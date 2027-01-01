import proofs.Sound.Optimizer.OptTrimWalk
import proofs.Sound.Run.ExecPath
import proofs.Sound.Optimizer.OptRegLe
import proofs.Sound.Optimizer.OptHopsBlocks

/-!
# `+trim-trace-hints` keeps the code

The code after runs every block that the walk reached without the pushes whose site does not stay and without the
pops whose frame does not stay (`trimMask`: the places of a body that stay).

**The relation on traces** (`TrR kp g t t'`, for the stack `g` of the sites of the frames this function pushed, top
first): `t` is `t'` with the frames of the sites that do not stay inserted.  Read from the top of `g`, the frame of
a site that stays is on top of both traces; the frame of a site that does not is on top of `t` alone; below `g`
both traces are the same (the caller's trace).  When every site of `g` stays, `t = t'` (`TrR.eq`).  Two stacks
that agree up to sites that stay (`SameKept`, what two ways into a block bring) are one to `TrR` (`TrR.same`).

**What reads the trace.**  An op that may crash (`trimKind` loud: `%inc`, `%cel`, `%lob`, `%spy`, `%nok`, the
calls, `%rtl`) puts the trace in a `%2` or hands it to a callee; at such an op every site of the stack stays
(`OpOK`, from the walk), so the traces are equal.  The same holds at an end that is not `%clq`, `%eqq`, `%brz`,
`%hop`.  A push that stays pushes the same frame on both traces (the registers are equal); a pop whose frame stays
pops the top of both (`TrR.inv_stay`).  The other ops pass the trace through.  So the tone, the registers and the
state are equal at every op that stays (`kept_pole`).

**The dropped ops** (`drop_pole`): a push whose site does not stay reads registers that `ReadsOK` says hold values
and puts a frame on the trace before alone; a pop whose frame does not stay takes the frame on top of the trace
before, which is that site's (`TrR.inv_drop`).  Neither crashes.

**The simulation** (`TrimI`): the same label, parameters, registers and state, the body after the body before at
the places that stay, the body before a suffix of the block's body whose prefix takes the stack of the block to
`gm`, and `TrR` of `gm` between the traces.  A step before is a step after or, for a dropped op, none; backward,
the code before first runs the dropped ops at its head (`trim_norm`), as in `dead_keeps`.

**The result**: `trim_keeps`, on a `topo` with `TopoOK` and bodies where a `%rtl` follows a call or a `%rtl`
(`rtlAdj`).  No other hypothesis on the blocks: where the frames of the code do not pair, the walk gives up.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Opt

open Nock Path

variable {Map : Type → Type} [HoonMap Map]

/-! ## Traces -/

/-- **The relation on traces**: `t` is `t'` with the frames of the sites of `g` that do not stay inserted. -/
inductive TrR (kp : Keep) : List Site → Trace → Trace → Prop
  | nil (t : Trace) : TrR kp [] t t
  | stay {s : Site} {g : List Site} {t t' : Trace} (f : Frame) :
      kp s = true → TrR kp g t t' → TrR kp (s :: g) (f :: t) (f :: t')
  | drop {s : Site} {g : List Site} {t t' : Trace} (f : Frame) :
      kp s = false → TrR kp g t t' → TrR kp (s :: g) (f :: t) t'

theorem TrR.eq {kp : Keep} : ∀ {g : List Site} {t t' : Trace}, TrR kp g t t' → (∀ s ∈ g, kp s = true) → t = t'
  | _, _, _, TrR.nil _, _ => rfl
  | _, _, _, TrR.stay f _ h, hg => by rw [h.eq fun s hs => hg s (List.mem_cons_of_mem _ hs)]
  | _, _, _, TrR.drop (s := s) _ hd _, hg => by rw [hg s List.mem_cons_self] at hd; cases hd

theorem TrR.inv_stay {kp : Keep} {s : Site} {g : List Site} {t t' : Trace} (h : TrR kp (s :: g) t t')
    (hs : kp s = true) : ∃ f t1 t1', t = f :: t1 ∧ t' = f :: t1' ∧ TrR kp g t1 t1' := by
  cases h with
  | stay f _ h => exact ⟨f, _, _, rfl, rfl, h⟩
  | drop f hd _ => rw [hs] at hd; cases hd

theorem TrR.inv_drop {kp : Keep} {s : Site} {g : List Site} {t t' : Trace} (h : TrR kp (s :: g) t t')
    (hs : kp s = false) : ∃ f t1, t = f :: t1 ∧ TrR kp g t1 t' := by
  cases h with
  | stay f hk _ => rw [hs] at hk; cases hk
  | drop f _ h => exact ⟨f, _, rfl, h⟩

/-- Two stacks that agree up to sites that stay are one to `TrR`. -/
theorem TrR.same {kp : Keep} : ∀ {c : List Site} {t t' : Trace}, TrR kp c t t' → ∀ {a : List Site},
    SameKept kp a c → TrR kp a t t'
  | _, _, _, TrR.nil t, a, h => by
    cases a with
    | nil => exact TrR.nil t
    | cons _ _ => exact h.elim
  | _, _, _, TrR.stay (s := s) f hs hr, a, h => by
    cases a with
    | nil => exact h.elim
    | cons a0 as =>
      obtain ⟨h1, h2⟩ := h
      refine TrR.stay f ?_ (hr.same h2)
      rcases h1 with rfl | ⟨h1, -⟩
      · exact hs
      · exact h1
  | _, _, _, TrR.drop (s := s) f hs hr, a, h => by
    cases a with
    | nil => exact h.elim
    | cons a0 as =>
      obtain ⟨h1, h2⟩ := h
      rcases h1 with rfl | ⟨-, h1⟩
      · exact TrR.drop f hs (hr.same h2)
      · rw [hs] at h1; cases h1

/-! ## One op -/

section
variable {σ : Type}

/-- The results of an op on the two traces: both crash, or the same tone,
registers and state, with `TrR` of `g` between the traces after a `%0`. -/
def TAg (kp : Keep) (g : List Site) :
    Option (Tone × Map (Option Noun) × Trace × σ) → Option (Tone × Map (Option Noun) × Trace × σ) → Prop
  | none, none => True
  | some (ton, R, t, s), some (ton', R', t', s') => ton = ton' ∧ R = R' ∧ s = s' ∧ (∀ n, ton = Tone.zero n → TrR kp g t t')
  | _, _ => False

theorem TAg.fwd {kp : Keep} {g : List Site} {r r' : Option (Tone × Map (Option Noun) × Trace × σ)}
    (h : TAg kp g r r') {ton : Tone} {R : Map (Option Noun)} {t : Trace} {s : σ} (hr : r = some (ton, R, t, s)) :
    ∃ t', r' = some (ton, R, t', s) ∧ (∀ n, ton = Tone.zero n → TrR kp g t t') := by
  subst hr
  match r', h with
  | some (ton', R', t', s'), h =>
    obtain ⟨rfl, rfl, rfl, h⟩ := h
    exact ⟨t', rfl, h⟩

theorem TAg.bwd {kp : Keep} {g : List Site} {r r' : Option (Tone × Map (Option Noun) × Trace × σ)}
    (h : TAg kp g r r') {ton : Tone} {R : Map (Option Noun)} {t' : Trace} {s : σ} (hr : r' = some (ton, R, t', s)) :
    ∃ t, r = some (ton, R, t, s) ∧ (∀ n, ton = Tone.zero n → TrR kp g t t') := by
  subst hr
  rcases r with _ | ⟨ton', R', t, s'⟩
  · exact h.elim
  · obtain ⟨rfl, rfl, rfl, h⟩ := h
    exact ⟨t, rfl, h⟩

theorem TAg.isSome {kp : Keep} {g : List Site} {r r' : Option (Tone × Map (Option Noun) × Trace × σ)}
    (h : TAg kp g r r') : r'.isSome = r.isSome := by
  match r, r', h with
  | none, none, _ => rfl
  | some _, some _, _ => rfl

/-- A `%0` of an op that may crash leaves the trace as it was. -/
theorem zero_trace {lib : Lib} {O : Oracle σ} {gul : Noun} {st : σ} {op : Pole} {R R2 : Map (Option Noun)}
    {t t2 : Trace} {st2 : σ} {n : Noun} (hk : trimKind op = TOp.loud)
    (h : execPole lib O gul st op R t = some (Tone.zero n, R2, t2, st2)) : t2 = t := by
  cases op with
  | nok u f d =>
    simp only [execPole, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, ⟨ton, s⟩, _, h⟩ := h
    cases ton <;> simp at h
    first | exact h.2.2.1.symm | exact h.2.1.symm | exact h.2.2.1 | exact h.2.1
  | cal a v d =>
    simp only [execPole, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, ⟨ton, s⟩, _, h⟩ := h
    cases ton <;> simp [afterCall] at h
    first | exact h.2.2.1.symm | exact h.2.1.symm | exact h.2.2.1 | exact h.2.1
  | caf a v d _ =>
    simp only [execPole, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, ⟨ton, s⟩, _, h⟩ := h
    cases ton <;> simp [afterCall] at h
    first | exact h.2.2.1.symm | exact h.2.1.symm | exact h.2.2.1 | exact h.2.1
  | cam a v d _ =>
    simp only [execPole, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, ⟨ton, s⟩, _, h⟩ := h
    cases ton <;> simp [afterCall] at h
    first | exact h.2.2.1.symm | exact h.2.1.symm | exact h.2.2.1 | exact h.2.1
  | csl a v d =>
    simp only [execPole, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, ⟨ton, s⟩, _, h⟩ := h
    cases ton <;> simp [afterCall] at h
    first | exact h.2.2.1.symm | exact h.2.1.symm | exact h.2.2.1 | exact h.2.1
  | csf a v d _ =>
    simp only [execPole, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, ⟨ton, s⟩, _, h⟩ := h
    cases ton <;> simp [afterCall] at h
    first | exact h.2.2.1.symm | exact h.2.1.symm | exact h.2.2.1 | exact h.2.1
  | csm a v d _ =>
    simp only [execPole, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, ⟨ton, s⟩, _, h⟩ := h
    cases ton <;> simp [afterCall] at h
    first | exact h.2.2.1.symm | exact h.2.1.symm | exact h.2.2.1 | exact h.2.1
  | spy e p d =>
    simp only [execPole, localPole, Option.map_eq_some_iff] at h
    obtain ⟨⟨ton, R', t'⟩, h, h'⟩ := h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h'
    split at h
    · simp at h
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨_, _, _, _, _, _, dr, _, h⟩ := h
      cases dr <;> simp at h
      exact h.2.2.symm
  | rtl i d => simp [execPole, localPole] at h
  | inc s d =>
    simp only [execPole, localPole, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    obtain ⟨⟨ton, R', t'⟩, ⟨v, _, h⟩, h'⟩ := h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h'
    cases v <;> simp at h <;> exact h.2.2.symm
  | cel p =>
    simp only [execPole, localPole, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    obtain ⟨⟨ton, R', t'⟩, ⟨v, _, h⟩, h'⟩ := h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h'
    cases v <;> simp at h <;> exact h.2.2.symm
  | lob p =>
    simp only [execPole, localPole, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    obtain ⟨⟨ton, R', t'⟩, ⟨v, _, h⟩, h'⟩ := h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h'
    split at h <;> simp at h
    exact h.2.2.symm
  | _ => simp [trimKind, notCrashing] at hk

theorem tag_refl {kp : Keep} {g : List Site} {t : Trace} {r : Option (Tone × Map (Option Noun) × Trace × σ)}
    (hr : TrR kp g t t) (h : ∀ ton R2 t2 s2 n, r = some (ton, R2, t2, s2) → ton = Tone.zero n → t2 = t) :
    TAg kp g r r := by
  rcases r with _ | ⟨ton, R2, t2, s2⟩
  · trivial
  · exact ⟨rfl, rfl, rfl, fun n hn => by rw [h ton R2 t2 s2 n rfl hn]; exact hr⟩

/-- A push puts one frame on the trace and changes nothing else. -/
theorem push_exec {lib : Lib} {O : Oracle σ} {gul : Noun} {st : σ} {op : Pole} {R R2 : Map (Option Noun)}
    {t t2 : Trace} {st2 : σ} {ton : Tone} {stay : Bool} (he : trimKind op = TOp.push stay)
    (h : execPole lib O gul st op R t = some (ton, R2, t2, st2)) :
    ton = Tone.zero (A 0) ∧ R2 = R ∧ st2 = st ∧ ∃ f, t2 = f :: t := by
  cases op with
  | htp n p f =>
    simp only [execPole, localPole, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    obtain ⟨_, ⟨v, _, h⟩, h'⟩ := h
    simp only [Option.some.injEq] at h; subst h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h'
    exact ⟨rfl, rfl, rfl, _, rfl⟩
  | hmp a v f =>
    simp only [execPole, localPole, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    obtain ⟨_, ⟨vs, _, h⟩, h'⟩ := h
    simp only [Option.some.injEq] at h; subst h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h'
    exact ⟨rfl, rfl, rfl, _, rfl⟩
  | hcp n f =>
    simp only [execPole, localPole, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, _, rfl⟩
  | _ => simp [trimKind, notCrashing] at he

/-- A pop pops the trace and changes nothing else. -/
theorem pop_exec {lib : Lib} {O : Oracle σ} {gul : Noun} {st : σ} {op : Pole} {R R2 : Map (Option Noun)}
    {t t2 : Trace} {st2 : σ} {ton : Tone} (he : trimKind op = TOp.pop)
    (h : execPole lib O gul st op R t = some (ton, R2, t2, st2)) :
    ton = Tone.zero (A 0) ∧ R2 = R ∧ st2 = st ∧ popTrace t = some t2 := by
  cases op with
  | hte =>
    simp only [execPole, localPole] at h
    rcases hp : popTrace t with _ | t1
    · rw [hp] at h; cases h
    · rw [hp] at h
      simp only [Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨rfl, rfl, rfl, rfl⟩
  | _ => simp [trimKind, notCrashing] at he

/-- What the test of the last loop says of an op that goes. -/
theorem trimDrops_true {kp : Keep} {ends : Ends} {s : Site} {op : Pole} (h : trimDrops kp ends s op = true) :
    (∃ stay, trimKind op = TOp.push stay ∧ kp s = false) ∨
      (trimKind op = TOp.pop ∧ ∃ e, ends s = some e ∧ kp e = false) := by
  unfold trimDrops at h
  cases hk : trimKind op with
  | push stay => rw [hk] at h; exact Or.inl ⟨stay, rfl, by simpa using h⟩
  | pop =>
    rw [hk] at h
    simp only at h
    cases he : ends s with
    | none => rw [he] at h; cases h
    | some e => rw [he] at h; exact Or.inr ⟨rfl, e, rfl, by simpa using h⟩
  | quiet => rw [hk] at h; cases h
  | loud => rw [hk] at h; cases h

/-- An op that goes is no call: `+eval-blob` does nothing behind it. -/
theorem trimDrops_partsOf {kp : Keep} {ends : Ends} {s : Site} {p : Pole} (h : trimDrops kp ends s p = true) :
    p.partsOf = none := by
  cases p <;> first | rfl | simp [trimDrops, trimKind, notCrashing] at h

/-- The pass keeps every `%cal`, `%caf` and `%rtl`. -/
theorem trimDrops_opens (kp : Keep) (ends : Ends) (s : Site) (q : Pole) (h : q.opensParts = true) :
    trimDrops kp ends s q = false := by
  cases q <;> first | rfl | simp [Pole.opensParts, Pole.isRtl, Pole.partsOf] at h

/-- **A dropped op** steps the code before alone, with `TrR` kept. -/
theorem drop_pole {lib : Lib} {O : Oracle σ} {gul : Noun} {st : σ} {op : Pole} {R R2 : Map (Option Noun)}
    {kp : Keep} {ends : Ends} {s : Site} {gm g1 : List Site} {t t' t2 : Trace} {st2 : σ} {ton : Tone}
    (hr : TrR kp gm t t') (hb : stkOp s gm (trimKind op) = some g1) (hok : OpOK kp ends s gm op)
    (hd : trimDrops kp ends s op = true) (h : execPole lib O gul st op R t = some (ton, R2, t2, st2)) :
    ton = Tone.zero (A 0) ∧ R2 = R ∧ st2 = st ∧ TrR kp g1 t2 t' := by
  rcases trimDrops_true hd with ⟨stay, hk, hs⟩ | ⟨hk, e, he, hs⟩
  · obtain ⟨h1, h2, h3, f, rfl⟩ := push_exec hk h
    rw [hk] at hb
    simp only [stkOp, Option.some.injEq] at hb
    subst hb
    exact ⟨h1, h2, h3, TrR.drop f hs hr⟩
  · obtain ⟨h1, h2, h3, hp⟩ := pop_exec hk h
    unfold OpOK at hok
    rw [hk] at hok
    obtain ⟨e', g', rfl, he'⟩ := hok
    rw [he] at he'
    cases he'
    rw [hk] at hb
    simp only [stkOp, Option.some.injEq] at hb
    subst hb
    obtain ⟨f, t1, rfl, h4⟩ := hr.inv_drop hs
    simp only [popTrace, Option.some.injEq] at hp
    subst hp
    exact ⟨h1, h2, h3, h4⟩

/-- **A dropped op does not crash**: its reads hold values and a pop finds a frame. -/
theorem drop_isSome {lib : Lib} {O : Oracle σ} {gul : Noun} {st : σ} {op : Pole} {R : Map (Option Noun)}
    {kp : Keep} {ends : Ends} {s : Site} {gm : List Site} {t t' : Trace}
    (hr : TrR kp gm t t') (hok : OpOK kp ends s gm op) (hd : trimDrops kp ends s op = true)
    (hrd : ∀ r ∈ poleReads gul op, ∃ v, read r R = some v) : (execPole lib O gul st op R t).isSome := by
  cases op with
  | htp n p f =>
    obtain ⟨v, hv⟩ := hrd p (by simp [poleReads])
    simp [execPole, localPole, hv]
  | hmp a v f =>
    have : ∃ vs, v.mapM (read · R) = some vs := by
      have key : ∀ l : List Nat, (∀ r ∈ l, ∃ v, read r R = some v) → ∃ vs, l.mapM (read · R) = some vs := by
        intro l; induction l with
        | nil => intro _; exact ⟨[], rfl⟩
        | cons a l ih =>
          intro hl
          obtain ⟨va, hva⟩ := hl a List.mem_cons_self
          obtain ⟨vs, hvs⟩ := ih fun r hr => hl r (List.mem_cons_of_mem _ hr)
          exact ⟨va :: vs, by simp [List.mapM_cons, hva, hvs]⟩
      exact key v (fun r hr => hrd r (by simpa [poleReads] using hr))
    obtain ⟨vs, hvs⟩ := this
    simp [execPole, localPole, hvs]
  | hcp n f => simp [execPole, localPole]
  | hte =>
    rcases trimDrops_true hd with ⟨stay, hk, -⟩ | ⟨-, e, he, hs⟩
    · simp [trimKind] at hk
    · have hok' : ∃ e g', gm = e :: g' ∧ ends s = some e := hok
      obtain ⟨e', g', rfl, he'⟩ := hok'
      rw [he] at he'
      cases he'
      obtain ⟨f', t1, rfl, -⟩ := hr.inv_drop hs
      simp [execPole, localPole, popTrace]
  | _ => simp [trimDrops, trimKind, notCrashing] at hd

/-- **A kept op** gives the same tone, registers and state on the two traces, with `TrR` kept: a push that stays
pushes the same frame on both, a pop whose frame stays pops the top of both, an op that may crash sees equal
traces, the others pass the trace through. -/
theorem kept_pole {lib : Lib} {O : Oracle σ} {gul : Noun} {st : σ} {op : Pole} {R : Map (Option Noun)}
    {kp : Keep} {ends : Ends} {s : Site} {gm g1 : List Site} {t t' : Trace} (hr : TrR kp gm t t')
    (hb : stkOp s gm (trimKind op) = some g1) (hok : OpOK kp ends s gm op)
    (hd : trimDrops kp ends s op = false) :
    TAg kp g1 (execPole lib O gul st op R t) (execPole lib O gul st op R t') := by
  have crash : trimKind op = TOp.loud →
      TAg kp g1 (execPole lib O gul st op R t) (execPole lib O gul st op R t') := by
    intro hk
    have hall : ∀ e ∈ gm, kp e = true := by unfold OpOK at hok; rw [hk] at hok; exact hok
    have htt := hr.eq hall
    subst htt
    rw [hk] at hb
    simp only [stkOp, Option.some.injEq] at hb
    subst hb
    exact tag_refl hr fun ton R2 t2 s2 n h hz => by subst hz; exact zero_trace hk h
  have push : ∀ (stay : Bool) (f : Frame), trimKind op = TOp.push stay →
      execPole lib O gul st op R t = (execPole lib O gul st op R []).map (fun x => (x.1, x.2.1, f :: t, x.2.2.2)) →
      execPole lib O gul st op R t' = (execPole lib O gul st op R []).map (fun x => (x.1, x.2.1, f :: t', x.2.2.2)) →
      TAg kp g1 (execPole lib O gul st op R t) (execPole lib O gul st op R t') := by
    intro stay f hk h1 h2
    have hs : kp s = true := by
      simp only [trimDrops, hk, Bool.not_eq_false'] at hd
      exact hd
    rw [hk] at hb
    simp only [stkOp, Option.some.injEq] at hb
    subst hb
    rw [h1, h2]
    rcases execPole lib O gul st op R [] with _ | ⟨a, b, c, d⟩
    · trivial
    · exact ⟨rfl, rfl, rfl, fun _ _ => TrR.stay f hs hr⟩
  have quiet : ∀ r : Option (Map (Option Noun)), trimKind op = TOp.quiet →
      (∀ u : Trace, execPole lib O gul st op R u = r.map fun R2 => (Tone.zero (A 0), R2, u, st)) →
      TAg kp g1 (execPole lib O gul st op R t) (execPole lib O gul st op R t') := by
    intro r hk h
    rw [hk] at hb
    simp only [stkOp, Option.some.injEq] at hb
    subst hb
    rw [h, h]
    rcases r with _ | R2
    · trivial
    · exact ⟨rfl, rfl, rfl, fun _ _ => hr⟩
  cases op with
  | imm n d => exact quiet (some (store d n R)) rfl fun u => rfl
  | mov a d => exact quiet (move a d R) rfl fun u => by simp only [execPole, localPole]; cases move a d R <;> rfl
  | con a b d =>
    exact quiet ((read a R).bind fun va => (read b R).bind fun vb => some (store d (C va vb) R)) rfl fun u => by
      simp only [execPole, localPole]; cases read a R <;> cases read b R <;> rfl
  | hed a d =>
    refine quiet ((read a R).bind fun v => match v with
      | Noun.cell x _ => some (store d x R)
      | Noun.atom _ => none) rfl fun u => ?_
    simp only [execPole, localPole]
    cases ea : read a R with
    | none => rfl
    | some v => cases v <;> rfl
  | tal a d =>
    refine quiet ((read a R).bind fun v => match v with
      | Noun.cell _ y => some (store d y R)
      | Noun.atom _ => none) rfl fun u => ?_
    simp only [execPole, localPole]
    cases ea : read a R with
    | none => rfl
    | some v => cases v <;> rfl
  | equ a b =>
    exact quiet ((read a R).bind fun _ => (read b R).bind fun _ => some R) rfl fun u => by
      simp only [execPole, localPole]; cases read a R <;> cases read b R <;> rfl
  | hsp a b => exact quiet (some R) rfl fun u => rfl
  | hse a b => exact quiet (some R) rfl fun u => rfl
  | hdp n p f => exact quiet (some R) rfl fun u => rfl
  | hde n p f => exact quiet (some R) rfl fun u => rfl
  | htp n p f =>
    cases ea : read p R with
    | none =>
      have : ∀ u : Trace, execPole lib O gul st (Pole.htp n p f) R u = none := fun u => by
        simp [execPole, localPole, ea]
      rw [this, this]; trivial
    | some v =>
      exact push _ (n.toNat, v) rfl (by simp [execPole, localPole, ea]) (by simp [execPole, localPole, ea])
  | hmp a v f =>
    cases ea : v.mapM (read · R) with
    | none =>
      have : ∀ u : Trace, execPole lib O gul st (Pole.hmp a v f) R u = none := fun u => by
        simp [execPole, localPole, ea]
      rw [this, this]; trivial
    | some vs =>
      exact push _ (Tag.meaf, C a.toNoun (listNoun id vs)) rfl (by simp [execPole, localPole, ea])
        (by simp [execPole, localPole, ea])
  | hcp n f => exact push _ (Tag.meac, n) rfl (by simp [execPole, localPole]) (by simp [execPole, localPole])
  | hte =>
    have hok' : ∃ e g', gm = e :: g' ∧ ends s = some e := hok
    obtain ⟨e, g', rfl, he⟩ := hok'
    have hs : kp e = true := by
      have hd' : (match ends s with
        | none => false
        | some e => !kp e) = false := hd
      rw [he] at hd'
      simpa using hd'
    have hb' : some g' = some g1 := hb
    cases hb'
    obtain ⟨f, t1, t1', rfl, rfl, h1⟩ := hr.inv_stay hs
    simp only [execPole, localPole, popTrace, Option.bind_some, Option.map_some]
    exact ⟨rfl, rfl, rfl, fun _ _ => h1⟩
  | inc => exact crash rfl
  | cel => exact crash rfl
  | lob => exact crash rfl
  | rtl => exact crash rfl
  | spy => exact crash rfl
  | nok => exact crash rfl
  | cal => exact crash rfl
  | caf => exact crash rfl
  | cam => exact crash rfl
  | csl => exact crash rfl
  | csf => exact crash rfl
  | csm => exact crash rfl

end

/-! ## The places that stay -/

/-- **The places of a body that stay**: in a block that the walk gave a stack, every place but the pushes and the
pops that go. -/
def trimMask (bl : Map Blob) (S : TSt Map) (o : Nat) (k : Nat) : Bool :=
  match HoonMap.get bl o with
  | none => true
  | some b =>
    match b.body[k]? with
    | none => true
    | some op => !((HoonMap.get S.stk o).isSome && trimDrops S.keep S.ends (o, k) op)

theorem mfilt_true : ∀ (l : List Pole) (m : Nat → Bool), (∀ k, k < l.length → m k = true) → mfilt m l = l
  | [], _, _ => rfl
  | a :: l, m, h => by
    rw [mfilt_cons_pos _ _ (h 0 (Nat.succ_pos _)), mfilt_true l _ fun k hk => h (k + 1) (Nat.succ_lt_succ hk)]

/-- The last loop of the pass is the body at the places where the test fails. -/
theorem trimOps_eq (kp : Keep) (ends : Ends) (o : Nat) : ∀ (ops : List Pole) (i : Nat) (m : Nat → Bool),
    (∀ k op, ops[k]? = some op → m k = !trimDrops kp ends (o, i + k) op) → trimOps kp ends o i ops = mfilt m ops
  | [], _, _, _ => rfl
  | op :: ops, i, m, h => by
    have h0 := h 0 op rfl
    have ht := trimOps_eq kp ends o ops (i + 1) (fun k => m (k + 1)) fun k q hq => by
      have := h (k + 1) q (by simpa using hq)
      rw [this, show i + (k + 1) = i + 1 + k by omega]
    rw [Nat.add_zero] at h0
    unfold trimOps
    cases hd : trimDrops kp ends (o, i) op with
    | true =>
      rw [hd] at h0
      rw [mfilt_cons_neg _ _ (by simp [h0]), ← ht]; rfl
    | false =>
      rw [hd] at h0
      rw [mfilt_cons_pos _ _ (by simp [h0]), ← ht]; rfl

/-- The gate of the pass at a block of the map: the body at the places that stay. -/
theorem trimBlob_eq {bl : Map Blob} (S : TSt Map) {o : Nat} {b : Blob} (hb : HoonMap.get bl o = some b) :
    trimBlob S o b = { b with body := mfilt (trimMask bl S o) b.body } := by
  unfold trimBlob
  cases hs : (HoonMap.get S.stk o).isSome with
  | false =>
    rw [ite_eq_right (by simp)]
    rw [mfilt_true b.body _ fun k hk => by
      simp only [trimMask, hb, hs, Bool.false_and, Bool.not_false]
      cases b.body[k]? <;> rfl]
  | true =>
    rw [ite_eq_left rfl]
    rw [trimOps_eq S.keep S.ends o b.body 0 (trimMask bl S o) fun k op hk => by
      simp only [trimMask, hb, hk, hs, Bool.true_and, Nat.zero_add]]

/-- The place of the next op of a body, by the test of the pass. -/
theorem trimMask_at {bl : Map Blob} {S : TSt Map} {o : Nat} {b0 : Blob} {pre rest : List Pole} {p : Pole}
    (hb : HoonMap.get bl o = some b0) (hpre : b0.body = pre ++ p :: rest) (hs : (HoonMap.get S.stk o).isSome) :
    trimMask bl S o pre.length = !trimDrops S.keep S.ends (o, pre.length) p := by
  simp only [trimMask, hb, hpre, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
    hs, Bool.true_and]

/-- The pass keeps every `%cal`, `%caf` and `%rtl`. -/
theorem trimMask_opens {bl : Map Blob} {S : TSt Map} {o : Nat} {b0 : Blob} {k : Nat} {q : Pole}
    (hb : HoonMap.get bl o = some b0) (hk : b0.body[k]? = some q) (hq : q.opensParts = true) :
    trimMask bl S o k = true := by
  simp only [trimMask, hb, hk, trimDrops_opens _ _ _ q hq, Bool.and_false, Bool.not_false]

/-- The `%rtl` ops that a call takes with it leave the stack of frames as it is. -/
theorem stkBody_rtls (o : Nat) : ∀ (tk : List Pole) (i : Nat) (g : List Site),
    (∀ q ∈ tk, q.isRtl = true) → stkBody o i tk g = some g
  | [], _, _, _ => rfl
  | q :: tk, i, g, h => by
    have hq := h q List.mem_cons_self
    have ht : ∀ q' ∈ tk, q'.isRtl = true := fun q' hq' => h q' (List.mem_cons_of_mem _ hq')
    cases q <;> simp [Pole.isRtl] at hq
    simp only [stkBody, trimKind, notCrashing, Bool.false_eq_true, ite_false, stkOp, Option.bind_some]
    exact stkBody_rtls o tk (i + 1) g ht

/-! ## The simulation -/

section Sim
variable {σ : Type} {lib : Lib} {O : Oracle σ} {gul : Noun} {c c' : Straight Map} {S : TSt Map}

/-- **The relation**: the same label, parameters, registers and state; the body before is a suffix of its block's
body, the body after is that suffix at the places that stay; the prefix takes the stack of the block to `gm`, and
the traces are in `TrR` of `gm`. -/
def TrimI (bl : Map Blob) (S : TSt Map) (x x' : Cfg σ Map) : Prop :=
  x'.lab = x.lab ∧ x'.params = x.params ∧ x'.regs = x.regs ∧ x'.st = x.st ∧ Reach bl x.lab ∧
  ∃ b0 pre top gm, HoonMap.get bl x.lab = some b0 ∧ x.b.fin = b0.fin ∧ b0.body = pre ++ x.b.body ∧
    x'.b = { x.b with body := mfilt (fun k => trimMask bl S x.lab (k + pre.length)) x.b.body } ∧
    HoonMap.get S.stk x.lab = some top ∧ stkBody x.lab 0 pre top = some gm ∧ TrR S.keep gm x.t x'.t

/-- The head of the body before is a dropped op. -/
def TDropped (bl : Map Blob) (S : TSt Map) (x : Cfg σ Map) : Prop :=
  x.params = [] ∧ x.b.par = [] ∧ ∃ b0 pre p rest, HoonMap.get bl x.lab = some b0 ∧ b0.body = pre ++ p :: rest ∧
    x.b.body = p :: rest ∧ trimDrops S.keep S.ends (x.lab, pre.length) p = true

/-- At a dropped op the code before steps or crashes: no end. -/
theorem tdropped_endOf {x : Cfg σ Map} (hd : TDropped c.blocks S x) : endOf lib O gul x = none := by
  obtain ⟨hp, hq, b0, pre, p, rest, -, -, hbd, hdr⟩ := hd
  unfold endOf
  split
  · rfl
  rw [hbd]
  simp only
  cases e : execPole lib O gul x.st p x.regs x.t with
  | none => rfl
  | some r =>
    obtain ⟨ton, R2, t2, st2⟩ := r
    rcases trimDrops_true hdr with ⟨stay, hk, -⟩ | ⟨hk, -⟩
    · obtain ⟨rfl, -⟩ := push_exec hk e; rfl
    · obtain ⟨rfl, -⟩ := pop_exec hk e; rfl

variable (TO : TrimOK c.blocks S)
  (hc' : ∀ o, HoonMap.get c'.blocks o = (HoonMap.get c.blocks o).map fun b =>
    { b with body := mfilt (trimMask c.blocks S o) b.body })
  (hadj : ∀ o b, HoonMap.get c.blocks o = some b → rtlAdj b.body = true)
include TO

/-- The facts at the next op of the body before. -/
theorem trimI_op {x x' : Cfg σ Map} {p : Pole} {rest : List Pole} (hr : TrimI c.blocks S x x')
    (hbd : x.b.body = p :: rest) :
    ∃ b0 pre top gm g1, HoonMap.get c.blocks x.lab = some b0 ∧ x.b.fin = b0.fin ∧ b0.body = pre ++ p :: rest ∧
      HoonMap.get S.stk x.lab = some top ∧ stkBody x.lab 0 pre top = some gm ∧ TrR S.keep gm x.t x'.t ∧
      stkOp (x.lab, pre.length) gm (trimKind p) = some g1 ∧ stkBody x.lab 0 (pre ++ [p]) top = some g1 ∧
      OpOK S.keep S.ends (x.lab, pre.length) gm p ∧
      x'.b = { x.b with body := mfilt (fun k => trimMask c.blocks S x.lab (k + pre.length)) x.b.body } ∧
      trimMask c.blocks S x.lab pre.length = !trimDrops S.keep S.ends (x.lab, pre.length) p := by
  obtain ⟨-, -, -, -, hreach, b0, pre, top, gm, hb0, hfin, hpre, hb', htop, hgm, htr⟩ := hr
  rw [hbd] at hpre
  obtain ⟨top', g, htop', hbody, hops, -, -⟩ := TO.2 x.lab b0 hreach hb0
  rw [htop] at htop'
  cases htop'
  have hbody' := hbody
  rw [hpre, stkBody_append, hgm, Option.bind_some] at hbody'
  simp only [stkBody, Nat.zero_add, Option.bind_eq_some_iff] at hbody'
  obtain ⟨g1, hg1, -⟩ := hbody'
  refine ⟨b0, pre, top, gm, g1, hb0, hfin, hpre, htop, hgm, htr, hg1, ?_, ?_, hb',
    trimMask_at hb0 hpre (by rw [htop]; rfl)⟩
  · rw [stkBody_append, hgm, Option.bind_some]
    simp only [stkBody, Nat.zero_add, hg1, Option.bind_some]
  · exact hops pre p rest gm hpre hgm

/-- At the end of the body before, the stack agrees with the one every jump target starts with, and a loud end
sees equal traces. -/
theorem trimI_fin {x x' : Cfg σ Map} (hr : TrimI c.blocks S x x') (hbd : x.b.body = []) :
    ∃ b0, HoonMap.get c.blocks x.lab = some b0 ∧ x.b.fin = b0.fin ∧
      (∀ j ∈ getJmps b0.fin, ∃ had, HoonMap.get S.stk j.there = some had ∧ TrR S.keep had x.t x'.t) ∧
      (finQuiet x.b.fin = false → x.t = x'.t) := by
  obtain ⟨-, -, -, -, hreach, b0, pre, top, gm, hb0, hfin, hpre, -, htop, hgm, htr⟩ := hr
  rw [hbd, List.append_nil] at hpre
  obtain ⟨top', g, htop', hbody, -, hloud, hj⟩ := TO.2 x.lab b0 hreach hb0
  rw [htop] at htop'
  cases htop'
  rw [hpre, hgm] at hbody
  cases hbody
  refine ⟨b0, hb0, hfin, fun j hjm => ?_, fun hq => htr.eq (hloud (by rw [← hfin]; exact hq))⟩
  obtain ⟨had, hhad, hsame⟩ := hj j hjm
  exact ⟨had, hhad, htr.same hsame⟩

include hc'

/-- The jump after from the jump before. -/
theorem trim_jump {x x' : Cfg σ Map} {j : Jmp} {b2 : Blob} (hr : TrimI c.blocks S x x')
    (hbd : x.b.body = []) (htk : taken x.regs x.b.fin = some j) (hb2 : HoonMap.get c.blocks j.there = some b2) :
    HoonMap.get c'.blocks j.there = some { b2 with body := mfilt (trimMask c.blocks S j.there) b2.body } ∧
    TrimI c.blocks S (⟨j.there, b2, j.args, x.regs, x.t, x.st⟩ : Cfg σ Map)
      ⟨j.there, { b2 with body := mfilt (trimMask c.blocks S j.there) b2.body }, j.args, x'.regs, x'.t, x'.st⟩ := by
  obtain ⟨b0, hb0, hfin, hK, -⟩ := trimI_fin TO hr hbd
  have hreach := hr.2.2.2.2.1
  rw [hfin] at htk
  obtain ⟨had, hhad, htr⟩ := hK j (taken_mem htk)
  exact ⟨by rw [hc', hb2]; rfl, rfl, rfl, hr.2.2.1, hr.2.2.2.1, Reach.jump hreach hb0 (taken_mem htk),
    b2, [], had, had, hb2, rfl, rfl, rfl, hhad, rfl, htr⟩

include hadj

/-- **Forward**: a step of the code before is a step after or none. -/
theorem trim_fwd_step {x y x' : Cfg σ Map} {es : List (Nat × Nat)} (hs : Step lib O c gul x es y)
    (hr : TrimI c.blocks S x x') :
    ∃ es' y', Steps lib O c' gul x' es' y' ∧ TrimI c.blocks S y y' := by
  obtain ⟨lab, b, params, regs, t, st⟩ := x
  obtain ⟨lab', b', params', regs', t', st'⟩ := x'
  have hr0 := hr
  obtain ⟨hl, hpe, hrg, hst, hreach, hrest⟩ := hr
  simp only at hl hpe hrg hst hreach hrest
  subst lab' params' regs' st'
  cases hs with
  | pass hne hR =>
    obtain ⟨b0, pre, top, gm, h1, h2, h3, h4, h5, h6, h7⟩ := hrest
    subst h4
    exact ⟨_, _, Steps.step (Step.pass (x := ⟨lab, _, params, regs, t', st⟩) hne hR) (Steps.refl _),
      rfl, rfl, rfl, rfl, hreach, b0, pre, top, gm, h1, h2, h3, rfl, h5, h6, h7⟩
  | @op p rest n R2 t2 st2 R3 rest3 hp hq hbd hpole htp =>
    simp only at hp hq hbd hpole htp
    subst hp
    obtain ⟨b0, pre, top, gm, g1, hb0, hfin, hpre, htop, hgm, htr, hg1, hpre1, hok, hb', hmask⟩ :=
      trimI_op TO hr0 hbd
    simp only at hb0 hfin hgm htr hpre1 hok hb' hmask htop hg1
    subst hb'
    cases hk : trimDrops S.keep S.ends (lab, pre.length) p with
    | true =>
      obtain ⟨-, rfl, rfl, htr2⟩ := drop_pole htr hg1 hok hk hpole
      rw [takeParts_none _ (trimDrops_partsOf hk)] at htp
      simp only [Option.some.injEq, Prod.mk.injEq] at htp
      obtain ⟨rfl, rfl⟩ := htp
      refine ⟨[], _, Steps.refl _, rfl, rfl, rfl, rfl, hreach, b0, pre ++ [p], top, g1, hb0, hfin,
        by rw [hpre]; simp, ?_, htop, hpre1, htr2⟩
      simp only [hbd]
      rw [mfilt_cons_neg _ _ (by simp only [Nat.zero_add, hmask, hk]; simp)]
      congr 1
      exact mfilt_congr _ fun k _ => by simp only [List.length_append, List.length_singleton]; congr 1; omega
    | false =>
      have hkp := kept_pole (lib := lib) (O := O) (gul := gul) (st := st) (R := regs) htr hg1 hok hk
      obtain ⟨t2', h2', htr2⟩ := hkp.fwd hpole
      obtain ⟨tk, hsplit, htk⟩ := takeParts_split htp
      have hadj1 : rtlAdj rest = true := rtlAdj_tail (rtlAdj_suffix (hadj _ _ hb0) ⟨pre, hpre.symm⟩)
      have hm0 : trimMask c.blocks S lab (0 + pre.length) = true := by
        rw [Nat.zero_add, hmask, hk]; rfl
      have hopens : ∀ k q, rest[k]? = some q → q.opensParts = true →
          trimMask c.blocks S lab (k + 1 + pre.length) = true := fun k q hkq hq' =>
        trimMask_opens hb0 (by
          rw [hpre, List.getElem?_append_right (by omega),
            show k + 1 + pre.length - pre.length = k + 1 by omega, List.getElem?_cons_succ]
          exact hkq) hq'
      have htp' := takeParts_mfilt (fun k => trimMask c.blocks S lab (k + 1 + pre.length)) (O.rets st2) p
        hopens hadj1 R2
      rw [htp] at htp'
      simp only [Option.map_some] at htp'
      refine ⟨_, _, Steps.step (Step.op (x := ⟨lab, _, [], regs, t', st⟩)
        (rest := mfilt (fun k => trimMask c.blocks S lab (k + 1 + pre.length)) rest) rfl hq
        (by simp only [hbd]; rw [mfilt_cons_pos _ _ hm0]) h2' htp') (Steps.refl _),
        rfl, rfl, rfl, rfl, hreach, b0, pre ++ p :: tk, top, g1, hb0, hfin, by rw [hpre, hsplit]; simp, ?_, htop, ?_,
        htr2 n rfl⟩
      · simp only
        congr 1
        refine mfilt_congr _ fun k _ => ?_
        have hl : rest.length - rest3.length = tk.length := by rw [hsplit]; simp
        simp only [hl, List.length_append, List.length_cons]
        congr 1; omega
      · rw [show pre ++ p :: tk = (pre ++ [p]) ++ tk by simp, stkBody_append, hpre1]
        exact stkBody_rtls lab tk _ g1 htk
  | @jump j b2 hp hq hbd htk hb2 =>
    simp only at hp hq hbd htk hb2
    subst hp
    obtain ⟨hb2', hr2⟩ := trim_jump TO hc' hr0 hbd htk hb2
    obtain ⟨b0, pre, top, gm, h1, h2, h3, h4, h5, h6, h7⟩ := hrest
    subst h4
    exact ⟨_, _, Steps.step (Step.jump (x := ⟨lab, _, [], regs, t', st⟩)
      rfl hq (by simp [hbd, mfilt]) htk hb2') (Steps.refl _), hr2⟩

/-- **Backward**: out of the normal form, a step after is matched by one step before. -/
theorem trim_bwd_step {x x' y' : Cfg σ Map} {es' : List (Nat × Nat)} (hs : Step lib O c' gul x' es' y')
    (hr : TrimI c.blocks S x x') (hnd : ¬ TDropped c.blocks S x) :
    ∃ es y, Steps lib O c gul x es y ∧ TrimI c.blocks S y y' := by
  obtain ⟨lab, b, params, regs, t, st⟩ := x
  obtain ⟨lab', b', params', regs', t', st'⟩ := x'
  have hr0 := hr
  obtain ⟨hl, hpe, hrg, hst, hreach, hrest⟩ := hr
  simp only at hl hpe hrg hst hreach hrest
  subst lab' params' regs' st'
  cases hs with
  | @pass R1 hne hR =>
    simp only at hne hR
    obtain ⟨b0, pre, top, gm, h1, h2, h3, h4, h5, h6, h7⟩ := hrest
    subst h4
    exact ⟨_, _, Steps.step (Step.pass (x := ⟨lab, b, params, regs, t, st⟩) hne hR) (Steps.refl _),
      rfl, rfl, rfl, rfl, hreach, b0, pre, top, gm, h1, h2, h3, rfl, h5, h6, h7⟩
  | @op p rest' n R2 t2' st2 R3 rest3' hp hq hbd hpole htp =>
    simp only at hp hq hbd hpole htp
    subst hp
    cases hb : b.body with
    | nil =>
      obtain ⟨b0, pre, top, gm, h1, h2, h3, h4, h5, h6, h7⟩ := hrest
      subst h4
      simp [hb, mfilt] at hbd
    | cons q rest =>
      obtain ⟨b0, pre, top, gm, g1, hb0, hfin, hpre, htop, hgm, htr, hg1, hpre1, hok, hb', hmask⟩ :=
        trimI_op TO hr0 hb
      simp only at hb0 hfin hgm htr hpre1 hok hb' hmask htop hg1
      subst hb'
      have hq0 : b.par = [] := hq
      cases hk : trimDrops S.keep S.ends (lab, pre.length) q with
      | true => exact (hnd ⟨rfl, hq0, b0, pre, q, rest, hb0, hpre, hb, hk⟩).elim
      | false =>
        have hm0 : trimMask c.blocks S lab (0 + pre.length) = true := by
          rw [Nat.zero_add, hmask, hk]; rfl
        simp only [hb] at hbd
        rw [mfilt_cons_pos _ _ hm0] at hbd
        simp only [List.cons.injEq] at hbd
        obtain ⟨rfl, rfl⟩ := hbd
        have hkp := kept_pole (lib := lib) (O := O) (gul := gul) (st := st) (R := regs) htr hg1 hok hk
        obtain ⟨t2, h2, htr2⟩ := hkp.bwd hpole
        have hadj1 : rtlAdj rest = true := rtlAdj_tail (rtlAdj_suffix (hadj _ _ hb0) ⟨pre, hpre.symm⟩)
        have hopens : ∀ k r, rest[k]? = some r → r.opensParts = true →
            trimMask c.blocks S lab (k + 1 + pre.length) = true := fun k r hkr hr' =>
          trimMask_opens hb0 (by
            rw [hpre, List.getElem?_append_right (by omega),
              show k + 1 + pre.length - pre.length = k + 1 by omega, List.getElem?_cons_succ]
            exact hkr) hr'
        rw [takeParts_mfilt (fun k => trimMask c.blocks S lab (k + 1 + pre.length)) (O.rets st2) q
          hopens hadj1 R2] at htp
        obtain ⟨⟨R3', rest3⟩, htp0, e⟩ := Option.map_eq_some_iff.mp htp
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        obtain ⟨tk, hsplit, htk⟩ := takeParts_split htp0
        refine ⟨_, _, Steps.step (Step.op (x := ⟨lab, b, [], regs, t, st⟩) (rest := rest) rfl hq0 hb h2 htp0)
          (Steps.refl _),
          rfl, rfl, rfl, rfl, hreach, b0, pre ++ q :: tk, top, g1, hb0, hfin, by rw [hpre, hsplit]; simp, ?_, htop,
          ?_, htr2 n rfl⟩
        · simp only
          congr 1
          refine mfilt_congr _ fun k _ => ?_
          have hl : rest.length - rest3.length = tk.length := by rw [hsplit]; simp
          simp only [hl, List.length_append, List.length_cons]
          congr 1; omega
        · rw [show pre ++ q :: tk = (pre ++ [q]) ++ tk by simp, stkBody_append, hpre1]
          exact stkBody_rtls lab tk _ g1 htk
  | @jump j b2' hp hq hbd htk' hb2' =>
    simp only at hp hq hbd htk' hb2'
    subst hp
    obtain ⟨b0, pre, top, gm, h1, h2, h3, h4, h5, h6, h7⟩ := hrest
    subst h4
    have hq0 : b.par = [] := hq
    have hb : b.body = [] := by
      cases hb : b.body with
      | nil => rfl
      | cons q rest =>
        rw [hb] at h3
        have hmask := trimMask_at (S := S) h1 h3 (by rw [h5]; rfl)
        cases hk : trimDrops S.keep S.ends (lab, pre.length) q with
        | true => exact (hnd ⟨rfl, hq0, b0, pre, q, rest, h1, h3, hb, hk⟩).elim
        | false =>
          simp only [hb] at hbd
          rw [mfilt_cons_pos _ _ (by rw [Nat.zero_add, hmask, hk]; rfl)] at hbd
          cases hbd
    rw [hc'] at hb2'
    obtain ⟨b2, hb2, rfl⟩ := Option.map_eq_some_iff.mp hb2'
    obtain ⟨-, hr2⟩ := trim_jump TO hc' hr0 hb htk' hb2
    exact ⟨_, _, Steps.step (Step.jump (x := ⟨lab, b, [], regs, t, st⟩) rfl hq0 hb htk' hb2) (Steps.refl _), hr2⟩

omit hc' hadj in
/-- **The normal form**: the code before runs the dropped ops at its head, which do not crash (their reads hold
values by `ReadsOK`, a pop finds the frame of its site). -/
theorem trim_norm (l : List Pole) : ∀ {x x' : Cfg σ Map}, x.b.body = l → TrimI c.blocks S x x' →
    (∀ es z k, Steps lib O c gul x es z → ReadsAt gul z k → ∃ v, read k z.regs = some v) →
    ∃ es z, Steps lib O c gul x es z ∧ TrimI c.blocks S z x' ∧ ¬ TDropped c.blocks S z := by
  induction l with
  | nil =>
    intro x x' hl0 hr _
    refine ⟨[], x, Steps.refl _, hr, ?_⟩
    rintro ⟨-, -, -, -, p, rest, -, -, hbd, -⟩
    rw [hl0] at hbd; cases hbd
  | cons q l ih =>
    intro x x' hl0 hr hl
    by_cases hd : TDropped c.blocks S x
    · obtain ⟨hp, hq, b0', pre', p, rest, hb0', hpre', hbd, hdr'⟩ := hd
      have hbd' := hbd
      rw [hl0] at hbd
      simp only [List.cons.injEq] at hbd
      obtain ⟨rfl, rfl⟩ := hbd
      obtain ⟨b0, pre, top, gm, g1, hb0, hfin, hpre, htop, hgm, htr, hg1, hpre1, hok, hb', hmask⟩ :=
        trimI_op TO hr hbd'
      have hlen : pre'.length = pre.length := by
        rw [hb0] at hb0'
        cases hb0'
        have := congrArg List.length (hpre.symm.trans hpre')
        simp only [List.length_append, List.length_cons] at this
        omega
      have hdr : trimDrops S.keep S.ends (x.lab, pre.length) q = true := by rw [← hlen]; exact hdr'
      have hsome := drop_isSome (lib := lib) (O := O) (gul := gul) (st := x.st) (R := x.regs) htr hok hdr
        (fun r hr' => hl [] x r (Steps.refl _) ⟨hp, hq, Or.inl ⟨q, l, hbd', hr'⟩⟩)
      obtain ⟨res, hres⟩ := Option.isSome_iff_exists.mp hsome
      obtain ⟨ton, R2, t2, st2⟩ := res
      obtain ⟨rfl, rfl, rfl, htr2⟩ := drop_pole htr hg1 hok hdr hres
      have hs : Step lib O c gul x [] ⟨x.lab, { x.b with body := l }, x.params, x.regs, t2, x.st⟩ :=
        Step.op hp hq hbd' hres (takeParts_none _ (trimDrops_partsOf hdr) _ _)
      obtain ⟨hl', hpe, hrg, hst, hreach, -⟩ := hr
      have hr2 : TrimI c.blocks S ⟨x.lab, { x.b with body := l }, x.params, x.regs, t2, x.st⟩ x' := by
        refine ⟨hl', hpe, hrg, hst, hreach, b0, pre ++ [q], top, g1, hb0, hfin, by rw [hpre]; simp, ?_, htop,
          hpre1, htr2⟩
        rw [hb', hbd']
        simp only
        rw [mfilt_cons_neg _ _ (by simp only [Nat.zero_add, hmask, hdr]; simp)]
        congr 1
        exact mfilt_congr _ fun k _ => by simp only [List.length_append, List.length_singleton]; congr 1; omega
      obtain ⟨es, z, hz, hrz, hnd⟩ := ih rfl hr2 (fun es z k hs' => hl _ z k (Steps.step hs hs'))
      exact ⟨[] ++ es, z, Steps.step hs hz, hrz, hnd⟩
    · exact ⟨[], x, Steps.refl _, hr, hd⟩

omit hc' hadj in
/-- The body after, out of the normal form: empty with the body before, or with the same op at its head. -/
theorem trimI_body {x x' : Cfg σ Map} (hr : TrimI c.blocks S x x') (hnd : ¬ TDropped c.blocks S x)
    (hp : x.params = []) (hq : x.b.par = []) :
    x'.b.par = x.b.par ∧ x'.b.fin = x.b.fin ∧
      ((x.b.body = [] ∧ x'.b.body = []) ∨ ∃ p rest rest', x.b.body = p :: rest ∧ x'.b.body = p :: rest' ∧
        ∃ pre gm g1, TrR S.keep gm x.t x'.t ∧ stkOp (x.lab, pre) gm (trimKind p) = some g1 ∧
          OpOK S.keep S.ends (x.lab, pre) gm p ∧ trimDrops S.keep S.ends (x.lab, pre) p = false) := by
  cases hbd : x.b.body with
  | nil =>
    obtain ⟨-, -, -, -, -, b0, pre, top, gm, -, -, -, hb', -⟩ := hr
    rw [hb']
    exact ⟨rfl, rfl, Or.inl ⟨rfl, by simp [hbd, mfilt]⟩⟩
  | cons p rest =>
    obtain ⟨b0, pre, top, gm, g1, hb0, hfin, hpre, htop, hgm, htr, hg1, hpre1, hok, hb', hmask⟩ :=
      trimI_op TO hr hbd
    cases hk : trimDrops S.keep S.ends (x.lab, pre.length) p with
    | true => exact (hnd ⟨hp, hq, b0, pre, p, rest, hb0, hpre, hbd, hk⟩).elim
    | false =>
      rw [hb']
      refine ⟨rfl, rfl, Or.inr ⟨p, rest, mfilt (fun k => trimMask c.blocks S x.lab (k + 1 + pre.length)) rest, rfl, ?_,
        pre.length, gm, g1, htr, hg1, hok, hk⟩⟩
      simp only [hbd]
      rw [mfilt_cons_pos _ _ (by rw [Nat.zero_add, hmask, hk]; rfl)]

omit hc' hadj in
/-- **An end out of the normal form is the same end.** -/
theorem trim_endOf {x x' : Cfg σ Map} (hr : TrimI c.blocks S x x') (hnd : ¬ TDropped c.blocks S x) :
    endOf lib O gul x' = endOf lib O gul x := by
  have hr0 := hr
  obtain ⟨hl, hpe, hrg, hst, hreach, b0, pre, top, gm, -, -, -, hb', -⟩ := hr
  by_cases hne : x.params ≠ [] ∨ x.b.par ≠ []
  · have hne' : x'.params ≠ [] ∨ x'.b.par ≠ [] := by rw [hpe, hb']; exact hne
    unfold endOf; rw [ite_eq_left hne, ite_eq_left hne']
  · have hne' : ¬ (x'.params ≠ [] ∨ x'.b.par ≠ []) := by rw [hpe, hb']; exact hne
    simp only [not_or, ne_eq, Decidable.not_not] at hne
    obtain ⟨hp, hq⟩ := hne
    obtain ⟨hpar, hf, hbody⟩ := trimI_body TO hr0 hnd hp hq
    rcases hbody with ⟨hbd, hbd'⟩ | ⟨p, rest, rest', hbd, hbd', pre1, gm1, g1, htr, hg1, hok, hk⟩
    · obtain ⟨b1, hb1, hfin, -, hloud⟩ := trimI_fin TO hr0 hbd
      cases hq' : finQuiet x.b.fin with
      | false =>
        have ht := hloud hq'
        unfold endOf
        rw [ite_eq_right hne', ite_eq_right (by simp [hp, hq]), hbd', hbd, hf, hrg, hst, ht]
      | true =>
        unfold endOf
        rw [ite_eq_right hne', ite_eq_right (by simp [hp, hq]), hbd', hbd, hf]
        cases e : x.b.fin <;> simp [finQuiet, e] at hq' ⊢
    · have hkp := kept_pole (lib := lib) (O := O) (gul := gul) (st := x.st) (R := x.regs) htr hg1 hok hk
      unfold endOf
      rw [ite_eq_right hne', ite_eq_right (by simp [hp, hq]), hbd', hbd]
      simp only
      rw [hst, hrg]
      revert hkp
      generalize execPole lib O gul x.st p x.regs x.t = r
      generalize execPole lib O gul x.st p x.regs x'.t = r'
      intro hkp
      rcases r with _ | ⟨ton, R, t, s⟩ <;> rcases r' with _ | ⟨ton', R', t', s'⟩
      · rfl
      · exact hkp.elim
      · exact hkp.elim
      · obtain ⟨rfl, rfl, rfl, -⟩ := hkp; cases ton <;> rfl

omit hc' hadj in
/-- A real read after, out of the normal form, is a real read before, of the same register file. -/
theorem trim_reads {x x' : Cfg σ Map} {k : Nat} (hr : TrimI c.blocks S x x')
    (hnd : ¬ TDropped c.blocks S x) (hk : ReadsAt gul x' k) : ReadsAt gul x k ∧ x'.regs = x.regs := by
  have hr0 := hr
  obtain ⟨hl, hpe, hrg, hst, hreach, b0, pre, top, gm, -, -, -, hb', -⟩ := hr
  refine ⟨?_, hrg⟩
  obtain ⟨hp, hq, hk⟩ := hk
  have hp0 : x.params = [] := by rw [← hpe]; exact hp
  have hq0 : x.b.par = [] := by rw [hb'] at hq; exact hq
  refine ⟨hp0, hq0, ?_⟩
  obtain ⟨-, hf, hbody⟩ := trimI_body TO hr0 hnd hp0 hq0
  rcases hbody with ⟨hbd, hbd'⟩ | ⟨p, rest, rest', hbd, hbd', -⟩
  · rcases hk with ⟨p, rest, h, -⟩ | ⟨-, hk⟩
    · rw [hbd'] at h; cases h
    · exact Or.inr ⟨hbd, by rw [← hf]; exact hk⟩
  · rcases hk with ⟨p', rest'', h, hk⟩ | ⟨h, -⟩
    · rw [hbd'] at h
      simp only [List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact Or.inl ⟨_, rest, hbd, hk⟩
    · rw [hbd'] at h; cases h

/-- **Forward, on paths.** -/
theorem trim_fwd {x z : Cfg σ Map} {es : List (Nat × Nat)} (hs : Steps lib O c gul x es z) {r : Tone × σ}
    (he : endOf lib O gul z = some r) : ∀ {x' : Cfg σ Map}, TrimI c.blocks S x x' →
      ∃ es' z', Steps lib O c' gul x' es' z' ∧ endOf lib O gul z' = some r := by
  induction hs with
  | refl y =>
    intro x' hr
    refine ⟨[], x', Steps.refl _, ?_⟩
    by_cases hd : TDropped c.blocks S y
    · rw [tdropped_endOf hd] at he; cases he
    · rw [trim_endOf TO hr hd]; exact he
  | step s _ ih =>
    intro x' hr
    obtain ⟨es1, y', hs1, hr1⟩ := trim_fwd_step TO hc' hadj s hr
    obtain ⟨es2, z', hs2, he'⟩ := ih he hr1
    exact ⟨_, z', steps_trans hs1 hs2, he'⟩

/-- **Backward, on paths**, to the normal form. -/
theorem trim_bwd {x' z' : Cfg σ Map} {es' : List (Nat × Nat)} (hs : Steps lib O c' gul x' es' z') :
    ∀ {x : Cfg σ Map}, (∀ es z k, Steps lib O c gul x es z → ReadsAt gul z k → ∃ v, read k z.regs = some v) →
    TrimI c.blocks S x x' →
    ∃ es z, Steps lib O c gul x es z ∧ TrimI c.blocks S z z' ∧ ¬ TDropped c.blocks S z := by
  induction hs with
  | refl => intro x hl hr; exact trim_norm TO _ rfl hr hl
  | step s _ ih =>
    intro x hl hr
    obtain ⟨es1, x1, hs1, hr1, hnd1⟩ := trim_norm TO _ rfl hr hl
    obtain ⟨es2, y, hs2, hr2⟩ := trim_bwd_step TO hc' hadj s hr1 hnd1
    obtain ⟨es3, z, hs3, hr3, hnd3⟩ :=
      ih (fun es z k hz => hl _ z k (steps_trans (steps_trans hs1 hs2) hz)) hr2
    exact ⟨_, z, steps_trans (steps_trans hs1 hs2) hs3, hr3, hnd3⟩

end Sim

/-- **The code after keeps the code before**, for any blocks after that are the blocks before at the places that
stay, given the facts of the walk. -/
theorem trim_keeps_of (c : Straight Map) {S : TSt Map} {bl' : Map Blob} (TO : TrimOK c.blocks S)
    (h0 : (HoonMap.get c.blocks 0).isSome)
    (hadj : ∀ o b, HoonMap.get c.blocks o = some b → rtlAdj b.body = true)
    (hbl : ∀ o, HoonMap.get bl' o = (HoonMap.get c.blocks o).map fun b =>
      { b with body := mfilt (trimMask c.blocks S o) b.body }) : Keeps c (withBlocks c bl') := by
  obtain ⟨b0, hb0⟩ := Option.isSome_iff_exists.mp h0
  have hc' : ∀ o, HoonMap.get (withBlocks c bl').blocks o = (HoonMap.get c.blocks o).map fun b =>
      { b with body := mfilt (trimMask c.blocks S o) b.body } := hbl
  have hb0' : HoonMap.get (withBlocks c bl').blocks 0 =
      some { b0 with body := mfilt (trimMask c.blocks S 0) b0.body } := by
    rw [hc', hb0]; rfl
  refine ⟨rfl, rfl, ?_, fun lib σ O gul st vals t ⟨hok, hargs, hloc⟩ => ?_⟩
  · show (HoonMap.get bl' 0).map Blob.par = (HoonMap.get c.blocks 0).map Blob.par
    rw [hbl, hb0]; rfl
  let x0 : Path.Cfg σ Map := ⟨0, b0, [], regsOf vals, t, st⟩
  let x0' : Path.Cfg σ Map := ⟨0, { b0 with body := mfilt (trimMask c.blocks S 0) b0.body }, [], regsOf vals, t, st⟩
  have hr0 : TrimI c.blocks S x0 x0' :=
    ⟨rfl, rfl, rfl, rfl, Reach.zero, b0, [], [], [], hb0, rfl, rfl, rfl, TO.1, rfl, TrR.nil t⟩
  have hl0 : ∀ es z k, Steps lib O c gul x0 es z → ReadsAt gul z k → ∃ v, read k z.regs = some v :=
    fun es z k hz hk => hok es z k ⟨b0, hb0, hz⟩ hk
  have back : ∀ es' y', Path.FromEntry (lib := lib) (O := O) (c := withBlocks c bl') (gul := gul) st vals t es' y' →
      ∃ es y, Path.Steps lib O c gul x0 es y ∧ TrimI c.blocks S y y' ∧ ¬ TDropped c.blocks S y := by
    rintro es' y' ⟨b0'', hb0'', hs'⟩
    rw [hb0'] at hb0''; cases hb0''
    exact trim_bwd TO hc' hadj hs' hl0 hr0
  refine ⟨Option.ext fun r => ⟨fun h' => ?_, fun h' => ?_⟩, fun es' y' k hy' hk => ?_,
    fun es' y' k hy' hk => ?_, fun es' y' p rest hy' hp hq hb hsa => ?_⟩
  · obtain ⟨es', y', hy', he'⟩ := (Path.execEntry_iff_path (c := withBlocks c bl') st vals t r).mp h'
    obtain ⟨es, y, hs, hn, hnd⟩ := back es' y' hy'
    exact (Path.execEntry_iff_path (c := c) st vals t r).mpr
      ⟨es, y, ⟨b0, hb0, hs⟩, by rw [← trim_endOf TO hn hnd]; exact he'⟩
  · obtain ⟨es, y, ⟨b0'', hb0'', hs⟩, he⟩ := (Path.execEntry_iff_path (c := c) st vals t r).mp h'
    rw [hb0] at hb0''; cases hb0''
    obtain ⟨es', z', hs', he'⟩ := trim_fwd TO hc' hadj hs he hr0
    exact (Path.execEntry_iff_path (c := withBlocks c bl') st vals t r).mpr ⟨es', z', ⟨_, hb0', hs'⟩, he'⟩
  · obtain ⟨es, y, hs, hn, hnd⟩ := back es' y' hy'
    obtain ⟨hk', hrg⟩ := trim_reads TO hn hnd hk
    obtain ⟨v, hv⟩ := hok es y k ⟨b0, hb0, hs⟩ hk'
    exact ⟨v, by rw [hrg, hv]⟩
  · obtain ⟨es, y, hs, hn, -⟩ := back es' y' hy'
    obtain ⟨-, hpe, hrg, -⟩ := hn
    have hk0 : some k ∈ y.params := by rw [← hpe]; exact hk
    rw [hrg]
    exact hargs es y k ⟨b0, hb0, hs⟩ hk0
  · obtain ⟨es, y, hs, hn, hnd⟩ := back es' y' hy'
    have hn0 := hn
    obtain ⟨-, hpe, hrg, hst, -, b1, pre, top, gm, -, -, -, hb', -⟩ := hn
    have hp0 : y.params = [] := by rw [← hpe]; exact hp
    have hq0 : y.b.par = [] := by rw [hb'] at hq; exact hq
    obtain ⟨-, -, hbody⟩ := trimI_body TO hn0 hnd hp0 hq0
    rcases hbody with ⟨-, hbd'⟩ | ⟨q, rest0, rest', hbd, hbd', pre1, gm1, g1, htr, hg1, hok', hk⟩
    · rw [hbd'] at hb; cases hb
    · rw [hbd'] at hb
      simp only [List.cons.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      have hkp := kept_pole (lib := lib) (O := O) (gul := gul) (st := y.st) (R := y.regs) htr hg1 hok' hk
      rw [hst, hrg, hkp.isSome]
      exact hloc es y q rest0 ⟨b0, hb0, hs⟩ hp0 hq0 hbd hsa

section
variable [MapKeys Map]

theorem trimRun_fold (bl : Map Blob) (f : Nat → Blob → Blob) : ∀ (ks : List Nat) (acc : Map Blob),
    (∀ o, o ∉ ks → HoonMap.get acc o = (HoonMap.get bl o).map (f o)) →
    (∀ o, HoonMap.get acc o = HoonMap.get bl o ∨ HoonMap.get acc o = (HoonMap.get bl o).map (f o)) →
    ∀ o, HoonMap.get (ks.foldl (fun acc o =>
      match HoonMap.get bl o with
      | some b => HoonMap.put acc o (f o b)
      | none => acc) acc) o = (HoonMap.get bl o).map (f o)
  | [], acc, h1, _, o => h1 o List.not_mem_nil
  | k :: ks, acc, h1, h2, o => by
    simp only [List.foldl_cons]
    refine trimRun_fold bl f ks _ (fun o' ho' => ?_) (fun o' => ?_) o
    · by_cases e : o' = k
      · subst e
        cases hb : HoonMap.get bl o' with
        | some b => simp [HoonMap.get_put]
        | none =>
          simp only
          rcases h2 o' with h | h <;> rw [h, hb] <;> rfl
      · have : HoonMap.get (match HoonMap.get bl k with
            | some b => HoonMap.put acc k (f k b)
            | none => acc) o' = HoonMap.get acc o' := by
          cases HoonMap.get bl k <;> simp [HoonMap.get_put, e]
        rw [this]
        exact h1 o' (fun h => by rcases List.mem_cons.mp h with h | h; exact e h; exact ho' h)
    · by_cases e : o' = k
      · subst e
        cases hb : HoonMap.get bl o' with
        | some b => right; simp [HoonMap.get_put, hb]
        | none => simp only; rw [← hb]; exact h2 o'
      · have : HoonMap.get (match HoonMap.get bl k with
            | some b => HoonMap.put acc k (f k b)
            | none => acc) o' = HoonMap.get acc o' := by
          cases HoonMap.get bl k <;> simp [HoonMap.get_put, e]
        rw [this]
        exact h2 o'

/-- **The blocks after `+trim-trace-hints`**: each block at the places that stay. -/
theorem trimRun_get (bl : Map Blob) (S : TSt Map) (o : Nat) :
    HoonMap.get (trimRun bl S) o = (HoonMap.get bl o).map fun b =>
      { b with body := mfilt (trimMask bl S o) b.body } := by
  have h := trimRun_fold bl (trimBlob S) (MapKeys.keys bl) bl (fun o' ho' => by
    have : HoonMap.get bl o' = none := by
      cases e : HoonMap.get bl o' with
      | none => rfl
      | some b => exact absurd ((MapKeys.mem_keys bl o').mpr (by simp [e])) ho'
    rw [this]; rfl) (fun _ => Or.inl rfl) o
  unfold trimRun
  refine h.trans ?_
  cases hb : HoonMap.get bl o with
  | none => rfl
  | some b => simp only [Option.map_some, trimBlob_eq S hb]

/-- **What the pass returns**: its input, where the walk gave up, or every block at the places that stay of a walk
with `TrimOK`. -/
theorem trimTraceHints_cases {bl : Map Blob} {topo : List Nat} {rev : Map (List Nat)} {bl' : Map Blob}
    (ht : TopoOK bl topo) (h : trimTraceHints bl topo rev = some bl') :
    bl' = bl ∨ ∃ S : TSt Map, TrimOK bl S ∧ ∀ o, HoonMap.get bl' o = (HoonMap.get bl o).map fun b =>
      { b with body := mfilt (trimMask bl S o) b.body } := by
  unfold trimTraceHints at h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
  cases r with
  | none => exact Or.inl rfl
  | some S => exact Or.inr ⟨S, trimWalk_ok ht hr, trimRun_get bl S⟩

/-- **`+trim-trace-hints` keeps the code**, on a `topo` with `TopoOK`. -/
theorem trim_keeps (c : Straight Map) {topo : List Nat} {rev : Map (List Nat)} {bl' : Map Blob}
    (ht : TopoOK c.blocks topo) (hadj : ∀ o b, HoonMap.get c.blocks o = some b → rtlAdj b.body = true)
    (h : trimTraceHints c.blocks topo rev = some bl') : Keeps c (withBlocks c bl') := by
  have h0 : (HoonMap.get c.blocks 0).isSome := ht.2.2.1 0 (List.mem_of_mem_head? ht.2.1)
  rcases trimTraceHints_cases ht h with rfl | ⟨S, TO, hbl⟩
  · exact keeps_refl c
  · exact trim_keeps_of c TO h0 hadj hbl

/-- What the pass returns, without the facts of the walk: every block at the places of some mask. -/
theorem trimTraceHints_mask {bl : Map Blob} {topo : List Nat} {rev : Map (List Nat)} {bl' : Map Blob}
    (h : trimTraceHints bl topo rev = some bl') :
    ∃ M : Nat → Nat → Bool, (∀ o, HoonMap.get bl' o = (HoonMap.get bl o).map fun b =>
        { b with body := mfilt (M o) b.body }) ∧
      ∀ o b k op, HoonMap.get bl o = some b → b.body[k]? = some op → M o k = false →
        op.opensParts = false ∧ ∃ stay, trimKind op = TOp.push stay ∨ trimKind op = TOp.pop := by
  unfold trimTraceHints at h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
  cases r with
  | none =>
    refine ⟨fun _ _ => true, fun o => ?_, fun o b k op _ _ hm => by cases hm⟩
    cases hb : HoonMap.get bl o with
    | none => rfl
    | some b => simp only [Option.map_some, mfilt_true b.body _ fun _ _ => rfl]
  | some S =>
    refine ⟨trimMask bl S, trimRun_get bl S, fun o b k op hb hk hm => ?_⟩
    simp only [trimMask, hb, hk, Bool.not_eq_false', Bool.and_eq_true] at hm
    refine ⟨?_, ?_⟩
    · cases ho : op.opensParts with
      | false => rfl
      | true => rw [trimDrops_opens _ _ _ op ho] at hm; exact absurd hm.2 (by simp)
    · rcases trimDrops_true hm.2 with ⟨stay, hk', -⟩ | ⟨hk', -⟩
      · exact ⟨stay, Or.inl hk'⟩
      · exact ⟨false, Or.inr hk'⟩

/-- The walk returns where every label of the list is a block. -/
theorem trimWalk_isSome {bl : Map Blob} : ∀ (l : List Nat) (s : TSt Map), (∀ o ∈ l, (HoonMap.get bl o).isSome) →
    (trimWalk bl l s).isSome
  | [], _, _ => rfl
  | o :: l, s, h => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h o List.mem_cons_self)
    have ih := fun s' => trimWalk_isSome l s' fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [trimWalk, trimStep, hb, Option.bind_some]
    cases HoonMap.get s.stk o with
    | none => exact ih s
    | some top =>
      simp only
      cases trimBody o 0 b.body top s.keep s.ends with
      | none => rfl
      | some r =>
        obtain ⟨g, keep, ends⟩ := r
        simp only
        cases trimJumps g (getJmps b.fin) s.stk (if finQuiet b.fin then keep else keep.gas g) with
        | none => rfl
        | some r2 => exact ih _

end

end Opt
end SkaModel
end Formalization
