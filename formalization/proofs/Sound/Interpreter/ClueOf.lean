import proofs.Sound.Interpreter.RetOf
import proofs.Sound.Interpreter.PairOf
import proofs.Sound.Interpreter.FrameOf
import proofs.Sound.Run.ExecPath

/-!
# Clue registers, from two statements about the code of the pokes

`CluePass` (`ChecksParts.lean`) is about a run: the interpreter that reads the clue register of each `%hdp`,
`%hde` and `%htp` returns what the interpreter returns that only pairs the hints.  This file proves it from two
statements about the code that the pokes answer with, neither of which has a run of the interpreter in it.

* `ClueCode lib poke K`: on every path of steps (`Path.Steps`, `proofs/Sound/Run/ExecPath.lean`) from the entry
  of the code that a poke answers with, started with at least as many values as the code takes arguments, every
  real read finds a value (`RdFrom`).  The real reads of an op are `Path.poleReads`, which has the clue register
  of the three ops.  The statement is against every oracle, state and trace.
* `ArityCode poke K Fit Cnt` (`ArityOf.lean`): every call of the code passes as many arguments as its callee
  takes.  It is here because the first statement speaks of entries with enough values: a call of the code enters
  its callee with exactly as many (`ArityCode.ask`), and the `%meaf` frame of a trace that `+eval-mook` renders
  holds as many (`interp_cnt` of `FrameOf.lean`, by which the trace that the plain interpreter leaves has the
  counts).

**`cluePass_of_code`**: the two give `CluePass`.  The induction is on the levels of calls (`clueSim`) and, inside
one activation, on the loop of `+eval-blob` (`execBlobG_clue`): the configuration of the loop is a configuration
of a path from the entry, each turn of the loop is a step of the path, and at an op with a clue register the
read is a real read of that configuration.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel

open Nock
open Lean.Order

section
variable {Map : Type → Type} [HoonMap Map] {σ : Type}

/-- Every real read on every path of steps from the configuration `x` finds a value. -/
def RdFrom (lib : Lib) (O : Oracle σ) (c : Straight Map) (gul : Noun) (x : Path.Cfg σ Map) : Prop :=
  ∀ es y k, Path.Steps lib O c gul x es y → Path.ReadsAt gul y k → ∃ v, read k y.regs = some v

theorem RdFrom.step {lib : Lib} {O : Oracle σ} {c : Straight Map} {gul : Noun} {x y : Path.Cfg σ Map}
    {e : List (Nat × Nat)} (h : RdFrom lib O c gul x) (hs : Path.Step lib O c gul x e y) : RdFrom lib O c gul y :=
  fun es z k hz hk => h (e ++ es) z k (Path.Steps.step hs hz) hk

/-- **Every real read of the code that the pokes answer with finds a value**, on every path from an entry with
enough values, against every oracle. -/
structure ClueCode (lib : Lib) (poke : σ → Ovum → Option (Prod Map × σ)) (K : σ → Prop) : Prop where
  dire : ∀ st a mono b c n st' b0, K st → poke st (Ovum.dire a mono) = some (Prod.ir b c n, st') →
    HoonMap.get c.blocks 0 = some b0 →
    ∀ (O : Oracle σ) (gul : Noun) (st2 : σ) (vals : List Noun) (t : Trace), c.nargs ≤ vals.length →
      RdFrom lib O c gul ⟨0, b0, [], regsOf vals, t, st2⟩
  full : ∀ st s f b c n st' b0, K st → poke st (Ovum.full s f) = some (Prod.ir b c n, st') →
    HoonMap.get c.blocks 0 = some b0 →
    ∀ (O : Oracle σ) (gul : Noun) (st2 : σ) (vals : List Noun) (t : Trace), c.nargs ≤ vals.length →
      RdFrom lib O c gul ⟨0, b0, [], regsOf vals, t, st2⟩

/-- Where the real reads of an op find values, `+eval-pair` with the reads of the clue registers answers what it
answers without them. -/
theorem evalPair_of_N {p : Pole} {hin h' : List Hin} {regs : Map (Option Noun)} {gul : Noun}
    (h : evalPairN p hin = some h') (hr : ∀ k ∈ Path.poleReads gul p, ∃ v, read k regs = some v) :
    evalPair p hin regs = some h' := by
  cases p with
  | hdp n q f =>
    obtain ⟨v, hv⟩ := hr q (by simp [Path.poleReads])
    simpa [evalPair, evalPairN, hv] using h
  | htp n q f =>
    obtain ⟨v, hv⟩ := hr q (by simp [Path.poleReads])
    simpa [evalPair, evalPairN, hv] using h
  | hde n q f =>
    obtain ⟨v, hv⟩ := hr q (by simp [Path.poleReads])
    simpa [evalPair, evalPairN, hv] using h
  | _ => exact h

variable {poke : σ → Ovum → Option (Prod Map × σ)} {rets : σ → Bell → Option Rets} {K : σ → Prop}
  {Fit : σ → Straight Map → Prop} {Cnt : σ → Bell → Nat → Prop} {lib : Lib}

/-- What the oracles `G` answer from a state with `K` at a call that passes the count of its callee, the oracles
`F` answer, and the state behind has whatever the pokes keep. -/
structure ClSim (poke : σ → Ovum → Option (Prod Map × σ)) (K : σ → Prop) (G F : RetMode → Oracle σ) : Prop where
  call : ∀ m st a mono vals t gul x, K st → CountAt poke st a mono vals.length →
    (G m).call st a mono vals t gul = some x → (F m).call st a mono vals t gul = some x ∧ Kept poke st x.2
  nok : ∀ m st u f gul x, K st → (G m).nok st u f gul = some x →
    (F m).nok st u f gul = some x ∧ Kept poke st x.2

/-- **One op**, which passes the count of its callee if it is a call. -/
theorem execPole_clue (hC : ArityCode poke K Fit Cnt) {G F : RetMode → Oracle σ} (hS : ClSim poke K G F)
    {scry : Noun} {st : σ} {p : Pole} {regs : Map (Option Noun)} {t : Trace}
    {x : Tone × Map (Option Noun) × Trace × σ} (hK : K st) (hp : PoleCnt (Cnt st) p)
    (h : execPole lib (G RetMode.own) scry st p regs t = some x) :
    execPole lib (F RetMode.own) scry st p regs t = some x ∧ Kept poke st x.2.2.2 := by
  have hm : ∀ a, CountAt poke st a true 1 := fun a b c n st' e => (hC.mono st a b c n st' hK e).1
  cases p with
  | nok u f d =>
    simp only [execPole, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨vu, hu, vf, hf, ⟨ton, st'⟩, hn, h⟩ := h
    obtain ⟨c1, c2⟩ := hS.nok RetMode.own st vu vf scry (ton, st') hK hn
    refine ⟨⟨vu, hu, vf, hf, (ton, st'), c1, h⟩, ?_⟩
    cases ton <;> simp at h <;> subst h <;> exact c2
  | cal a v d =>
    simp only [execPole, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨vs, hvs, ⟨ton, st'⟩, hc, h⟩ := h
    obtain ⟨c1, c2⟩ := hS.call RetMode.own st a false vs t scry (ton, st') hK
      (fun b c n st' e => by rw [mapM_some_length hvs]; exact hC.ask st a _ b c n st' hK hp e) hc
    refine ⟨⟨vs, hvs, (ton, st'), c1, h⟩, ?_⟩
    rw [afterCall_state h]; exact c2
  | caf a v d n =>
    simp only [execPole, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨vs, hvs, ⟨ton, st'⟩, hc, h⟩ := h
    obtain ⟨c1, c2⟩ := hS.call RetMode.own st a false vs t scry (ton, st') hK
      (fun b c n st' e => by rw [mapM_some_length hvs]; exact hC.ask st a _ b c n st' hK hp e) hc
    refine ⟨⟨vs, hvs, (ton, st'), c1, h⟩, ?_⟩
    rw [afterCall_state h]; exact c2
  | cam a v d k =>
    simp only [execPole, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨vs, hvs, ⟨ton, st'⟩, hc, h⟩ := h
    obtain ⟨c1, c2⟩ := hS.call RetMode.own st a false vs t scry (ton, st') hK
      (fun b c n st' e => by rw [mapM_some_length hvs]; exact hC.ask st a _ b c n st' hK hp e) hc
    refine ⟨⟨vs, hvs, (ton, st'), c1, h⟩, ?_⟩
    rw [afterCall_state h]; exact c2
  | csl a s d =>
    simp only [execPole, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨vs, hvs, ⟨ton, st'⟩, hc, h⟩ := h
    obtain ⟨c1, c2⟩ := hS.call RetMode.own st a true [vs] t scry (ton, st') hK (hm a) hc
    refine ⟨⟨vs, hvs, (ton, st'), c1, h⟩, ?_⟩
    rw [afterCall_state h]; exact c2
  | csf a s d n =>
    simp only [execPole, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨vs, hvs, ⟨ton, st'⟩, hc, h⟩ := h
    obtain ⟨c1, c2⟩ := hS.call RetMode.own st a true [vs] t scry (ton, st') hK (hm a) hc
    refine ⟨⟨vs, hvs, (ton, st'), c1, h⟩, ?_⟩
    rw [afterCall_state h]; exact c2
  | csm a s d k =>
    simp only [execPole, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨vs, hvs, ⟨ton, st'⟩, hc, h⟩ := h
    obtain ⟨c1, c2⟩ := hS.call RetMode.own st a true [vs] t scry (ton, st') hK (hm a) hc
    refine ⟨⟨vs, hvs, (ton, st'), c1, h⟩, ?_⟩
    rw [afterCall_state h]; exact c2
  | _ =>
    refine ⟨h, ?_⟩
    simp only [execPole, Option.map_eq_some_iff] at h
    obtain ⟨y, -, rfl⟩ := h
    exact Kept.refl _ _

/-- **One activation**: the loop of `+eval-blob` that only pairs the hints, from a state with `K` on code with
`Fit`, at a configuration from which every real read finds a value, returns what the loop returns that also reads
the clue registers. -/
theorem execBlobG_clue (hC : ArityCode poke K Fit Cnt) {G F : RetMode → Oracle σ} (hS : ClSim poke K G F)
    (hrG : (G RetMode.own).rets = (F RetMode.own).rets) (s : Straight Map) (scry : Noun) (ret : Rets) :
    ∀ (st : σ) (regs : Map (Option Noun)) (t : Trace) (b : Blob) (params : List (Option Nat)) (hin : List Hin)
      (r : Tone × σ),
      execBlobG (fun op hin (_ : Map (Option Noun)) => evalPairN op hin) false lib G s scry ret st regs t b
        params hin = some r →
      K st → Fit st s →
      (∃ o b0, HoonMap.get s.blocks o = some b0 ∧ b0.fin = b.fin ∧ ∀ p, p ∈ b.body → p ∈ b0.body) →
      (∃ lab, RdFrom lib (G RetMode.own) s scry ⟨lab, b, params, regs, t, st⟩) →
      execBlobG (fun op hin regs => evalPair op hin regs) false lib F s scry ret st regs t b params hin =
        some r ∧ Kept poke st r.2 := by
  refine execBlobG.fixpoint_induct (fun op hin (_ : Map (Option Noun)) => evalPairN op hin) false lib G s scry ret
    (fun f => ∀ st regs t b params hin r, f st regs t b params hin = some r → K st → Fit st s →
      (∃ o b0, HoonMap.get s.blocks o = some b0 ∧ b0.fin = b.fin ∧ ∀ p, p ∈ b.body → p ∈ b0.body) →
      (∃ lab, RdFrom lib (G RetMode.own) s scry ⟨lab, b, params, regs, t, st⟩) →
      execBlobG (fun op hin regs => evalPair op hin regs) false lib F s scry ret st regs t b params hin =
        some r ∧ Kept poke st r.2) ?_ ?_
  · exact admissible_pi_apply _ fun st => admissible_pi_apply _ fun regs => admissible_pi_apply _ fun t =>
      admissible_pi_apply _ fun b => admissible_pi_apply _ fun params => admissible_pi_apply _ fun hin =>
        admissible_pi _ fun r => Option.admissible_eq_some _ r
  · intro f hf st regs t b params hin r hr hK hF hb hrd
    have hm : ∀ a, CountAt poke st a true 1 := fun a b c n st' e => (hC.mono st a b c n st' hK e).1
    obtain ⟨lab, hrd⟩ := hrd
    obtain ⟨par, body, fin⟩ := b
    rw [execBlobG]
    by_cases hp : params ≠ [] ∨ par ≠ []
    · simp only [hp, ite_true] at hr ⊢
      cases e : evalPass params par regs with
      | none => rw [e] at hr; cases hr
      | some regs' =>
        rw [e] at hr
        exact hf st regs' t _ [] hin r hr hK hF hb
          ⟨lab, hrd.step (Path.Step.pass (x := ⟨lab, ⟨par, body, fin⟩, params, regs, t, st⟩) hp e)⟩
    · simp only [hp, ite_false] at hr ⊢
      have hp1 : params = [] := Classical.byContradiction fun h => hp (Or.inl h)
      have hq1 : par = [] := Classical.byContradiction fun h => hp (Or.inr h)
      subst hp1
      subst hq1
      have hop : ∀ (j : Jmp), Path.taken regs fin = some j → body = [] →
          (HoonMap.get s.blocks j.there >>= fun b' => f st regs t b' j.args hin) = some r →
          (HoonMap.get s.blocks j.there >>= fun b' =>
            execBlobG (fun op hin regs => evalPair op hin regs) false lib F s scry ret st regs t b' j.args hin) =
              some r ∧ Kept poke st r.2 := by
        intro j htk hbd h
        cases e : HoonMap.get s.blocks j.there with
        | none => rw [e] at h; cases h
        | some b' =>
          rw [e] at h
          exact hf st regs t b' j.args hin r h hK hF ⟨_, b', e, rfl, fun _ h => h⟩
            ⟨j.there, hrd.step
              (Path.Step.jump (x := ⟨lab, ⟨[], body, fin⟩, [], regs, t, st⟩) rfl rfl hbd htk e)⟩
      obtain ⟨o0, b0, hb0, hfin, hbody⟩ := hb
      have hsite := hC.site st s o0 b0 hK hF hb0
      cases body with
      | cons p rest =>
        simp only at hr ⊢
        cases e0 : evalPairN p hin with
        | none => rw [e0] at hr; cases hr
        | some hin' =>
          rw [e0] at hr
          rw [show evalPair p hin regs = some hin' from evalPair_of_N (gul := scry) e0 (fun k hk =>
            hrd [] _ k (Path.Steps.refl _) ⟨rfl, rfl, Or.inl ⟨p, rest, rfl, hk⟩⟩)]
          cases e : execPole lib (G RetMode.own) scry st p regs t with
          | none => rw [e] at hr; cases hr
          | some x =>
            rw [e] at hr
            obtain ⟨eF, hk⟩ := execPole_clue (lib := lib) hC hS hK (hsite.1 p (hbody p (List.mem_cons_self ..))) e
            rw [eF]
            obtain ⟨ton, regs', t', st'⟩ := x
            have hk' : Kept poke st st' := hk
            cases ton with
            | zero n0 =>
              have hK' : K st' ∧ Fit st' s := hk' _ (hC.fit s) ⟨hK, hF⟩
              have hr' : (takeParts ((G RetMode.own).rets st') p regs' rest).bind
                  (fun y => f st' y.1 t' ⟨[], y.2, fin⟩ [] hin') = some r := hr
              show (takeParts ((F RetMode.own).rets st') p regs' rest).bind
                  (fun y => execBlobG (fun op hin regs => evalPair op hin regs) false lib F s scry ret st' y.1 t'
                    ⟨[], y.2, fin⟩ [] hin') = some r ∧ Kept poke st r.2
              rw [← hrG]
              cases ey : takeParts ((G RetMode.own).rets st') p regs' rest with
              | none => rw [ey] at hr'; cases hr'
              | some y =>
                rw [ey] at hr'
                obtain ⟨h1, h2⟩ := hf st' y.1 t' ⟨[], y.2, fin⟩ [] hin' r hr' hK'.1 hK'.2
                  ⟨o0, b0, hb0, hfin,
                    fun q hq => hbody q (List.mem_cons_of_mem _ ((takeParts_suffix ey).subset hq))⟩
                  ⟨lab, hrd.step
                    (Path.Step.op (x := ⟨lab, ⟨[], p :: rest, fin⟩, [], regs, t, st⟩) (R' := y.1) (rest' := y.2)
                      rfl rfl rfl e ey)⟩
                exact ⟨h1, hk'.trans h2⟩
            | one v =>
              have hr2 : some (Tone.one v, st') = some r := hr
              cases hr2
              exact ⟨rfl, hk'⟩
            | two v =>
              have hr2 : some (Tone.two v, st') = some r := hr
              cases hr2
              exact ⟨rfl, hk'⟩
      | nil =>
        simp only at hr ⊢
        have hff := hsite.2
        rw [show b0.fin = fin from hfin] at hff
        cases fin with
        | lti n x z o =>
          simp only at hr ⊢
          cases e : SkaModel.read x regs with
          | none => rw [e] at hr; cases hr
          | some v => rw [e] at hr; exact hop _ (by unfold Path.taken; rw [e]; rfl) rfl hr
        | clq x z o =>
          simp only at hr ⊢
          cases e : SkaModel.read x regs with
          | none => rw [e] at hr; cases hr
          | some v => rw [e] at hr; exact hop _ (by unfold Path.taken; rw [e]; rfl) rfl hr
        | eqq l x z o =>
          simp only at hr ⊢
          cases e : SkaModel.read l regs with
          | none => rw [e] at hr; cases hr
          | some v =>
            rw [e] at hr
            cases e2 : SkaModel.read x regs with
            | none => rw [e2] at hr; cases hr
            | some w => rw [e2] at hr; exact hop _ (by simp [Path.taken, e, e2]) rfl hr
        | brn x z o =>
          simp only at hr ⊢
          cases e : SkaModel.read x regs with
          | none => rw [e] at hr; cases hr
          | some v =>
            rw [e] at hr
            show (if v = A 0 then _ else if v = A 1 then _ else _) = some r ∧ Kept poke st r.2
            have hr' : (if v = A 0 then
                  (HoonMap.get s.blocks z.there >>= fun b' => f st regs t b' z.args hin)
                else if v = A 1 then
                  (HoonMap.get s.blocks o.there >>= fun b' => f st regs t b' o.args hin)
                else some (Tone.two t, st)) = some r := hr
            by_cases c0 : v = A 0
            · rw [ite_eq_left c0] at hr' ⊢
              exact hop z (by simp [Path.taken, e, c0]) rfl hr'
            · rw [ite_eq_right c0] at hr' ⊢
              by_cases c1 : v = A 1
              · rw [ite_eq_left c1] at hr' ⊢
                exact hop o (by simp [Path.taken, e, c0, c1]) rfl hr'
              · rw [ite_eq_right c1] at hr' ⊢
                cases hr'
                exact ⟨rfl, Kept.refl _ _⟩
        | brz x z o =>
          simp only at hr ⊢
          cases e : SkaModel.read x regs with
          | none => rw [e] at hr; cases hr
          | some v => rw [e] at hr; exact hop _ (by simp [Path.taken, e]) rfl hr
        | hop j => exact hop j rfl rfl hr
        | jmp a v =>
          by_cases hh : hin = []
          · simp only [hh, ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
            obtain ⟨vs, hvs, hc⟩ := hr
            obtain ⟨h1, h2⟩ := hS.call (RetMode.caller ret) st a false vs t scry r hK
              (fun b c n st' e => by rw [mapM_some_length hvs]; exact hC.ask st a _ b c n st' hK hff e) hc
            exact ⟨⟨vs, hvs, h1⟩, h2⟩
          · simp only [hh, ite_false] at hr; cases hr
        | jmf a v x =>
          by_cases hh : hin = []
          · simp only [hh, ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
            obtain ⟨vs, hvs, hc⟩ := hr
            obtain ⟨h1, h2⟩ := hS.call (RetMode.caller ret) st a false vs t scry r hK
              (fun b c n st' e => by rw [mapM_some_length hvs]; exact hC.ask st a _ b c n st' hK hff e) hc
            exact ⟨⟨vs, hvs, h1⟩, h2⟩
          · simp only [hh, ite_false] at hr; cases hr
        | jsp a x =>
          simp only at hr ⊢
          split at hr
          · rename_i hc0
            rw [ite_eq_left hc0]
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
            obtain ⟨vs, hvs, hc⟩ := hr
            obtain ⟨h1, h2⟩ := hS.call RetMode.own st a true [vs] t scry r hK (hm a) hc
            exact ⟨⟨vs, hvs, h1⟩, h2⟩
          · cases hr
        | jsf a x y =>
          simp only at hr ⊢
          split at hr
          · rename_i hc0
            rw [ite_eq_left hc0]
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
            obtain ⟨vs, hvs, hc⟩ := hr
            obtain ⟨h1, h2⟩ := hS.call RetMode.own st a true [vs] t scry r hK (hm a) hc
            exact ⟨⟨vs, hvs, h1⟩, h2⟩
          · cases hr
        | don x =>
          simp only at hr ⊢
          split at hr
          · rename_i hc0
            rw [ite_eq_left hc0]
            refine ⟨hr, ?_⟩
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hr
            obtain ⟨v, -, rfl⟩ := hr
            exact Kept.refl _ _
          · cases hr
        | dox v n =>
          simp only at hr ⊢
          split at hr
          · rename_i hc0
            rw [ite_eq_left hc0]
            refine ⟨hr, ?_⟩
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hr
            obtain ⟨vs, -, w, -, rfl⟩ := hr
            exact Kept.refl _ _
          · cases hr
        | bom x =>
          have hr2 : some (Tone.two t, st) = some r := hr
          cases hr2
          exact ⟨rfl, Kept.refl _ _⟩

/-! ## The levels of calls -/

/-- A call that only pairs the hints, over oracles of which one activation is proved: the same call with the
reads of the clue registers. -/
theorem callBodyG_clue (hP : PokeKeeps poke K) (hA : ArityCode poke K Fit Cnt) (hC : ClueCode lib poke K)
    {G F : RetMode → Oracle σ}
    (blob : ∀ (c : Straight Map) (scry : Noun) (ret : Rets) (st : σ) (regs : Map (Option Noun)) (t : Trace)
      (b : Blob) (params : List (Option Nat)) (hin : List Hin) (r : Tone × σ),
      execBlobG (fun op hin (_ : Map (Option Noun)) => evalPairN op hin) false lib G c scry ret st regs t b
        params hin = some r →
      K st → Fit st c →
      (∃ o b0, HoonMap.get c.blocks o = some b0 ∧ b0.fin = b.fin ∧ ∀ p, p ∈ b.body → p ∈ b0.body) →
      (∃ lab, RdFrom lib (G RetMode.own) c scry ⟨lab, b, params, regs, t, st⟩) →
      execBlobG (fun op hin regs => evalPair op hin regs) false lib F c scry ret st regs t b params hin =
        some r ∧ Kept poke st r.2)
    {m : RetMode} {st : σ} {a : Bell} {mono : Bool} {vals : List Noun} {t : Trace} {gul : Noun} {x : Tone × σ}
    (hK : K st) (hc : CountAt poke st a mono vals.length)
    (h : callBodyG (fun op hin (_ : Map (Option Noun)) => evalPairN op hin) false lib poke rets G m st a mono
      vals t gul = some x) :
    callBodyG (fun op hin regs => evalPair op hin regs) false lib poke rets F m st a mono vals t gul = some x ∧
      Kept poke st x.2 := by
  have hG : callBodyG (fun op hin (_ : Map (Option Noun)) => evalPairN op hin) false lib poke rets
      G m st a mono
      vals t gul = some x := h
  show callBodyG (fun op hin regs => evalPair op hin regs) false lib poke rets
      F m st a mono vals t gul =
      some x ∧ Kept poke st x.2
  unfold callBodyG at hG ⊢
  obtain ⟨⟨p, st1⟩, hp, hG⟩ := Option.bind_eq_some_iff.mp hG
  have hK1 : K st1 := hP.dire _ _ _ _ _ hK hp
  have hk1 : Kept poke st st1 := fun P hPP h0 => hPP.dire _ _ _ _ _ h0 hp
  cases p with
  | ir b c n =>
    obtain ⟨y, hy, h2⟩ := Option.bind_eq_some_iff.mp hG
    have hxy : y = x := by
      split at h2
      · exact Option.some.inj h2
      · cases h2
    subst hxy
    unfold execEntryG at hy
    obtain ⟨b0, hb0, hy⟩ := Option.bind_eq_some_iff.mp hy
    have hfit : Fit st1 c := by
      cases mono with
      | true => exact (hA.mono _ _ _ _ _ _ hK hp).2
      | false => exact hA.nary _ _ _ _ _ _ hK hp
    have hn : c.nargs ≤ vals.length := Nat.le_of_eq (hc b c n st1 hp)
    obtain ⟨h1, h3⟩ := blob c gul _ st1 _ _ b0 [] [] y hy hK1 hfit ⟨0, b0, hb0, rfl, fun _ h => h⟩
      ⟨0, hC.dire st a mono b c n st1 b0 hK hp hb0 _ gul st1 vals t hn⟩
    refine ⟨?_, hk1.trans h3⟩
    refine Option.bind_eq_some_iff.mpr ⟨(Prod.ir b c n, st1), hp, ?_⟩
    show (execEntryG (fun op hin regs => evalPair op hin regs) false lib
        F st1 c vals t gul
        (retOf rets m mono a b st1)).bind
      (fun x => if false = false ∨ retStable rets m mono a (retOf rets m mono a b st1) x = true then some x
        else none) = some y
    refine Option.bind_eq_some_iff.mpr ⟨y, ?_, ?_⟩
    · unfold execEntryG
      exact Option.bind_eq_some_iff.mpr ⟨b0, hb0, h1⟩
    · rw [ite_eq_left (Or.inl rfl)]
  | _ => simp at hG

/-- `+eval-top` that only pairs the hints, over oracles of which one activation is proved: the same with the
reads of the clue registers. -/
theorem topBodyG_clue (hP : PokeKeeps poke K) (hA : ArityCode poke K Fit Cnt) (hC : ClueCode lib poke K)
    {G F : RetMode → Oracle σ}
    (blob : ∀ (c : Straight Map) (scry : Noun) (ret : Rets) (st : σ) (regs : Map (Option Noun)) (t : Trace)
      (b : Blob) (params : List (Option Nat)) (hin : List Hin) (r : Tone × σ),
      execBlobG (fun op hin (_ : Map (Option Noun)) => evalPairN op hin) false lib G c scry ret st regs t b
        params hin = some r →
      K st → Fit st c →
      (∃ o b0, HoonMap.get c.blocks o = some b0 ∧ b0.fin = b.fin ∧ ∀ p, p ∈ b.body → p ∈ b0.body) →
      (∃ lab, RdFrom lib (G RetMode.own) c scry ⟨lab, b, params, regs, t, st⟩) →
      execBlobG (fun op hin regs => evalPair op hin regs) false lib F c scry ret st regs t b params hin =
        some r ∧ Kept poke st r.2)
    {k : Nat} {st : σ} {u f gul : Noun} {x : Tone × σ} (hK : K st)
    (h : topBodyG (fun op hin (_ : Map (Option Noun)) => evalPairN op hin) false lib poke G k st u f gul =
      some x) :
    topBodyG (fun op hin regs => evalPair op hin regs) false lib poke F k st u f gul = some x ∧
      Kept poke st x.2 := by
  have hG : topBodyG (fun op hin (_ : Map (Option Noun)) => evalPairN op hin) false lib poke
      G k st u f gul =
      some x := h
  show topBodyG (fun op hin regs => evalPair op hin regs) false lib poke
      F k st u f gul = some x ∧
    Kept poke st x.2
  unfold topBodyG at hG ⊢
  cases f with
  | atom a0 =>
    have hG' : some (Tone.two [], st) = some x := hG
    cases hG'
    exact ⟨rfl, Kept.refl _ _⟩
  | cell f1 f2 =>
    simp only at hG ⊢
    by_cases hb : isBare (Noun.cell f1 f2)
    · rw [ite_eq_left hb] at hG ⊢
      refine ⟨hG, ?_⟩
      obtain ⟨r0, -, rfl⟩ := Option.map_eq_some_iff.mp hG
      exact Kept.refl _ _
    · rw [ite_eq_right hb] at hG ⊢
      obtain ⟨⟨p, st1⟩, hp, hG⟩ := Option.bind_eq_some_iff.mp hG
      have hK1 : K st1 := hP.full _ _ _ _ _ hK hp
      have hk1 : Kept poke st st1 := fun P hPP h0 => hPP.full _ _ _ _ _ h0 hp
      cases p with
      | ir b c n =>
        have hG1 : (if c.nargs = 1 ∧ c.need = NeedOrd.this then
            (HoonMap.get c.blocks 0).bind fun b0 =>
              if b0.par = [] then
                execBlobG (fun op hin (_ : Map (Option Noun)) => evalPairN op hin) false lib
                  G c
                  gul Rets.one st1 (regsOf [u]) [] b0 [] []
              else none
          else none) = some x := hG
        by_cases hn : c.nargs = 1 ∧ c.need = NeedOrd.this
        · rw [ite_eq_left hn] at hG1
          obtain ⟨b0, hb0, hG2⟩ := Option.bind_eq_some_iff.mp hG1
          by_cases hq : b0.par = []
          · have hG3 : execBlobG (fun op hin (_ : Map (Option Noun)) => evalPairN op hin) false lib
                G c
                gul Rets.one st1 (regsOf [u]) [] b0 [] [] = some x := by
              have hG2' : (if b0.par = [] then
                  execBlobG (fun op hin (_ : Map (Option Noun)) => evalPairN op hin) false lib
                    G
                    c gul Rets.one st1 (regsOf [u]) [] b0 [] []
                else none) = some x := hG2
              rw [ite_eq_left hq] at hG2'
              exact hG2'
            obtain ⟨h1, h2⟩ := blob c gul Rets.one st1 _ _ b0 [] [] x hG3 hK1
              (hA.full _ _ _ _ _ _ _ hK hp) ⟨0, b0, hb0, rfl, fun _ h => h⟩
              ⟨0, hC.full st u (Noun.cell f1 f2) b c n st1 b0 hK hp hb0 _ gul st1 [u] []
                (Nat.le_of_eq hn.1)⟩
            refine ⟨?_, hk1.trans h2⟩
            refine Option.bind_eq_some_iff.mpr ⟨(Prod.ir b c n, st1), hp, ?_⟩
            show (if c.nargs = 1 ∧ c.need = NeedOrd.this then
                (HoonMap.get c.blocks 0).bind fun b0 =>
                  if b0.par = [] then
                    execBlobG (fun op hin regs => evalPair op hin regs) false lib
                      F c gul Rets.one
                      st1 (regsOf [u]) [] b0 [] []
                  else none
              else none) = some x
            rw [ite_eq_left hn]
            refine Option.bind_eq_some_iff.mpr ⟨b0, hb0, ?_⟩
            show (if b0.par = [] then
                execBlobG (fun op hin regs => evalPair op hin regs) false lib
                  F c gul Rets.one
                  st1 (regsOf [u]) [] b0 [] []
              else none) = some x
            rw [ite_eq_left hq]
            exact h1
          · have hG2' : (if b0.par = [] then
                execBlobG (fun op hin (_ : Map (Option Noun)) => evalPairN op hin) false lib
                  G c
                  gul Rets.one st1 (regsOf [u]) [] b0 [] []
              else none) = some x := hG2
            rw [ite_eq_right hq] at hG2'
            cases hG2'
        · rw [ite_eq_right hn] at hG1
          cases hG1
      | _ => simp at hG

/-- **The levels of calls**: what the interpreter that only pairs the hints answers from a state with `K`, at a
call that passes the count of its callee, the interpreter answers that also reads the clue registers. -/
theorem clueSim (lib : Lib) (hP : PokeKeeps poke K) (hA : ArityCode poke K Fit Cnt) (hC : ClueCode lib poke K) :
    ∀ k, ClSim poke K (interpG (fun op hin (_ : Map (Option Noun)) => evalPairN op hin) false lib poke rets k)
      (interpG (fun op hin regs => evalPair op hin regs) false lib poke rets k)
  | 0 => ⟨fun m st a mono vals t gul x hK hc h => by simp [interpG] at h,
      fun m st u f gul x hK h => by simp [interpG] at h⟩
  | k + 1 => by
    have ih := clueSim lib hP hA hC k
    have hrets : (interpG (fun op hin (_ : Map (Option Noun)) => evalPairN op hin) false lib poke rets k
          RetMode.own).rets =
        (interpG (fun op hin regs => evalPair op hin regs) false lib poke rets k RetMode.own).rets :=
      (interpG_rets _ false lib poke rets k _).trans (interpG_rets _ false lib poke rets k _).symm
    have blob := fun c scry ret => execBlobG_clue (lib := lib) hA ih hrets c scry ret
    exact ⟨fun m st a mono vals t gul x hK hc h => callBodyG_clue hP hA hC blob hK hc h,
      fun m st u f gul x hK h => topBodyG_clue hP hA hC blob hK h⟩

/-! ## The interpreter with a step of the hints answers what the plain one answers -/

section Le
variable {lib : Lib} {s : Straight Map} {scry : Noun} {OR : RetMode → Oracle σ} {O : Oracle σ}
  {pr : Pole → List Hin → Map (Option Noun) → Option (List Hin)} {rc : Bool}

private theorem hopSubG
    (f : σ → Map (Option Noun) → Trace → Blob → List (Option Nat) → List Hin → Option (Tone × σ))
    (g : σ → Map (Option Noun) → Trace → Blob → List (Option Nat) → List Hin → Option (Tone × σ))
    (hf : ∀ st regs t b params hin r, f st regs t b params hin = some r → g st regs t b params hin = some r)
    (st : σ) (regs : Map (Option Noun)) (t : Trace) (j : Jmp) (hin : List Hin) (r : Tone × σ)
    (h : (HoonMap.get s.blocks j.there >>= fun b' => f st regs t b' j.args hin) = some r) :
    (HoonMap.get s.blocks j.there >>= fun b' => g st regs t b' j.args hin) = some r := by
  cases e : HoonMap.get s.blocks j.there with
  | none => rw [e] at h; cases h
  | some b' =>
    rw [e] at h
    exact hf st regs t b' j.args hin r h

private theorem bind_kG {α β : Type} {o : Option α} {k k' : α → Option β} {x : β}
    (hk : ∀ r, k r = some x → k' r = some x) (h : o.bind k = some x) : o.bind k' = some x := by
  cases o with
  | none => cases h
  | some r => exact hk r h

/-- **What a block returns under `OR` with the step `pr` of the hints, it returns without the hints under an
oracle that answers more.** -/
theorem execBlobG_le (hle : ∀ m, OracleSub (OR m) O) (ret : Rets) :
    ∀ (st : σ) (regs : Map (Option Noun)) (t : Trace) (b : Blob) (params : List (Option Nat))
      (hin : List Hin) (r : Tone × σ),
      execBlobG pr rc lib OR s scry ret st regs t b params hin = some r →
      execBlob lib O s scry st regs t b params = some r := by
  refine execBlobG.fixpoint_induct pr rc lib OR s scry ret
    (fun f => ∀ st regs t b params hin r, f st regs t b params hin = some r →
      execBlob lib O s scry st regs t b params = some r) ?_ ?_
  · exact admissible_pi_apply _ fun st => admissible_pi_apply _ fun regs => admissible_pi_apply _ fun t =>
      admissible_pi_apply _ fun b => admissible_pi_apply _ fun params => admissible_pi_apply _ fun hin =>
        admissible_pi _ fun r => Option.admissible_eq_some _ r
  · intro f hf st regs t b params hin r hr
    have hop := hopSubG (s := s) f (fun st regs t b params _ => execBlob lib O s scry st regs t b params) hf st regs t
    obtain ⟨par, body, fin⟩ := b
    rw [execBlob]
    by_cases hp : params ≠ [] ∨ par ≠ []
    · simp only [hp, ite_true] at hr ⊢
      cases e : evalPass params par regs with
      | none => rw [e] at hr; cases hr
      | some regs' =>
        rw [e] at hr
        exact hf st regs' t _ [] hin r hr
    · simp only [hp, ite_false] at hr ⊢
      cases body with
      | cons p rest =>
        simp only at hr ⊢
        cases e0 : pr p hin regs with
        | none => rw [e0] at hr; cases hr
        | some hin' =>
          rw [e0] at hr
          cases e : execPole lib (OR RetMode.own) scry st p regs t with
          | none => rw [e] at hr; cases hr
          | some x =>
            rw [e] at hr
            rw [execPole_sub (hle RetMode.own) lib scry st p regs t x e]
            obtain ⟨ton, regs', t', st'⟩ := x
            cases ton with
            | zero _ =>
              have hr' : (takeParts ((OR RetMode.own).rets st') p regs' rest).bind
                  (fun y => f st' y.1 t' ⟨par, y.2, fin⟩ [] hin') = some r := hr
              show (takeParts (O.rets st') p regs' rest).bind
                  (fun y => execBlob lib O s scry st' y.1 t' ⟨par, y.2, fin⟩ []) = some r
              rw [← (hle RetMode.own).rets]
              exact bind_kG (fun y hy => hf st' y.1 t' ⟨par, y.2, fin⟩ [] hin' r hy) hr'
            | one _ => exact hr
            | two _ => exact hr
      | nil =>
        simp only at hr ⊢
        cases fin with
        | lti n x z o =>
          simp only at hr ⊢
          cases e : SkaModel.read x regs with
          | none => rw [e] at hr; cases hr
          | some v => rw [e] at hr; exact hop _ hin r hr
        | clq x z o =>
          simp only at hr ⊢
          cases e : SkaModel.read x regs with
          | none => rw [e] at hr; cases hr
          | some v => rw [e] at hr; exact hop _ hin r hr
        | eqq l x z o =>
          simp only at hr ⊢
          cases e : SkaModel.read l regs with
          | none => rw [e] at hr; cases hr
          | some v =>
            rw [e] at hr
            cases e2 : SkaModel.read x regs with
            | none => rw [e2] at hr; cases hr
            | some w => rw [e2] at hr; exact hop _ hin r hr
        | brn x z o =>
          simp only at hr ⊢
          cases e : SkaModel.read x regs with
          | none => rw [e] at hr; cases hr
          | some v =>
            rw [e] at hr
            show (if v = A 0 then _ else if v = A 1 then _ else _) = some r
            have hr' : (if v = A 0 then
                  (HoonMap.get s.blocks z.there >>= fun b' => f st regs t b' z.args hin)
                else if v = A 1 then
                  (HoonMap.get s.blocks o.there >>= fun b' => f st regs t b' o.args hin)
                else some (Tone.two t, st)) = some r := hr
            by_cases c0 : v = A 0
            · rw [ite_eq_left c0] at hr' ⊢
              exact hop z hin r hr'
            · rw [ite_eq_right c0] at hr' ⊢
              by_cases c1 : v = A 1
              · rw [ite_eq_left c1] at hr' ⊢
                exact hop o hin r hr'
              · rw [ite_eq_right c1] at hr' ⊢
                exact hr'
        | brz x z o =>
          simp only at hr ⊢
          cases e : SkaModel.read x regs with
          | none => rw [e] at hr; cases hr
          | some v => rw [e] at hr; exact hop _ hin r hr
        | hop j => exact hop j hin r hr
        | jmp a v =>
          by_cases hh : hin = []
          · simp only [hh, ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
            obtain ⟨vs, hvs, hc⟩ := hr
            exact ⟨vs, hvs, (hle _).call _ _ _ _ _ _ _ hc⟩
          · simp only [hh, ite_false] at hr; cases hr
        | jmf a v x =>
          by_cases hh : hin = []
          · simp only [hh, ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
            obtain ⟨vs, hvs, hc⟩ := hr
            exact ⟨vs, hvs, (hle _).call _ _ _ _ _ _ _ hc⟩
          · simp only [hh, ite_false] at hr; cases hr
        | jsp a x =>
          simp only at hr ⊢
          split at hr
          · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
            obtain ⟨vs, hvs, hc⟩ := hr
            exact ⟨vs, hvs, (hle _).call _ _ _ _ _ _ _ hc⟩
          · cases hr
        | jsf a x y =>
          simp only at hr ⊢
          split at hr
          · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
            obtain ⟨vs, hvs, hc⟩ := hr
            exact ⟨vs, hvs, (hle _).call _ _ _ _ _ _ _ hc⟩
          · cases hr
        | don x =>
          simp only at hr ⊢
          split at hr
          · exact hr
          · cases hr
        | dox v n =>
          simp only at hr ⊢
          split at hr
          · exact hr
          · cases hr
        | bom x => exact hr

theorem callBodyG_le (poke : σ → Ovum → Option (Prod Map × σ)) (rets : σ → Bell → Option Rets)
    (hle : ∀ m, OracleSub (OR m) O) {md : RetMode} {st : σ} {a : Bell}
    {m : Bool} {vals : List Noun} {t : Trace} {gul : Noun} {r : Tone × σ}
    (h : callBodyG pr rc lib poke rets OR md st a m vals t gul = some r) :
    callBody lib poke O st a m vals t gul = some r := by
  simp only [callBodyG, callBody, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨⟨p, st'⟩, hp, h1⟩ := h
  refine ⟨(p, st'), hp, ?_⟩
  cases p with
  | ir b c n =>
    simp only [Option.bind_eq_some_iff] at h1
    obtain ⟨x, hx, h2⟩ := h1
    have hx' : execEntry lib O st' c vals t gul = some x := by
      simp only [execEntryG, execEntry, Option.bind_eq_some_iff] at hx ⊢
      obtain ⟨b0, hb0, hx⟩ := hx
      exact ⟨b0, hb0, execBlobG_le hle _ _ _ _ _ _ _ _ hx⟩
    split at h2
    · rw [Option.some.injEq] at h2; subst h2; exact hx'
    · cases h2
  | _ => cases h1

theorem topBodyG_le (poke : σ → Ovum → Option (Prod Map × σ)) (hle : ∀ m, OracleSub (OR m) O) {k : Nat}
    {st : σ} {u f gul : Noun} {r : Tone × σ}
    (h1 : topBodyG pr rc lib poke OR k st u f gul = some r) :
    topBody lib poke O k st u f gul = some r := by
  unfold topBodyG at h1
  unfold topBody
  cases f with
  | atom a => exact h1
  | cell fh ft =>
    simp only at h1 ⊢
    by_cases hb : isBare (Noun.cell fh ft) = true
    · rw [ite_eq_left hb] at h1 ⊢
      exact h1
    · rw [ite_eq_right hb] at h1 ⊢
      simp only [Option.bind_eq_some_iff] at h1 ⊢
      obtain ⟨⟨p, st'⟩, hp, h1⟩ := h1
      refine ⟨(p, st'), hp, ?_⟩
      cases p with
      | ir b c n =>
        simp only at h1 ⊢
        by_cases hn : c.nargs = 1 ∧ c.need = NeedOrd.this
        · rw [ite_eq_left hn] at h1 ⊢
          simp only [Option.bind_eq_some_iff] at h1 ⊢
          obtain ⟨b0, hb0, h1⟩ := h1
          refine ⟨b0, hb0, ?_⟩
          by_cases hpar : b0.par = []
          · rw [ite_eq_left hpar] at h1 ⊢
            exact execBlobG_le hle _ _ _ _ _ _ _ _ h1
          · rw [ite_eq_right hpar] at h1
            cases h1
        · rw [ite_eq_right hn] at h1
          cases h1
      | _ => cases h1

end Le

/-- **What the interpreter with a step of the hints answers, the plain interpreter answers.** -/
theorem interpG_le (pr : Pole → List Hin → Map (Option Noun) → Option (List Hin)) (rc : Bool) (lib : Lib)
    (poke : σ → Ovum → Option (Prod Map × σ)) (rets : σ → Bell → Option Rets) :
    ∀ k m, OracleSub (interpG pr rc lib poke rets k m) (interp lib poke rets k)
  | 0, _ => ⟨fun _ _ _ _ _ _ _ h => by simp [interpG] at h, fun _ _ _ _ _ h => by simp [interpG] at h, rfl⟩
  | k + 1, _ => by
    have ih := interpG_le pr rc lib poke rets k
    exact ⟨fun st a m vals t gul r h => callBodyG_le poke rets ih h,
      fun st u f gul r h => topBodyG_le poke ih h, rfl⟩

/-! ## The frames of `+eval-mook` -/

/-- What the interpreter that only pairs the hints answers, the plain interpreter answers. -/
theorem interpGN_le (lib : Lib) (poke : σ → Ovum → Option (Prod Map × σ)) (rets : σ → Bell → Option Rets) :
    ∀ k m, OracleSub (interpG (fun op hin (_ : Map (Option Noun)) => evalPairN op hin) false lib poke rets k m)
      (interp lib poke rets k) :=
  interpG_le _ false lib poke rets

/-- **One frame of `+eval-mook`**, of a trace with the counts, from a state with `K`. -/
theorem evalRend_clue (lib : Lib) (hP : PokeKeeps poke K) (hA : ArityCode poke K Fit Cnt)
    (hC : ClueCode lib poke K) {k j : Nat} {st : σ} {fr : Frame} {r : Noun × σ} (hK : K st)
    (hfr : fr.1 = Tag.meaf → ∀ hd tl a vs, fr.2 = Noun.cell hd tl → Bell.ofNoun? hd = some a →
      nounList? tl = some vs → Cnt st a vs.length)
    (h : evalRend lib (interpG (fun op hin (_ : Map (Option Noun)) => evalPairN op hin) false lib poke rets k
      RetMode.answer) j st fr = some r) :
    evalRend lib (interpG (fun op hin regs => evalPair op hin regs) false lib poke rets k RetMode.answer) j st
      fr = some r ∧ Kept poke st r.2 := by
  unfold evalRend at h ⊢
  by_cases h1 : fr.1 = Tag.meac
  · rw [ite_eq_left h1] at h ⊢
    cases h
    exact ⟨rfl, Kept.refl _ _⟩
  · rw [ite_eq_right h1] at h ⊢
    by_cases h2 : fr.1 = Tag.meaf
    · rw [ite_eq_left h2] at h ⊢
      cases hd : fr.2 with
      | atom a => rw [hd] at h; cases h
      | cell hh tl =>
        rw [hd] at h
        simp only [Option.bind_eq_some_iff] at h ⊢
        obtain ⟨vs, hvs, a, ha, ⟨ton, st'⟩, hc, h⟩ := h
        have hcnt : Cnt st a vs.length := hfr h2 hh tl a vs hd ha hvs
        obtain ⟨c1, c2⟩ := (clueSim (rets := rets) lib hP hA hC k).call RetMode.answer st a false vs [] (A 0)
          (ton, st') hK (fun b c m st1 e => hA.ask st a _ b c m st1 hK hcnt e) hc
        refine ⟨⟨vs, hvs, a, ha, (ton, st'), c1, h⟩, ?_⟩
        cases ton <;> simp only [Option.some.injEq] at h <;> subst h <;> exact c2
    · rw [ite_eq_right h2] at h ⊢
      obtain ⟨tank, ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨by rw [ht]; rfl, Kept.refl _ _⟩

/-- The loop of `+eval-mook` over frames with the counts. -/
theorem evalMookLoop_clue (lib : Lib) (hP : PokeKeeps poke K) (hA : ArityCode poke K Fit Cnt)
    (hC : ClueCode lib poke K) {k j : Nat} :
    ∀ (frs : List Frame) (st : σ) (out : List Noun) (r : List Noun × σ), K st → TraceCnt (Cnt st) frs →
      evalMookLoop lib (interpG (fun op hin (_ : Map (Option Noun)) => evalPairN op hin) false lib poke rets k
        RetMode.answer) j st frs out = some r →
      evalMookLoop lib (interpG (fun op hin regs => evalPair op hin regs) false lib poke rets k RetMode.answer) j
        st frs out = some r
  | [], _, _, _, _, _, h => h
  | fr :: rest, st, out, r, hK, ht, h => by
    simp only [evalMookLoop, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨⟨tank, st'⟩, hr, h⟩ := h
    obtain ⟨h1, h2⟩ := evalRend_clue lib hP hA hC hK (ht fr List.mem_cons_self) hr
    have hK' : K st' := h2 K hP hK
    have hcnt : ∀ a n, Cnt st a n → Cnt st' a n := fun a n hc => (h2 _ (hA.cnt a n) ⟨hK, hc⟩).2
    exact ⟨(tank, st'), h1, evalMookLoop_clue lib hP hA hC rest st' _ r hK'
      (TraceCnt.mono hcnt fun fr' hfr' => ht fr' (List.mem_cons_of_mem _ hfr')) h⟩

/-- **Clue registers, from the two statements about the code.** -/
theorem cluePass_of_code (lib : Lib) (hP : PokeKeeps poke K) {R : σ → Prop} (hR : ∀ st, R st → K st)
    (hA : ArityCode poke K Fit Cnt) (hC : ClueCode lib poke K) : CluePass lib poke rets R := by
  unfold CluePass
  have hL := hA.laws hP
  refine ⟨fun st u f gul ton st' hr ⟨k, hk⟩ => ⟨k, ?_⟩, fun st u f gul toon st'' hr ⟨k, ton, st', h1, h2⟩ => ?_⟩
  · exact ((clueSim lib hP hA hC k).nok _ _ _ _ _ _ (hR st hr) hk).1
  · obtain ⟨a1, a2⟩ := (clueSim (rets := rets) lib hP hA hC k).nok RetMode.own _ _ _ _ _ (hR st hr) h1
    refine ⟨k, ton, st', a1, ?_⟩
    obtain ⟨hK', -, htr⟩ := (interp_cnt lib hL k).nok _ _ _ _ _ _ (hR st hr)
      ((interpGN_le lib poke rets k RetMode.own).nok _ _ _ _ _ h1)
    cases ton with
    | zero p => exact h2
    | one p => exact h2
    | two tr =>
      simp only [evalMook, Option.map_eq_some_iff] at h2 ⊢
      obtain ⟨⟨out, st2⟩, h3, h4⟩ := h2
      exact ⟨(out, st2), evalMookLoop_clue lib hP hA hC _ _ _ _ hK' ((htr tr rfl).skip lib) h3, h4⟩

end

end SkaModel
end Formalization
