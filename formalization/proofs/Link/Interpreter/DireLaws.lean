import proofs.Total.InterpKeeps
import proofs.Sound.Interpreter.MinkTrace
import proofs.Sound.Interpreter.Parts

/-!
# The laws (G1)..(G3) of the one-way `%dire`, and what the model's interpreter keeps under them

The pill link of `+poke` is one-way at a `%dire` ovum: where the model's poke returns, the Nock returns that.  The
interpreter pokes `%dire` at the bells of the call ops and call ends of the straight it runs, and `+eval-mook` at
the bells of the `%meaf` frames of the trace, which the `%hmp` ops of the straights pushed.  So "the model's poke
returns at this bell" has to come from a fact about the straight being run.  This file states that fact as three
laws about an abstract poke, an invariant `K` of the compiler's state and a predicate `P st a` ("the bell `a` is
good at the state `st`"; at the pill: the bell has code), and proves, on the MODEL's interpreter alone, what the
induction over the pill's run needs:

* `poleBell`, `finBell`, `poleMeafBell`, `BlobDire`, `StraightDire`: the bells of the call ops, of the call ends and of the
  `%hmp` ops of a block and of a straight are in a set.  `TraceDire`: so are the bells of the `%meaf` frames of a trace
  (the bells that `+validate-bell` reads off them).
* **`DireLaws poke K P`**: `K` is kept by the three issued pokes; (G1) `answered`: at a state with `K`, a `%dire` poke
  returns at a good bell, in either mode; (G2) `good`: the straight that a `%dire` or a `%full` poke returns is
  `StraightDire (P st')` at the state the poke leaves; (G3) `kept`: a good bell stays good across a `%dire` or a `%full`
  poke.
* `OracleDire K P O`, **`interp_dire`**: every answer of the interpreter's oracle leaves a state with `K`, at which every
  bell that was good is good, and whose crash trace is `TraceDire`.  `execPole_tr`, `execBlob_tr`: the same for one op
  and for a run of a block of a `StraightDire` straight.  `evalTop_tr`, `evalRend_tr`: for `+eval-top` and for one frame
  of `+eval-mook`.

The trace of a `%bare` formula is `+mink`'s: its frames have the tags of `stopTag` (`minkF_good`), never `%meaf`.
-/

namespace Formalization
namespace SkaModel

open Nock

/-- A `%dire` or a `%full` ovum: the pokes that the interpreter issues. -/
def DireOrFull (ov : Ovum) : Prop := (∃ b m, ov = Ovum.dire b m) ∨ ∃ s f, ov = Ovum.full s f

/-- The bell of an op that calls (either family, jetted and memoized included: the interpreter runs them as
plain calls). -/
def poleBell : Pole → Option Bell
  | Pole.cal a _ _ => some a
  | Pole.caf a _ _ _ => some a
  | Pole.cam a _ _ _ => some a
  | Pole.csl a _ _ => some a
  | Pole.csf a _ _ _ => some a
  | Pole.csm a _ _ _ => some a
  | _ => none

/-- The bell of an op that pushes a `%meaf` frame. -/
def poleMeafBell : Pole → Option Bell
  | Pole.hmp a _ _ => some a
  | _ => none

/-- The bell of an end that calls. -/
def finBell : Termin → Option Bell
  | Termin.jmp a _ => some a
  | Termin.jmf a _ _ => some a
  | Termin.jsp a _ => some a
  | Termin.jsf a _ _ => some a
  | _ => none

/-- Every bell of a call op, of a `%hmp` op and of the call end of the block is in `Q`. -/
def BlobDire (Q : Bell → Prop) (b : Blob) : Prop :=
  (∀ p ∈ b.body, (∀ a, poleBell p = some a → Q a) ∧ ∀ a, poleMeafBell p = some a → Q a) ∧
    ∀ a, finBell b.fin = some a → Q a

/-- Every bell of a `%meaf` frame of the trace (as `+validate-bell` reads it) is in `Q`. -/
def TraceDire (Q : Bell → Prop) (tr : Trace) : Prop :=
  ∀ fr ∈ tr, fr.1 = Tag.meaf → ∀ hd tl a, fr.2 = Noun.cell hd tl → Bell.ofNoun? hd = some a → Q a

theorem BlobDire.mono {Q Q' : Bell → Prop} (h : ∀ a, Q a → Q' a) {b : Blob} (hb : BlobDire Q b) : BlobDire Q' b :=
  ⟨fun p hp => ⟨fun a ha => h a ((hb.1 p hp).1 a ha), fun a ha => h a ((hb.1 p hp).2 a ha)⟩,
    fun a ha => h a (hb.2 a ha)⟩

theorem TraceDire.nil {Q : Bell → Prop} : TraceDire Q [] := fun _ h => by cases h

theorem TraceDire.mono {Q Q' : Bell → Prop} (h : ∀ a, Q a → Q' a) {tr : Trace} (ht : TraceDire Q tr) : TraceDire Q' tr :=
  fun fr hfr hm hd tl a e ea => h a (ht fr hfr hm hd tl a e ea)

theorem TraceDire.append {Q : Bell → Prop} {t u : Trace} (ht : TraceDire Q t) (hu : TraceDire Q u) : TraceDire Q (t ++ u) :=
  fun fr hfr => by
    rcases List.mem_append.mp hfr with h | h
    · exact ht fr h
    · exact hu fr h

theorem TraceDire.sub {Q : Bell → Prop} {t u : Trace} (hu : TraceDire Q u) (h : ∀ fr ∈ t, fr ∈ u) : TraceDire Q t :=
  fun fr hfr => hu fr (h fr hfr)

theorem TraceDire.cons_other {Q : Bell → Prop} {fr : Frame} {t : Trace} (h : fr.1 ≠ Tag.meaf) (ht : TraceDire Q t) :
    TraceDire Q (fr :: t) := fun fr' hfr hm => by
  rcases List.mem_cons.mp hfr with rfl | h'
  · exact absurd hm h
  · exact ht fr' h' hm

/-- What `+validate-bell` reads off the noun of a bell is that bell. -/
theorem bell_ofNoun_self {a a' : Bell} (h : Bell.ofNoun? a.toNoun = some a') : a' = a := by
  obtain ⟨l, f⟩ := a
  cases l with
  | void => simp [Bell.toNoun, Sock.toNoun, Bell.ofNoun?, C, A] at h
  | mk c d =>
    cases f with
    | atom n => simp [Bell.toNoun, Sock.toNoun, Bell.ofNoun?, C, A] at h
    | cell f g =>
      have e := Bell.ofNoun?_toNoun c d f g
      simp only [C] at e
      rw [e] at h
      exact (Option.some.inj h).symm

theorem TraceDire.cons_meaf {Q : Bell → Prop} {a : Bell} {x : Noun} {t : Trace} (h : Q a) (ht : TraceDire Q t) :
    TraceDire Q ((Tag.meaf, C a.toNoun x) :: t) := fun fr' hfr hm hd tl a' e ea => by
  rcases List.mem_cons.mp hfr with rfl | h'
  · simp only [C, Noun.cell.injEq] at e
    obtain ⟨rfl, -⟩ := e
    rw [bell_ofNoun_self ea]
    exact h
  · exact ht fr' h' hm hd tl a' e ea

theorem TraceDire.pop {Q : Bell → Prop} {t t' : Trace} (h : popTrace t = some t') (ht : TraceDire Q t) : TraceDire Q t' := by
  cases t with
  | nil => simp [popTrace] at h
  | cons fr rest =>
    simp only [popTrace, Option.some.injEq] at h
    subst h
    exact fun fr' hfr => ht fr' (List.mem_cons_of_mem _ hfr)

/-- The frames that `+eval-mook` renders of a trace with good `%meaf` bells have good `%meaf` bells: `+skip`
keeps frames of the trace and adds a `%lose` frame. -/
theorem TraceDire.skip {Q : Bell → Prop} (lib : Lib) {tr : Trace} (ht : TraceDire Q tr) :
    TraceDire Q (skip lib (fun m => (Tag.lose, m)) tr).reverse := by
  intro fr hfr
  rw [List.mem_reverse] at hfr
  unfold SkaModel.skip at hfr
  split at hfr
  · rcases List.mem_append.mp hfr with h | h
    · exact ht fr (List.mem_of_mem_take h)
    · rcases List.mem_cons.mp h with rfl | h
      · intro hm
        exact absurd hm (by show Tag.lose ≠ Tag.meaf; decide)
      · exact ht fr (List.mem_of_mem_drop h)
  · exact ht fr hfr

theorem stopTag_ne_meaf {n : Nat} (h : stopTag n = true) : n ≠ Tag.meaf := by
  rintro rfl
  revert h
  decide

/-- The crash trace of `+mink` from the empty trace has no `%meaf` frame. -/
theorem traceDire_of_good {Q : Bell → Prop} {tr : Trace} (h : GoodTone [] (Tone.two tr)) : TraceDire Q tr :=
  fun fr hfr hm => by
    rcases h tr rfl fr hfr with hs | hn
    · exact absurd hm (stopTag_ne_meaf hs)
    · cases hn

section
variable {Map : Type → Type} [HoonMap Map] {σ : Type}

/-- Every block of the straight is `BlobDire Q`. -/
def StraightDire (Q : Bell → Prop) (s : Straight Map) : Prop :=
  ∀ k b, HoonMap.get s.blocks k = some b → BlobDire Q b

theorem StraightDire.mono {Q Q' : Bell → Prop} (h : ∀ a, Q a → Q' a) {s : Straight Map} (hs : StraightDire Q s) : StraightDire Q' s :=
  fun k b hb => (hs k b hb).mono h

/-- **The laws of the one-way `%dire`** about a poke, an invariant `K` of the compiler's state and the good bells
`P st` of a state. -/
structure DireLaws (poke : σ → Ovum → Option (Prod Map × σ)) (K : σ → Prop) (P : σ → Bell → Prop) : Prop where
  /-- The two pokes of the interpreter keep `K`. -/
  keep : PokeKeeps poke K
  /-- A `%fast` poke keeps `K`. -/
  fast : ∀ st r q p st', K st → poke st (Ovum.fast r q) = some (p, st') → K st'
  /-- (G1) At a state with `K`, a `%dire` poke returns at a good bell, in either mode. -/
  answered : ∀ st a m, K st → P st a → ∃ r, poke st (Ovum.dire a m) = some r
  /-- (G2) The straight that a `%dire` or a `%full` poke returns has good bells at the state the poke leaves. -/
  good : ∀ st ov b c new st', K st → DireOrFull ov → poke st ov = some (Prod.ir b c new, st') → StraightDire (P st') c
  /-- (G3) A good bell stays good across a `%dire` or a `%full` poke. -/
  kept : ∀ st ov p st' a, K st → DireOrFull ov → poke st ov = some (p, st') → P st a → P st' a

/-- Under the laws, the interpreter's two pokes keep "`K`, and every bell good at `st0` is good". -/
theorem DireLaws.keepsFrom {poke : σ → Ovum → Option (Prod Map × σ)} {K : σ → Prop} {P : σ → Bell → Prop}
    (hG : DireLaws poke K P) (st0 : σ) : PokeKeeps poke (fun st => K st ∧ ∀ a, P st0 a → P st a) where
  dire := fun _ b m _ _ hI hp => ⟨hG.keep.dire _ _ _ _ _ hI.1 hp,
    fun a ha => hG.kept _ _ _ _ a hI.1 (Or.inl ⟨b, m, rfl⟩) hp (hI.2 a ha)⟩
  full := fun _ s f _ _ hI hp => ⟨hG.keep.full _ _ _ _ _ hI.1 hp,
    fun a ha => hG.kept _ _ _ _ a hI.1 (Or.inr ⟨s, f, rfl⟩) hp (hI.2 a ha)⟩

/-- Every answer of the oracle, from a state with `K` (a call: at a trace whose `%meaf` bells are good), leaves a
state with `K` at which every good bell is still good, and a crash trace whose `%meaf` bells are good. -/
structure OracleDire (K : σ → Prop) (P : σ → Bell → Prop) (O : Oracle σ) : Prop where
  call : ∀ st b m vals t gul ton st', K st → TraceDire (P st) t → O.call st b m vals t gul = some (ton, st') →
    K st' ∧ (∀ a, P st a → P st' a) ∧ ∀ tr, ton = Tone.two tr → TraceDire (P st') tr
  nok : ∀ st u f gul ton st', K st → O.nok st u f gul = some (ton, st') →
    K st' ∧ (∀ a, P st a → P st' a) ∧ ∀ tr, ton = Tone.two tr → TraceDire (P st') tr

theorem tr_ret {Q : Bell → Prop} {ton : Tone} {rg : Map (Option Noun)} {t' : Trace}
    {r : Tone × Map (Option Noun) × Trace} (h : some (ton, rg, t') = some r) (h1 : TraceDire Q t')
    (h2 : ∀ tr, ton = Tone.two tr → TraceDire Q tr) : TraceDire Q r.2.2 ∧ ∀ tr, r.1 = Tone.two tr → TraceDire Q tr := by
  cases h
  exact ⟨h1, h2⟩

set_option hygiene false in
/-- The end of a case of `localPole_tr`: the trace is the one before. -/
macro "lp_fin" : tactic => `(tactic| first
  | exact tr_ret h ht (fun _ e => by first | (cases e; exact ht) | cases e)
  | (simp at h; done))

/-- **An op that stays in the function keeps the trace good**: a `%hmp` op pushes a `%meaf` frame of its bell,
every other push has another tag. -/
theorem localPole_tr {Q : Bell → Prop} {lib : Lib} {scry : Noun} {pole : Pole} {regs : Map (Option Noun)}
    {trace : Trace} {r : Tone × Map (Option Noun) × Trace}
    (h : localPole lib scry pole regs trace = some r) (hp : ∀ a, poleMeafBell pole = some a → Q a)
    (ht : TraceDire Q trace) : TraceDire Q r.2.2 ∧ ∀ tr, r.1 = Tone.two tr → TraceDire Q tr := by
  cases pole
  case imm n d => simp only [localPole] at h; lp_fin
  case mov s d =>
    simp only [localPole, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h; lp_fin
  case inc s d =>
    simp only [localPole, Option.bind_eq_some_iff] at h
    obtain ⟨v, _, h⟩ := h
    cases v <;> lp_fin
  case con hh t d =>
    simp only [localPole, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, h⟩ := h; lp_fin
  case hed s d =>
    simp only [localPole, Option.bind_eq_some_iff] at h
    obtain ⟨v, _, h⟩ := h
    cases v <;> lp_fin
  case tal s d =>
    simp only [localPole, Option.bind_eq_some_iff] at h
    obtain ⟨v, _, h⟩ := h
    cases v <;> lp_fin
  case cel p =>
    simp only [localPole, Option.bind_eq_some_iff] at h
    obtain ⟨v, _, h⟩ := h
    cases v <;> lp_fin
  case lob p =>
    simp only [localPole, Option.bind_eq_some_iff] at h
    obtain ⟨v, _, h⟩ := h
    split at h <;> lp_fin
  case equ l rr =>
    simp only [localPole, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, h⟩ := h; lp_fin
  case hsp n f => simp only [localPole] at h; lp_fin
  case hse n f => simp only [localPole] at h; lp_fin
  case hdp n p f => simp only [localPole] at h; lp_fin
  case hde n p f => simp only [localPole] at h; lp_fin
  case htp n p f =>
    simp only [localPole] at h
    obtain ⟨v, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact tr_ret h (TraceDire.cons_other n.toNat_ne_meaf ht) (fun _ e => by cases e)
  case hmp a v f =>
    simp only [localPole, Option.bind_eq_some_iff] at h
    obtain ⟨vs, _, h⟩ := h
    exact tr_ret h (TraceDire.cons_meaf (hp a rfl) ht) (fun _ e => by cases e)
  case hcp n f =>
    simp only [localPole] at h
    exact tr_ret h (TraceDire.cons_other (fr := (Tag.meac, n)) (by show Tag.meac ≠ Tag.meaf; decide) ht) (fun _ e => by cases e)
  case hte =>
    simp only [localPole, Option.bind_eq_some_iff] at h
    obtain ⟨t, hpop, h⟩ := h
    exact tr_ret h (ht.pop hpop) (fun _ e => by cases e)
  case spy e p d =>
    simp only [localPole] at h
    split at h
    · lp_fin
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨ref, _, pax, _, res, _, dr, _, h⟩ := h
      cases dr with
      | block => exact tr_ret h ht (fun _ e => by cases e)
      | hunk =>
        have h2 : TraceDire Q ((Tag.hunk, C ref pax) :: trace) :=
          TraceDire.cons_other (fr := (Tag.hunk, C ref pax)) (by show Tag.hunk ≠ Tag.meaf; decide) ht
        exact tr_ret h h2 (fun _ e => by cases e; exact h2)
      | val v => exact tr_ret h ht (fun _ e => by cases e)
  all_goals simp [localPole] at h

/-- **One op**, under an oracle with `OracleDire`: the state it leaves has `K`, keeps the good bells, and the trace
it leaves and its crash trace are good there. -/
theorem execPole_tr {K : σ → Prop} {P : σ → Bell → Prop} {O : Oracle σ} (hO : OracleDire K P O) {lib : Lib}
    {scry : Noun} {st : σ} {pole : Pole} {regs : Map (Option Noun)} {trace : Trace}
    {r : Tone × Map (Option Noun) × Trace × σ} (h : execPole lib O scry st pole regs trace = some r)
    (hK : K st) (hp : ∀ a, poleMeafBell pole = some a → P st a) (ht : TraceDire (P st) trace) :
    K r.2.2.2 ∧ (∀ a, P st a → P r.2.2.2 a) ∧ TraceDire (P r.2.2.2) r.2.2.1 ∧
      ∀ tr, r.1 = Tone.two tr → TraceDire (P r.2.2.2) tr := by
  have call : ∀ {a : Bell} {m : Bool} {vs : List Noun} {d : Nat},
      ((O.call st a m vs trace scry).bind fun x => afterCall x.2 regs trace d x.1) = some r →
      K r.2.2.2 ∧ (∀ a, P st a → P r.2.2.2 a) ∧ TraceDire (P r.2.2.2) r.2.2.1 ∧
        ∀ tr, r.1 = Tone.two tr → TraceDire (P r.2.2.2) tr := by
    intro a m vs d h
    obtain ⟨⟨ton, st'⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k1, k2, k3⟩ := hO.call _ _ _ _ _ _ _ _ hK ht hc
    cases ton <;> simp only [afterCall, Option.some.injEq] at h <;> subst h
    · exact ⟨k1, k2, ht.mono k2, fun _ e => by cases e⟩
    · exact ⟨k1, k2, ht.mono k2, fun _ e => by cases e⟩
    · exact ⟨k1, k2, ht.mono k2, fun _ e => by cases e; exact k3 _ rfl⟩
  cases pole
  case nok u f d =>
    simp only [execPole, Option.bind_eq_some_iff] at h
    obtain ⟨vu, _, vf, _, ⟨ton, st'⟩, hn, h⟩ := h
    obtain ⟨k1, k2, k3⟩ := hO.nok _ _ _ _ _ _ hK hn
    cases ton <;> simp only [Option.some.injEq] at h <;> subst h
    · exact ⟨k1, k2, ht.mono k2, fun _ e => by cases e⟩
    · exact ⟨k1, k2, ht.mono k2, fun _ e => by cases e⟩
    · exact ⟨k1, k2, ht.mono k2, fun _ e => by cases e; exact (k3 _ rfl).append (ht.mono k2)⟩
  case cal a v d =>
    simp only [execPole] at h
    obtain ⟨vs, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact call h
  case caf a v d _ =>
    simp only [execPole] at h
    obtain ⟨vs, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact call h
  case cam a v d _ =>
    simp only [execPole] at h
    obtain ⟨vs, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact call h
  case csl a s d =>
    simp only [execPole] at h
    obtain ⟨vs, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact call h
  case csf a s d _ =>
    simp only [execPole] at h
    obtain ⟨vs, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact call h
  case csm a s d _ =>
    simp only [execPole] at h
    obtain ⟨vs, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact call h
  all_goals
    simp only [execPole, Option.map_eq_some_iff] at h
    obtain ⟨r', hl, rfl⟩ := h
    obtain ⟨l1, l2⟩ := localPole_tr hl hp ht
    exact ⟨hK, fun _ h => h, l1, l2⟩

/-- **A run of a block** of a straight with good bells, under an oracle with `OracleDire`. -/
theorem execBlob_tr {K : σ → Prop} {P : σ → Bell → Prop} {O : Oracle σ} (hO : OracleDire K P O) {lib : Lib}
    {s : Straight Map} {scry : Noun} :
    ∀ st regs trace b params r, execBlob lib O s scry st regs trace b params = some r →
      K st → StraightDire (P st) s → BlobDire (P st) b → TraceDire (P st) trace →
      K r.2 ∧ (∀ a, P st a → P r.2 a) ∧ ∀ tr, r.1 = Tone.two tr → TraceDire (P r.2) tr := by
  intro st regs trace b params r h
  refine execBlob.partial_correctness lib O s scry
    (fun st _ trace b _ r => K st → StraightDire (P st) s → BlobDire (P st) b → TraceDire (P st) trace →
      K r.2 ∧ (∀ a, P st a → P r.2 a) ∧ ∀ tr, r.1 = Tone.two tr → TraceDire (P r.2) tr) ?_
    st regs trace b params r h
  intro rec ih st regs trace b params r h hK hs hb ht
  simp only [Option.bind_eq_bind] at h
  have hop : ∀ (j : Jmp), ((HoonMap.get s.blocks j.there).bind fun b' =>
      rec st regs trace b' j.args) = some r →
      K r.2 ∧ (∀ a, P st a → P r.2 a) ∧ ∀ tr, r.1 = Tone.two tr → TraceDire (P r.2) tr := by
    intro j h
    obtain ⟨b', hg, h⟩ := Option.bind_eq_some_iff.mp h
    exact ih _ _ _ _ _ _ h hK hs (hs _ _ hg) ht
  have stay : ∀ {ton : Tone}, some (ton, st) = some r → (∀ tr, ton = Tone.two tr → tr = trace) →
      K r.2 ∧ (∀ a, P st a → P r.2 a) ∧ ∀ tr, r.1 = Tone.two tr → TraceDire (P r.2) tr := by
    intro ton h h2
    cases h
    exact ⟨hK, fun _ h => h, fun tr e => by rw [h2 tr e]; exact ht⟩
  split at h
  · obtain ⟨regs', _, h⟩ := Option.bind_eq_some_iff.mp h
    exact ih _ _ _ _ _ _ h hK hs ⟨hb.1, hb.2⟩ ht
  · split at h
    · rename_i p rest hbody
      obtain ⟨⟨ton, regs', trace', st'⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
      have hmem : p ∈ b.body := by rw [hbody]; exact List.mem_cons_self
      obtain ⟨k1, k2, k3, k4⟩ := execPole_tr hO hp hK (hb.1 p hmem).2 ht
      split at h
      · obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
        -- the ops left behind the call and its `%rtl` ops are ops of the body
        have hb' : BlobDire (P st') { b with body := y.2 } :=
          BlobDire.mono k2 ⟨fun q hq => hb.1 q (by
            rw [hbody]; exact List.mem_cons_of_mem _ ((takeParts_suffix hy).subset hq)), hb.2⟩
        obtain ⟨j1, j2, j3⟩ := ih _ _ _ _ _ _ h k1 (hs.mono k2) hb' k3
        exact ⟨j1, fun a ha => j2 a (k2 a ha), j3⟩
      · cases h
        exact ⟨k1, k2, k4⟩
    · split at h
      · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h; exact hop _ h
      · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h; exact hop _ h
      · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
        exact hop _ h
      · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
        split at h
        · exact hop _ h
        · split at h
          · exact hop _ h
          · exact stay h (fun _ e => by cases e; rfl)
      · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h; exact hop _ h
      · exact hop _ h
      · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h; exact hO.call _ _ _ _ _ _ _ _ hK ht h
      · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h; exact hO.call _ _ _ _ _ _ _ _ hK ht h
      · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h; exact hO.call _ _ _ _ _ _ _ _ hK ht h
      · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h; exact hO.call _ _ _ _ _ _ _ _ hK ht h
      · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
        exact stay h (fun _ e => by cases e)
      · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
        exact stay h (fun _ e => by cases e)
      · exact stay h (fun _ e => by cases e; rfl)

/-- **The interpreter's own oracle has `OracleDire`** under the laws: its state changes by pokes only, a callee's
straight is the one a poke returned (G2), and good bells stay good (G3). -/
theorem interp_dire (lib : Lib) {poke : σ → Ovum → Option (Prod Map × σ)} {rets : σ → Bell → Option Rets}
    {K : σ → Prop} {P : σ → Bell → Prop} (hG : DireLaws poke K P) : ∀ k, OracleDire K P (interp lib poke rets k) := by
  intro k
  induction k with
  | zero => exact ⟨fun _ _ _ _ _ _ _ _ _ _ h => by simp [interp] at h,
                   fun _ _ _ _ _ _ _ h => by simp [interp] at h⟩
  | succ k ih =>
    constructor
    · intro st b m vals t gul ton st' hK ht h
      simp only [interp, callBody, Option.bind_eq_some_iff] at h
      obtain ⟨⟨p, st1⟩, hp, h⟩ := h
      rcases p with _ | ⟨b', c, new⟩ | _
      · simp at h
      · have hov : DireOrFull (Ovum.dire b m) := Or.inl ⟨b, m, rfl⟩
        have k1 := hG.keep.dire _ _ _ _ _ hK hp
        have k2 : ∀ a, P st a → P st1 a := fun a ha => hG.kept _ _ _ _ a hK hov hp ha
        have hs := hG.good _ _ _ _ _ _ hK hov hp
        simp only [execEntry, Option.bind_eq_some_iff] at h
        obtain ⟨b0, hb0, h⟩ := h
        obtain ⟨j1, j2, j3⟩ := execBlob_tr ih _ _ _ _ _ _ h k1 hs (hs _ _ hb0) (ht.mono k2)
        exact ⟨j1, fun a ha => j2 a (k2 a ha), j3⟩
      · simp at h
    · intro st u f gul ton st' hK h
      cases f with
      | atom n =>
        simp only [interp, topBody, Option.some.injEq] at h
        cases h
        exact ⟨hK, fun _ h => h, fun _ e => by cases e; exact TraceDire.nil⟩
      | cell fa fb =>
        simp only [interp, topBody] at h
        split at h
        · obtain ⟨t, hm, h⟩ := Option.map_eq_some_iff.mp h
          cases h
          exact ⟨hK, fun _ h => h, fun tr e => by
            subst e
            exact traceDire_of_good (minkF_good _ _ _ _ _ _ _ hm)⟩
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨⟨p, st1⟩, hp, h⟩ := h
        rcases p with _ | ⟨b', c, new⟩ | _
        · simp at h
        · have hov : DireOrFull (Ovum.full u (Noun.cell fa fb)) := Or.inr ⟨u, _, rfl⟩
          have k1 := hG.keep.full _ _ _ _ _ hK hp
          have k2 : ∀ a, P st a → P st1 a := fun a ha => hG.kept _ _ _ _ a hK hov hp ha
          have hs := hG.good _ _ _ _ _ _ hK hov hp
          dsimp only at h
          split at h
          · obtain ⟨b0, hb0, h⟩ := Option.bind_eq_some_iff.mp h
            split at h
            · obtain ⟨j1, j2, j3⟩ := execBlob_tr ih _ _ _ _ _ _ h k1 hs (hs _ _ hb0) TraceDire.nil
              exact ⟨j1, fun a ha => j2 a (k2 a ha), j3⟩
            · cases h
          · cases h
        · simp at h

/-- **`+eval-top`** from a state with `K`: the state it leaves has `K`, keeps the good bells, and the `%meaf`
bells of its crash trace are good there. -/
theorem evalTop_tr (lib : Lib) {poke : σ → Ovum → Option (Prod Map × σ)} {rets : σ → Bell → Option Rets}
    {K : σ → Prop} {P : σ → Bell → Prop} (hG : DireLaws poke K P) {st st' : σ} {s f gul : Noun} {ton : Tone} (hK : K st)
    (h : EvalTop lib poke rets st s f gul ton st') :
    K st' ∧ (∀ a, P st a → P st' a) ∧ ∀ tr, ton = Tone.two tr → TraceDire (P st') tr := by
  obtain ⟨k, hk⟩ := h
  exact (interp_dire lib hG k).nok _ _ _ _ _ _ hK hk

/-- **One frame of `+eval-mook`** from a state with `K`: the state it leaves has `K` and keeps the good bells. -/
theorem evalRend_tr (lib : Lib) {poke : σ → Ovum → Option (Prod Map × σ)} {rets : σ → Bell → Option Rets}
    {K : σ → Prop} {P : σ → Bell → Prop} (hG : DireLaws poke K P) {k j : Nat} {st : σ} {fr : Frame} {r : Noun × σ} (hK : K st)
    (h : evalRend lib (interp lib poke rets k) j st fr = some r) : K r.2 ∧ ∀ a, P st a → P r.2 a := by
  unfold evalRend at h
  split at h
  · cases h
    exact ⟨hK, fun _ h => h⟩
  · split at h
    · split at h
      · cases h
      · simp only [Option.bind_eq_some_iff] at h
        obtain ⟨vs, _, a, _, ⟨ton, st'⟩, hc, h⟩ := h
        obtain ⟨k1, k2, -⟩ := (interp_dire lib hG k).call _ _ _ _ _ _ _ _ hK TraceDire.nil hc
        cases ton <;> simp only [Option.some.injEq] at h <;> subst h <;> exact ⟨k1, k2⟩
    · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
      cases h
      exact ⟨hK, fun _ h => h⟩

end

end SkaModel
end Formalization
