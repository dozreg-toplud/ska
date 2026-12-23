import lemmas.RunS.RunHop
import lemmas.Run.NoSub

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The proxies and the cell guard of the blocks that the walk writes: `BlkCel` (track W, run one, 2026-12-23)

ONE field of `BlkShape` (`RunBlkShape.lean`, which imports this file), so that `Post.shape : BlkShape sa →
BlkShape sb` carries it through every law of the walk.  Three clauses, over the RAW blocks `s.g.blocks`:

* `pdef`: no register that a block defines (a parameter, the destination of an op) is a proxy (a key of
  `cond.gen`): the first half of the field `proxy` of track TOT's `PreOpt` / `PreOptN`;
* `pbase`: the base of a proxy is no proxy: the second half;
* `cel`: the body of a block is `K ++ M`, where every `%hed` / `%tal` of `K` is guarded inside `K` (`OpsCel`: a
  `%cel d` in front of it, no write of `d` between, and a write of `d` in front of the `%cel`), and `M` is empty
  or exactly a body of `+mono-try-call` (`MonoBody`: `[%hed r rh] [%tal r rt]`, or that and `[%mov r rn]` behind,
  in this order: `monoTryLoop`, `CompDirectM.lean` 64, 72), and then some block of the state is a call by subject
  (`BySub`: the pessimistic block of `monoBlocksR`, written before `+mono-try-call`, when the memo key is no
  cell; with a cell key the need is `this` and `+mono-try-call` writes one `%mov`).

The clause `cel` is stated on the body AS WRITTEN, so a write of `cond.gen` (`+proxy`) does not touch it; the text
of `PreOptN.cel`, which reads the bodies through `unproxy`, follows from it with `pdef` where no block is a call by
subject (`BlkCel.celText`): the split register is written in its own body, so it is no proxy, and no destination
is one.

`BlkShape` is ONE type for both mono modes and the blocks of `+mono-try-call` (no `%cel`) are written under it at
mono `&`; hence the second case.  `K` is what was put in front since: a step of the walk may put ops in front of
any block (`Prep`), and the step lemma does not know which labels are blocks of `+mono-try-call`.  The splits of
`M` are excused whatever `K` holds (a `%cel` in `K` of the register that `M` takes apart does not make them
guarded in the sense of `OpsCel`, and nothing asks it); the rows say that `K` is empty at those blocks.

Executed (harness `S/w/h84`, rows `sWProxyDef`, `sWProxyBase`, `sWCelU`, `sWCelRaw`, `sWCelDef`, `sWCelOrMono`,
at every state behind a sub-run, both modes): 0 false.

`BySub` is track NS's (`lemmas/Run/NoSub.lean`): some block ends in `%jsp` / `%jsf` or holds a `%csl` / `%csf` or
a `%csm` with an ATOM key.  A `%csm` with a cell key is no mark: the soft walk writes it too (`callOpR`,
`CompRingCall.lean` 70).  At mono `&` the pessimistic block of `monoBlocksR` is the mark when the memo key is
none or an atom; with a cell key the need of the callee is `this` (`memoNeed`) and `+mono-try-call` takes nothing
apart.  Track NS proves that the walk at mono `|` keeps `¬ BySub` (`walkNoSub`, `lemmas/Run/NoSubWalk.lean`). -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-! ## 1. Guarded splits -/

/-- The register a `%hed` or `%tal` takes apart (`Glue.splitReg` of `lemmas/Glue/Entry.lean`, which sits above
this file). -/
def splitOf : Pole → Option Nat
  | Pole.hed s _ => some s
  | Pole.tal s _ => some s
  | _ => none

/-- **The split of `d` at index `i` of `body` is guarded**: a `%cel d` at some `j < i`, no write of `d` strictly
between, and a write of `d` in front of the `%cel`. -/
def CelAt (body : List Pole) (i d : Nat) : Prop :=
  ∃ j, j < i ∧ body[j]? = some (Pole.cel d) ∧
    (∀ l, j < l → l < i → ∀ q, body[l]? = some q → Opt.aliasDst q ≠ some d) ∧
    ∃ m q, m < j ∧ body[m]? = some q ∧ Opt.aliasDst q = some d

/-- **Ops whose splits are guarded among themselves.** -/
def OpsCel (K : List Pole) : Prop := ∀ i p d, K[i]? = some p → splitOf p = some d → CelAt K i d

theorem CelAt.left {K : List Pole} {i d : Nat} (h : CelAt K i d) (hi : i ≤ K.length) (L : List Pole) :
    CelAt (K ++ L) i d := by
  obtain ⟨j, hj, hc, hno, m, q, hm, hq, hd⟩ := h
  refine ⟨j, hj, ?_, ?_, m, q, hm, ?_, hd⟩
  · rw [List.getElem?_append_left (by omega)]; exact hc
  · intro l hl1 hl2 q' hq'
    rw [List.getElem?_append_left (by omega)] at hq'
    exact hno l hl1 hl2 q' hq'
  · rw [List.getElem?_append_left (by omega)]; exact hq

theorem CelAt.right {L : List Pole} {i d : Nat} (h : CelAt L i d) (K : List Pole) :
    CelAt (K ++ L) (K.length + i) d := by
  obtain ⟨j, hj, hc, hno, m, q, hm, hq, hd⟩ := h
  refine ⟨K.length + j, by omega, ?_, ?_, K.length + m, q, by omega, ?_, hd⟩
  · rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact hc
  · intro l hl1 hl2 q' hq'
    rw [List.getElem?_append_right (by omega)] at hq'
    exact hno (l - K.length) (by omega) (by omega) q' hq'
  · rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact hq

theorem opsCel_nil : OpsCel [] := fun i p d hp _ => by simp at hp

theorem OpsCel.append {K L : List Pole} (hK : OpsCel K) (hL : OpsCel L) : OpsCel (K ++ L) := by
  intro i p d hp hs
  by_cases hi : i < K.length
  · rw [List.getElem?_append_left hi] at hp
    exact (hK i p d hp hs).left (by omega) L
  · rw [List.getElem?_append_right (by omega)] at hp
    have := (hL _ p d hp hs).right K
    rwa [show K.length + (i - K.length) = i by omega] at this

/-- Ops without a `%hed` / `%tal`. -/
theorem OpsCel.of_noSplit {K : List Pole} (h : ∀ p ∈ K, splitOf p = none) : OpsCel K :=
  fun i p d hp hs => by rw [h p (List.mem_of_getElem? hp)] at hs; cases hs

/-! ## 2. Calls by subject, and the bodies of `+mono-try-call` -/

/-- A terminator that calls by subject (`%jsp`, `%jsf`). -/
def SubFin : Termin → Prop
  | Termin.jsp _ _ => True
  | Termin.jsf _ _ _ => True
  | _ => False

/-- The mark stays when every block keeps its body under ops put in front, at some label, and a terminator that
calls by subject stays with it. -/
theorem BySub.mono {s s' : GenSf TM} (h : BySub s)
    (hk : ∀ o b, HoonMap.get s.g.blocks o = some b → ∃ o' b' K, HoonMap.get s'.g.blocks o' = some b' ∧
      (SubFin b.fin → b'.fin = b.fin) ∧ b'.body = K ++ b.body) : BySub s' := by
  obtain ⟨o, b, hb, hs⟩ := h
  obtain ⟨o', b', K, hb', hf, hbd⟩ := hk o b hb
  refine ⟨o', b', hb', ?_⟩
  rcases hs with ⟨a, r, e⟩ | ⟨a, r, n, e⟩ | ⟨p, hp, hs⟩
  · exact Or.inl ⟨a, r, by rw [hf (by rw [e]; trivial)]; exact e⟩
  · exact Or.inr (Or.inl ⟨a, r, n, by rw [hf (by rw [e]; trivial)]; exact e⟩)
  · exact Or.inr (Or.inr ⟨p, by rw [hbd]; exact List.mem_append_right K hp, hs⟩)

theorem BySub.same {s s' : GenSf TM} (h : BySub s) (e : s'.g.blocks = s.g.blocks) : BySub s' := by
  obtain ⟨o, b, hb, hs⟩ := h
  exact ⟨o, b, by rw [e]; exact hb, hs⟩

/-- The mark stays under a new block (`emitS`), when the labels of the blocks are below `bo-gen`. -/
theorem BySub.emitS {s : GenSf TM} (h : BySub s)
    (hl : ∀ o b, HoonMap.get s.g.blocks o = some b → o < s.g.bo) (b : Blob) : BySub (RunSpec.emitS s b) :=
  h.mono fun o b0 h0 => ⟨o, b0, [], by
    simp only [RunSpec.emitS, HoonMap.get_put]
    have := hl o b0 h0
    rw [if_neg (by omega)]
    exact h0, fun _ => rfl, rfl⟩

/-- **An op that calls by subject with no memo key or with an atom key**: the third branch of `BySub`. -/
def SubOp (p : Pole) : Prop :=
  (∃ a x d, p = Pole.csl a x d) ∨ (∃ a x d n, p = Pole.csf a x d n) ∨
    ∃ a x d k, p = Pole.csm a x d (Noun.atom k)

theorem BySub.ofOp {s : GenSf TM} {o : Nat} {b : Blob} {p : Pole} (hb : HoonMap.get s.g.blocks o = some b)
    (hp : p ∈ b.body) (h : SubOp p) : BySub s := ⟨o, b, hb, Or.inr (Or.inr ⟨p, hp, h⟩)⟩

/-- An op that defines no register is no `%hed` / `%tal`. -/
theorem splitOf_of_noDst {p : Pole} (h : Opt.aliasDst p = none) : splitOf p = none := by
  cases p <;> first | rfl | (simp [Opt.aliasDst] at h)

/-- **A body of `+mono-try-call` that takes the register `r` apart** (`monoTryLoop`, `CompDirectM.lean` 64,
72).  Its own ops do not write `r`, and the two halves go into two registers (since 2026-12-23, the
coordinator's ruling for RN1's carrier at `mono` `&`): `r-t` and `r-h` are two results of `+re` in a row (Hoon:
`=^  r-t  gen  re`, `=^  r-h  gen  re` of `+mono-try-call`), `r` is older, and the `%mov` is behind
`?<  =(r r.ned)`. -/
def MonoBodyAt (r : Nat) (M : List Pole) : Prop :=
  ∃ rh rt, rh ≠ r ∧ rt ≠ r ∧ rh ≠ rt ∧
    (M = [Pole.hed r rh, Pole.tal r rt] ∨ ∃ rn, rn ≠ r ∧ M = [Pole.hed r rh, Pole.tal r rt, Pole.mov r rn])

/-- A body of `+mono-try-call`. -/
def MonoBody (M : List Pole) : Prop := ∃ r, MonoBodyAt r M

/-- **The clause `cel` at one body**: ops guarded among themselves, in front of nothing or of a body of
`+mono-try-call` in a state with a call by subject. -/
def BodyCel (s : GenSf TM) (body : List Pole) : Prop :=
  ∃ K M, body = K ++ M ∧ OpsCel K ∧ (M = [] ∨ (MonoBody M ∧ BySub s))

theorem BodyCel.ofOps (s : GenSf TM) {K : List Pole} (h : OpsCel K) : BodyCel s K :=
  ⟨K, [], by simp, h, Or.inl rfl⟩

theorem BodyCel.nil (s : GenSf TM) : BodyCel s [] := BodyCel.ofOps s opsCel_nil

theorem BodyCel.ofMono {s : GenSf TM} {M : List Pole} (hM : MonoBody M) (hs : BySub s) : BodyCel s M :=
  ⟨[], M, rfl, opsCel_nil, Or.inr ⟨hM, hs⟩⟩

theorem BodyCel.front {s : GenSf TM} {body : List Pole} (h : BodyCel s body) {K : List Pole} (hK : OpsCel K) :
    BodyCel s (K ++ body) := by
  obtain ⟨K0, M, e, h0, hM⟩ := h
  exact ⟨K ++ K0, M, by rw [e, List.append_assoc], hK.append h0, hM⟩

theorem BodyCel.state {s s' : GenSf TM} {body : List Pole} (h : BodyCel s body) (hs : BySub s → BySub s') :
    BodyCel s' body := by
  obtain ⟨K0, M, e, h0, hM⟩ := h
  exact ⟨K0, M, e, h0, hM.imp id (fun x => ⟨x.1, hs x.2⟩)⟩

/-- Where no block calls by subject, the body is guarded. -/
theorem BodyCel.ops {s : GenSf TM} {body : List Pole} (h : BodyCel s body) (hn : ¬ BySub s) : OpsCel body := by
  obtain ⟨K0, M, e, h0, hM⟩ := h
  rcases hM with rfl | ⟨_, hs⟩
  · rw [e, List.append_nil]; exact h0
  · exact absurd hs hn

/-! ## 3. The invariant -/

/-- The destinations of a list of ops. -/
abbrev opDsts (K : List Pole) : List Nat := K.filterMap Opt.aliasDst

/-- No register of `l` is a proxy. -/
def NoPx (c : TM (Nat × List Nat)) (l : List Nat) : Prop := ∀ d ∈ l, HoonMap.get c d = none

theorem noPx_nil (c : TM (Nat × List Nat)) : NoPx c [] := fun _ h => by cases h

theorem NoPx.append {c : TM (Nat × List Nat)} {l l' : List Nat} (h : NoPx c l) (h' : NoPx c l') :
    NoPx c (l ++ l') := fun d hd => (List.mem_append.1 hd).elim (h d) (h' d)

/-- A register at or above the bound of the keys of `cond` is no proxy (`StOK.cond`). -/
theorem noPx_ge {c : TM (Nat × List Nat)} {N : Nat} (hc : ∀ k e, HoonMap.get c k = some e → k < N ∧ e.1 < N)
    {l : List Nat} (hl : ∀ d ∈ l, N ≤ d) : NoPx c l := by
  intro d hd
  cases hg : HoonMap.get c d with
  | none => rfl
  | some e => have := (hc d e hg).1; have := hl d hd; omega

/-- **The proxies and the cell guard of the blocks** (see the head of the file). -/
structure BlkCel (s : GenSf TM) : Prop where
  /-- no register that a block defines is a proxy -/
  pdef : ∀ o b, HoonMap.get s.g.blocks o = some b → NoPx s.g.cond (Opt.blockDefs b)
  /-- the base of a proxy is no proxy -/
  pbase : ∀ k e, HoonMap.get s.g.cond k = some e → HoonMap.get s.g.cond e.1 = none
  /-- the splits of a body are guarded, or it is a body of `+mono-try-call` under ops put in front -/
  cel : ∀ o b, HoonMap.get s.g.blocks o = some b → BodyCel s b.body

/-- **The one step lemma for a step that writes blocks and no proxy**: every block of the new state has
parameters that are no proxies, and its body is right by itself (`BodyCel`, destinations no proxies), or ops
`K` that are (`OpsCel`) in front of the body of an old block. -/
theorem BlkCel.step {s s' : GenSf TM} (h : BlkCel s) (ec : s'.g.cond = s.g.cond)
    (hb : ∀ o b', HoonMap.get s'.g.blocks o = some b' → NoPx s.g.cond b'.par ∧
      ((NoPx s.g.cond (opDsts b'.body) ∧ BodyCel s b'.body) ∨
        ∃ K o0 b0, HoonMap.get s.g.blocks o0 = some b0 ∧ b'.body = K ++ b0.body ∧ OpsCel K ∧
          NoPx s.g.cond (opDsts K)))
    (hsub : BySub s → BySub s') : BlkCel s' := by
  refine ⟨fun o b' hg => ?_, by rw [ec]; exact h.pbase, fun o b' hg => ?_⟩
  · rw [ec]
    obtain ⟨hp, hbd⟩ := hb o b' hg
    intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · exact hp r hr
    · rcases hbd with ⟨hd, _⟩ | ⟨K, o0, b0, h0, e, _, hd⟩
      · exact hd r hr
      · rw [e, List.filterMap_append] at hr
        rcases List.mem_append.1 hr with hr | hr
        · exact hd r hr
        · exact h.pdef o0 b0 h0 r (List.mem_append_right _ hr)
  · rcases (hb o b' hg).2 with ⟨_, hc⟩ | ⟨K, o0, b0, h0, e, hK, _⟩
    · exact hc.state hsub
    · rw [e]
      exact ((h.cel o0 b0 h0).front hK).state hsub

/-- A step that changes no block and no proxy. -/
theorem BlkCel.same {s s' : GenSf TM} (h : BlkCel s) (eb : s'.g.blocks = s.g.blocks)
    (ec : s'.g.cond = s.g.cond) : BlkCel s' :=
  ⟨fun o b hg => by rw [ec]; exact h.pdef o b (by rw [← eb]; exact hg), by rw [ec]; exact h.pbase,
    fun o b hg => (h.cel o b (by rw [← eb]; exact hg)).state (fun hs => hs.same eb)⟩

/-- The step of `+emit`: a block under the fresh label. -/
theorem BlkCel.emitS {s : GenSf TM} (h : BlkCel s) (hl : ∀ o b, HoonMap.get s.g.blocks o = some b → o < s.g.bo)
    {b : Blob} (hp : NoPx s.g.cond (Opt.blockDefs b)) (hc : BodyCel s b.body) : BlkCel (emitS s b) := by
  refine h.step rfl (fun o b' hg => ?_) (fun hs => hs.mono fun o b0 h0 => ⟨o, b0, [], ?_, fun _ => rfl, rfl⟩)
  · simp only [RunSpec.emitS, HoonMap.get_put] at hg
    split at hg
    · cases hg
      exact ⟨fun d hd => hp d (List.mem_append_left _ hd),
        Or.inl ⟨fun d hd => hp d (List.mem_append_right _ hd), hc⟩⟩
    · exact ⟨fun d hd => h.pdef o b' hg d (List.mem_append_left _ hd), Or.inr ⟨[], o, b', hg, rfl, opsCel_nil,
        noPx_nil _⟩⟩
  · simp only [RunSpec.emitS, HoonMap.get_put]
    have := hl o b0 h0
    rw [if_neg (by omega)]
    exact h0

/-- **Ops put in front of blocks** (`Prep`, `+add-ops`): at every block the ops are guarded among themselves and
their destinations are no proxies. -/
theorem BlkCel.prep {s s' : GenSf TM} (h : BlkCel s) (ec : s'.g.cond = s.g.cond) {K : Nat → List Pole}
    (hbl : ∀ o, HoonMap.get s'.g.blocks o =
      (HoonMap.get s.g.blocks o).map fun b => ⟨b.par, K o ++ b.body, b.fin⟩)
    (hK : ∀ o, (HoonMap.get s.g.blocks o).isSome = true → OpsCel (K o) ∧ NoPx s.g.cond (opDsts (K o))) :
    BlkCel s' := by
  refine h.step ec (fun o b' hg => ?_) (fun hs => hs.mono fun o b0 h0 =>
    ⟨o, ⟨b0.par, K o ++ b0.body, b0.fin⟩, K o, by rw [hbl, h0]; rfl, fun _ => rfl, rfl⟩)
  rw [hbl] at hg
  cases h0 : HoonMap.get s.g.blocks o with
  | none => rw [h0] at hg; cases hg
  | some b0 =>
    rw [h0] at hg
    cases hg
    obtain ⟨hc, hd⟩ := hK o (by rw [h0]; rfl)
    exact ⟨fun d hd' => h.pdef o b0 h0 d (List.mem_append_left _ hd'), Or.inr ⟨K o, o, b0, h0, rfl, hc, hd⟩⟩

/-- **A law of the walk** (`Wk`, `WkS`): ops in front of blocks and new proxies at once.  The ops at a block are
guarded among themselves and define no proxy of the new state; a new proxy is a new register whose base is no
proxy.  The bounds are `StOK.defs` and `StOK.cond`. -/
theorem BlkCel.wk {s s' : GenSf TM} (h : BlkCel s) {K : Nat → List Pole}
    (hbl : ∀ o, HoonMap.get s'.g.blocks o =
      (HoonMap.get s.g.blocks o).map fun b => ⟨b.par, K o ++ b.body, b.fin⟩)
    (hK : ∀ o, (HoonMap.get s.g.blocks o).isSome = true → OpsCel (K o))
    (hdfs : ∀ o, ∀ p ∈ K o, ∀ d, Opt.aliasDst p = some d → HoonMap.get s'.g.cond d = none)
    (hdefs : ∀ o b, HoonMap.get s.g.blocks o = some b → ∀ x ∈ b.par ++ Opt.blockDefs b, x < s.g.re)
    (hcond : ∀ k e, HoonMap.get s.g.cond k = some e → k < s.g.re ∧ e.1 < s.g.re)
    (hold : ∀ k, k < s.g.re → HoonMap.get s'.g.cond k = HoonMap.get s.g.cond k)
    (hnew : ∀ k e, HoonMap.get s'.g.cond k = some e →
      HoonMap.get s.g.cond k = some e ∨ HoonMap.get s'.g.cond e.1 = none) : BlkCel s' := by
  refine ⟨fun o b' hg d hd => ?_, fun k e hk => ?_, fun o b' hg => ?_⟩
  · rw [hbl] at hg
    cases h0 : HoonMap.get s.g.blocks o with
    | none => rw [h0] at hg; cases hg
    | some b0 =>
      rw [h0] at hg
      cases hg
      have hd' : d ∈ b0.par ++ ((K o).filterMap Opt.aliasDst ++ b0.body.filterMap Opt.aliasDst) := by
        simpa [Opt.blockDefs, List.filterMap_append] using hd
      have hold' : d ∈ Opt.blockDefs b0 → HoonMap.get s'.g.cond d = none := fun hm => by
        rw [hold d (hdefs o b0 h0 d (List.mem_append_right _ hm))]
        exact h.pdef o b0 h0 d hm
      rcases List.mem_append.1 hd' with hm | hm
      · exact hold' (List.mem_append_left _ hm)
      · rcases List.mem_append.1 hm with hm | hm
        · obtain ⟨p, hp, hpd⟩ := List.mem_filterMap.1 hm
          exact hdfs o p hp d hpd
        · exact hold' (List.mem_append_right _ hm)
  · rcases hnew k e hk with hk' | hk'
    · rw [hold _ (hcond k e hk').2]
      exact h.pbase k e hk'
    · exact hk'
  · rw [hbl] at hg
    cases h0 : HoonMap.get s.g.blocks o with
    | none => rw [h0] at hg; cases hg
    | some b0 =>
      rw [h0] at hg
      cases hg
      exact ((h.cel o b0 h0).front (hK o (by rw [h0]; rfl))).state (fun hs => hs.mono fun o1 b1 h1 =>
        ⟨o1, ⟨b1.par, K o1 ++ b1.body, b1.fin⟩, K o1, by rw [hbl, h1]; rfl, fun _ => rfl, rfl⟩)

/-- **A step in the shape of `StOK_grow`**: the old blocks stay as they are, the others are right by themselves. -/
theorem BlkCel.fresh {s s' : GenSf TM} (h : BlkCel s) (ec : s'.g.cond = s.g.cond)
    (hkeep : ∀ o b, HoonMap.get s.g.blocks o = some b → HoonMap.get s'.g.blocks o = some b)
    (hb : ∀ o b, HoonMap.get s'.g.blocks o = some b → HoonMap.get s.g.blocks o = some b ∨
      (NoPx s.g.cond (Opt.blockDefs b) ∧ BodyCel s b.body)) : BlkCel s' := by
  refine h.step ec (fun o b' hg => ?_)
    (fun hs => hs.mono fun o b0 h0 => ⟨o, b0, [], hkeep o b0 h0, fun _ => rfl, rfl⟩)
  rcases hb o b' hg with hold | ⟨hp, hc⟩
  · exact ⟨fun d hd => h.pdef o b' hold d (List.mem_append_left _ hd), Or.inr ⟨[], o, b', hold, rfl, opsCel_nil,
      noPx_nil _⟩⟩
  · exact ⟨fun d hd => hp d (List.mem_append_left _ hd),
      Or.inl ⟨fun d hd => hp d (List.mem_append_right _ hd), hc⟩⟩

/-- **The step of `+proxy`**: the next register becomes a proxy of `r`, a register of the state that is no
proxy.  The bounds are `StOK.defs` and `StOK.cond`. -/
theorem BlkCel.proxy {s s' : GenSf TM} (h : BlkCel s) (eb : s'.g.blocks = s.g.blocks) {r : Nat} {tag : List Nat}
    (ec : s'.g.cond = HoonMap.put s.g.cond s.g.re (r, tag))
    (hdefs : ∀ o b, HoonMap.get s.g.blocks o = some b → ∀ x ∈ b.par ++ Opt.blockDefs b, x < s.g.re)
    (hcond : ∀ k e, HoonMap.get s.g.cond k = some e → k < s.g.re ∧ e.1 < s.g.re)
    (hr : r < s.g.re) (hrn : HoonMap.get s.g.cond r = none) : BlkCel s' := by
  refine ⟨fun o b hg d hd => ?_, fun k e hk => ?_, fun o b hg =>
    (h.cel o b (by rw [← eb]; exact hg)).state (fun hs => hs.same eb)⟩
  · rw [eb] at hg
    rw [ec, HoonMap.get_put, if_neg (by have := hdefs o b hg d (List.mem_append_right _ hd); omega)]
    exact h.pdef o b hg d hd
  · rw [ec, HoonMap.get_put] at hk
    rw [ec, HoonMap.get_put]
    split at hk
    · cases hk
      rw [if_neg (by show r ≠ s.g.re; omega)]
      exact hrn
    · rw [if_neg (by have := (hcond k e hk).2; omega)]
      exact h.pbase k e hk

/-! ## 4. The texts of track TOT from the invariant -/

theorem splitOf_renPole (u : Nat → Nat) (p : Pole) : splitOf (renPole u p) = (splitOf p).map u := by
  cases p <;> rfl

theorem aliasDst_renPole' (u : Nat → Nat) (p : Pole) : Opt.aliasDst (renPole u p) = (Opt.aliasDst p).map u := by
  cases p <;> rfl

theorem unproxy_noPx {c : TM (Nat × List Nat)} {x : Nat} (h : HoonMap.get c x = none) : unproxy c x = x := by
  simp [unproxy, h]

/-- **The field `proxy` of `PreOpt` / `PreOptN`**, in track TOT's text. -/
theorem BlkCel.proxyText {s : GenSf TM} (h : BlkCel s) :
    (∀ o b, HoonMap.get s.g.blocks o = some b → ∀ r ∈ Opt.blockDefs b, HoonMap.get s.g.cond r = none) ∧
    ∀ k e, HoonMap.get s.g.cond k = some e → HoonMap.get s.g.cond e.1 = none :=
  ⟨h.pdef, h.pbase⟩

/-- **The field `cel` of `PreOptN`** (the mono `|` case of the cell guard), in track TOT's text with `splitOf`
for `Glue.splitReg`, where no block of the state is a call by subject. -/
theorem BlkCel.celText {s : GenSf TM} (h : BlkCel s) (hn : ¬ BySub s) :
    ∀ o b i p r, HoonMap.get s.g.blocks o = Option.some b →
      (b.body.map (renPole (unproxy s.g.cond)))[i]? = Option.some p → splitOf p = Option.some r →
      ∃ j : Nat, j < i ∧ (b.body.map (renPole (unproxy s.g.cond)))[j]? = Option.some (Pole.cel r) ∧
        ∀ l, j < l → l < i → ∀ q, (b.body.map (renPole (unproxy s.g.cond)))[l]? = Option.some q →
          Opt.aliasDst q ≠ Option.some r := by
  intro o b i p r hb hp hs
  rw [List.getElem?_map] at hp
  cases hp0 : b.body[i]? with
  | none => rw [hp0] at hp; cases hp
  | some p0 =>
    rw [hp0] at hp
    cases hp
    rw [splitOf_renPole] at hs
    cases hd : splitOf p0 with
    | none => rw [hd] at hs; cases hs
    | some d =>
      rw [hd] at hs
      cases hs
      obtain ⟨j, hj, hc, hno, m, q, hm, hq, hqd⟩ := (h.cel o b hb).ops hn i p0 d hp0 hd
      have hdn : HoonMap.get s.g.cond d = none :=
        h.pdef o b hb d (List.mem_append_right _ (List.mem_filterMap.2 ⟨q, List.mem_of_getElem? hq, hqd⟩))
      rw [unproxy_noPx hdn]
      refine ⟨j, hj, by rw [List.getElem?_map, hc]; simp [renPole, unproxy_noPx hdn], ?_⟩
      intro l hl1 hl2 q' hq' he
      rw [List.getElem?_map] at hq'
      cases hq0 : b.body[l]? with
      | none => rw [hq0] at hq'; cases hq'
      | some q0 =>
        rw [hq0] at hq'
        cases hq'
        rw [aliasDst_renPole'] at he
        cases hd0 : Opt.aliasDst q0 with
        | none => rw [hd0] at he; cases he
        | some d0 =>
          rw [hd0] at he
          have hn0 : HoonMap.get s.g.cond d0 = none :=
            h.pdef o b hb d0 (List.mem_append_right _ (List.mem_filterMap.2 ⟨q0, List.mem_of_getElem? hq0, hd0⟩))
          simp only [Option.map_some, Option.some.injEq, unproxy_noPx hn0] at he
          exact hno l hl1 hl2 q0 hq0 (by rw [hd0, he])

/-! ## 5. The ops of `+kern-need` are guarded -/

/-- Ops whose splits are guarded among themselves, the splits of `d` apart, which have no write of `d` in front
of them: what stands behind `[%mov r d] [%cel d]` in `kernBoth`. -/
def CelGuard (d : Nat) (X : List Pole) : Prop :=
  ∀ i p d', X[i]? = some p → splitOf p = some d' →
    CelAt X i d' ∨ (d' = d ∧ ∀ l, l < i → ∀ q, X[l]? = some q → Opt.aliasDst q ≠ some d)

theorem CelGuard.ofOps {d : Nat} {X : List Pole} (h : OpsCel X) : CelGuard d X :=
  fun i p d' hp hs => Or.inl (h i p d' hp hs)

theorem CelGuard.cons {d : Nat} {X : List Pole} (h : CelGuard d X) {p : Pole} (hp : Opt.aliasDst p ≠ some d)
    (hs : splitOf p = none ∨ splitOf p = some d) : CelGuard d (p :: X) := by
  intro i q d' hq hsq
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
    subst hq
    rcases hs with hs | hs
    · rw [hs] at hsq; cases hsq
    · rw [hs] at hsq; cases hsq
      exact Or.inr ⟨rfl, fun l hl => absurd hl (Nat.not_lt_zero _)⟩
  | succ i =>
    rw [List.getElem?_cons_succ] at hq
    rcases h i q d' hq hsq with hc | ⟨rfl, hno⟩
    · have := hc.right [p]
      rw [show [p].length + i = i + 1 from Nat.add_comm _ _] at this
      exact Or.inl this
    · refine Or.inr ⟨rfl, fun l hl q' hq' => ?_⟩
      cases l with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hq'; subst hq'; exact hp
      | succ l => rw [List.getElem?_cons_succ] at hq'; exact hno l (by omega) q' hq'

theorem CelGuard.append {d : Nat} {X Y : List Pole} (hX : CelGuard d X) (hY : CelGuard d Y)
    (hd : ∀ q ∈ X, Opt.aliasDst q ≠ some d) : CelGuard d (X ++ Y) := by
  intro i p d' hp hs
  by_cases hi : i < X.length
  · rw [List.getElem?_append_left hi] at hp
    rcases hX i p d' hp hs with hc | ⟨rfl, hno⟩
    · exact Or.inl (hc.left (by omega) Y)
    · refine Or.inr ⟨rfl, fun l hl q hq => ?_⟩
      rw [List.getElem?_append_left (by omega)] at hq
      exact hno l hl q hq
  · rw [List.getElem?_append_right (by omega)] at hp
    rcases hY _ p d' hp hs with hc | ⟨rfl, hno⟩
    · have := hc.right X
      rw [show X.length + (i - X.length) = i by omega] at this
      exact Or.inl this
    · refine Or.inr ⟨rfl, fun l hl q hq => ?_⟩
      by_cases hl' : l < X.length
      · rw [List.getElem?_append_left hl'] at hq
        exact hd q (List.mem_of_getElem? hq)
      · rw [List.getElem?_append_right (by omega)] at hq
        exact hno (l - X.length) (by omega) q hq

/-- `[%mov r d] [%cel d]` in front of ops whose splits of `d` have no write of `d` in front. -/
theorem CelGuard.close {d : Nat} {X : List Pole} (h : CelGuard d X) (r : Nat) :
    OpsCel (Pole.mov r d :: Pole.cel d :: X) := by
  intro i p d' hp hs
  match i, hp with
  | 0, hp => simp only [List.getElem?_cons_zero, Option.some.injEq] at hp; subst hp; cases hs
  | 1, hp =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp; subst hp; cases hs
  | i + 2, hp =>
    simp only [List.getElem?_cons_succ] at hp
    rcases h i p d' hp hs with hc | ⟨hdd, hno⟩
    · have := hc.right [Pole.mov r d, Pole.cel d]
      rw [show [Pole.mov r d, Pole.cel d].length + i = i + 2 from Nat.add_comm _ _] at this
      exact this
    · rw [hdd]
      refine ⟨1, by omega, rfl, fun l hl1 hl2 q hq => ?_, 0, Pole.mov r d, by omega, rfl, rfl⟩
      obtain ⟨l, rfl⟩ : ∃ l', l = l' + 2 := ⟨l - 2, by omega⟩
      simp only [List.getElem?_cons_succ] at hq
      exact hno l (by omega) q hq

/-- (CEL) of `+kern-need`: the ops that it adds are in front, their splits are guarded among themselves, and
they define registers of the need or new ones. -/
def KernCel (ned : Need) (k : Nat → List Pole → CM TM (List Pole)) : Prop :=
  ∀ (r : Nat) (ops : List Pole) (g g' : Gen TM) (ops' : List Pole), k r ops g = some (ops', g') →
    (∀ x ∈ flattenNeed ned, x < g.re) →
    ∃ K, ops' = K ++ ops ∧ OpsCel K ∧ g.re ≤ g'.re ∧
      ∀ x ∈ opDsts K, x ∈ flattenNeed ned ∨ (g.re ≤ x ∧ x < g'.re)

/-- `bindC_some` of `RunLook.lean`, which is above this file. -/
private theorem bindC_some' {α β : Type} {x : CM TM α} {f : α → CM TM β} {g : Gen TM} {r : β × Gen TM}
    (h : (x >>= f) g = some r) : ∃ a g1, x g = some (a, g1) ∧ f a g1 = some r := by
  have h' : (x g).bind (fun p => f p.1 p.2) = some r := h
  cases hx : x g with
  | none => rw [hx] at h'; cases h'
  | some p => rw [hx] at h'; exact ⟨p.1, p.2, rfl, h'⟩

theorem kernBoth_cel {h t : Need} {kh kt : Nat → List Pole → CM TM (List Pole)}
    (hh : KernCel h kh) (ht : KernCel t kt) (r d : Nat) (ops : List Pole) (g g' : Gen TM)
    (ops' : List Pole) (hk : kernBoth r d kh kt ops g = some (ops', g')) (hd : d < g.re)
    (hdh : d ∉ flattenNeed h) (hreg : ∀ x ∈ flattenNeed h ++ flattenNeed t, x < g.re) :
    ∃ K, ops' = K ++ ops ∧ OpsCel K ∧ g.re ≤ g'.re ∧
      ∀ x ∈ opDsts K, x = d ∨ x ∈ flattenNeed h ++ flattenNeed t ∨ (g.re ≤ x ∧ x < g'.re) := by
  unfold kernBoth at hk
  obtain ⟨rt, g1, e1', hk⟩ := bindC_some' hk
  have e1'' : some (g.re, { g with re := g.re + 1 }) = some (rt, g1) := e1'
  cases e1''
  obtain ⟨ops1, g2, h1, hk⟩ := bindC_some' hk
  obtain ⟨Kt, e1, c1, le1, d1⟩ := ht g.re ops _ g2 ops1 h1
    (fun x hx => Nat.lt_succ_of_lt (hreg x (List.mem_append_right _ hx)))
  obtain ⟨rh, g3, e3, hk⟩ := bindC_some' hk
  have e3' : some (g2.re, { g2 with re := g2.re + 1 }) = some (rh, g3) := e3
  cases e3'
  obtain ⟨ops2, g4, h2, hk⟩ := bindC_some' hk
  have le1' : g.re + 1 ≤ g2.re := le1
  obtain ⟨Kh, e2, c2, le2, d2⟩ := hh g2.re _ _ g4 ops2 h2
    (fun x hx => by have := hreg x (List.mem_append_left _ hx); show x < g2.re + 1; omega)
  have le2' : g2.re + 1 ≤ g4.re := le2
  by_cases hrd : r = d
  · rw [if_pos hrd] at hk; simp [crashM] at hk
  · rw [if_neg hrd] at hk
    have hk' : some ((_ : List Pole), g4) = some (ops', g') := hk
    cases hk'
    -- the two parts in front of `ops`
    obtain ⟨Ka, ea, ga, da⟩ : ∃ Ka, (if ops1 ≠ ops then Pole.tal d g.re :: ops1 else ops1) = Ka ++ ops ∧
        CelGuard d Ka ∧ ∀ x ∈ opDsts Ka, x = g.re ∨ x ∈ opDsts Kt := by
      split
      · exact ⟨Pole.tal d g.re :: Kt, by rw [e1]; rfl,
          (CelGuard.ofOps c1).cons (by simp [Opt.aliasDst]; omega) (Or.inr rfl),
          fun x hx => by simpa [opDsts, Opt.aliasDst] using hx⟩
      · exact ⟨Kt, e1, CelGuard.ofOps c1, fun x hx => Or.inr hx⟩
    rw [ea] at e2
    obtain ⟨Kb, eb, gb, db⟩ : ∃ Kb,
        (if ops2 ≠ Ka ++ ops then Pole.hed d g2.re :: ops2 else ops2) = Kb ++ (Ka ++ ops) ∧
        CelGuard d Kb ∧ ∀ x ∈ opDsts Kb, x = g2.re ∨ x ∈ opDsts Kh := by
      split
      · exact ⟨Pole.hed d g2.re :: Kh, by rw [e2]; rfl,
          (CelGuard.ofOps c2).cons (by simp [Opt.aliasDst]; omega) (Or.inr rfl),
          fun x hx => by simpa [opDsts, Opt.aliasDst] using hx⟩
      · exact ⟨Kh, e2, CelGuard.ofOps c2, fun x hx => Or.inr hx⟩
    have hbd : ∀ q ∈ Kb, Opt.aliasDst q ≠ some d := by
      intro q hq he
      rcases db d (List.mem_filterMap.2 ⟨q, hq, he⟩) with e | hx
      · omega
      · rcases d2 d hx with hx | hx
        · exact hdh hx
        · have : g2.re + 1 ≤ d := hx.1
          omega
    refine ⟨Pole.mov r d :: Pole.cel d :: (Kb ++ Ka), ?_, (gb.append ga hbd).close r, by omega, ?_⟩
    · rw [ea, eb]; simp
    · intro x hx
      simp only [opDsts, List.filterMap_cons, Opt.aliasDst, List.mem_cons, List.filterMap_append,
        List.mem_append] at hx
      rcases hx with rfl | hx | hx
      · exact Or.inl rfl
      · rcases db x hx with rfl | hx
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
        · rcases d2 x hx with hx | hx
          · exact Or.inr (Or.inl (List.mem_append_left _ hx))
          · have : g2.re + 1 ≤ x := hx.1
            exact Or.inr (Or.inr ⟨by omega, hx.2⟩)
      · rcases da x hx with rfl | hx
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
        · rcases d1 x hx with hx | hx
          · exact Or.inr (Or.inl (List.mem_append_right _ hx))
          · have : g.re + 1 ≤ x := hx.1
            exact Or.inr (Or.inr ⟨by omega, by omega⟩)

/-- **(CEL) of the loop of `+kern-need`**, for a need whose registers are apart. -/
theorem kernLoop_cel : ∀ (ned : Need), (flattenNeed ned).Nodup → KernCel ned (fun r ops => kernLoop r ned ops)
  | Need.none, _ => by
    intro r ops g g' ops' h _
    simp only [kernLoop] at h
    cases h
    exact ⟨[], rfl, opsCel_nil, Nat.le_refl _, fun x hx => by cases hx⟩
  | Need.this d, _ => by
    intro r ops g g' ops' h _
    simp only [kernLoop] at h
    split at h
    · cases h
    · cases h
      exact ⟨[Pole.mov r d], rfl, OpsCel.of_noSplit (by simp [splitOf]), Nat.le_refl _,
        fun x hx => by simp [opDsts, Opt.aliasDst] at hx; simp [flattenNeed, hx]⟩
  | Need.pair p q, hn => by
    intro r ops g g' ops' h hreg
    simp only [kernLoop, bind, StateT.bind, re] at h
    simp only [flattenNeed] at hn hreg
    obtain ⟨K, e, c, le, d⟩ := kernBoth_cel (kernLoop_cel p (List.nodup_append.1 hn).1)
      (kernLoop_cel q (List.nodup_append.1 hn).2.1) r g.re ops _ g' ops' h (Nat.lt_succ_self _)
      (fun hx => by have := hreg _ (List.mem_append_left _ hx); omega)
      (fun x hx => Nat.lt_succ_of_lt (hreg x hx))
    have le' : g.re + 1 ≤ g'.re := le
    refine ⟨K, e, c, by omega, fun x hx => ?_⟩
    rcases d x hx with rfl | hx | hx
    · exact Or.inr ⟨Nat.le_refl _, by omega⟩
    · exact Or.inl hx
    · have : g.re + 1 ≤ x := hx.1
      exact Or.inr ⟨by omega, hx.2⟩
  | Need.both d hh t, hn => by
    intro r ops g g' ops' h hreg
    simp only [kernLoop] at h
    simp only [flattenNeed, List.nodup_cons] at hn
    obtain ⟨K, e, c, le, dd⟩ := kernBoth_cel (kernLoop_cel hh (List.nodup_append.1 hn.2).1)
      (kernLoop_cel t (List.nodup_append.1 hn.2).2.1) r d ops g g' ops' h
      (hreg d (by simp [flattenNeed]))
      (fun hx => hn.1 (List.mem_append_left _ hx))
      (fun x hx => hreg x (by simp only [flattenNeed, List.mem_cons]; exact Or.inr hx))
    refine ⟨K, e, c, le, fun x hx => ?_⟩
    rcases dd x hx with rfl | hx | hx
    · exact Or.inl (by simp [flattenNeed])
    · exact Or.inl (by simp only [flattenNeed, List.mem_cons]; exact Or.inr hx)
    · exact Or.inr hx
  | Need.lax gg d hh t, _ => by
    intro r ops g g' ops' h _
    simp only [kernLoop] at h
    split at h
    · cases h
    · cases h
      refine ⟨laxWholeOps r gg d hh t, rfl, OpsCel.of_noSplit (fun p hp => ?_), Nat.le_refl _, fun x hx => ?_⟩
      · simp only [laxWholeOps, List.mem_cons, List.mem_map] at hp
        rcases hp with rfl | rfl | ⟨y, _, rfl⟩ <;> rfl
      · obtain ⟨p, hp, hx⟩ := List.mem_filterMap.1 hx
        simp only [laxWholeOps, List.mem_cons, List.mem_map] at hp
        rcases hp with rfl | rfl | ⟨y, hy, rfl⟩
        · simp [Opt.aliasDst] at hx; simp [flattenNeed, hx]
        · simp [Opt.aliasDst] at hx; simp [flattenNeed, hx]
        · simp [Opt.aliasDst] at hx; subst hx
          simp only [flattenNeed, List.mem_cons]; exact Or.inl (Or.inr (Or.inr hy))

/-- **The ops of `+kern-need`**: guarded among themselves, and they define registers of the need or new ones. -/
theorem kernNeed_cel {r : Nat} {ned : Need} {g g' : Gen TM} {ops : List Pole}
    (h : kernNeed r ned g = some (ops, g')) (hn : (flattenNeed ned).Nodup) (hreg : ∀ x ∈ flattenNeed ned, x < g.re) :
    OpsCel ops ∧ ∀ x ∈ opDsts ops, x ∈ flattenNeed ned ∨ (g.re ≤ x ∧ x < g'.re) := by
  obtain ⟨K, e, c, _, d⟩ := kernLoop_cel ned hn r [] g g' ops h hreg
  rw [List.append_nil] at e
  subst e
  exact ⟨c, d⟩

/-- The tactic of the auto-param `hc` of the emit lemmas of `BlkShape`: an empty body, or ops written out with
no `%hed` / `%tal` among them. -/
macro "ops_cel" : tactic => `(tactic| first
  | exact BodyCel.nil _
  | exact BodyCel.ofOps _ (OpsCel.of_noSplit (by simp [splitOf])))

/-- The tactic of the auto-param `hp` of the emit lemmas of `BlkShape`: no parameter and ops written out with no
destination. -/
macro "no_px" : tactic => `(tactic| first
  | exact noPx_nil _
  | (intro d hd; simp [Opt.blockDefs, Opt.aliasDst] at hd))

/-- Registers at or above `re-gen` of a well formed state are no proxies. -/
theorem StOK.noPx {s : GenSf TM} (h : StOK s) {l : List Nat} (hl : ∀ d ∈ l, s.g.re ≤ d) : NoPx s.g.cond l :=
  noPx_ge h.cond hl

/-- `px_fresh hok`: the destinations written out are at or above `re-gen` of the well formed state of `hok`. -/
macro "px_fresh" h:term : tactic =>
  `(tactic| exact noPx_ge (StOK.cond $h) (by simp [opDsts, Opt.aliasDst, Opt.blockDefs] <;> omega))

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.BlkCel.step
#print axioms Formalization.SkaModel.RunSpec.BlkCel.emitS
#print axioms Formalization.SkaModel.RunSpec.BlkCel.prep
#print axioms Formalization.SkaModel.RunSpec.BlkCel.fresh
#print axioms Formalization.SkaModel.RunSpec.BlkCel.proxy
#print axioms Formalization.SkaModel.RunSpec.BlkCel.proxyText
#print axioms Formalization.SkaModel.RunSpec.BlkCel.celText
#print axioms Formalization.SkaModel.RunSpec.kernNeed_cel
