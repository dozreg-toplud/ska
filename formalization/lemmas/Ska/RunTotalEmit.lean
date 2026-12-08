import lemmas.Ska.RunTotalDone
import lemmas.Ska.RunTotalSrc

/-!
# `+soft-emit` answers (track W17)

`+soft-done` (`softDone softEmit`) answers where `softEmit` answers at every entry of the soft map in
turn.  Here its asserts are read as facts of ONE entry at the state where its `softEmit` starts
(`SoftEmitOK`, executed at the 163 entries of the 501 `%done` runs, `checks/Ska/DoneFinCheck.lean`):

* the head block is `[~ * %hop ~ *]`, the block `last` is `[~ ~ %hop ~ *]`, `kin ≤ 2`, the `out` of a
  call is a block, at `%mean` the epilogue `aux` and the block `plain` have the shapes of their
  asserts, the bell's sock is not `%void` (`+soft-cons`), the registers of `req` are made, and the
  cuts of `req` answer with tries whose needs `+need-ord-alloc-regs` takes (`CutOK`, a fact of the
  entry's data at every state where the registers of `req` are made);
* **`softEmit_ret`**: `softEmit` answers at such an entry, from a state whose every successor block is
  there (`NextClosed`, for `+soft-free`), writing only fresh blocks and the entry's own labels (`ExtW`);
* **`softDoneL_ret`**: over a list of entries with pairwise disjoint labels (`SoftDisj`), from a
  state with `RG` and the graph facts (`GI`), `+soft-done` answers (the entries' facts pass from one
  entry to the next by the frame `ExtW`, `NextClosed` comes back at each entry from `bg_gx_of`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy Raw

variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- `n` fresh registers, the counter up by `n`. -/
theorem reN_ret : ∀ (n : Nat) (g : Gen Map),
    Ret (reN n : CM Map (List Nat)) g fun l g' => l.length = n ∧ OnlyRe g g' ∧ g'.re = g.re + n
  | 0, g => by unfold reN; exact Ret.pure ⟨rfl, OnlyRe.refl g, rfl⟩
  | n + 1, g => by
    unfold reN
    refine Ret.bind (ret_re g) fun r g1 h1 => ?_
    obtain ⟨rfl, rfl⟩ := h1
    refine Ret.bind (reN_ret n _) fun l g2 h2 => ?_
    exact Ret.pure ⟨by simp [h2.1], (OnlyRe.succ g).trans h2.2.1, by rw [h2.2.2]; simp; omega⟩

/-! ## `+soft-free` answers on a closed graph -/

/-- **Every successor `+soft-free` follows from a block is a block.** -/
def NextClosed (g : Gen Map) : Prop := ∀ k b, HoonMap.get g.blocks k = some b → ∀ x ∈ finNext b.fin, HasB g x

theorem finNext_jump {f : Termin} {x : Nat} (h : x ∈ finNext f) : ∃ j ∈ finJumps f, j.there = x := by
  cases f <;> simp only [finNext, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h <;>
    first
    | exact ⟨_, by simp [finJumps], h.symm⟩
    | (rcases h with h | h <;> exact ⟨_, by simp [finJumps], h.symm⟩)

/-- The block graph and the complete graph close the graph. -/
theorem nextClosed_of {g : Gen Map} (hb : BG g) (hx : GX g) : NextClosed g := fun k b hk x hn => by
  obtain ⟨j, hj, rfl⟩ := finNext_jump hn
  obtain ⟨l1, l2, -⟩ := (hb.blk k b hk).2.2.2 j (finJumps_sub_finTs hj)
  exact hx.1 _ l1 l2

/-- `+emit` keeps a closed graph where the block's successors are blocks or the new label. -/
theorem NextClosed.emitted {g : Gen Map} (h : NextClosed g) (hd : g.drop = false) {b : Blob}
    (hb : ∀ x ∈ finNext b.fin, HasB g x ∨ x = g.bo) : NextClosed (g.emitted b) := by
  have eg : ∀ k, HoonMap.get (g.emitted b).blocks k = if k = g.bo then some b else HoonMap.get g.blocks k :=
    fun k => by simp only [Gen.emitted, hd, Bool.false_eq_true, if_false, HoonMap.get_put]
  have hh : ∀ x, HasB g x ∨ x = g.bo → HasB (g.emitted b) x := fun x hx => by
    unfold HasB; rw [eg]
    rcases hx with hx | rfl
    · split
      · rfl
      · exact hx
    · rw [if_pos rfl]; rfl
  intro k b' hk x hn
  rw [eg] at hk
  split at hk
  · cases hk; exact hh x (hb x hn)
  · exact hh x (Or.inl (h k b' hk x hn))

/-- `+emir` keeps a closed graph where the block's successors are blocks or its label. -/
theorem NextClosed.emir {g : Gen Map} (h : NextClosed g) (hd : g.drop = false) {a : Nat} {b : Blob}
    (hb : ∀ x ∈ finNext b.fin, HasB g x ∨ x = a) :
    NextClosed (if g.drop then g else { g with blocks := HoonMap.put g.blocks a b }) := by
  rw [if_neg (by rw [hd]; exact Bool.false_ne_true)]
  have hh : ∀ x, HasB g x ∨ x = a → HasB ({ g with blocks := HoonMap.put g.blocks a b } : Gen Map) x :=
    fun x hx => by
      unfold HasB; simp only [HoonMap.get_put]
      rcases hx with hx | rfl
      · split
        · rfl
        · exact hx
      · rw [if_pos rfl]; rfl
  intro k b' hk x hn
  simp only [HoonMap.get_put] at hk
  split at hk
  · cases hk; exact hh x (hb x hn)
  · exact hh x (Or.inl (h k b' hk x hn))

theorem ret_emir (a : Nat) (b : Blob) (g : Gen Map) :
    Ret (emir a b : CM Map Unit) g fun _ g' => ExtW (· = a) g g' ∧
      (g.drop = false → HoonMap.get g'.blocks a = some b) ∧
      (NextClosed g → g.drop = false → (∀ x ∈ finNext b.fin, HasB g x ∨ x = a) → NextClosed g') :=
  ⟨_, _, emir_apply a b g, extW_emir a b g, fun hd => by simp [hd, HoonMap.get_put], fun C hd hb => C.emir hd hb⟩

/-- **`+soft-free` answers** on a closed graph from blocks that are there, with fuel above the
potential. -/
theorem softFreeF_isSome (bs : Map Blob) (las : Nat) (dfn : List Nat)
    (hc : ∀ k b, HoonMap.get bs k = some b → ∀ x ∈ finNext b.fin, (HoonMap.get bs x).isSome = true) :
    ∀ (F : Nat) (todo seen : List Nat), (∀ i ∈ todo, (HoonMap.get bs i).isSome = true) →
      softPot bs todo seen < F → (softFreeF bs las dfn F todo seen).isSome = true := by
  intro F
  induction F with
  | zero => intro todo seen _ h; omega
  | succ n ih =>
    intro todo seen ht hp
    cases todo with
    | nil => simp [softFreeF]
    | cons i rest =>
      unfold softFreeF
      by_cases hk : i = las ∨ i ∈ seen
      · rw [if_pos hk]
        exact ih rest seen (fun j hj => ht j (List.mem_cons_of_mem _ hj))
          (by simp only [softPot, List.length_cons] at hp ⊢; omega)
      · rw [if_neg hk]
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (ht i List.mem_cons_self)
        simp only [hb]
        split
        · rfl
        · split
          · rfl
          · exact ih _ _ (fun j hj => by
              rcases List.mem_append.mp hj with hj | hj
              · exact hc i b hb j hj
              · exact ht j (List.mem_cons_of_mem _ hj))
              (by have := softPot_step bs i rest seen b hb (fun e => hk (Or.inr e)); omega)

/-! ## `+mono-try-call`, `+soft-try`, `flag` answer -/

/-- **`+soft-try` answers** on a need `+need-ord-alloc-regs` takes, from a register that is made. -/
theorem softTry_ret {W : Nat → Prop} {src : Nat} {ned : Need} {pre f nxt : Nat} {g : Gen Map}
    (ho : OrdAlloc (needToOrd ned)) (hs : src < g.re) :
    Ret (softTry src ned pre f nxt : CM Map Nat) g fun _ g' => ExtW W g g' := by
  unfold softTry
  refine Ret.bind (ret_emit _ g (W := W)) fun merge g1 h1 => ?_
  obtain ⟨-, rfl, x1⟩ := h1
  refine Ret.bind (Ret.spec (needOrdAllocRegs_ret _ _ ho) fun x g' e => (needOrdAllocRegs_ge _ _ _ _ e).2)
    fun tem g2 h2 => ?_
  obtain ⟨⟨o2, nb2, -⟩, ge2⟩ := h2
  refine Ret.bind (ret_emit _ g2 (W := W)) fun good g3 h3 => ?_
  obtain ⟨-, rfl, x3⟩ := h3
  refine Ret.bind (ret_reW _ (W := W)) fun zr g4 h4 => ?_
  obtain ⟨rfl, r4, x4⟩ := h4
  refine Ret.bind (ret_reW _ (W := W)) fun one g5 h5 => ?_
  obtain ⟨rfl, r5, x5⟩ := h5
  refine Ret.bind (ret_emit _ g5 (W := W)) fun bad g6 h6 => ?_
  obtain ⟨-, rfl, x6⟩ := h6
  have X := (((x3.trans x4).trans x5).trans x6)
  refine (monoTryLoop_ret bad (W := W) tem src good _ (NB.mono nb2 X.re)
    (topNe_of_ge (fun y hy => (ge2 y hy).1) (Nat.lt_of_lt_of_le hs x1.re))).mono fun _ g7 x7 => ?_
  exact ((x1.trans (ExtW.onlyRe o2)).trans X).trans x7.1

/-- The facts of the tries that `flag` and `+mono-try-call` read: the need is one
`+need-ord-alloc-regs` takes, the noun's register is made, and so are the need's. -/
def TryOK (re : Nat) (t : Nat × Nat × Need) : Prop := OrdAlloc (needToOrd t.2.2) ∧ t.2.1 < re ∧ NB re t.2.2

theorem TryOK.mono {r r' : Nat} {t : Nat × Nat × Need} (h : TryOK r t) (hr : r ≤ r') : TryOK r' t :=
  ⟨h.1, Nat.lt_of_lt_of_le h.2.1 hr, h.2.2.mono hr⟩

theorem softFlagLoop_ret (f0 : Nat) {W : Nat → Prop} :
    ∀ (tops : List (Nat × Nat × Need)) (fla : List Nat) (nxt : Nat) (g : Gen Map),
      tops.length ≤ fla.length → (∀ t ∈ tops, TryOK g.re t) →
      Ret (softFlagLoop f0 tops fla nxt : CM Map (Nat × Nat)) g fun _ g' => ExtW W g g'
  | [], _, _, g, _, _ => by unfold softFlagLoop; exact Ret.pure (ExtW.refl g)
  | (q, r, ned) :: tops, fl :: fla, nxt, g, hl, ht => by
    unfold softFlagLoop
    dsimp only
    have h0 := ht _ List.mem_cons_self
    refine Ret.bind (softTry_ret (W := W) h0.1 h0.2.1) fun n g1 x1 => ?_
    refine Ret.bind (softFlagLoop_ret f0 (W := W) tops fla n g1 (by simp at hl; omega)
      (fun t hm => (ht t (List.mem_cons_of_mem _ hm)).mono x1.re)) fun p g2 x2 => ?_
    obtain ⟨fir, _⟩ := p
    exact Ret.pure (x1.trans x2)
  | _ :: _, [], _, _, hl, _ => by simp at hl

/-- **`flag` answers** on tries with their facts: fresh blocks, and the head and `last` written. -/
theorem softFlag_ret {s : SoftCall} {ops : List Pole} {tries : List (Nat × Nat × Need)} {ht lt : Jmp}
    {fail : Nat} {g : Gen Map} (hT : ∀ t ∈ tries, TryOK g.re t) :
    Ret (softFlag s ops tries ht lt fail : CM Map Nat) g fun _ g' =>
      ExtW (fun x => x = s.head ∨ x = s.last) g g' := by
  unfold softFlag
  refine Ret.bind (ret_reW g (W := fun x => x = s.head ∨ x = s.last)) fun f0 g1 h1 => ?_
  obtain ⟨-, -, x1⟩ := h1
  refine Ret.bind (reN_ret tries.length g1) fun fla g2 h2 => ?_
  obtain ⟨hl, o2, -⟩ := h2
  refine Ret.bind (softFlagLoop_ret f0 (W := fun x => x = s.head ∨ x = s.last) tries.reverse fla.reverse _ g2
    (by simp [hl]) (fun t hm => (hT t (List.mem_reverse.mp hm)).mono (x1.trans (ExtW.onlyRe o2)).re))
    fun p g3 x3 => ?_
  obtain ⟨first, f⟩ := p
  refine Ret.bind (ret_emir _ _ g3) fun _ g4 h4 => ?_
  refine Ret.bind (ret_emir _ _ g4) fun _ g5 h5 => ?_
  exact Ret.pure ((((x1.trans (ExtW.onlyRe o2)).trans x3).trans (h4.1.mono fun x h => Or.inl h)).trans
    (h5.1.mono fun x h => Or.inr h))

theorem tryFold_ret {W : Nat → Prop} (F : Nat → Nat × Nat × Need → CM Map Nat)
    (hF : ∀ nxt t (g : Gen Map), TryOK g.re t → TopNe t.2.1 t.2.2 → Ret (F nxt t) g fun _ g' => ExtW W g g') :
    ∀ (tries : List (Nat × Nat × Need)) (nxt : Nat) (g : Gen Map), (∀ t ∈ tries, TryOK g.re t ∧ TopNe t.2.1 t.2.2) →
      Ret (tries.foldlM F nxt : CM Map Nat) g fun _ g' => ExtW W g g'
  | [], nxt, g, _ => by rw [List.foldlM_nil]; exact Ret.pure (ExtW.refl g)
  | t :: rest, nxt, g, h => by
    rw [List.foldlM_cons]
    have h0 := h _ List.mem_cons_self
    refine Ret.bind (hF nxt t g h0.1 h0.2) fun y g1 x1 => ?_
    exact (tryFold_ret F hF rest y g1 fun t' ht => ⟨(h t' (List.mem_cons_of_mem _ ht)).1.mono x1.re,
      (h t' (List.mem_cons_of_mem _ ht)).2⟩).mono fun _ _ x2 => x1.trans x2

/-- The tries of `+soft-emit` hold no `%this` / `%both` at their top (`softTriesP` makes a `%both` a
`%pair`): `+mono-try-call` asserts nothing at their top. -/
theorem softTriesP_top {tops : List (Nat × Nat × Need)} {t : Nat × Nat × Need} (h : t ∈ softTriesP tops)
    (r : Nat) : TopNe r t.2.2 := by
  unfold softTriesP at h
  obtain ⟨⟨q, r', ned⟩, -, e⟩ := List.mem_filterMap.mp h
  cases ned <;> simp at e <;> subst e <;> simp [TopNe]

/-! ## The facts of one entry, and `+soft-emit` answers -/

/-- **The cuts of an entry answer** (a fact of its data): at every state where the registers of
`req` are made, `softCutsM` over `req` answers (`?<  =(src r)`, the sock at an axis), and its tries
have their facts (`TryOK`). -/
def CutOK (s : SoftCall) : Prop :=
  ∀ g : Gen Map, (∀ p ∈ s.req, p.1 < g.re ∧ NB g.re p.2) →
    ∃ r g', (softCutsM (softAxes s.ned 1 []) s.sur s.b.less s.req ([], []) : CM Map _) g = some (r, g') ∧
      ∀ t ∈ softTriesP r.2, TryOK g'.re t

/-! ### `CutOK` from the sock and two facts of each requirement (track W22)

`+soft-cut` crashes at `?<  =(src r)` (the source is the top register of the need, where the need
has no place in the callee's subject or is cut further) and at `+sure-at` on `%void`.  Below its top
the sources are fresh registers (`+re`), so only the top of each requirement is asked; the tries are
parts of the requirements' needs, so `+need-ord-alloc-regs` takes them where it takes the needs. -/

/-- The places of `+soft-axes` are not `0`. -/
def AxPos (axs : List (Nat × Nat)) : Prop := ∀ r a, axs.lookup r = some a → a ≠ 0

theorem axPos_cons {axs : List (Nat × Nat)} {r a : Nat} (h : AxPos axs) (ha : a ≠ 0) : AxPos ((r, a) :: axs) := by
  intro r' a' e
  simp only [List.lookup] at e
  split at e
  · cases e; exact ha
  · exact h r' a' e

theorem axPos_softAxes : ∀ (ned : Need) (axe : Nat) (m : List (Nat × Nat)), axe ≠ 0 → AxPos m →
    AxPos (softAxes ned axe m) := by
  intro ned
  induction ned with
  | none => intro axe m _ hm; exact hm
  | this r => intro axe m ha hm; exact axPos_cons hm ha
  | pair h t ihh iht =>
    intro axe m ha hm
    have h2 := Hoon.pegF_pos axe (by omega) 2 (by omega)
    have h3 := Hoon.pegF_pos axe (by omega) 3 (by omega)
    exact iht _ _ (by omega) (ihh _ _ (by omega) hm)
  | both r h t ihh iht =>
    intro axe m ha hm
    have h2 := Hoon.pegF_pos axe (by omega) 2 (by omega)
    have h3 := Hoon.pegF_pos axe (by omega) 3 (by omega)
    exact iht _ _ (by omega) (ihh _ _ (by omega) (axPos_cons hm ha))

theorem softPair_at {a b : SoftAx} {q : Nat} (h : softPair a b = SoftAx.at q) : q ≠ 0 := by
  unfold softPair at h
  split at h
  · cases h
  · cases h
  · dsimp only at h
    split at h <;> (try split at h) <;> (try split at h) <;> (cases h; try assumption)

theorem softAxis_at {axs : List (Nat × Nat)} (hax : AxPos axs) : ∀ (ned : Need) (q : Nat),
    softAxis axs ned = SoftAx.at q → q ≠ 0
  | Need.none, q, e => by simp [softAxis] at e
  | Need.this r, q, e => by
    simp only [softAxis] at e
    split at e
    next => cases e
    next a ha => cases e; exact hax r _ ha
  | Need.pair h t, q, e => softPair_at e
  | Need.both r h t, q, e => by
    simp only [softAxis] at e
    split at e
    next =>
      split at e
      next => cases e
      next => exact softPair_at e
    next a ha =>
      split at e
      next => cases e; exact hax r _ ha
      next => cases e
      next =>
        split at e
        next => cases e
        next => exact softPair_at e

/-- `+sure-at` answers at an axis not `0` of a sock that is not void. -/
theorem sureAt_some (axe : Nat) (sur : NeedOrd) (k : Sock) (ha : axe ≠ 0) (hk : k ≠ Sock.void) :
    ∃ b, sureAt axe sur k = some b := by
  rw [sureAt]
  split
  · exact cellSure_some sur hk
  · split
    · exact sureAt_some _ _ _ (by have := mas_pos axe (by omega); omega) (so_hed_ne_void hk)
    · exact sureAt_some _ _ _ (by have := mas_pos axe (by omega); omega) (so_tel_ne_void hk)
termination_by axe
decreasing_by all_goals exact mas_lt axe (by omega)

/-- A try of `+soft-cut` at `re`: its source and its need's registers below `re`, its need one
`+need-ord-alloc-regs` takes. -/
def CutT (re : Nat) (t : Nat × Nat × Need) : Prop := t.2.1 < re ∧ NB re t.2.2 ∧ OrdAlloc (needToOrd t.2.2)

theorem CutT.mono {re re' : Nat} {t : Nat × Nat × Need} (h : CutT re t) (hr : re ≤ re') : CutT re' t :=
  ⟨Nat.lt_of_lt_of_le h.1 hr, h.2.1.mono hr, h.2.2⟩

/-- **`+soft-cut` answers** at a requirement whose source is not its need's top register and whose
need `+need-ord-alloc-regs` takes, on a sock that is not void; its tries have `CutT`. -/
theorem softCutM_ret {axs : List (Nat × Nat)} {sur : NeedOrd} {k : Sock} (hk : k ≠ Sock.void) (hax : AxPos axs) :
    ∀ (ned : Need) (src : Nat) (g : Gen Map), TopNe src ned → OrdAlloc (needToOrd ned) → NB g.re ned →
      src < g.re → Ret (softCutM axs sur k src ned : CM Map _) g fun r g' => g.re ≤ g'.re ∧ ∀ t ∈ r.2, CutT g'.re t := by
  intro ned
  induction ned with
  | none => intro src g _ _ _ _; exact Ret.pure ⟨Nat.le_refl _, fun t ht => by cases ht⟩
  | this r =>
    intro src g ht ho hn hs
    simp only [softCutM]
    split
    · exact Ret.pure ⟨Nat.le_refl _, fun t ht' => by
        simp only [List.mem_singleton] at ht'; subst ht'; exact ⟨hs, hn, ho⟩⟩
    · rw [if_neg ht]
      exact Ret.pure ⟨Nat.le_refl _, fun t ht' => by cases ht'⟩
  | pair h t ihh iht =>
    intro src g ht ho hn hs
    have hnh : NB g.re h := fun x hx => hn x (Or.inl hx)
    have hnt : NB g.re t := fun x hx => hn x (Or.inr hx)
    have go : Ret (do
        let rh ← re
        let rt ← re
        let (oh, th) ← softCutM axs sur k rh h
        let (ot, tt) ← softCutM axs sur k rt t
        pure (Pole.cel src :: (softSide (Pole.hed src rh) oh th ++ softSide (Pole.tal src rt) ot tt), th ++ tt) :
          CM Map (List Pole × List (Nat × Nat × Need))) g
        fun r g' => g.re ≤ g'.re ∧ ∀ t ∈ r.2, CutT g'.re t := by
      refine Ret.bind (ret_re g) fun rh g1 e1 => ?_
      obtain ⟨rfl, rfl⟩ := e1
      refine Ret.bind (ret_re _) fun rt g2 e2 => ?_
      obtain ⟨rfl, rfl⟩ := e2
      refine Ret.bind (ihh _ _ (topNe_of_le hnh (Nat.le_refl _)) ho.1 (hnh.mono (by simp; omega)) (by simp; omega))
        fun x g3 h3 => ?_
      obtain ⟨oh, th⟩ := x
      simp only at h3
      refine Ret.bind (iht _ _ (topNe_of_le hnt (by simp)) ho.2.1 (hnt.mono (by omega)) (by simp only; omega))
        fun y g4 h4 => ?_
      obtain ⟨ot, tt⟩ := y
      exact Ret.pure ⟨by omega, fun t' ht' => by
        rcases List.mem_append.mp ht' with ht' | ht'
        · exact (h3.2 t' ht').mono h4.1
        · exact h4.2 t' ht'⟩
    simp only [softCutM]
    split
    · exact Ret.pure ⟨Nat.le_refl _, fun t ht' => by cases ht'⟩
    · rename_i q eq
      split
      · rename_i e
        obtain ⟨b, eb⟩ := sureAt_some q sur k (softAxis_at hax _ _ eq) hk
        rw [e] at eb; cases eb
      · exact Ret.pure ⟨Nat.le_refl _, fun t' ht' => by
          simp only [List.mem_singleton] at ht'; subst ht'; exact ⟨hs, hn, ho⟩⟩
      · exact go
    · exact go
  | both r h t ihh iht =>
    intro src g ht ho hn hs
    have hnh : NB g.re h := fun x hx => hn x (Or.inr (Or.inl hx))
    have hnt : NB g.re t := fun x hx => hn x (Or.inr (Or.inr hx))
    have go : Ret ((if src = r then crashM else do
        let rh ← re
        let rt ← re
        let (oh, th) ← softCutM axs sur k rh h
        let (ot, tt) ← softCutM axs sur k rt t
        pure (Pole.mov src r :: Pole.cel src ::
          (softSide (Pole.hed src rh) oh th ++ softSide (Pole.tal src rt) ot tt), th ++ tt)) :
          CM Map (List Pole × List (Nat × Nat × Need))) g
        fun r g' => g.re ≤ g'.re ∧ ∀ t ∈ r.2, CutT g'.re t := by
      rw [if_neg ht]
      refine Ret.bind (ret_re g) fun rh g1 e1 => ?_
      obtain ⟨rfl, rfl⟩ := e1
      refine Ret.bind (ret_re _) fun rt g2 e2 => ?_
      obtain ⟨rfl, rfl⟩ := e2
      refine Ret.bind (ihh _ _ (topNe_of_le hnh (Nat.le_refl _)) ho.1 (hnh.mono (by simp; omega)) (by simp; omega))
        fun x g3 h3 => ?_
      obtain ⟨oh, th⟩ := x
      simp only at h3
      refine Ret.bind (iht _ _ (topNe_of_le hnt (by simp)) ho.2.1 (hnt.mono (by omega)) (by simp only; omega))
        fun y g4 h4 => ?_
      obtain ⟨ot, tt⟩ := y
      exact Ret.pure ⟨by omega, fun t' ht' => by
        rcases List.mem_append.mp ht' with ht' | ht'
        · exact (h3.2 t' ht').mono h4.1
        · exact h4.2 t' ht'⟩
    simp only [softCutM]
    split
    · exact Ret.pure ⟨Nat.le_refl _, fun t ht' => by cases ht'⟩
    · rename_i q eq
      split
      · rename_i e
        obtain ⟨b, eb⟩ := sureAt_some q sur k (softAxis_at hax _ _ eq) hk
        rw [e] at eb; cases eb
      · exact Ret.pure ⟨Nat.le_refl _, fun t' ht' => by
          simp only [List.mem_singleton] at ht'; subst ht'; exact ⟨hs, hn, ho⟩⟩
      · exact go
    · exact go

/-- The loop of `+soft-emit` over `req` answers, its tries with `CutT`. -/
theorem softCutsM_ret {axs : List (Nat × Nat)} {sur : NeedOrd} {k : Sock} (hk : k ≠ Sock.void) (hax : AxPos axs) :
    ∀ (req : List (Nat × Need)) (acc : List Pole × List (Nat × Nat × Need)) (g : Gen Map),
      (∀ p ∈ req, p.1 < g.re ∧ NB g.re p.2 ∧ TopNe p.1 p.2 ∧ OrdAlloc (needToOrd p.2)) →
      (∀ t ∈ acc.2, CutT g.re t) →
      Ret (softCutsM axs sur k req acc : CM Map _) g fun r g' => ∀ t ∈ r.2, CutT g'.re t
  | [], acc, g, _, ha => Ret.pure ha
  | (src, ned) :: rest, acc, g, hr, ha => by
    simp only [softCutsM]
    have h0 := hr (src, ned) (List.mem_cons_self ..)
    refine Ret.bind (softCutM_ret hk hax ned src g h0.2.2.1 h0.2.2.2 h0.2.1 h0.1) fun x g1 h1 => ?_
    obtain ⟨o, t⟩ := x
    exact softCutsM_ret hk hax rest _ g1
      (fun p hp => have h := hr p (List.mem_cons_of_mem _ hp); ⟨Nat.lt_of_lt_of_le h.1 h1.1, h.2.1.mono h1.1, h.2.2⟩)
      (fun t' ht' => by
        rcases List.mem_append.mp ht' with ht' | ht'
        · exact h1.2 t' ht'
        · exact (ha t' ht').mono h1.1)

/-- **The facts of `req` that `CutOK` reads** (track W22): the source of each requirement is not the
top register of its need (`?<  =(src r)` of `+soft-cut`), and its need is one `+need-ord-alloc-regs`
takes (the tries are its parts).  EXECUTED (`checks/Ska/DoneFinCheck.lean`, `reqSummary`): where
`+soft-done` starts, at the 443 requirements of the 163 soft entries of the 501 `%done` runs, both
hold, and no source is a register of its need at all. -/
def ReqCut (c : SoftCall) : Prop := ∀ p ∈ c.req, TopNe p.1 p.2 ∧ OrdAlloc (needToOrd p.2)

/-- **The first half of `ReqCut`**: the source of each requirement is not the top register of its
need (track W23: the second half, `OrdAlloc` of the needs, is a theorem where `+soft-done` starts,
`Compiler.reqOA_fin`). -/
def ReqTop (c : SoftCall) : Prop := ∀ p ∈ c.req, TopNe p.1 p.2

/-- **`CutOK` from the sock and `ReqCut`** (track W22). -/
theorem cutOK_of {c : SoftCall} (hv : c.b.less ≠ Sock.void) (hr : ReqCut c) : CutOK (Map := Map) c := by
  intro g hg
  obtain ⟨r, g', e, ht⟩ := softCutsM_ret (Map := Map) hv
    (axPos_softAxes c.ned 1 [] (by decide) fun _ _ e => by cases e) c.req ([], []) g
    (fun p hp => ⟨(hg p hp).1, (hg p hp).2, hr p hp⟩) (fun t ht => by cases ht)
  refine ⟨r, g', e, fun t htp => ?_⟩
  unfold softTriesP at htp
  obtain ⟨⟨q, r', ned⟩, hm, e'⟩ := List.mem_filterMap.mp htp
  have C := ht _ hm
  cases ned with
  | none => cases e'
  | this _ => cases e'
  | pair h t => cases e'; exact ⟨C.2.2, C.1, C.2.1⟩
  | both rn h t => cases e'; exact ⟨C.2.2, C.1, fun x hx => C.2.1 x (Or.inr hx)⟩

#check @softCutM_ret
#check @softCutsM_ret
#check @ReqCut
#check @cutOK_of
#print axioms cutOK_of

/-- **What `+soft-emit` asks of one entry `(o, s)` at the state `g` where it starts** (its asserts,
and that the walk of `+soft-free` starts at a block; executed at the 163 entries of the 501 `%done`
runs after the run and where `+soft-done` starts, `checks/Ska/DoneFinCheck.lean`). -/
structure SoftEmitOK (g : Gen Map) (o : Nat) (s : SoftCall) : Prop where
  drop : g.drop = false
  key : HasB g o
  head : s.head < g.bo ∧ ∃ b t, HoonMap.get g.blocks s.head = some b ∧ b.par = [] ∧ b.fin = Termin.hop t ∧
    t.args = []
  last : s.last < g.bo ∧ ∃ b t, HoonMap.get g.blocks s.last = some b ∧ b.par = [] ∧ b.body = [] ∧
    b.fin = Termin.hop t ∧ t.args = []
  kin : s.kin ≤ 2
  out : s.kin = 0 → HasB g s.out
  plain : s.kin = 2 → s.plain < g.bo ∧ ∃ b t, HoonMap.get g.blocks s.plain = some b ∧ b.par = [] ∧
    b.fin = Termin.hop t ∧ t.args = []
  epil : s.kin = 2 → ∃ a body, s.aux = some (a, body) ∧ a < g.bo ∧ a ≠ s.plain ∧ a ≠ s.head ∧ a ≠ s.last ∧
    ∃ b t, HoonMap.get g.blocks a = some b ∧ b.par = [] ∧ b.fin = Termin.hop t
  less : s.b.less ≠ Sock.void
  req : ∀ p ∈ s.req, p.1 < g.re ∧ NB g.re p.2
  cut : CutOK (Map := Map) s

theorem hopOf_some {o : Nat} {bd : Bool} {g : Gen Map} {b : Blob} {t : Jmp} (hb : HoonMap.get g.blocks o = some b)
    (hp : b.par = []) (hbd : bd = true ∨ b.body = []) (hf : b.fin = Termin.hop t) (ha : t.args = []) :
    (hopOf o bd : CM Map (Blob × Jmp)) g = some ((b, t), g) := by
  simp only [hopOf]
  rw [hb, Option.bind_some, if_pos ⟨hp, hbd⟩, hf]
  simp [ha]

theorem blobAt_ret {o : Nat} {g : Gen Map} {b : Blob} (hb : HoonMap.get g.blocks o = some b) :
    Ret (blobAt o : CM Map Blob) g fun x g' => x = b ∧ g = g' :=
  ⟨b, g, by simp [blobAt, hb], rfl, rfl⟩

theorem hasB_emitted_self {g : Gen Map} (hd : g.drop = false) (b : Blob) : HasB (g.emitted b) g.bo := by
  unfold HasB; simp [Gen.emitted, hd, HoonMap.get_put]

theorem NextClosed.re {g : Gen Map} (h : NextClosed g) (k : Nat) : NextClosed { g with re := k } := h

theorem NextClosed.onlyRe {g g' : Gen Map} (h : NextClosed g) (o : OnlyRe g g') : NextClosed g' := by
  obtain ⟨k, rfl, -⟩ := o; exact h

/-- **The `%mean` branch of `+soft-emit` answers** at an epilogue and a block `plain` of the
shapes of their asserts, with a `flag` that answers writing apart from the epilogue. -/
theorem softEmitMean_ret {aux : Option (Nat × Noun)} {out plain : Nat} {flag : Nat → CM Map Nat}
    {kon : List Pole} {rub : Nat} {W V : Nat → Prop} {g : Gen Map} {a : Nat} {body : Noun}
    (hax : aux = some (a, body)) (hpW : W plain) (haW : W a) (hVW : ∀ x, V x → W x) (hVa : ¬ V a)
    (hpl : plain < g.bo)
    (hpb : ∃ b t, HoonMap.get g.blocks plain = some b ∧ b.par = [] ∧ b.fin = Termin.hop t ∧ t.args = [])
    (hal : a < g.bo) (hap : a ≠ plain)
    (hab : ∃ b t, HoonMap.get g.blocks a = some b ∧ b.par = [] ∧ b.fin = Termin.hop t)
    (hflag : ∀ f (g' : Gen Map), g.re ≤ g'.re → Ret (flag f) g' fun _ g'' => ExtW V g' g'') :
    Ret (softEmitMean aux out plain flag kon rub : CM Map Unit) g fun _ g' => ExtW W g g' := by
  subst hax
  unfold softEmitMean
  dsimp only
  refine Ret.bind (ret_reW g (W := fun _ => False)) fun rum g1 h1 => ?_
  obtain ⟨-, -, x1⟩ := h1
  refine Ret.bind (ret_emit _ g1 (W := fun _ => False)) fun join g2 h2 => ?_
  obtain ⟨-, -, x2⟩ := h2
  refine Ret.bind (ret_emit _ g2 (W := fun _ => False)) fun fail g3 h3 => ?_
  obtain ⟨-, -, x3⟩ := h3
  have X3 := (x1.trans x2).trans x3
  obtain ⟨pb, pt, ep, pp, pf, pa⟩ := hpb
  refine Ret.bind (blobAt_ret ((X3.old plain hpl id).trans ep)) fun pla g4 h4 => ?_
  obtain ⟨rfl, rfl⟩ := h4
  rw [if_neg (by simp [pp, pf, hopJmp, pa])]
  refine Ret.bind (ret_emir plain _ g3) fun _ g5 h5 => ?_
  obtain ⟨x5, -⟩ := h5
  refine Ret.bind (hflag fail g5 (Nat.le_trans X3.re x5.re)) fun f g6 x6 => ?_
  obtain ⟨eb, et, ea, ep', ef⟩ := hab
  have ea6 : HoonMap.get g6.blocks a = some eb := by
    rw [x6.old a (Nat.lt_of_lt_of_le hal (Nat.le_trans X3.bo x5.bo)) hVa, x5.old a (Nat.lt_of_lt_of_le hal X3.bo) hap,
      X3.old a hal id, ea]
  refine Ret.bind (blobAt_ret ea6) fun epi g7 h7 => ?_
  obtain ⟨rfl, rfl⟩ := h7
  rw [if_neg (by simp [ep', ef, hopJmp])]
  refine Ret.bind (ret_emit _ g6 (W := fun _ => False)) fun epa g8 h8 => ?_
  obtain ⟨-, -, x8⟩ := h8
  refine Ret.bind (ret_emit _ g8 (W := fun _ => False)) fun epb g9 h9 => ?_
  obtain ⟨-, -, x9⟩ := h9
  refine (ret_emir a _ g9).mono fun _ g10 h10 => ?_
  exact ((((X3.mono fun _ h => h.elim).trans (x5.mono fun x h => by subst h; exact hpW)).trans
    (x6.mono hVW)).trans ((x8.trans x9).mono fun _ h => h.elim)).trans (h10.1.mono fun x h => by subst h; exact haW)

/-- **`+soft-emit` answers** at an entry with its facts, from a closed graph; it writes only fresh
blocks and the entry's own labels. -/
theorem softEmit_ret {g : Gen Map} {o : Nat} {s : SoftCall} (E : SoftEmitOK g o s) (C : NextClosed g) :
    Ret (softEmit o s : CM Map Unit) g fun _ g' => ExtW (SoftLab s) g g' := by
  unfold softEmit
  by_cases hq : s.req = []
  · rw [if_pos hq]; exact Ret.pure (ExtW.refl g)
  rw [if_neg hq]
  obtain ⟨⟨opsC, topsC⟩, g1, e1, hT⟩ := E.cut g E.req
  have o1 : OnlyRe g g1 := (orm_softCutsM _ _ _ _ _).q _ _ _ e1
  have s1 := OnlyRe.same o1
  refine Ret.bind (Q := fun p g' => p = (opsC, topsC) ∧ g1 = g') ⟨_, _, e1, rfl, rfl⟩ fun p g1' h1 => ?_
  obtain ⟨rfl, rfl⟩ := h1
  dsimp only
  obtain ⟨-, hb, ht, ehb, hpb, hfb, hab⟩ := E.head
  refine Ret.bind (Q := fun p g' => p = (hb, ht) ∧ g1 = g')
    ⟨_, _, hopOf_some (by rw [s1.2.1]; exact ehb) hpb (Or.inl rfl) hfb hab, rfl, rfl⟩ fun p g2 h2 => ?_
  obtain ⟨rfl, rfl⟩ := h2
  dsimp only
  by_cases htr : softTriesP topsC = []
  · rw [if_pos htr]
    exact (ret_emir _ _ g1).mono fun _ _ h => (ExtW.onlyRe o1).trans (h.1.mono fun x h => Or.inl h)
  rw [if_neg htr]
  obtain ⟨-, lb, lt, elb, lpb, lbb, lfb, lab⟩ := E.last
  refine Ret.bind (Q := fun p g' => p = (lb, lt) ∧ g1 = g')
    ⟨_, _, hopOf_some (by rw [s1.2.1]; exact elb) lpb (Or.inr lbb) lfb lab, rfl, rfl⟩ fun p g2 h2 => ?_
  obtain ⟨rfl, rfl⟩ := h2
  dsimp only
  refine Ret.bind (softConsM_ret _ _ _ _ g1 E.less) fun kr g2 o2 => ?_
  obtain ⟨kon, rub⟩ := kr
  dsimp only
  have O2 := o1.trans o2
  have s2 := OnlyRe.same O2
  have hT2 : ∀ t ∈ softTriesP topsC, TryOK g2.re t := fun t h => (hT t h).mono o2.le
  by_cases hk2 : s.kin = 2
  · rw [if_pos hk2]
    obtain ⟨a, body, hax, hal, hap, hah, hall, eb, et, ea, ep, ef⟩ := E.epil hk2
    obtain ⟨hpl, pb, pt, epb, ppb, pfb, pab⟩ := E.plain hk2
    refine (softEmitMean_ret (W := SoftLab s) (V := fun x => x = s.head ∨ x = s.last) hax
      (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr ⟨body, hax⟩)))
      (fun x h => h.elim Or.inl fun h => Or.inr (Or.inl h)) (fun h => h.elim hah hall)
      (by rw [s2.1]; exact hpl) ⟨pb, pt, by rw [s2.2.1]; exact epb, ppb, pfb, pab⟩
      (by rw [s2.1]; exact hal) hap ⟨eb, et, by rw [s2.2.1]; exact ea, ep, ef⟩
      (fun f g' hre => softFlag_ret fun t h => (hT2 t h).mono hre)).mono fun _ g' X => (ExtW.onlyRe O2).trans X
  rw [if_neg hk2]
  have hd2 : g2.drop = false := s2.2.2.2.trans E.drop
  have C2 : NextClosed g2 := C.onlyRe O2
  have hout : s.kin = 0 → HasB g2 s.out := fun k => by unfold HasB; rw [s2.2.1]; exact E.out k
  refine Ret.bind (Q := fun pes g3 => ExtW (SoftLab s) g2 g3 ∧ HasB g3 pes ∧ NextClosed g3 ∧ g3.drop = false) ?pes
    fun pes g3 h3 => ?_
  case pes =>
    by_cases hk1 : s.kin = 1
    · rw [if_pos hk1]
      have hn : finNext (jumpOpR s.b s.rin (some rub) []) = [] := by unfold jumpOpR; split <;> rfl
      refine (ret_emit _ g2 (W := SoftLab s)).mono fun pes g3 h => ?_
      obtain ⟨rfl, rfl, x⟩ := h
      exact ⟨x, hasB_emitted_self hd2 _, C2.emitted hd2 (fun x hx => by rw [hn] at hx; cases hx), hd2⟩
    rw [if_neg hk1]
    by_cases hk0 : s.kin = 0
    · rw [if_pos hk0]
      refine Ret.bind (ret_re g2) fun proOpt g4 h4 => ?_
      refine Ret.bind (ret_re g4) fun proPes g5 h5 => ?_
      refine Ret.bind (ret_re g5) fun merged g6 h6 => ?_
      have O6 : OnlyRe g2 g6 := by
        obtain ⟨-, rfl⟩ := h4; obtain ⟨-, rfl⟩ := h5; obtain ⟨-, rfl⟩ := h6
        exact (OnlyRe.succ _).trans ((OnlyRe.succ _).trans (OnlyRe.succ _))
      have C6 := C2.onlyRe O6
      have d6 : g6.drop = false := (OnlyRe.same O6).2.2.2.trans hd2
      have ho6 : HasB g6 s.out := by unfold HasB; rw [(OnlyRe.same O6).2.1]; exact hout hk0
      refine Ret.bind (ret_emit _ g6 (W := SoftLab s)) fun merge g7 h7 => ?_
      obtain ⟨rfl, rfl, x7⟩ := h7
      have C7 := C6.emitted (b := ⟨[merged], [Pole.mov merged s.pro], Termin.hop (jmp0 s.out)⟩) d6
        (fun x hx => Or.inl (by simp only [finNext, jmp0, List.mem_singleton] at hx; rw [hx]; exact ho6))
      have hm7 := hasB_emitted_self d6 ⟨[merged], [Pole.mov merged s.pro], Termin.hop (jmp0 s.out)⟩
      have hd2 := d6
      refine Ret.bind (ret_emir _ _ _) fun _ g8 h8 => ?_
      obtain ⟨x8, -, c8⟩ := h8
      have C8 := c8 C7 hd2 (fun x hx => Or.inl (by simp only [finNext, List.mem_singleton] at hx; rw [hx]; exact hm7))
      have d8 : g8.drop = false := x8.drop.trans hd2
      refine (ret_emit _ g8 (W := SoftLab s)).mono fun pes g9 h9 => ?_
      obtain ⟨rfl, rfl, x9⟩ := h9
      refine ⟨((ExtW.onlyRe O6).trans x7).trans ((x8.mono fun x h => by subst h; exact Or.inr (Or.inr (Or.inl rfl))).trans x9),
        hasB_emitted_self d8 _, C8.emitted d8 (fun x hx => Or.inl (by
          simp only [finNext, List.mem_singleton] at hx; rw [hx]; exact x8.has _ hm7)), d8⟩
    · rw [if_neg hk0]
      exact absurd E.kin (by omega)
  obtain ⟨x3, hp3, C3, d3⟩ := h3
  refine Ret.bind (ret_emit _ g3 (W := SoftLab s)) fun fail g4 h4 => ?_
  obtain ⟨rfl, rfl, x4⟩ := h4
  have C4 := C3.emitted (b := ⟨[], kon, Termin.hop (jmp0 pes)⟩) d3 (fun x hx => Or.inl (by
    simp only [finNext, jmp0, List.mem_singleton] at hx; rw [hx]; exact hp3))
  have X4 := ((ExtW.onlyRe O2).trans x3).trans x4
  have key4 : HasB (g3.emitted ⟨[], kon, Termin.hop (jmp0 pes)⟩) o := X4.has _ E.key
  refine Ret.bind (ret_get _) fun gg g5 h5 => ?_
  obtain ⟨rfl, rfl⟩ := h5
  have hs := softFreeF_isSome _ s.last ((softTriesP topsC).map fun x => flattenNeed x.2.2).flatten C4 _ [o] []
    (fun i hi => by simp only [List.mem_singleton] at hi; subst hi; exact key4) (softPot_start _ _)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
  have hT4 : ∀ t ∈ softTriesP topsC, TryOK (g3.emitted ⟨[], kon, Termin.hop (jmp0 pes)⟩).re t :=
    fun t h => (hT2 t h).mono (x3.trans x4).re
  simp only [hv]
  cases v
  · exact Ret.bind (softFlag_ret hT4) fun _ g6 x6 =>
      Ret.pure (X4.trans (x6.mono fun x h => h.elim Or.inl fun h => Or.inr (Or.inl h)))
  · refine Ret.bind (tryFold_ret (W := fun _ => False) _ (fun nxt t g h1 h2 => by
      obtain ⟨q, r, n⟩ := t
      exact (monoTryLoop_ret _ n r nxt g h1.2.2 h2).mono fun _ _ h => h.1) _ _ _
      fun t h => ⟨hT4 t h, softTriesP_top h _⟩)
      fun first g6 x6 => ?_
    refine Ret.bind (ret_emir _ _ g6) fun _ g7 h7 => ?_
    refine (ret_emir _ _ g7).mono fun _ g8 h8 => ?_
    exact ((X4.trans (x6.mono fun _ h => h.elim)).trans (h7.1.mono fun x h => Or.inl h)).trans
      (h8.1.mono fun x h => Or.inr (Or.inl h))

/-! ## `+soft-done` answers -/

/-- **The labels of two entries are apart** (no label `+soft-emit` writes for one is a label of the
other). -/
def SoftDisj (p q : Nat × SoftCall) : Prop := ∀ x, SoftLab p.2 x → ¬ SoftLab q.2 x

/-- **An entry keeps its facts** over a step that writes only fresh blocks and apart from its labels. -/
theorem SoftEmitOK.ext {g g' : Gen Map} {o : Nat} {s : SoftCall} {W : Nat → Prop} (E : SoftEmitOK g o s)
    (X : ExtW W g g') (hW : ∀ x, SoftLab s x → ¬ W x) : SoftEmitOK g' o s where
  drop := X.drop.trans E.drop
  key := X.has _ E.key
  head := by
    obtain ⟨l, b, t, e, p, f, a⟩ := E.head
    exact ⟨Nat.lt_of_lt_of_le l X.bo, b, t, (X.old _ l (hW _ (Or.inl rfl))).trans e, p, f, a⟩
  last := by
    obtain ⟨l, b, t, e, p, bb, f, a⟩ := E.last
    exact ⟨Nat.lt_of_lt_of_le l X.bo, b, t, (X.old _ l (hW _ (Or.inr (Or.inl rfl)))).trans e, p, bb, f, a⟩
  kin := E.kin
  out := fun k => X.has _ (E.out k)
  plain := fun k => by
    obtain ⟨l, b, t, e, p, f, a⟩ := E.plain k
    exact ⟨Nat.lt_of_lt_of_le l X.bo, b, t, (X.old _ l (hW _ (Or.inr (Or.inr (Or.inl rfl))))).trans e, p, f, a⟩
  epil := fun k => by
    obtain ⟨a, body, hx, l, h1, h2, h3, b, t, e, p, f⟩ := E.epil k
    exact ⟨a, body, hx, Nat.lt_of_lt_of_le l X.bo, h1, h2, h3, b, t,
      (X.old _ l (hW _ (Or.inr (Or.inr (Or.inr ⟨body, hx⟩))))).trans e, p, f⟩
  less := E.less
  req := fun p hp => ⟨Nat.lt_of_lt_of_le (E.req p hp).1 X.re, (E.req p hp).2.mono X.re⟩
  cut := E.cut

/-- **`+soft-done` over a list answers** from a state with `RG` and the graph facts, where every
entry has its needs (`SoftEnt`) and its facts (`SoftEmitOK`) and the labels of the entries are apart. -/
theorem softDoneL_ret : ∀ (l : List (Nat × SoftCall)) (g : Gen Map), RG g → GI 0 g →
    (∀ p ∈ l, SoftEnt g p.2 ∧ SoftEmitOK g p.1 p.2) → l.Pairwise SoftDisj →
    Ret (softDoneL softEmit l : CM Map Unit) g fun _ _ => True
  | [], g, _, _, _, _ => by unfold softDoneL; exact Ret.pure trivial
  | (x, s) :: rest, g, R, G, hE, hP => by
    unfold softDoneL
    obtain ⟨B, X⟩ := bg_gx_of R G
    obtain ⟨u1, g1, e1, X1⟩ := softEmit_ret (hE _ List.mem_cons_self).2 (nextClosed_of B X)
    obtain ⟨R1, -, K1⟩ := rg_softEmit R (hE _ List.mem_cons_self).1 e1
    have G1 := (gm_softEmit (o := 0) x s).gi _ _ _ e1 G
    have hP' := List.pairwise_cons.mp hP
    refine Ret.bind (Q := fun _ g' => g1 = g') ⟨u1, g1, e1, rfl⟩ fun _ g1' h1 => ?_
    subst h1
    exact softDoneL_ret rest g1 R1 G1 (fun p hp => ⟨(hE p (List.mem_cons_of_mem _ hp)).1.keep R
      (fun y hlt hy => K1 y hlt (fun hl => hP'.1 p hp y hl (by
        rcases hy with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)))) X1.bo,
      (hE p (List.mem_cons_of_mem _ hp)).2.ext X1 (fun y hy hl => hP'.1 p hp y hl hy)⟩) hP'.2

/-- **`+soft-done` answers** on a state with `RG`, the graph facts and the soft clause, where every
entry of the soft map has its facts and the labels of different entries are apart, for a `tapS` that
lists the entries of the map, each key once. -/
theorem softDone_some {tapS : Map SoftCall → List (Nat × SoftCall)}
    (hT : ∀ m x, x ∈ tapS m → HoonMap.get m x.1 = some x.2) (hN : ∀ m, ((tapS m).map Prod.fst).Nodup)
    {g3 : GenSf Map} (R : RG g3.g) (G : GI 0 g3.g) (H : SoftMapOK g3.g g3.soft)
    (hE : ∀ k s, HoonMap.get g3.soft k = some s → SoftEmitOK g3.g k s)
    (hD : ∀ k s k' s', HoonMap.get g3.soft k = some s → HoonMap.get g3.soft k' = some s' → k ≠ k' →
      SoftDisj (k, s) (k', s')) :
    ∃ g3', softDone softEmit tapS g3 = some g3' := by
  unfold softDone
  rw [if_neg (by rw [R.drop]; exact Bool.false_ne_true)]
  have h1 : (tapS g3.soft).Pairwise (fun a b => a.1 ≠ b.1) := List.pairwise_map.mp (hN _)
  obtain ⟨u, g', e, -⟩ := softDoneL_ret (tapS g3.soft) g3.g R G
    (fun p hp => ⟨H.1 p.1 p.2 (hT _ p hp), hE p.1 p.2 (hT _ p hp)⟩)
    (h1.imp_of_mem fun ha hb hne => hD _ _ _ _ (hT _ _ ha) (hT _ _ hb) hne)
  exact ⟨g', by rw [e]; rfl⟩

#check @SoftDisj
#check @SoftEmitOK.ext
#check @softDoneL_ret
#check @softDone_some
#print axioms softEmit_ret
#print axioms softDone_some

#check @CutOK
#check @SoftEmitOK
#check @softEmitMean_ret
#check @softEmit_ret

#check @ExtW
#check @NextClosed
#check @nextClosed_of
#check @softFreeF_isSome
#check @softTry_ret
#check @TryOK
#check @softFlag_ret

variable {S : Type} [HoonSet S]

/-- **`+soft-done` answers at the finish** (the state after the `%done` run, `+need-ord-alloc-regs`
and `+coerce-lazy`, with the collapse's `CovNode` that `+coerce-lazy` reads) where every entry of its
soft map has its facts (`SoftEmitOK`) and the labels of different entries are apart (`SoftDisj`): `RG` and
the soft clause as in `softDoneFin_fin`, the graphs `BG` / `GX` as in `finishLFCS2_of` (the run keeps
them from the empty state, the registers and `+coerce-lazy` too).  This is the item `hsd` of
`Compiler.memFinS2_of` from the entries' facts. -/
theorem softDone_fin {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    {tapS : Map SoftCall → List (Nat × SoftCall)}
    (hT : ∀ m x, x ∈ tapS m → HoonMap.get m x.1 = some x.2) (hN : ∀ m, ((tapS m).map Prod.fst).Nodup)
    (hpre : RunPre env snd true Option.none nm) (hC : SoftCases env nm)
    {nex : NextL S} {g1 : GenSf Map} {nedF : Need} {g2 : Gen Map} {u : Unit} {g3 : GenSf Map}
    (h1 : runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1))
    (h2 : (needOrdAllocRegs ord : CM Map Need) g1.g = some (nedF, g2))
    (hcov : Nodes (fun _ s => CovNode Map nedF less s) 0 nex.laz)
    (h3 : coerceLazyLS nedF less nex.th.there nex.laz (⟨g2, g1.soft⟩ : GenSf Map) = some (u, g3))
    (hE : ∀ k s, HoonMap.get g3.soft k = some s → SoftEmitOK g3.g k s)
    (hD : ∀ k s k' s', HoonMap.get g3.soft k = some s → HoonMap.get g3.soft k' = some s' → k ≠ k' →
      SoftDisj (k, s) (k', s')) :
    ∃ g3', softDone softEmit tapS g3 = some g3' := by
  have P := runOK_runLCS2 env snd nm Option.none _ _ _ _ _ h1 rg_gen0
    ⟨trivial, (fun _ _ e => by cases e), (fun x hx => False.elim hx), softI_empty _, fun x hp => absurd hp (pl_empty x)⟩
  have q2 := (kdl_qm_needOrd ord).q _ _ _ h2
  obtain ⟨R2, -⟩ := rg_quiet (T := fun _ => True) P.rg q2
  have H2 : SoftMapOK (⟨g2, g1.soft⟩ : GenSf Map).g (⟨g2, g1.soft⟩ : GenSf Map).soft := P.soft.ok.quiet P.rg q2
  have q3 := (qs_coerceLazyLS nedF less _ _).q _ _ _ h3
  obtain ⟨R3, -⟩ := rg_quiet (T := fun _ => True) R2 q3
  obtain ⟨u', g3x, e3, u23⟩ := coerceFin_ret hpre hC h1 h2 less hcov
  rw [h3] at e3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e3)
  obtain ⟨x, g1', e, π', w, -, -, -⟩ := runLCS2_ret (S := S) (Map := Map) env snd nm Option.none hpre hC (fun o => o)
    CGoalL.done [] (GenSf.ofGen gen0) gen0_drop gen0_below bgx_gen0 trivial (softHeads_ofGen gen0)
  rw [h1] at e
  cases e
  have B1 : BG g1.g := w.1.gr bg_gen0
  have X1 : GX g1.g := w.1.gx bg_gen0 gx_gen0
  obtain ⟨o12, -⟩ := needOrdAllocRegs_ge ord g1.g nedF g2 h2
  have u13 := (OnlyRe.up o12).trans u23
  have B3 := u13.gr B1
  exact softDone_some hT hN R3 (gi_of R3.drop B3 (u13.gx B1 X1)
    (fun k b hk j hj => Nat.ne_of_gt ((B3.blk k b hk).2.2.2 j hj).1)) (SoftMapOK.coerce h3 R2 H2) hE hD

#check @softDone_fin
#print axioms softDone_fin

/-- `SoftEntG` reads no `req`: it passes to an entry with the same bare entry (`softBare`). -/
theorem softBare_eq {e e' : SoftCall} (hb : softBare e' = softBare e) : e' = { e with req := e'.req } := by
  cases e; cases e'
  simp only [softBare, SoftCall.mk.injEq, and_true] at hb
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hb
  rfl

theorem SoftEntG.bare {g : Gen Map} {k : Nat} {e e' : SoftCall} (hb : softBare e' = softBare e)
    (E : SoftEntG g k e) : SoftEntG g k e' := by
  rw [softBare_eq hb]; exact E.withReq _

/-- The labels of an entry are those of its bare entry. -/
theorem softLab_bare {e e' : SoftCall} (hb : softBare e' = softBare e) {x : Nat} (h : SoftLab e' x) : SoftLab e x := by
  rw [softBare_eq hb] at h; exact h

/-- **`SoftEntG` at every entry where `+soft-done` starts** (tracks W19, W20): at the finish's state
(after the `%done` run, `+need-ord-alloc-regs`, `+coerce-lazy` with `CovNode`), in `%run` mode, every
entry of the soft map has `SoftEntG`: its key a block, `kin ≤ 2`, at kin 0 its `out` a block, its
head and `last` untagged `%hop`s with no parameters and no arguments, and at kin 2 the prologue and
the epilogue of their shapes (the fields `drop`, `key`, `head`, `kin`, `out`, `plain`, `epil` of
`SoftEmitOK`, and `last` but its empty body, `softEmitOK_of`).  The run's invariant `SoftHeads` at
its answer, along the frame of `+need-ord-alloc-regs` and `+coerce-lazy`, whose soft steps change
only `req` (`kcs_coerceLazyLS`). -/
theorem softEnt_fin {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    (hpre : RunPre env snd true Option.none nm) (hC : SoftCases env nm)
    {nex : NextL S} {g1 : GenSf Map} {nedF : Need} {g2 : Gen Map} {u : Unit} {g3 : GenSf Map}
    (h1 : runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1))
    (h2 : (needOrdAllocRegs ord : CM Map Need) g1.g = some (nedF, g2))
    (hcov : Nodes (fun _ s => CovNode Map nedF less s) 0 nex.laz)
    (h3 : coerceLazyLS nedF less nex.th.there nex.laz (⟨g2, g1.soft⟩ : GenSf Map) = some (u, g3)) :
    g3.g.drop = false ∧ (∀ k s, HoonMap.get g3.soft k = some s → SoftEntG g3.g k s) ∧
      (∀ k s k' s', HoonMap.get g3.soft k = some s → HoonMap.get g3.soft k' = some s' → k ≠ k' →
        SoftDisj (k, s) (k', s')) ∧ SoftRegApart (fun _ => False) g3.g g3.soft := by
  obtain ⟨x, g1', e, π', -, d1, n1, hok, -⟩ := runLCS2_ret (S := S) (Map := Map) env snd nm Option.none hpre hC
    (fun o => o) CGoalL.done [] (GenSf.ofGen gen0) gen0_drop gen0_below bgx_gen0 trivial (softHeads_ofGen gen0)
  rw [h1] at e
  cases e
  obtain ⟨o12, -⟩ := needOrdAllocRegs_ge ord g1.g nedF g2 h2
  obtain ⟨u', g3x, e3, u23⟩ := coerceFin_ret hpre hC h1 h2 less hcov
  rw [h3] at e3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e3)
  have u13 := (OnlyRe.up o12).trans u23
  have A := (kcs_coerceLazyLS (keptI_softAs g1.soft) nedF less nex.th.there nex.laz).keep _ u g3 h3 (fun k => rfl)
  -- every entry of the finish's map is one of the run's, but for `req`
  have B : ∀ k s', HoonMap.get g3.soft k = some s' → ∃ c, HoonMap.get g1.soft k = some c ∧ softBare s' = softBare c :=
    fun k s' hs' => by
      have hk := A k
      rw [hs'] at hk
      cases hs : HoonMap.get g1.soft k with
      | none => rw [hs] at hk; cases hk
      | some c => rw [hs] at hk; exact ⟨c, rfl, Option.some.inj hk⟩
  refine ⟨u13.drop.trans d1, fun k s' hs' => ?_, fun k s k' s' hs hs' hk x hx hx' => ?_, ?_⟩
  · obtain ⟨c, hc, hb⟩ := B k s' hs'
    -- (track W27c) `last` keeps its empty body: it is not the run's entry (`SoftEntG.into`)
    exact ((hok.2 k c hc).1.up u13.fr (fun _ _ => id) (frB_fin n1 h2 h3)
      ((hok.2 k c hc).1.into.ne (runLCS2_done_noInto hpre hC h1))
      (fun h0 => ((hok.2 k c hc).1.intoP h0).ne (runLCS2_done_noInto hpre hC h1)) hok.bg).bare hb
  · obtain ⟨c, hc, hb⟩ := B k s hs
    obtain ⟨c', hc', hb'⟩ := B k' s' hs'
    exact hok.3 k c k' c' hc hc' hk x (softLab_bare hb hx) (softLab_bare hb' hx')
  · -- (track W28f) the run's `SoftRegApart`, along the frame; the entries keep their labels
    have R := hok.apart.up u13.fr hok.bg (fun k c e _ => (hok.2 k c e).1.hf) fun k c e => (hok.2 k c e).1.lt
    intro k s k' s' hs hs' hk hP y p hy
    obtain ⟨c, hc, hb⟩ := B k s hs
    obtain ⟨c', hc', hb'⟩ := B k' s' hs'
    rw [softBare_eq hb] at p
    rw [softBare_eq hb'] at hy
    exact R k c k' c' hc hc' hk hP y p hy

#check @softEnt_fin
#print axioms softEnt_fin

/-- **`plain` hops to `out` where `+soft-done` starts** (track W22, the field C3 asks for `SoftDoneDP`,
EXECUTED by `checks/Ska/DownParSoftCheck.lean`): at every soft call of kind `%call` or `%mean`, the
block `plain` ends in a `%hop` to `out` passing nothing (`SoftEntP.plain`, kept by the run and the
frame of `+need-ord-alloc-regs` and `+coerce-lazy`). -/
theorem softPlain_fin {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    (hpre : RunPre env snd true Option.none nm) (hC : SoftCases env nm)
    {nex : NextL S} {g1 : GenSf Map} {nedF : Need} {g2 : Gen Map} {u : Unit} {g3 : GenSf Map}
    (h1 : runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1))
    (h2 : (needOrdAllocRegs ord : CM Map Need) g1.g = some (nedF, g2))
    (hcov : Nodes (fun _ s => CovNode Map nedF less s) 0 nex.laz)
    (h3 : coerceLazyLS nedF less nex.th.there nex.laz (⟨g2, g1.soft⟩ : GenSf Map) = some (u, g3)) :
    ∀ o s, HoonMap.get g3.soft o = some s → s.kin = 0 ∨ s.kin = 2 →
      ∃ b, HoonMap.get g3.g.blocks s.plain = some b ∧ b.fin = Termin.hop ⟨[], s.out⟩ := by
  intro o s hs hk
  obtain ⟨-, b, t, eb, -, fb, rfl⟩ := ((softEnt_fin hpre hC h1 h2 hcov h3).2.1 o s hs).plain hk
  exact ⟨b, eb, fb⟩

#check @softPlain_fin
#print axioms softPlain_fin

/-- **What the answer of `+soft-done` still asks at an entry** (track W20): the fields of
`SoftEmitOK` that `SoftEntG` does not give, but the needs of `req` below `re` (a theorem at the
finish, `Compiler.reqNB_fin`) and (track W21) the source registers of `req` below `re` (a theorem
at the finish, `softSrc_fin`): the body of `last` is empty, `CutOK`.  Track W22: the sock is not void
is `SoftEntP.less` (from `SoftCases`), and `CutOK` follows from it and `ReqCut` (`cutOK_of`).  Track
W23: of `ReqCut` only its first half `ReqTop`; the needs `OrdAlloc` are a theorem at the finish
(`Compiler.reqOA_fin`).  Track W25: `ReqTop` is a theorem at the finish (`softTop_fin`, the run's
`SoftHeads.top`): what is left is the empty body of `last`.  Track W27c: a theorem too
(`softRest_of_run`). -/
def SoftRest (g : Gen Map) (c : SoftCall) : Prop :=
  ∀ b, HoonMap.get g.blocks c.last = some b → b.body = []

/-- **`SoftRest` at the end of the `%done` run** (track W26: from two facts of the run; track W27: the
second is a theorem, `last` is not the run's entry, since some block leads to `last`, `SoftEntG.into`,
and none to the entry, `runLCS2_done_noInto`; track W27c: the first too, `last`'s empty body where
the `%done` run ends is `SoftEntG.lastNil`, kept by the body frame of every step).  `+need-ord-alloc-regs` and `+coerce-lazy` keep the empty
body (`emptyBody_fin`: `+coerce-lazy` writes at the entry and at the tree's tagged entries only), and
every entry where `+soft-done` starts is one of the run's but for `req` (`kcs_coerceLazyLS`), so with
the same `last`, untagged, a block below the counter (`SoftEntG.last`, `SoftEntP.lt`). -/
theorem softRest_of_run {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    (hpre : RunPre env snd true Option.none nm) (hC : SoftCases env nm)
    {nex : NextL S} {g1 : GenSf Map} {nedF : Need} {g2 : Gen Map} {u : Unit} {g3 : GenSf Map}
    (h1 : runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1))
    (h2 : (needOrdAllocRegs ord : CM Map Need) g1.g = some (nedF, g2))
    (h3 : coerceLazyLS nedF less nex.th.there nex.laz (⟨g2, g1.soft⟩ : GenSf Map) = some (u, g3)) :
    ∀ k s, HoonMap.get g3.soft k = some s → SoftRest g3.g s := by
  obtain ⟨x, g1', e, π', -, -, n1, hok, -⟩ := runLCS2_ret (S := S) (Map := Map) env snd nm Option.none hpre hC
    (fun o => o) CGoalL.done [] (GenSf.ofGen gen0) gen0_drop gen0_below bgx_gen0 trivial (softHeads_ofGen gen0)
  rw [h1] at e
  cases e
  have A := (kcs_coerceLazyLS (keptI_softAs g1.soft) nedF less nex.th.there nex.laz).keep _ u g3 h3 (fun k => rfl)
  intro k s hs
  have hk := A k
  rw [hs] at hk
  cases hc : HoonMap.get g1.soft k with
  | none => rw [hc] at hk; cases hk
  | some c =>
    rw [hc] at hk
    have hl : s.last = c.last := by rw [softBare_eq (Option.some.inj hk)]
    have E := (hok.2 k c hc).1
    obtain ⟨hT, b0, t0, e0, -⟩ := E.last
    intro b eb
    rw [hl] at eb
    exact emptyBody_fin n1 h2 h3 (E.into.ne (runLCS2_done_noInto hpre hC h1)) (E.lt _ (Or.inr (Or.inl rfl))) hT
      (by unfold HasB; rw [e0]; rfl)
      E.lastNil b eb

#check @softRest_of_run
#print axioms softRest_of_run

/-- **`SoftEmitOK` from `SoftEntG`, `SoftRest` and the sources and needs of `req` below `re`**
(track W20; track W21: the sources apart from `SoftRest`; track W23: the needs `OrdAlloc` apart; track
W25: each source off its need apart). -/
theorem softEmitOK_of {g : Gen Map} {k : Nat} {c : SoftCall} (hd : g.drop = false) (E : SoftEntG g k c)
    (R : SoftRest g c) (hs : ∀ p ∈ c.req, p.1 < g.re) (hn : ∀ p ∈ c.req, NB g.re p.2)
    (ha : ∀ p ∈ c.req, OrdAlloc (needToOrd p.2)) (ht : ∀ p ∈ c.req, ¬ NMem p.2 p.1) : SoftEmitOK g k c := by
  obtain ⟨-, bh, th, eh, ph, fh, ah⟩ := E.head
  obtain ⟨-, bl, tl, el, pl, fl, al⟩ := E.last
  refine ⟨hd, E.key, ⟨E.lt _ (Or.inl rfl), bh, th, eh, ph, fh, ah⟩,
    ⟨E.lt _ (Or.inr (Or.inl rfl)), bl, tl, el, pl, R bl el, fl, al⟩, E.kin, E.out, fun e => ?_, fun e => ?_,
    E.less, fun p hp => ⟨hs p hp, hn p hp⟩, cutOK_of E.less fun p hp => ⟨topNe_of_not_mem (ht p hp), ha p hp⟩⟩
  · obtain ⟨-, b, t, eb, pb, fb, rfl⟩ := E.plain (Or.inr e)
    exact ⟨E.lt _ (Or.inr (Or.inr (Or.inl rfl))), b, _, eb, pb, fb, rfl⟩
  · obtain ⟨a, body, ha, n1, -, b, t, eb, pb, fb, -⟩ := E.epil e
    exact ⟨a, body, ha, E.lt a (Or.inr (Or.inr (Or.inr ⟨body, ha⟩))), n1, (E.aux a body ha).1,
      (E.aux a body ha).2, b, t, eb, pb, fb⟩

/-- **`+soft-done` answers at the finish from `SoftRest` at every entry** (track W20):
`softDone_fin`, its `SoftEmitOK` from `softEnt_fin` and `SoftRest` (track W21: and the sources of
`req` below `re`, `softSrc_fin`; track W25: each source off its need, `softTop_fin`), `SoftDisj` from
`softEnt_fin` (the run's invariant `SoftHeads.disj`: every soft label is a fresh `+emit`). -/
theorem softDone_rest {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    {tapS : Map SoftCall → List (Nat × SoftCall)}
    (hT : ∀ m x, x ∈ tapS m → HoonMap.get m x.1 = some x.2) (hN : ∀ m, ((tapS m).map Prod.fst).Nodup)
    (hpre : RunPre env snd true Option.none nm) (hC : SoftCases env nm)
    {nex : NextL S} {g1 : GenSf Map} {nedF : Need} {g2 : Gen Map} {u : Unit} {g3 : GenSf Map}
    (h1 : runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1))
    (h2 : (needOrdAllocRegs ord : CM Map Need) g1.g = some (nedF, g2))
    (hcov : Nodes (fun _ s => CovNode Map nedF less s) 0 nex.laz)
    (h3 : coerceLazyLS nedF less nex.th.there nex.laz (⟨g2, g1.soft⟩ : GenSf Map) = some (u, g3))
    (hR : ∀ k s, HoonMap.get g3.soft k = some s → SoftRest g3.g s)
    (hn : ∀ k s, HoonMap.get g3.soft k = some s → ∀ p ∈ s.req, NB g3.g.re p.2)
    (ha : ∀ k s, HoonMap.get g3.soft k = some s → ∀ p ∈ s.req, OrdAlloc (needToOrd p.2)) :
    ∃ g3', softDone softEmit tapS g3 = some g3' := by
  obtain ⟨d3, E, D, -⟩ := softEnt_fin hpre hC h1 h2 hcov h3
  exact softDone_fin hT hN hpre hC h1 h2 hcov h3
    (fun k s hs => softEmitOK_of d3 (E k s hs) (hR k s hs) (softSrc_fin hpre hC h1 h2 h3 k s hs) (hn k s hs) (ha k s hs)
      (softTop_fin hpre hC h1 h2 h3 k s hs)) D

#check @ReqTop
#check @SoftRest
#check @softEmitOK_of
#check @softDone_rest
#print axioms softDone_rest

end Comp
end SkaModel
end Formalization
