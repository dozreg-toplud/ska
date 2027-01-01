import proofs.Total.SccOfSpec

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `inl.cache` in the state of the instance

The Hoon's `+inlined` (3630 to 3720) reads `inl.cache` first (3639) and writes the nomm it makes (3645).  The
instance has the cache in its state (`CRX.inl`, `InstanceX.lean`): `tabX` reads it first, `inlWrite` writes it.

What the cache holds was computed by an EARLIER poke, on a smaller code table.  The invariant `InlInv` says it is
what the model of `+inlined` computes NOW: for every function `sc` that gives each bell the `~(tap in s)` of its
class (`SccT`; there is one such function, `sccT_unique`), the entry of a bell is `inlinedM` of it on the table of
the state, at the depth "number of bells of the code table".

* `inlWalk_mono`, `inlinedM_mono`, `withInl_const` (moved here from `InstanceXRet.lean`);
* `inlWalk_congr`, `inlinedM_congr`: `+inlined` is one nomm on two tables that agree at the bells it visits;
* **`inlInv_scan`**: the scan keeps `InlInv` (the table grows and keeps its old entries whole; a class of old
  bells does not move, (CALLS-IN));
* **`tabX_eq`**: under `InlInv` the table that reads the cache is the table that computes (`tabX0`): every theorem
  about the driver on `tabX0` holds of the instance;
* **`inlInv_write`**: `inlWrite` keeps `InlInv`.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-! ## `+inlined` at a depth past the rank -/

theorem inlWalk_mono (T : Drv.Tab) (S : Bell → List Bell × List Bell) {rec rec' : Bell → Option Nomm}
    (hr : ∀ c m, rec c = some m → rec' c = some m) :
    ∀ (nm r : Nomm), inlWalk T S rec nm = some r → inlWalk T S rec' nm = some r := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro r h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
    obtain ⟨a, ha, d, hd, rfl⟩ := h
    exact ⟨a, ihp a ha, d, ihq d hd, rfl⟩
  | n0 a => exact fun r h => h
  | n1 x => exact fun r h => h
  | n2 p q info ihp ihq =>
    intro r h
    simp only [inlWalk, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨p', hp, q', hq, h⟩ := h
    refine ⟨p', ihp p' hp, q', ihq q' hq, ?_⟩
    cases info with
    | none => exact h
    | some ck =>
      obtain ⟨c, k⟩ := ck
      dsimp only at h ⊢
      split at h
      · rename_i ht
        rw [ite_eq_left ht]
        obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [hr c m hm]
        rfl
      · rename_i ht
        rw [ite_eq_right ht]
        exact h
  | n3 p ih =>
    intro r h
    simp only [inlWalk, Option.map_eq_some_iff] at h ⊢
    obtain ⟨a, ha, rfl⟩ := h
    exact ⟨a, ih a ha, rfl⟩
  | n4 p ih =>
    intro r h
    simp only [inlWalk, Option.map_eq_some_iff] at h ⊢
    obtain ⟨a, ha, rfl⟩ := h
    exact ⟨a, ih a ha, rfl⟩
  | n5 p q ihp ihq =>
    intro r h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
    obtain ⟨a, ha, d, hd, rfl⟩ := h
    exact ⟨a, ihp a ha, d, ihq d hd, rfl⟩
  | n6 p q r ihp ihq ihr =>
    intro r' h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
    obtain ⟨a, ha, d, hd, e, he, rfl⟩ := h
    exact ⟨a, ihp a ha, d, ihq d hd, e, ihr e he, rfl⟩
  | n7 p q ihp ihq =>
    intro r h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
    obtain ⟨a, ha, d, hd, rfl⟩ := h
    exact ⟨a, ihp a ha, d, ihq d hd, rfl⟩
  | n10 ax v q ihv ihq =>
    intro r h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
    obtain ⟨a, ha, d, hd, rfl⟩ := h
    exact ⟨a, ihv a ha, d, ihq d hd, rfl⟩
  | n11s tag q body ih =>
    intro r h
    simp only [inlWalk, Option.map_eq_some_iff] at h ⊢
    obtain ⟨a, ha, rfl⟩ := h
    exact ⟨a, ih a ha, rfl⟩
  | n11d tag h q body ihh ihq =>
    intro r h'
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h' ⊢
    obtain ⟨a, ha, d, hd, rfl⟩ := h'
    exact ⟨a, ihh a ha, d, ihq d hd, rfl⟩
  | n12 p q ihp ihq =>
    intro r h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
    obtain ⟨a, ha, d, hd, rfl⟩ := h
    exact ⟨a, ihp a ha, d, ihq d hd, rfl⟩
  | mean p b q body key ihp ihq =>
    intro r h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
    obtain ⟨a, ha, d, hd, rfl⟩ := h
    exact ⟨a, ihp a ha, d, ihq d hd, rfl⟩

/-- **More depth does not move `+inlined`.** -/
theorem inlinedM_mono (T : Drv.Tab) (S : Bell → List Bell × List Bell) :
    ∀ (n k : Nat) (b : Bell) (r : Nomm), inlinedM T S n b = some r → inlinedM T S (n + k) b = some r
  | 0, _, _, _, h => by cases h
  | n + 1, k, b, r, h => by
    rw [Nat.add_right_comm]
    simp only [inlinedM, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨m, hm, hw⟩ := h
    exact ⟨m, hm, inlWalk_mono T S (fun c m' hc => inlinedM_mono T S n k c m' hc) m r hw⟩

theorem rkOf_le (code : M Bell (VarEntry M)) (b : Bell) : rkOf code b ≤ (Treap.tap code).length := by
  unfold rkOf
  exact List.length_filter_le _ _

/-- **The table at a constant depth past the ranks is the table at the rank.** -/
theorem withInl_const {lib : Lib} {L : LongB M} (hI : InvB lib L) (hcov : CallsCover L.code)
    {scc : Bell → List Bell} (hs : SccIs L.code scc) (fl : Bell → Option Bool) (cole : Bell → Option Ring)
    {N : Nat} (hN : (Treap.tap L.code).length ≤ N) :
    withInl (scanTab L fl cole held) (sccOrd (scanTab L fl cole held) scc) (fun _ => N) =
      withInl (scanTab L fl cole held) (sccOrd (scanTab L fl cole held) scc) (rkOf L.code) := by
  have hi : InlOK (scanTab L fl cole held) (sccOrd (scanTab L fl cole held) scc) :=
    { cls := fun b k hk => sccIs_cls hs b k hk
      self := by
        intro b m hb hin
        have hb' : (Treap.get L.code b).map (·.nomm) = some m := hb
        obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hb'
        show b ∈ ((Treap.get L.code b).map fun e => (Treap.tap e.calls).map Prod.fst).getD []
        rw [he]
        exact (mem_tap_keys e.calls b).mpr (scan_self hcov b e he hin)
      closed := scan_closed hI }
  have key : ∀ b, inlinedM (scanTab L fl cole held) (sccOrd (scanTab L fl cole held) scc) (N + 1) b =
      inlinedM (scanTab L fl cole held) (sccOrd (scanTab L fl cole held) scc) (rkOf L.code b + 1) b := by
    intro b
    cases hc : (scanTab L fl cole held).code b with
    | none => simp [inlinedM, hc]
    | some m =>
      obtain ⟨r, hr, -⟩ := inlinedM_ret (rk := rkOf L.code) (scan_a10 hI) (fun b => sccIs_self hs b)
        (downU_scan hcov hs fl cole) hi (rkOf L.code b + 1) b ⟨m, hc⟩ (Nat.lt_succ_self _)
      have hle := rkOf_le L.code b
      have e : N + 1 = (rkOf L.code b + 1) + (N - rkOf L.code b) := by omega
      rw [hr, e]
      exact inlinedM_mono _ _ _ _ _ _ hr
  unfold withInl
  congr 1
  funext b
  exact key b

/-! ## `+inlined` on two tables that agree where it looks -/

theorem inlWalk_congr {T T' : Drv.Tab} {S S' : Bell → List Bell × List Bell} {rec rec' : Bell → Option Nomm} :
    ∀ nm : Nomm, (∀ c, c ∈ infoB nm → inlCand T' S' c = inlCand T S c ∧ rec' c = rec c) →
      inlWalk T' S' rec' nm = inlWalk T S rec nm := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro h
    simp only [inlWalk]
    rw [ihp (fun c hc => h c (List.mem_append_left _ hc)), ihq (fun c hc => h c (List.mem_append_right _ hc))]
  | n0 a => intro _; rfl
  | n1 x => intro _; rfl
  | n2 p q info ihp ihq =>
    intro h
    cases info with
    | none =>
      simp only [inlWalk]
      rw [ihp (fun c hc => h c (List.mem_append_left _ hc)), ihq (fun c hc => h c (List.mem_append_right _ hc))]
    | some ck =>
      obtain ⟨c, k, a⟩ := ck
      have hp := ihp (fun c' hc => h c' (List.mem_cons_of_mem _ (List.mem_append_left _ hc)))
      have hq := ihq (fun c' hc => h c' (List.mem_cons_of_mem _ (List.mem_append_right _ hc)))
      obtain ⟨h1, h2⟩ := h c List.mem_cons_self
      have ht : inlTry T' S' q c k = inlTry T S q c k := by
        unfold inlTry
        rw [h1]
      simp only [inlWalk]
      rw [hp, hq, ht, h2]
  | n3 p ih => intro h; simp only [inlWalk]; rw [ih h]
  | n4 p ih => intro h; simp only [inlWalk]; rw [ih h]
  | n5 p q ihp ihq =>
    intro h
    simp only [inlWalk]
    rw [ihp (fun c hc => h c (List.mem_append_left _ hc)), ihq (fun c hc => h c (List.mem_append_right _ hc))]
  | n6 p q r ihp ihq ihr =>
    intro h
    simp only [inlWalk]
    rw [ihp (fun c hc => h c (List.mem_append_left _ hc)),
      ihq (fun c hc => h c (List.mem_append_right _ (List.mem_append_left _ hc))),
      ihr (fun c hc => h c (List.mem_append_right _ (List.mem_append_right _ hc)))]
  | n7 p q ihp ihq =>
    intro h
    simp only [inlWalk]
    rw [ihp (fun c hc => h c (List.mem_append_left _ hc)), ihq (fun c hc => h c (List.mem_append_right _ hc))]
  | n10 ax v q ihv ihq =>
    intro h
    simp only [inlWalk]
    rw [ihv (fun c hc => h c (List.mem_append_left _ hc)), ihq (fun c hc => h c (List.mem_append_right _ hc))]
  | n11s tag q body ih => intro h; simp only [inlWalk]; rw [ih h]
  | n11d tag hh q body ihh ihq =>
    intro h
    simp only [inlWalk]
    rw [ihh (fun c hc => h c (List.mem_append_left _ hc)), ihq (fun c hc => h c (List.mem_append_right _ hc))]
  | n12 p q ihp ihq =>
    intro h
    simp only [inlWalk]
    rw [ihp (fun c hc => h c (List.mem_append_left _ hc)), ihq (fun c hc => h c (List.mem_append_right _ hc))]
  | mean p b q body key ihp ihq =>
    intro h
    simp only [inlWalk]
    rw [ihp (fun c hc => h c (List.mem_append_left _ hc)), ihq (fun c hc => h c (List.mem_append_right _ hc))]

/-- **`+inlined` is one nomm on two tables that agree at the bells it visits**: `K` holds of the bells it visits
(closed under the direct callees of the code), the code is one at them, and `inlCand` is one at them. -/
theorem inlinedM_congr {T T' : Drv.Tab} {S S' : Bell → List Bell × List Bell} (K : Bell → Prop)
    (hcl : ∀ b m, K b → T.code b = some m → ∀ c, c ∈ infoB m → K c)
    (hcode : ∀ b, K b → T'.code b = T.code b)
    (hcand : ∀ c, K c → inlCand T' S' c = inlCand T S c) :
    ∀ (n : Nat) (b : Bell), K b → inlinedM T' S' n b = inlinedM T S n b
  | 0, _, _ => rfl
  | n + 1, b, hb => by
    simp only [inlinedM]
    rw [hcode b hb]
    cases hm : T.code b with
    | none => rfl
    | some m =>
      simp only [Option.bind_some]
      exact inlWalk_congr m (fun c hc =>
        ⟨hcand c (hcl b m hb hm c hc), inlinedM_congr K hcl hcode hcand n c (hcl b m hb hm c hc)⟩)

/-! ## The invariant of `inl.cache` -/

/-- **The invariant of `inl.cache`**: an entry is what the model of `+inlined` computes on the table of the state,
at the depth "number of bells of the code table", with the SCC of every bell the `~(tap in s)` of its class. -/
def InlInv (L : LongB M) (j : JX M R) (inl : M Bell Nomm) : Prop :=
  ∀ sc, SccT L.code sc → ∀ b n, Treap.get inl b = some n →
    inlinedM (tab0X L j) (sccOrd (tab0X L j) sc) ((Treap.tap L.code).length + 1) b = some n

theorem inlInv_empty (L : LongB M) (j : JX M R) : InlInv L j (Treap.empty : M Bell Nomm) :=
  fun sc _ b n h => by simp [Treap.get_empty] at h

/-- **Under `InlInv` the table that reads `inl.cache` first is the table that computes.** -/
theorem tabX_eq {fS : SccFuel M} {L : LongB M} {j : JX M R} {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit}
    {inl : M Bell Nomm} (hi : InlInv L j inl) (hT : SccT L.code (sccX fS L sccs scc)) :
    tabX fS L j sccs scc inl = tabX0 fS L j sccs scc := by
  have e : (fun b => (Treap.get inl b).or ((tabX0 fS L j sccs scc).inl b)) = (tabX0 fS L j sccs scc).inl := by
    funext b
    cases hg : Treap.get inl b with
    | none => rfl
    | some n =>
      have := hi _ hT b n hg
      exact this.symm
  unfold tabX
  rw [e]

theorem get_foldl_inlPut (T : Drv.Tab) : ∀ (l : List Bell) (acc : M Bell Nomm) (b : Bell) (n : Nomm),
    Treap.get (l.foldl (inlPut T) acc) b = some n → Treap.get acc b = some n ∨ T.inl b = some n
  | [], _, _, _, h => Or.inl h
  | x :: l, acc, b, n, h => by
    rcases get_foldl_inlPut T l (inlPut T acc x) b n h with h1 | h1
    · cases hx : T.inl x with
      | none =>
        simp only [inlPut, hx] at h1
        exact Or.inl h1
      | some v =>
        simp only [inlPut, hx, Treap.get_put] at h1
        by_cases e : b = x
        · subst e
          rw [ite_eq_left rfl] at h1
          exact Or.inr (hx.trans h1)
        · rw [ite_eq_right e] at h1
          exact Or.inl h1
    · exact Or.inr h1

/-- A fold of steps that write only entries of the table writes only entries of the table. -/
theorem get_foldl_step (T : Drv.Tab) {f : M Bell Nomm → Bell → M Bell Nomm}
    (hf : ∀ (acc : M Bell Nomm) (x b : Bell) (n : Nomm), Treap.get (f acc x) b = some n →
      Treap.get acc b = some n ∨ T.inl b = some n) :
    ∀ (l : List Bell) (acc : M Bell Nomm) (b : Bell) (n : Nomm),
      Treap.get (l.foldl f acc) b = some n → Treap.get acc b = some n ∨ T.inl b = some n
  | [], _, _, _, h => Or.inl h
  | x :: l, acc, b, n, h => by
    rcases get_foldl_step T hf l (f acc x) b n h with h1 | h1
    · exact hf acc x b n h1
    · exact Or.inr h1

/-- **An entry behind `inlEnter` was there before or is the table's.** -/
theorem get_inlEnter (T : Drv.Tab) (S : Bell → List Bell × List Bell) :
    ∀ (k : Nat) (acc : M Bell Nomm) (x b : Bell) (n : Nomm),
      Treap.get (inlEnter T S k acc x) b = some n → Treap.get acc b = some n ∨ T.inl b = some n
  | 0, _, _, _, _, h => Or.inl h
  | k + 1, acc, x, b, n, h => by
    rw [inlEnter] at h
    split at h
    · exact Or.inl h
    · rcases get_foldl_inlPut T [x] _ b n h with h1 | h1
      · cases hc : T.code x with
        | none =>
          rw [hc] at h1
          exact Or.inl h1
        | some nm =>
          rw [hc] at h1
          exact get_foldl_step T (get_inlEnter T S k) _ acc b n h1
      · exact Or.inr h1

/-- **`inlWrite` keeps `InlInv`**: the entries it writes are those of the table. -/
theorem inlInv_write {fS : SccFuel M} {L : LongB M} {j : JX M R} {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit}
    {inl : M Bell Nomm} (hi : InlInv L j inl) (hT : SccT L.code (sccX fS L sccs scc))
    (S : Bell → List Bell × List Bell) (n : Nat) (bs : List Bell) :
    InlInv L j (inlWrite (tabX fS L j sccs scc inl) S n bs inl) := by
  intro sc hsc b nm hg
  unfold inlWrite at hg
  rcases get_foldl_step _ (get_inlEnter _ S n) _ _ _ _ hg with h | h
  · exact hi sc hsc b nm h
  · rw [tabX_eq hi hT] at h
    rw [sccT_unique hsc hT]
    exact h

/-! ## The scan keeps `InlInv` -/

/-- **The scan keeps `InlInv`**: the code table grows and keeps its old entries whole (`hold`), so the class of an
old bell does not move ((CALLS-IN) of the old table) and `+inlined` of an old bell visits old bells only. -/
theorem inlInv_scan {lib : Lib} {L L' : LongB M} {j j' : JX M R} {inl : M Bell Nomm} (hB : InvB lib L)
    (hin : CallsIn L.code) (hB' : InvB lib L') (hcov' : CallsCover L'.code)
    (hold : ∀ b e, Treap.get L.code b = some e → Treap.get L'.code b = some e)
    (hi : InlInv L j inl) : InlInv L' j' inl := by
  intro sc' hsc' b n hg
  -- reachability from an old bell is the old one
  have hup : ∀ a c, CReach L.code a c → CReach L'.code a c := by
    intro a c h
    induction h with
    | refl => exact CReach.refl _
    | step e _ ih => exact CReach.step ⟨e.choose, hold _ _ e.choose_spec.1, e.choose_spec.2⟩ ih
  have hdn : ∀ a c, CReach L'.code a c → (Treap.get L.code a).isSome = true →
      CReach L.code a c ∧ (Treap.get L.code c).isSome = true := by
    intro a c h
    induction h with
    | refl => exact fun ha => ⟨CReach.refl _, ha⟩
    | step e _ ih =>
      intro ha
      obtain ⟨e0, he0⟩ := Option.isSome_iff_exists.mp ha
      obtain ⟨e1, he1, hc⟩ := e
      rw [hold _ e0 he0] at he1
      cases he1
      obtain ⟨e2, he2⟩ := hin _ e0 _ he0 hc
      obtain ⟨g1, g2⟩ := ih (by rw [he2]; rfl)
      exact ⟨CReach.step ⟨e0, he0, hc⟩ g1, g2⟩
  -- the class function of the old table
  have hsc : SccT L.code (fun x => if (Treap.get L.code x).isSome = true then sc' x
      else tapKeys (Treap.silt [x] : M Bell Unit)) := by
    intro x
    by_cases hx : (Treap.get L.code x).isSome = true
    · obtain ⟨t, e, ht⟩ := hsc' x
      refine ⟨t, by simp only [ite_eq_left hx]; exact e, fun y => ?_⟩
      rw [ht y]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨g1, gy⟩ := hdn _ _ h1 hx
        exact ⟨g1, (hdn _ _ h2 gy).1⟩
      · exact fun h => ⟨hup _ _ h.1, hup _ _ h.2⟩
    · refine ⟨Treap.silt [x], by simp only [ite_eq_right hx], fun y => ?_⟩
      rw [Treap.has_silt]
      constructor
      · intro hy
        rw [List.mem_singleton.mp hy]
        exact ⟨CReach.refl _, CReach.refl _⟩
      · rintro ⟨h1, -⟩
        cases h1 with
        | refl => exact List.mem_singleton.mpr rfl
        | step e _ =>
          obtain ⟨e1, he1, -⟩ := e
          rw [he1] at hx
          exact absurd rfl hx
  have h0 := hi _ hsc b n hg
  have hbK : (Treap.get L.code b).isSome = true := by
    cases hc : Treap.get L.code b with
    | some e => rfl
    | none =>
      have : (tab0X L j).code b = none := by simp [tab0X, scanTab, realOf, hc]
      simp only [inlinedM, this, Option.bind_none] at h0
      cases h0
  have hK := inlinedM_congr (T := tab0X L j) (T' := tab0X L' j')
    (S := sccOrd (tab0X L j) (fun x => if (Treap.get L.code x).isSome = true then sc' x
      else tapKeys (Treap.silt [x] : M Bell Unit)))
    (S' := sccOrd (tab0X L' j') sc') (fun x => (Treap.get L.code x).isSome = true)
    (fun x m hx hm c hc => by
      obtain ⟨m', hm'⟩ := scan_closed hB x m hm c (infoB_sub_callB m c hc)
      obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.mp hm'
      rw [he]; rfl)
    (fun x hx => by
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hx
      simp [tab0X, scanTab, realOf, he, hold x e he])
    (fun c hc => by
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hc
      simp [inlCand, tab0X, scanTab, sccOrd, he, hold c e he, hc])
    ((Treap.tap L.code).length + 1) b hbK
  rw [h0] at hK
  -- the depth
  have hs' : SccIs L'.code sc' := sccT_is hsc'
  have e1 := congrFun (congrArg Drv.Tab.inl (withInl_const hB' hcov' hs' (flagX L')
    (fun b => Treap.get j'.cole b) (held := fun b => Treap.gut j'.held b (Cape.no, Cape.no)) (Nat.le_refl (Treap.tap L'.code).length))) b
  have e2 := congrFun (congrArg Drv.Tab.inl (withInl_const hB' hcov' hs' (flagX L')
    (fun b => Treap.get j'.cole b) (held := fun b => Treap.gut j'.held b (Cape.no, Cape.no)) (Nat.le_max_right (Treap.tap L.code).length (Treap.tap L'.code).length))) b
  have e3 := inlinedM_mono (tab0X L' j') (sccOrd (tab0X L' j') sc') ((Treap.tap L.code).length + 1)
    (max (Treap.tap L.code).length (Treap.tap L'.code).length - (Treap.tap L.code).length) b n hK
  rw [show (Treap.tap L.code).length + 1 +
      (max (Treap.tap L.code).length (Treap.tap L'.code).length - (Treap.tap L.code).length) =
      max (Treap.tap L.code).length (Treap.tap L'.code).length + 1 from by omega] at e3
  show inlinedM (tab0X L' j') (sccOrd (tab0X L' j') sc') ((Treap.tap L'.code).length + 1) b = some n
  exact (e1.trans e2.symm).trans e3

end Formalization.SkaModel.Total
