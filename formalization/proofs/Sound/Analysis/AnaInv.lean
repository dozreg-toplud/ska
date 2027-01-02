import proofs.Sound.Analysis.Bridge

/-!
# The construction invariant of the state-passing analysis

What every arm of `Analysis.lean` keeps: the graph is well formed, the memo
of the poke has well-formed products, the keys of `order` are the members of
the stack, each in the graph, and the stack has no duplicates (`SInv`).  Each
arm changes the graph only by the abstract writes of `GStepR`, and leaves
alone the entries and the `order` of the functions below it on the stack
(`Keep`).  So the identity a run is about keeps its entry during its own
`fol-loop` (`hold`), the answers of `resolve` on a well-formed subject sock
have well-formed products, and `resolve` keeps the invariant (`ResOK`), which discharges the hypotheses of `run_folTopR` and
`runEnd_gStepR`.
-/

namespace Formalization
namespace SkaModel
namespace Ana

open Nock

variable {M : Type → Type → Type} [Treap M] {R : Type} {cx : RunCtx} {kok : Cape}

/-! ## Maps and sets -/

namespace Treap

theorem get_ins {κ : Type} [DecidableEq κ] [TKey κ] (s : M κ Unit) (k k' : κ) :
    get (ins s k) k' = if k' = k then some () else get s k' := get_put _ _ _ _

theorem has_iff {κ ν : Type} [DecidableEq κ] [TKey κ] (m : M κ ν) (k : κ) : has m k = true ↔ ∃ v, get m k = some v := by
  unfold has; cases get m k <;> simp

theorem has_ins {κ : Type} [DecidableEq κ] [TKey κ] (s : M κ Unit) (k k' : κ) :
    has (ins s k) k' = true ↔ k' = k ∨ has s k' = true := by
  simp only [has_iff, get_ins]
  split <;> simp_all

theorem has_silt_aux {κ : Type} [DecidableEq κ] [TKey κ] : ∀ (l : List κ) (s : M κ Unit) (k : κ),
    has (l.foldl ins s) k = true ↔ k ∈ l ∨ has s k = true
  | [], s, k => by simp
  | x :: l, s, k => by
    simp only [List.foldl_cons, has_silt_aux l (ins s x) k, has_ins, List.mem_cons]
    constructor
    · rintro (h | h | h)
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    · rintro ((h | h) | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)

theorem has_silt {κ : Type} [DecidableEq κ] [TKey κ] (l : List κ) (k : κ) :
    has (silt l : M κ Unit) k = true ↔ k ∈ l := by
  unfold silt
  rw [has_silt_aux]
  simp [has, get_empty]

theorem get_foldl_del {κ ν μ : Type} [DecidableEq κ] [TKey κ] : ∀ (l : List (κ × μ)) (a : M κ ν) (k : κ),
    get (l.foldl (fun s k => del s k.1) a) k = if k ∈ l.map (·.1) then none else get a k
  | [], a, k => by simp
  | x :: l, a, k => by
    simp only [List.foldl_cons, get_foldl_del l (del a x.1) k, get_del, List.map_cons, List.mem_cons]
    by_cases h1 : k ∈ l.map (·.1) <;> by_cases h2 : k = x.1 <;> simp [h1, h2]

theorem get_dif {κ ν μ : Type} [DecidableEq κ] [TKey κ] (a : M κ ν) (b : M κ μ) (k : κ) :
    get (dif a b) k = if has b k = true then none else get a k := by
  unfold dif
  rw [get_foldl_del]
  have e : (k ∈ (tap b).map (·.1)) ↔ has b k = true := by
    rw [has_iff]
    constructor
    · intro h
      obtain ⟨⟨k', v⟩, hm, rfl⟩ := List.mem_map.mp h
      exact ⟨v, (mem_tap b k' v).mp hm⟩
    · rintro ⟨v, hv⟩
      exact List.mem_map.mpr ⟨(k, v), (mem_tap b k v).mpr hv, rfl⟩
  by_cases h : has b k = true
  · rw [ite_eq_left (e.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (e.mp h')), ite_eq_right h]

end Treap

/-! ## The stack -/

theorem above_eq {id : Ident} : ∀ {stk : List Ident} {ab : List Ident}, above id stk = some ab →
    ∃ ab0 rest, ab = ab0 ++ [id] ∧ stk = ab0 ++ id :: rest ∧ id ∉ ab0
  | [], _, h => by simp [above] at h
  | i :: stk, ab, h => by
    unfold above at h
    by_cases e : id = i
    · rw [ite_eq_left e] at h
      cases h; subst e
      exact ⟨[], stk, rfl, rfl, by simp⟩
    · rw [ite_eq_right e] at h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨ab', h', rfl⟩ := h
      obtain ⟨ab0, rest, rfl, rfl, hn⟩ := above_eq h'
      exact ⟨i :: ab0, rest, rfl, rfl, by simp only [List.mem_cons, not_or]; exact ⟨e, hn⟩⟩

theorem above_of_mem {id : Ident} : ∀ {stk : List Ident}, id ∈ stk → ∃ ab, above id stk = some ab
  | [], h => by simp at h
  | i :: stk, h => by
    unfold above
    by_cases e : id = i
    · rw [ite_eq_left e]; exact ⟨_, rfl⟩
    · rw [ite_eq_right e]
      have : id ∈ stk := by simp [e] at h; exact h
      obtain ⟨ab, hab⟩ := above_of_mem this
      exact ⟨_, by rw [hab]; rfl⟩

/-! ## `+recursive-call` -/

theorem recKin_mem {mug : Noun → Nat} {g : Sock × Noun → Option Datum} {cap : Cape} {kid : Sock × Noun} {km : Nat} :
    ∀ {kin : List (Sock × Noun)} {i : Sock × Noun}, recKin mug g cap kid km kin = some (some i) →
    i ∈ kin ∧ hitTest ⟨i.1, i.2, SkaModel.gitG g i⟩ kid.1 = some true
  | [], _, h => by simp [recKin] at h
  | j :: kin, i, h => by
    unfold recKin at h
    split at h
    · obtain ⟨a, b⟩ := recKin_mem h
      exact ⟨List.mem_cons_of_mem _ a, b⟩
    · split at h
      · cases h
      · rename_i ht
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨List.mem_cons_self, ht⟩
      · obtain ⟨a, b⟩ := recKin_mem h
        exact ⟨List.mem_cons_of_mem _ a, b⟩

theorem heUp_some {test : Sock → Sock → Bool} {kith : Sock × Noun → Option (Option (Sock × Noun) × Nat)}
    {kid : Sock × Noun} : ∀ {left : Nat} {u : Option (Sock × Noun)} {j : Sock × Noun},
    heUp test kith kid left u = some j → j ≠ kid ∧ test kid.1 j.1 = true
  | _, none, _, h => by simp [heUp] at h
  | 0, some _, _, h => by simp [heUp] at h
  | left + 1, some u, j, h => by
    unfold heUp at h
    split at h
    · rename_i hc
      cases h; exact hc
    · split at h
      · cases h
      · exact heUp_some h

/-- **The function that a call is generalized with** is another function than the call, or is in progress. -/
theorem hePartner_some {test : Sock → Sock → Bool} {th : Nat} {kid : Sock × Noun} {kin : List (Sock × Noun)}
    {top : Option (Sock × Noun)} {kith : Sock × Noun → Option (Option (Sock × Noun) × Nat)} {j : Sock × Noun}
    (h : hePartner test th kid kin top kith = some j) : (j ≠ kid ∨ j ∈ kin) ∧ test kid.1 j.1 = true := by
  unfold hePartner at h
  split at h
  · rename_i u hu
    cases h
    unfold walkKith at hu
    split at hu
    · cases hu
    · split at hu
      · exact ⟨Or.inl (heUp_some hu).1, (heUp_some hu).2⟩
      · cases hu
  · split at h
    · exact ⟨Or.inr (List.mem_of_find?_eq_some h), by simpa using List.find?_some h⟩
    · cases h

/-- **The answers of `+recursive-call`.**  `%rec`: a function in progress with the formula, which passes the test.
`%he`: `+msg-sock` of the subject sock and that of another identity or of one in progress, which the subject sock
embeds. -/
theorem recursiveCall_cases {mug : Noun → Nat} {he : Sock → Sock → Bool} {th : Nat} {kid : Sock × Noun}
    {kin : List (Sock × Noun)} {g : Sock × Noun → Option Datum} {cap : Cape} {top : Option (Sock × Noun)}
    {kith : Sock × Noun → Option (Option (Sock × Noun) × Nat)} {b : Bool} {i : Sock × Noun}
    (h : recursiveCall mug he th kid kin g cap top kith = some (some (b, i))) :
    (b = true ∧ i ∈ kin ∧ hitTest ⟨i.1, i.2, SkaModel.gitG g i⟩ kid.1 = some true) ∨
    (b = false ∧ ∃ j, (j ≠ kid ∨ j ∈ kin) ∧ heTest mug he kid.1 j.1 = true ∧ msgSock kid.1 j.1 = some i.1 ∧
      i.2 = kid.2) := by
  unfold recursiveCall at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨r, hr, h⟩ := h
  cases r with
  | some j =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inl ⟨rfl, recKin_mem hr⟩
  | none =>
    simp only at h
    split at h
    · simp at h
    · rename_i u hu
      simp only [Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨m, hm, hb, rfl⟩ := h
      exact Or.inr ⟨hb.symm, u, (hePartner_some hu).1, (hePartner_some hu).2, hm, rfl⟩

/-- What `+msg-sock` keeps of its first sock alone: a property of socks with capes that the halves of a cell have
and that `+knit-fold:so` keeps. -/
theorem msgSock_keeps {P : Sock → Prop} (hd : P Sock.dunno)
    (hh : ∀ {ch ct : Cape} {d1 d2 : Noun}, P (Sock.mk (Cape.cell ch ct) (Noun.cell d1 d2)) → P (Sock.mk ch d1))
    (ht : ∀ {ch ct : Cape} {d1 d2 : Noun}, P (Sock.mk (Cape.cell ch ct) (Noun.cell d1 d2)) → P (Sock.mk ct d2))
    (hk : ∀ {a b : Sock}, P a → P b → P (So.knitFold a b)) {a b m : Sock} (hv : a ≠ Sock.void) (ha : P a)
    (hm : msgSock a b = some m) : P m := by
  have go : ∀ (k : Nat) (a b m : Sock), nsize a.data < k → a ≠ Sock.void → P a → msgSock a b = some m → P m := by
    intro k
    induction k with
    | zero => intro _ _ _ h; omega
    | succ k ih =>
    intro a b m hn hv ha hm
    unfold msgSock at hm
    split at hm
    · cases hm; exact ha
    · split at hm
      · exact absurd rfl hv
      · cases hm; exact ha
      · rename_i ah aT ad1 ad2 bh bT bd1 bd2 _
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
        obtain ⟨h, e1, t, e2, rfl⟩ := hm
        simp only [Sock.data, nsize] at hn
        exact hk (ih (Sock.mk ah ad1) _ _ (by simp only [Sock.data]; omega) (by simp) (hh ha) e1)
          (ih (Sock.mk aT ad2) _ _ (by simp only [Sock.data]; omega) (by simp) (ht ha) e2)
      · cases hm
      · cases hm; exact hd
  exact go _ a b m (Nat.lt_succ_self _) hv ha hm

theorem wf_msgSock_left {a b m : Sock} (hv : a ≠ Sock.void) (ha : WellFormed a) (hm : msgSock a b = some m) :
    WellFormed m :=
  msgSock_keeps (P := WellFormed) wf_dunno (fun h => wf_hed h) (fun h => wf_tel h) (fun h1 h2 => wf_knitFold h1 h2)
    hv ha hm

/-- **`+msg-sock` of a sock that is not `%void` is not `%void`.** -/
theorem msgSock_ne_void {a b m : Sock} (ha : a ≠ Sock.void) (hm : msgSock a b = some m) : m ≠ Sock.void :=
  msgSock_keeps (P := (· ≠ Sock.void)) (by simp [Sock.dunno]) (fun _ => by simp) (fun _ => by simp)
    (fun h1 h2 => knitFold_ne_void h1 h2) ha ha hm

/-! ## `+git:mi` -/

/-- The memo has well-formed products. -/
def MemoWF (m : Memo M) : Prop :=
  ∀ f ms s e, Treap.get m f = some ms → Treap.get ms s = some e → WellFormed e.2.prod

/-- A hit of `+git:mi` is a memo entry patched for the subject sock. -/
theorem gitLoop_hit {s : Sock} : ∀ {l : List (Sock × (Ident × FDatum M))} {i : Ident} {d : FDatum M},
    gitLoop s l = some (some (i, d)) →
    ∃ k d0, (k, (i, d0)) ∈ l ∧ Hits ⟨i.1, i.2, d0.core⟩ s ∧
      d = { d0 with prod := (patchProd d0.prod d0.map s).sock, map := (patchProd d0.prod d0.map s).src }
  | [], _, _, h => by simp [gitLoop] at h
  | (k, (i0, d0)) :: l, i, d, h => by
    unfold gitLoop at h
    split at h
    · cases h
    · rename_i ht
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨k, d0, List.mem_cons_self, testUnder_hits ht, rfl⟩
    · obtain ⟨k', d1, hm, ht, hd⟩ := gitLoop_hit h
      exact ⟨k', d1, List.mem_cons_of_mem _ hm, ht, hd⟩

theorem gitMi_hit {m : Memo M} {f : Noun} {s : Sock} {i : Ident} {d : FDatum M}
    (h : gitMi m f s = some (some (i, d))) :
    ∃ k d0, Treap.get (gutMi m f) k = some (i, d0) ∧ Hits ⟨i.1, i.2, d0.core⟩ s ∧
      d.core = patchDatum d0.core s ∧ d.prod = (patchDatum d0.core s).prod := by
  obtain ⟨k, d0, hm, ht, rfl⟩ := gitLoop_hit h
  exact ⟨k, d0, (Treap.mem_tap _ _ _).mp hm, ht, rfl, rfl⟩

theorem gitMi_wf {m : Memo M} (hm : MemoWF m) {f : Noun} {s : Sock} {i : Ident} {d : FDatum M}
    (hs : WellFormed s) (h : gitMi m f s = some (some (i, d))) : WellFormed d.prod := by
  obtain ⟨k, d0, hg, _, hc, hp⟩ := gitMi_hit h
  rw [hp]
  have hg' : Treap.get m f = some (gutMi m f) ∨ gutMi m f = Treap.empty := by
    unfold gutMi Treap.gut
    cases e : Treap.get m f <;> simp
  rcases hg' with hg' | hg'
  · exact wf_patchDatum (hm f _ k _ hg' hg) hs
  · rw [hg', Treap.get_empty] at hg; cases hg

theorem MemoWF.putMi {m : Memo M} (hm : MemoWF m) {i : Ident} {d : FDatum M} (hd : WellFormed d.prod) :
    MemoWF (putMi m i d) := by
  intro f ms s e h1 h2
  unfold Ana.putMi at h1
  rw [Treap.get_put] at h1
  split at h1
  · cases h1
    rw [Treap.get_put] at h2
    split at h2
    · cases h2; exact hd
    · unfold gutMi Treap.gut at h2
      rename_i hf _
      subst hf
      cases e' : Treap.get m i.2 with
      | none => rw [e'] at h2; simp [Treap.get_empty] at h2
      | some ms' => rw [e'] at h2; exact hm _ _ _ _ e' h2
  · exact hm _ _ _ _ h1 h2

theorem MemoWF.empty : MemoWF (Treap.empty : Memo M) := by
  intro f ms s e h; rw [Treap.get_empty] at h; cases h

/-! ## The invariant and the frame -/

/-- **The construction invariant of the state.** -/
structure SInv (st : SkaState M R) : Prop where
  g_wf : GraphWF (gCore st.g)
  done_wf : MemoWF st.done
  ord_g : ∀ i o, Treap.get st.order i = some o → ∃ d, Treap.get st.g i = some d
  ord_stk : ∀ i, (∃ o, Treap.get st.order i = some o) ↔ i ∈ st.stk
  nodup : st.stk.Nodup
  fam_stk : ∀ f, ∀ i ∈ Treap.gut st.fam f [], i ∈ st.stk ∧ i.2 = f

theorem SInv.init (env : Env R) (root : Ident) (reg : R) : SInv (SkaState.init env root reg : SkaState M R) where
  g_wf := by
    intro i d h
    simp [gCore, SkaState.init, Treap.get_empty] at h
  done_wf := MemoWF.empty
  ord_g := by intro i o h; simp [SkaState.init, Treap.get_empty] at h
  ord_stk := by intro i; simp [SkaState.init, Treap.get_empty]
  nodup := List.nodup_nil
  fam_stk := by intro f i h; simp [SkaState.init, Treap.gut, Treap.get_empty] at h

theorem SInv.mem_g {st : SkaState M R} (h : SInv st) {i : Ident} (hi : i ∈ st.stk) :
    ∃ d, Treap.get st.g i = some d := by
  obtain ⟨o, ho⟩ := (h.ord_stk i).mpr hi
  exact h.ord_g i o ho

theorem SInv.not_mem {st : SkaState M R} (h : SInv st) {i : Ident} (hg : Treap.get st.g i = none) :
    i ∉ st.stk := fun hi => by
  obtain ⟨d, hd⟩ := h.mem_g hi
  rw [hg] at hd; cases hd

theorem SInv.wf_stk {st : SkaState M R} (h : SInv st) {i : Ident} (hi : i ∈ st.stk) : WellFormed i.1 := by
  obtain ⟨d, hd⟩ := h.mem_g hi
  exact (h.g_wf i d.core (by simp [gCore, hd])).1

theorem SInv.wf_get {st : SkaState M R} (h : SInv st) {i : Ident} {d : FDatum M}
    (hd : Treap.get st.g i = some d) : WellFormed i.1 ∧ WellFormed d.prod :=
  h.g_wf i d.core (by simp [gCore, hd])

theorem SInv.wf_gitG {st : SkaState M R} (h : SInv st) (i : Ident) : WellFormed (gitG st.g i).prod := by
  unfold gitG Treap.gut
  cases e : Treap.get st.g i with
  | none => exact wf_void
  | some d => exact (h.wf_get e).2

/-- **What an arm leaves alone**: the stack `bo` stays at the bottom of the
stack with its `order`, and the graph is the same at the identities `bg`. -/
def Keep (bo : List Ident) (bg : Ident → Prop) (st st' : SkaState M R) : Prop :=
  (∃ l, st'.stk = l ++ bo) ∧ (∀ j ∈ bo, Treap.get st'.order j = Treap.get st.order j) ∧
    ∀ j, bg j → Treap.get st'.g j = Treap.get st.g j

theorem Keep.trans {bo : List Ident} {bg : Ident → Prop} {st st' st'' : SkaState M R}
    (h1 : Keep bo bg st st') (h2 : Keep bo bg st' st'') : Keep bo bg st st'' :=
  ⟨h2.1, fun j hj => (h2.2.1 j hj).trans (h1.2.1 j hj), fun j hj => (h2.2.2 j hj).trans (h1.2.2 j hj)⟩

theorem Keep.mono {bo : List Ident} {bg bg' : Ident → Prop} {st st' : SkaState M R}
    (h : Keep bo bg st st') (hb : ∀ j, bg' j → bg j) : Keep bo bg' st st' :=
  ⟨h.1, h.2.1, fun j hj => h.2.2 j (hb j hj)⟩

theorem gStepsR_trans {g g' g'' : Graph} (h1 : GStepsR g g') (h2 : GStepsR g' g'') : GStepsR g g'' := by
  induction h2 with
  | refl => exact h1
  | tail _ h ih => exact ih.tail h

theorem gStepsR_one {g g' : Graph} (h : GStepR g g') : GStepsR g g' := (GStepsR.refl g).tail h

/-! ## The functions in progress by formula -/

/-- The lists after `+fam-drop` have what they had, without the dropped. -/
theorem famDrop_mem : ∀ (dead : List Ident) (fam : M Noun (List Ident)) {f : Noun} {i : Ident},
    i ∈ Treap.gut (famDrop fam dead) f [] → i ∈ Treap.gut fam f [] ∧ (i.2 = f → i ∉ dead)
  | [], _, _, _, h => ⟨h, fun _ => by simp⟩
  | x :: dead, fam, f, i, h => by
    unfold famDrop at h
    obtain ⟨h1, h2⟩ := famDrop_mem dead _ h
    by_cases e : f = x.2
    · subst e
      have h3 : i ∈ (Treap.gut fam x.2 []).filter (fun j => !decide (j = x)) := by
        split at h1
        · simp [Treap.gut, Treap.get_del] at h1
        · simpa [Treap.gut, Treap.get_put] using h1
      obtain ⟨h4, h5⟩ := List.mem_filter.mp h3
      refine ⟨h4, fun hf => ?_⟩
      simp only [List.mem_cons, not_or]
      exact ⟨by simpa using h5, h2 hf⟩
    · have h3 : i ∈ Treap.gut fam f [] := by
        split at h1
        · simpa [Treap.gut, Treap.get_del, e] using h1
        · simpa [Treap.gut, Treap.get_put, e] using h1
      refine ⟨h3, fun hf => ?_⟩
      simp only [List.mem_cons, not_or]
      exact ⟨fun e' => e (by rw [← hf, e']), h2 hf⟩

theorem famPush_stk {fam : M Noun (List Ident)} {stk : List Ident} {id : Ident}
    (h : ∀ f, ∀ i ∈ Treap.gut fam f [], i ∈ stk ∧ i.2 = f) :
    ∀ f, ∀ i ∈ Treap.gut (famPush fam id) f [], i ∈ id :: stk ∧ i.2 = f := by
  intro f i hi
  by_cases e : f = id.2
  · subst e
    simp only [famPush, Treap.gut, Treap.get_put, ite_true, Option.getD_some, List.mem_cons] at hi
    rcases hi with rfl | hi
    · exact ⟨List.mem_cons_self, rfl⟩
    · obtain ⟨a, b⟩ := h id.2 i hi
      exact ⟨List.mem_cons_of_mem _ a, b⟩
  · have hi : i ∈ Treap.gut fam f [] := by
      simpa [famPush, Treap.gut, Treap.get_put, e] using hi
    obtain ⟨a, b⟩ := h f i hi
    exact ⟨List.mem_cons_of_mem _ a, b⟩

/-! ## The writes of `+analyze` -/

/-- The write of a memo hit from an earlier poke. -/
theorem hit_ok {memoF : Memo M} (hmF : MemoWF memoF) {st : SkaState M R} (hi : SInv st) {id : Ident}
    {hit : Ident × FDatum M} (hw : WellFormed id.1) (hg : Treap.get st.g id = none)
    (h : gitMi memoF id.2 id.1 = some (some hit)) :
    let st' := { st with g := Treap.put st.g id hit.2, done := putMi st.done id hit.2, kons := Treap.del st.kons id, kith := Treap.del st.kith id }
    SInv st' ∧ GStepsR (gCore st.g) (gCore st'.g) ∧ Keep st.stk (· ∈ st.stk) st st' := by
  obtain ⟨k, d0, hk, _, hc, hp⟩ := gitMi_hit (s := id.1) (i := hit.1) (d := hit.2) h
  have hwd : WellFormed hit.2.prod := gitMi_wf hmF hw h
  have hstep : GStepR (gCore st.g) (gCore (Treap.put st.g id hit.2)) := by
    rw [gCore_put, hc]
    obtain ⟨k', d1, hk1, _, _, _⟩ := gitMi_hit (s := id.1) (i := hit.1) (d := hit.2) h
    have hwd0 : WellFormed d0.prod := by
      have hg' : Treap.get memoF id.2 = some (gutMi memoF id.2) ∨ gutMi memoF id.2 = Treap.empty := by
        unfold gutMi Treap.gut
        cases e : Treap.get memoF id.2 <;> simp
      rcases hg' with hg' | hg'
      · exact hmF _ _ _ _ hg' hk
      · rw [hg', Treap.get_empty] at hk; cases hk
    exact GStepR.memo hw hwd0
  refine ⟨⟨hstep.wf hi.g_wf, hi.done_wf.putMi hwd, fun i o ho => ?_, hi.ord_stk, hi.nodup, hi.fam_stk⟩,
    gStepsR_one hstep, ⟨⟨[], rfl⟩, fun _ _ => rfl, fun j hj => ?_⟩⟩
  · obtain ⟨d, hd⟩ := hi.ord_g i o ho
    simp only [Treap.get_put]
    split
    · exact ⟨_, rfl⟩
    · exact ⟨d, hd⟩
  · simp only [Treap.get_put]
    rw [ite_eq_right]
    rintro rfl
    exact hi.not_mem hg hj

/-- The push of a new function. -/
theorem push_ok {st : SkaState M R} (hi : SInv st) {id : Ident} (hw : WellFormed id.1)
    (hg : Treap.get st.g id = none) (index : Nat) :
    let st' := { st with next := index + 1, order := Treap.put st.order id index, stk := id :: st.stk, fam := famPush st.fam id,
                         g := Treap.put st.g id FDatum.bunt }
    SInv st' ∧ GStepsR (gCore st.g) (gCore st'.g) ∧ Keep st.stk (· ∈ st.stk) st st' := by
  have hstep : GStepR (gCore st.g) (gCore (Treap.put st.g id FDatum.bunt)) := by
    rw [gCore_put, FDatum.bunt_core]; exact GStepR.start hw
  have hn := hi.not_mem hg
  refine ⟨⟨hstep.wf hi.g_wf, hi.done_wf, fun i o ho => ?_, fun i => ?_, List.nodup_cons.mpr ⟨hn, hi.nodup⟩,
      famPush_stk hi.fam_stk⟩,
    gStepsR_one hstep, ⟨⟨[id], rfl⟩, fun j hj => ?_, fun j hj => ?_⟩⟩
  · simp only [Treap.get_put]
    split
    · exact ⟨_, rfl⟩
    · rw [Treap.get_put, ite_eq_right ‹_›] at ho; exact hi.ord_g i o ho
  · simp only [Treap.get_put, List.mem_cons]
    split
    · rename_i e; exact ⟨fun _ => Or.inl e, fun _ => ⟨_, rfl⟩⟩
    · rename_i e; rw [hi.ord_stk i]; exact ⟨Or.inr, fun h => h.resolve_left e⟩
  · simp only [Treap.get_put]; rw [ite_eq_right]; rintro rfl; exact hn hj
  · simp only [Treap.get_put]; rw [ite_eq_right]; rintro rfl; exact hn hj

/-! ## The write of `+run` -/

theorem runEnd_fields {id : Ident} {data : FDatum M} {out : FolOut} {gs : GenS M R}
    {r : (Nat × Bool × Bool) × SkaState M R} (h : runEnd id data out gs = some r) :
    r.2.order = gs.st.order ∧ r.2.stk = gs.st.stk ∧ r.2.done = gs.st.done ∧
    (∃ dn, r.2.g = Treap.put gs.st.g id dn) := by
  unfold runEnd at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨rd, _, rfl⟩ := h
  simp only
  split <;> exact ⟨rfl, rfl, rfl, _, rfl⟩

theorem runEnd_fam {id : Ident} {data : FDatum M} {out : FolOut} {gs : GenS M R}
    {r : (Nat × Bool × Bool) × SkaState M R} (h : runEnd id data out gs = some r) : r.2.fam = gs.st.fam := by
  unfold runEnd at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨rd, _, rfl⟩ := h
  simp only
  split <;> rfl

/-- The write at the end of `+run` keeps the invariant. -/
theorem runEnd_ok {gs : GenS M R} (hi : SInv gs.st) {id : Ident} {data : FDatum M} {out : FolOut}
    {r : (Nat × Bool × Bool) × SkaState M R} (hr : runEnd id data out gs = some r)
    (hstep : GStepR (gCore gs.st.g) (gCore r.2.g)) :
    SInv r.2 ∧ Keep gs.st.stk (· ≠ id) gs.st r.2 := by
  obtain ⟨ho, hs, hd, dn, hg⟩ := runEnd_fields hr
  refine ⟨⟨hstep.wf hi.g_wf, hd ▸ hi.done_wf, fun i o h => ?_, fun i => ?_, hs ▸ hi.nodup, by
      rw [runEnd_fam hr, hs]; exact hi.fam_stk⟩,
    ⟨⟨[], by rw [hs]; rfl⟩, fun j _ => by rw [ho], fun j hj => by rw [hg, Treap.get_put, ite_eq_right hj]⟩⟩
  · rw [ho] at h
    obtain ⟨d, e⟩ := hi.ord_g i o h
    rw [hg, Treap.get_put]
    split
    · exact ⟨_, rfl⟩
    · exact ⟨d, e⟩
  · rw [ho, hs]; exact hi.ord_stk i

/-! ## `+pop` -/

theorem FDatum.pop_core (d : FDatum M) :
    (if d.prod = Sock.void then { d with prod := Sock.dunno } else d).core =
      if d.core.prod = Sock.void then { d.core with prod := Sock.dunno } else d.core := by
  unfold FDatum.core; split <;> rfl

theorem popGo_ok {id : Ident} : ∀ (l : List Ident) (st st' : SkaState M R), st.stk = l → SInv st →
    popGo id l st = some st' →
    SInv st' ∧ GStepsR (gCore st.g) (gCore st'.g) ∧ (∃ pre, l = pre ++ id :: st'.stk) ∧
    ∀ j ∈ st'.stk, Treap.get st'.order j = Treap.get st.order j ∧ Treap.get st'.g j = Treap.get st.g j
  | [], _, _, _, _, h => by simp [popGo] at h
  | top :: rest, st, st', hl, hi, h => by
    unfold popGo at h
    simp only at h
    have htop : top ∈ st.stk := by rw [hl]; exact List.mem_cons_self
    obtain ⟨d0, hd0⟩ := hi.mem_g htop
    have hnd : (top :: rest).Nodup := hl ▸ hi.nodup
    have hnr : top ∉ rest := (List.nodup_cons.mp hnd).1
    have hgit : gitG st.g top = d0 := by simp [gitG, Treap.gut, hd0]
    simp only [hgit] at h
    let d' : FDatum M := if d0.prod = Sock.void then { d0 with prod := Sock.dunno } else d0
    have hstep : GStepR (gCore st.g) (gCore (Treap.put st.g top d')) := by
      rw [gCore_put, FDatum.pop_core]
      exact GStepR.pop (by simp [gCore, hd0])
    have hwd : WellFormed d'.prod := by
      show WellFormed (if d0.prod = Sock.void then { d0 with prod := Sock.dunno } else d0).prod
      split
      · exact wf_dunno
      · exact (hi.wf_get hd0).2
    let st2 : SkaState M R :=
      { st with stk := rest, order := Treap.del st.order top, ticks := Treap.del st.ticks top, kons := Treap.del st.kons top, kith := Treap.del st.kith top, fam := famDrop st.fam [top], g := Treap.put st.g top d', done := putMi st.done top d' }
    have i2 : SInv st2 := by
      refine ⟨hstep.wf hi.g_wf, hi.done_wf.putMi hwd, fun i o ho => ?_, fun i => ?_, (List.nodup_cons.mp hnd).2,
        fun f i h => ?_⟩
      rotate_right
      · obtain ⟨h1, h2⟩ := famDrop_mem _ _ h
        obtain ⟨h3, h4⟩ := hi.fam_stk f i h1
        exact ⟨by rw [hl] at h3; exact (List.mem_cons.mp h3).resolve_left (fun e => h2 h4 (by simp [e])), h4⟩
      · simp only [st2, Treap.get_del] at ho
        split at ho
        · cases ho
        · obtain ⟨d, e⟩ := hi.ord_g i o ho
          simp only [st2, Treap.get_put]
          split
          · exact ⟨_, rfl⟩
          · exact ⟨d, e⟩
      · simp only [st2, Treap.get_del]
        split
        · rename_i e; subst e; simp [hnr]
        · rename_i e; rw [hi.ord_stk i, hl]; simp [e]
    have k2 : ∀ j ∈ rest, Treap.get st2.order j = Treap.get st.order j ∧ Treap.get st2.g j = Treap.get st.g j := by
      intro j hj
      have hne : j ≠ top := fun e => hnr (e ▸ hj)
      simp [st2, Treap.get_del, Treap.get_put, hne]
    by_cases e : top = id
    · rw [ite_eq_left e] at h
      cases h
      exact ⟨i2, gStepsR_one hstep, ⟨[], by rw [e]; rfl⟩, k2⟩
    · rw [ite_eq_right e] at h
      obtain ⟨i', s', ⟨pre, hpre⟩, k'⟩ := popGo_ok rest st2 st' rfl i2 h
      refine ⟨i', gStepsR_trans (gStepsR_one hstep) s', ⟨top :: pre, by rw [hpre]; rfl⟩, fun j hj => ?_⟩
      have hjr : j ∈ rest := by rw [hpre]; simp [hj]
      obtain ⟨a1, a2⟩ := k' j hj
      obtain ⟨b1, b2⟩ := k2 j hjr
      exact ⟨a1.trans b1, a2.trans b2⟩

theorem nodup_split_unique {α : Type} {x : α} : ∀ {a a' b b' : List α}, (a ++ x :: b).Nodup →
    a ++ x :: b = a' ++ x :: b' → a = a' ∧ b = b'
  | [], [], _, _, _, h => by simp at h; exact ⟨rfl, h⟩
  | [], y :: a', b, b', hn, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp at hn
  | y :: a, [], b, b', hn, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp at hn
  | y :: a, z :: a', b, b', hn, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨e1, e2⟩ := nodup_split_unique (List.nodup_cons.mp hn).2 h
    exact ⟨by rw [e1], e2⟩

/-- **`+pop` keeps the invariant**: it writes the graph by `GStepR.pop`, and
leaves the stack below `id` alone. -/
theorem pop_ok {id : Ident} {st st' : SkaState M R} (hi : SInv st) (h : pop id st = some st')
    {ab0 rest : List Ident} (hs : st.stk = ab0 ++ id :: rest) :
    SInv st' ∧ GStepsR (gCore st.g) (gCore st'.g) ∧ Keep rest (· ∈ rest) st st' := by
  obtain ⟨i', s', ⟨pre, hpre⟩, k'⟩ := popGo_ok st.stk st st' rfl hi h
  have hu := nodup_split_unique (hs ▸ hi.nodup) (hs.symm.trans hpre)
  refine ⟨i', s', ⟨⟨[], by rw [← hu.2]; rfl⟩, fun j hj => (k' j (hu.2 ▸ hj)).1, fun j hj => (k' j (hu.2 ▸ hj)).2⟩⟩

/-! ## `+cull` -/

theorem liveLoop_mono {st : SkaState M R} {members : M Ident Unit} : ∀ (n : Nat) (q : List Ident)
    (live live' : M Ident Unit), liveLoop st members n q live = some live' →
    ∀ k, Treap.has live k = true → Treap.has live' k = true
  | 0, _, _, _, h => by simp [liveLoop] at h
  | n + 1, [], live, live', h => by
    simp only [liveLoop, Option.some.injEq] at h; subst h; exact fun _ h => h
  | n + 1, i :: q, live, live', h => by
    unfold liveLoop at h
    split at h
    · exact liveLoop_mono n q live live' h
    · intro k hk; exact liveLoop_mono n _ _ live' h k ((Treap.has_ins _ _ _).mpr (Or.inr hk))

theorem liveLoop_head {st : SkaState M R} {members : M Ident Unit} {n : Nat} {i : Ident} {q : List Ident}
    {live live' : M Ident Unit} (h : liveLoop st members n (i :: q) live = some live')
    (hm : Treap.has members i = true) : Treap.has live' i = true := by
  cases n with
  | zero => simp [liveLoop] at h
  | succ n =>
    unfold liveLoop at h
    split at h
    · rename_i hc
      rcases hc with hc | hc
      · exact liveLoop_mono n q live live' h i hc
      · rw [hm] at hc; cases hc
    · exact liveLoop_mono n _ _ live' h i ((Treap.has_ins _ _ _).mpr (Or.inl rfl))

theorem gCore_del (g : Callgraph M) (i : Ident) : gCore (Treap.del g i) = Graph.del (gCore g) i := by
  funext j
  simp only [gCore, Graph.del, Treap.get_del]
  split <;> rfl

/-- One deletion of `+cull`. -/
def cullStep (st : SkaState M R) (i : Ident × Unit) : SkaState M R :=
  { st with order := Treap.del st.order i.1, ticks := Treap.del st.ticks i.1, kons := Treap.del st.kons i.1, g := Treap.del st.g i.1 }

theorem cullFold_fam : ∀ (l : List (Ident × Unit)) (st : SkaState M R), (l.foldl cullStep st).fam = st.fam
  | [], _ => rfl
  | _ :: l, _ => cullFold_fam l _

theorem mem_map_tap {κ ν : Type} [DecidableEq κ] [TKey κ] (m : M κ ν) (k : κ) (h : Treap.has m k = true) :
    k ∈ (Treap.tap m).map (·.1) := by
  obtain ⟨v, hv⟩ := (Treap.has_iff _ _).mp h
  exact List.mem_map.mpr ⟨(k, v), (Treap.mem_tap _ _ _).mpr hv, rfl⟩

theorem cullFold_ok : ∀ (l : List (Ident × Unit)) (st : SkaState M R),
    (l.foldl cullStep st).stk = st.stk ∧ (l.foldl cullStep st).done = st.done ∧
    (∀ k, Treap.get (l.foldl cullStep st).order k = if k ∈ l.map (·.1) then none else Treap.get st.order k) ∧
    (∀ k, Treap.get (l.foldl cullStep st).g k = if k ∈ l.map (·.1) then none else Treap.get st.g k) ∧
    GStepsR (gCore st.g) (gCore (l.foldl cullStep st).g)
  | [], st => ⟨rfl, rfl, fun k => by simp, fun k => by simp, GStepsR.refl _⟩
  | x :: l, st => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := cullFold_ok l (cullStep st x)
    refine ⟨a1, a2, fun k => ?_, fun k => ?_, gStepsR_trans (gStepsR_one ?_) a5⟩
    · rw [List.foldl_cons, a3]
      simp only [cullStep, Treap.get_del, List.map_cons, List.mem_cons]
      by_cases h1 : k ∈ l.map (·.1) <;> by_cases h2 : k = x.1 <;> simp [h1, h2]
    · rw [List.foldl_cons, a4]
      simp only [cullStep, Treap.get_del, List.map_cons, List.mem_cons]
      by_cases h1 : k ∈ l.map (·.1) <;> by_cases h2 : k = x.1 <;> simp [h1, h2]
    · simp only [cullStep]; rw [gCore_del]; exact GStepR.cull

theorem mem_rap_keys {κ : Type} [DecidableEq κ] [TKey κ] (m : M κ Unit) (k : κ) :
    k ∈ (Treap.rap m).map (·.1) ↔ Treap.has m k = true := by
  rw [Treap.has_iff]
  constructor
  · intro h
    obtain ⟨⟨k', v⟩, hm, rfl⟩ := List.mem_map.mp h
    exact ⟨v, (Treap.mem_rap m k' v).mp hm⟩
  · rintro ⟨v, hv⟩
    exact List.mem_map.mpr ⟨(k, v), (Treap.mem_rap m k v).mpr hv, rfl⟩

/-- `+cull` with its deletions as `cullStep`. -/
theorem cull_eq (n : Nat) (id : Ident) (st : SkaState M R) : cull n id st =
    (above id st.stk).bind fun ab =>
    (liveLoop st (Treap.silt ab) n [id] Treap.empty).map fun live =>
    if Treap.tap (Treap.dif (Treap.silt ab : M Ident Unit) live) = [] then st else
    (Treap.rap (Treap.dif (Treap.silt ab : M Ident Unit) live)).foldl cullStep
      { st with stats := { st.stats with culled := st.stats.culled + Treap.wyt (Treap.dif (Treap.silt ab : M Ident Unit) live) },
                stk := st.stk.filter (fun i => !Treap.has (Treap.dif (Treap.silt ab : M Ident Unit) live) i), fam := famDrop st.fam ((Treap.tap (Treap.dif (Treap.silt ab : M Ident Unit) live)).map (·.1)),
                moved := Treap.dif st.moved (Treap.dif (Treap.silt ab : M Ident Unit) live) } := rfl

/-- **`+cull` keeps the invariant**: it deletes from the graph (`GStepR.cull`)
members above `id` only, and keeps `id` and the stack below it. -/
theorem cull_ok {n : Nat} {id : Ident} {st st' : SkaState M R} (hi : SInv st) (h : cull n id st = some st')
    {ab0 rest : List Ident} (hs : st.stk = ab0 ++ id :: rest) :
    SInv st' ∧ GStepsR (gCore st.g) (gCore st'.g) ∧ Keep (id :: rest) (· ∈ id :: rest) st st' := by
  rw [cull_eq] at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨ab, hab, live, hlive, hst⟩ := h
  obtain ⟨ab0', rest', rfl, hs', _⟩ := above_eq hab
  obtain ⟨rfl, rfl⟩ := nodup_split_unique (hs ▸ hi.nodup) (hs.symm.trans hs')
  have hnd := hs ▸ hi.nodup
  have hmem : ∀ k, Treap.has (Treap.silt (ab0 ++ [id]) : M Ident Unit) k = true ↔ k ∈ ab0 ++ [id] :=
    fun k => Treap.has_silt _ k
  have hid : Treap.has live id = true := liveLoop_head hlive ((hmem id).mpr (by simp))
  generalize hdd : (Treap.dif (Treap.silt (ab0 ++ [id])) live : M Ident Unit) = dead at hst
  have hdead : ∀ k, Treap.has dead k = true → Treap.has live k ≠ true ∧ k ∈ ab0 ++ [id] := by
    intro k hk
    rw [← hdd] at hk
    rw [← hmem k]
    have e : Treap.has (Treap.dif (Treap.silt (ab0 ++ [id]) : M Ident Unit) live) k =
        (Treap.get (Treap.dif (Treap.silt (ab0 ++ [id]) : M Ident Unit) live) k).isSome := rfl
    rw [e, Treap.get_dif] at hk
    by_cases hl : Treap.has live k = true
    · rw [ite_eq_left hl] at hk; cases hk
    · rw [ite_eq_right hl] at hk; exact ⟨hl, hk⟩
  have hnd2 : ((ab0 ++ [id]) ++ rest).Nodup := by simpa using hnd
  have hkeep : ∀ j ∈ id :: rest, Treap.has dead j ≠ true := by
    intro j hj hd
    obtain ⟨hl, hm⟩ := hdead j hd
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hl hid
    · exact (List.nodup_append.mp hnd2).2.2 j hm j hj rfl
  split at hst
  · subst hst
    exact ⟨hi, GStepsR.refl _, ⟨⟨ab0, hs⟩, fun _ _ => rfl, fun _ _ => rfl⟩⟩
  · subst hst
    obtain ⟨a1, a2, a3, a4, a5⟩ := cullFold_ok (Treap.rap dead)
      { st with stats := { st.stats with culled := st.stats.culled + Treap.wyt dead },
                stk := st.stk.filter (fun i => !Treap.has dead i), fam := famDrop st.fam ((Treap.tap dead).map (·.1)), moved := Treap.dif st.moved dead }
    have hL : ∀ k, k ∈ (Treap.rap dead).map (·.1) ↔ Treap.has dead k = true := mem_rap_keys dead
    refine ⟨⟨graphWF_stepsR a5 hi.g_wf, by rw [a2]; exact hi.done_wf, fun i o ho => ?_, fun i => ?_, ?_, fun f i h => ?_⟩, a5, ⟨⟨ab0.filter (fun i => !Treap.has dead i), ?_⟩, fun j hj => ?_, fun j hj => ?_⟩⟩
    · rw [a3] at ho
      split at ho
      · cases ho
      · rename_i hn
        obtain ⟨d, hd⟩ := hi.ord_g i o ho
        exact ⟨d, by rw [a4, ite_eq_right hn]; exact hd⟩
    · rw [a3, a1]
      simp only [List.mem_filter, Bool.not_eq_true', ← hi.ord_stk i]
      by_cases hd : Treap.has dead i = true
      · simp [(hL i).mpr hd, hd]
      · have : Treap.has dead i = false := by simpa using hd
        simp only [this, Bool.false_eq_true, not_false_eq_true, and_true]
        rw [ite_eq_right (fun h => hd ((hL i).mp h))]
    · rw [a1]; exact hi.nodup.filter _
    · rw [cullFold_fam] at h
      obtain ⟨h1, h2⟩ := famDrop_mem _ _ h
      obtain ⟨h3, h4⟩ := hi.fam_stk f i h1
      rw [a1]
      refine ⟨List.mem_filter.mpr ⟨h3, ?_⟩, h4⟩
      cases e : Treap.has dead i with
      | false => rfl
      | true => exact absurd (mem_map_tap dead i e) (h2 h4)
    · rw [a1, hs, List.filter_append, List.filter_cons]
      have hid' : Treap.has dead id ≠ true := hkeep id (by simp)
      have hr : rest.filter (fun i => !Treap.has dead i) = rest := by
        apply List.filter_eq_self.mpr
        intro j hj
        have := hkeep j (List.mem_cons_of_mem _ hj)
        simpa using this
      simp only [show (!Treap.has dead id) = true by simpa using hid', ite_true, hr]
    · rw [a3, ite_eq_right (fun h => hkeep j hj ((hL j).mp h))]
    · rw [a4, ite_eq_right (fun h => hkeep j hj ((hL j).mp h))]

/-! ## `+sweep` -/

theorem sweepLoop_mem {st : SkaState M R} {was : M Ident Unit} {id : Ident} : ∀ (n : Nat)
    (seen : M Ident Unit) (stack : List (Ident × List Ident)) (out res : List Ident),
    sweepLoop st was n seen stack out = some res → (∀ x ∈ out, x = id ∨ Treap.has was x = true) →
    (∀ e ∈ stack, e.1 = id ∨ Treap.has was e.1 = true) → ∀ x ∈ res, x = id ∨ Treap.has was x = true
  | 0, _, _, _, _, h, _, _ => by simp [sweepLoop] at h
  | n + 1, seen, [], out, res, h, ho, _ => by
    simp only [sweepLoop, Option.some.injEq] at h
    subst h; intro x hx; exact ho x (List.mem_reverse.mp hx)
  | n + 1, seen, (i, []) :: rest, out, res, h, ho, hs => by
    simp only [sweepLoop] at h
    refine sweepLoop_mem n seen rest (i :: out) res h ?_ (fun e he => hs e (List.mem_cons_of_mem _ he))
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hs (x, []) List.mem_cons_self
    · exact ho x hx
  | n + 1, seen, (i, k :: ks) :: rest, out, res, h, ho, hs => by
    simp only [sweepLoop] at h
    split at h
    · refine sweepLoop_mem n seen ((i, ks) :: rest) out res h ho ?_
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hs (i, k :: ks) List.mem_cons_self
      · exact hs e (List.mem_cons_of_mem _ he)
    · rename_i hc
      refine sweepLoop_mem n _ _ out res h ho ?_
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · refine Or.inr ?_
        cases hw : Treap.has was k
        · exact absurd (Or.inr hw) hc
        · rfl
      · rcases List.mem_cons.mp he with rfl | he
        · exact hs (i, k :: ks) List.mem_cons_self
        · exact hs e (List.mem_cons_of_mem _ he)

theorem sweep_mem {n : Nat} {id : Ident} {was : M Ident Unit} {st : SkaState M R} {res : List Ident}
    (h : sweep n id was st = some res) : ∀ x ∈ res, x = id ∨ Treap.has was x = true :=
  sweepLoop_mem n _ _ [] res h (by simp) (by simp)

/-! ## The arms, by induction on the fuel -/

/-- The answers of `resolve` at a well-formed subject sock have well-formed
products. -/
def PWF : Sock → Noun → TabEntry → Prop := fun s _ a => WellFormed s → WellFormed a.prod

theorem pwf_tab : ∀ tab, TabIn PWF tab → TabWF tab := fun _ ht s f a hs h => ht s f a h hs

theorem SInv.congr {st st' : SkaState M R} (h : SInv st) (h1 : st'.g = st.g) (h2 : st'.done = st.done)
    (h3 : st'.order = st.order) (h4 : st'.stk = st.stk) (h5 : st'.fam = st.fam := by rfl) : SInv st' := by
  obtain ⟨a, b, c, d, e, f⟩ := h
  exact ⟨h1 ▸ a, h2 ▸ b, h3 ▸ h1 ▸ c, h3 ▸ h4 ▸ d, h4 ▸ e, h5 ▸ h4 ▸ f⟩

theorem Keep.refl' {st st' : SkaState M R} (bg : Ident → Prop) (h1 : st'.g = st.g)
    (h3 : st'.order = st.order) (h4 : st'.stk = st.stk) : Keep st.stk bg st st' :=
  ⟨⟨[], by rw [h4]; rfl⟩, fun j _ => by rw [h3], fun j _ => by rw [h1]⟩

theorem Keep.weaken {bo bo' : List Ident} {bg bg' : Ident → Prop} {st st' : SkaState M R}
    (h : Keep bo bg st st') (hb : ∃ l, bo = l ++ bo') (hg : ∀ j, bg' j → bg j) : Keep bo' bg' st st' := by
  obtain ⟨⟨l1, e1⟩, h2, h3⟩ := h
  obtain ⟨l, rfl⟩ := hb
  exact ⟨⟨l1 ++ l, by rw [e1, List.append_assoc]⟩, fun j hj => h2 j (List.mem_append_right _ hj),
    fun j hj => h3 j (hg j hj)⟩

/-- What `resolve` keeps. -/
def ResP (res : ResGo M R) : Prop :=
  ∀ idT gs r gs', SInv gs.st → WellFormed idT.1 → idT.1 ≠ Sock.void → res idT gs = some (r, gs') →
    SInv gs'.st ∧ GStepsR (gCore gs.st.g) (gCore gs'.st.g) ∧ Keep gs.st.stk (· ∈ gs.st.stk) gs.st gs'.st ∧
      gs'.gen = gs.gen ∧ WellFormed r.2.prod

/-- What the `resolve` loop begun with `orig` keeps: `ResP` for every current
identity, when `orig.1` is well formed (the `%rec` branch patches with it).
The memo lookup is at the current identity's sock, so its hit is well formed
by `gitMi_wf`. -/
def ResPL (orig : Ident) (res : ResGo M R) : Prop :=
  ∀ idT gs r gs', WellFormed orig.1 →
    SInv gs.st → WellFormed idT.1 → idT.1 ≠ Sock.void → res idT gs = some (r, gs') →
    SInv gs'.st ∧ GStepsR (gCore gs.st.g) (gCore gs'.st.g) ∧ Keep gs.st.stk (· ∈ gs.st.stk) gs.st gs'.st ∧
      gs'.gen = gs.gen ∧ WellFormed r.2.prod

theorem resP_of_loop {resl : Ident → ResGo M R} (h : ∀ orig, ResPL orig (resl orig)) :
    ResP (fun i => resl i i) :=
  fun idT gs r gs' hi hw hv e => h idT idT gs r gs' hw hi hw hv e

/-- The lookup of a call (`resolveR`: `+fold-dark` of the site sock, then the
`resolve` loop begun with the site's own identity) keeps what the loop keeps:
the folded sock of a well-formed sock is well formed (`wf_foldDark`). -/
theorem resP_resolveR {env : Env R} {memoF : Memo M} {n : Nat}
    (h : ∀ cx kok orig, ResPL orig (resolve env memoF n cx kok orig)) : ∀ cx kok, ResP (resolveR env memoF n cx kok) := by
  intro cx kok idT gs r gs' hi hw hv e
  simp only [resolveR, Option.bind_eq_some_iff] at e
  obtain ⟨s, hs, e⟩ := e
  exact h cx kok idT (s, idT.2) gs r gs' hw hi (wf_foldDark hw hs) (foldDark_ne_void hv hs) e

/-- What `+analyze` keeps. -/
def AnaP (ana : AnaGo M R) : Prop :=
  ∀ id st low st', SInv st → WellFormed id.1 → Treap.get st.g id = none → ana id st = some (low, st') →
    SInv st' ∧ GStepsR (gCore st.g) (gCore st'.g) ∧ Keep st.stk (· ∈ st.stk) st st'

/-- What `+run` keeps. -/
def RunP (run : RunGo M R) : Prop :=
  ∀ id index st r st', SInv st → id ∈ st.stk → run id index st = some (r, st') →
    SInv st' ∧ GStepsR (gCore st.g) (gCore st'.g) ∧ Keep st.stk (fun j => j ∈ st.stk ∧ j ≠ id) st st'

/-- What the member loop keeps. -/
def MemP (mem : MemGo M R) : Prop :=
  ∀ index pass ms st r st' (bo : List Ident) (bg : Ident → Prop), SInv st → (∃ l, st.stk = l ++ bo) →
    (∀ j, bg j → j ∈ bo) → (∀ m ∈ ms, ¬ bg m) → mem index pass ms st = some (r, st') →
    SInv st' ∧ GStepsR (gCore st.g) (gCore st'.g) ∧ Keep bo bg st st'

/-- What the pass loop keeps. -/
def PassP (pass : PassGo M R) : Prop :=
  ∀ id index p st low st' (ab0 rest : List Ident), SInv st → st.stk = ab0 ++ id :: rest →
    pass id index p st = some (low, st') →
    SInv st' ∧ GStepsR (gCore st.g) (gCore st'.g) ∧ Keep rest (· ∈ rest) st st'

/-- The invariant of a run of `fol-loop` that began in the state `st0`. -/
def RInv (st0 : SkaState M R) (gs : GenS M R) : Prop :=
  SInv gs.st ∧ GStepsR (gCore st0.g) (gCore gs.st.g) ∧ Keep st0.stk (· ∈ st0.stk) st0 gs.st

theorem rInv_stable (st0 : SkaState M R) : LocalStable (RInv (M := M) st0) := by
  intro gs gs' h _ _ e1 e2 e3 e4 _ _ _ _ e5 _
  obtain ⟨a, b, c⟩ := h
  refine ⟨a.congr e1 e2 e3 e4 e5, by rw [e1]; exact b, ?_⟩
  obtain ⟨⟨l, el⟩, c2, c3⟩ := c
  exact ⟨⟨l, by rw [e4]; exact el⟩, fun j hj => by rw [e3]; exact c2 j hj, fun j hj => by rw [e1]; exact c3 j hj⟩

theorem resOK_of_resP {res : ResGo M R} (h : ResP res) (st0 : SkaState M R) : ResOK PWF (RInv st0) res := by
  intro idT gs r gs' hi hw hv e
  obtain ⟨i1, s1, k1⟩ := hi
  obtain ⟨i2, s2, k2, g2, w2⟩ := h idT gs r gs' i1 hw hv e
  refine ⟨fun _ => w2, ⟨i2, gStepsR_trans s1 s2, k1.trans (k2.weaken k1.1 (fun j hj => ?_))⟩, g2⟩
  obtain ⟨l, el⟩ := k1.1
  rw [el]; exact List.mem_append_right _ hj

theorem resolveStep_ok (env : Env R) {orig : Ident} {resolve : ResGo M R} {analyze : AnaGo M R}
    (hres : ResPL orig resolve) (hana : AnaP analyze) : ResPL orig (resolveStep env cx kok resolve analyze orig) := by
  intro idT gs r gs' hwo hi hw hv e
  unfold resolveStep at e
  cases hg : Treap.get gs.st.g idT with
  | some d =>
    simp only [hg] at e
    have hwd := (hi.wf_get hg).2
    cases ho : Treap.get gs.st.order idT with
    | none =>
      simp only [ho, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨hi, GStepsR.refl _, Keep.refl' _ rfl rfl rfl, rfl, hwd⟩
    | some o =>
      simp only [ho, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨hi, GStepsR.refl _, Keep.refl' _ rfl rfl rfl, rfl, hwd⟩
  | none =>
    rw [hg] at e
    simp only at e
    split at e
    · cases e
    · rename_i m hm
      cases e
      exact ⟨hi, GStepsR.refl _, Keep.refl' _ rfl rfl rfl, rfl, gitMi_wf hi.done_wf hw hm⟩
    · split at e
      · cases e
      · rename_i i hrc
        have hwi : WellFormed i.1 := by
          rcases recursiveCall_cases hrc with ⟨hb, _⟩ | ⟨_, j, _, _, hm, _⟩
          · cases hb
          · exact wf_msgSock_left hv hw hm
        have hvi : i.1 ≠ Sock.void := by
          rcases recursiveCall_cases hrc with ⟨hb, _⟩ | ⟨_, j, _, _, hm, _⟩
          · cases hb
          · exact msgSock_ne_void hv hm
        exact hres i gs r gs' hwo hi hwi hvi e
      · rename_i i hrc
        simp only [Option.map_eq_some_iff] at e
        obtain ⟨o, _, e⟩ := e
        cases e
        refine ⟨hi, GStepsR.refl _, Keep.refl' _ rfl rfl rfl, rfl, ?_⟩
        exact wf_patchDatum (d := (gitG gs.st.g i).core) (hi.wf_gitG i) hwo
      · simp only [Option.map_eq_some_iff] at e
        obtain ⟨⟨low, st'⟩, ha, e⟩ := e
        cases e
        obtain ⟨i', s', k'⟩ := hana idT (findNew gs.st cx.id orig.2 idT kok) low st' (hi.congr rfl rfl rfl rfl) hw hg ha
        exact ⟨i', s', k', rfl, i'.wf_gitG idT⟩

theorem runStep_ok (env : Env R) (memoF : Memo M) {n : Nat}
    (hres : ∀ k, k < n → ∀ cx kok, ResP (resolveR env memoF k cx kok)) : RunP (runStep (folLoop env memoF n)) := by
  intro id index st r st' hi hid e
  unfold runStep at e
  simp only [Option.bind_eq_some_iff] at e
  obtain ⟨⟨out, gs⟩, hf, e⟩ := e
  let st0 : SkaState M R := { st with stats := { st.stats with runs := st.stats.runs + 1 } }
  have i0 : SInv st0 := hi.congr rfl rfl rfl rfl
  have r0 : RInv st0 (genInit index st0) := ⟨i0, GStepsR.refl _, Keep.refl' _ rfl rfl rfl⟩
  obtain ⟨⟨i1, s1, k1⟩, hF⟩ := run_folTopR env memoF pwf_tab (rInv_stable st0)
    (fun k hk => fun cx kok => resOK_of_resP (hres k hk cx kok) st0) r0 (hi.wf_stk hid) hf
  obtain ⟨d0, hd0⟩ := hi.mem_g hid
  have hold : gCore gs.st.g id = some (gitG st0.g id).core := by
    have e1 : Treap.get gs.st.g id = Treap.get st0.g id := k1.2.2 id hid
    simp only [gCore, e1]
    show Option.map FDatum.core (Treap.get st.g id) = some (gitG st.g id).core
    simp [hd0, gitG, Treap.gut]
  have hstep := runEnd_gStepR pwf_tab hF hold e
  obtain ⟨i2, k2⟩ := runEnd_ok i1 e hstep
  refine ⟨i2, gStepsR_trans s1 (gStepsR_one hstep), ?_⟩
  refine (k1.mono (fun j hj => hj.1)).trans (k2.weaken k1.1 (fun j hj => hj.2))

theorem member_tail {run : RunGo M R} {mem : MemGo M R} (hrun : RunP run) (hmem : MemP mem)
    {index pass : Nat} {m : Ident} {ms : List Ident} {st st1 st' : SkaState M R} {r : Nat × Bool}
    {bo : List Ident} {bg : Ident → Prop} (hi : SInv st) (h1 : st1.g = st.g) (h2 : st1.done = st.done)
    (h3 : st1.order = st.order) (h4 : st1.stk = st.stk) (h5 : st1.fam = st.fam) (hbo : ∃ l, st.stk = l ++ bo)
    (hbg : ∀ j, bg j → j ∈ bo) (hm : ¬ bg m) (hms : ∀ m ∈ ms, ¬ bg m)
    (e : ((Treap.get st.order m).bind fun o => (run m o st1).bind fun r =>
      if r.1.1 < index then some ((r.1.1, r.1.2.2), r.2) else
      (mem index pass ms r.2).map fun t => ((min r.1.1 t.1.1, r.1.2.2 || t.1.2), t.2)) = some (r, st')) :
    SInv st' ∧ GStepsR (gCore st.g) (gCore st'.g) ∧ Keep bo bg st st' := by
  simp only [Option.bind_eq_some_iff] at e
  obtain ⟨o, ho, ⟨r1, st2⟩, hr, e⟩ := e
  have i1 : SInv st1 := hi.congr h1 h2 h3 h4 h5
  have hm1 : m ∈ st1.stk := (i1.ord_stk m).mp ⟨o, by rw [h3]; exact ho⟩
  obtain ⟨i2, s2, k2⟩ := hrun m o st1 r1 st2 i1 hm1 hr
  have hbo1 : ∃ l, st1.stk = l ++ bo := by rw [h4]; exact hbo
  have hgj : ∀ j, bg j → j ∈ st1.stk ∧ j ≠ m := by
    intro j hj
    obtain ⟨l, el⟩ := hbo
    refine ⟨?_, fun e => hm (e ▸ hj)⟩
    rw [h4, el]; exact List.mem_append_right _ (hbg j hj)
  have K : Keep bo bg st st2 := by
    obtain ⟨⟨l, el⟩, ko, kg⟩ := k2.weaken hbo1 hgj
    exact ⟨⟨l, el⟩, fun j hj => by rw [ko j hj, h3], fun j hj => by rw [kg j hj, h1]⟩
  have S : GStepsR (gCore st.g) (gCore st2.g) := by rw [← h1]; exact s2
  split at e
  · simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨_, rfl⟩ := e
    exact ⟨i2, S, K⟩
  · simp only [Option.map_eq_some_iff] at e
    obtain ⟨⟨t1, st3⟩, ht, e⟩ := e
    cases e
    obtain ⟨i3, s3, k3⟩ := hmem index pass ms st2 t1 st3 bo bg i2 K.1 hbg hms ht
    exact ⟨i3, gStepsR_trans S s3, K.trans k3⟩

theorem memberStep_ok {run : RunGo M R} {mem : MemGo M R} (hrun : RunP run) (hmem : MemP mem) :
    MemP (memberStep run mem) := by
  intro index pass ms st r st' bo bg hi hbo hbg hms e
  cases ms with
  | nil =>
    simp only [memberStep, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨_, rfl⟩ := e
    exact ⟨hi, GStepsR.refl _, ⟨hbo, fun _ _ => rfl, fun _ _ => rfl⟩⟩
  | cons m ms =>
    have hms' : ∀ m' ∈ ms, ¬ bg m' := fun m' h => hms m' (List.mem_cons_of_mem _ h)
    have hm : ¬ bg m := hms m List.mem_cons_self
    simp only [memberStep] at e
    split at e
    · exact hmem index pass ms st r st' bo bg hi hbo hbg hms' e
    · by_cases hp : pass > 1
      · simp only [hp, ite_true] at e
        exact member_tail (st1 := { st with stats := { st.stats with lateRuns := st.stats.lateRuns + 1 } })
          hrun hmem hi rfl rfl rfl rfl rfl hbo hbg hm hms' e
      · simp only [hp, ite_false] at e
        exact member_tail (st1 := st) hrun hmem hi rfl rfl rfl rfl rfl hbo hbg hm hms' e

theorem passStep_ok {n : Nat} {mem : MemGo M R} {pass : PassGo M R} (hmem : MemP mem) (hpass : PassP pass) :
    PassP (passStep n mem pass) := by
  intro id index p st low st' ab0 rest hi hs e
  unfold passStep at e
  simp only [Option.bind_eq_some_iff] at e
  obtain ⟨ab, hab, members, hsw, e⟩ := e
  obtain ⟨ab0', rest', rfl, hs', _⟩ := above_eq hab
  obtain ⟨rfl, rfl⟩ := nodup_split_unique (hs ▸ hi.nodup) (hs.symm.trans hs')
  have hnd2 : ((ab0 ++ [id]) ++ rest).Nodup := by simpa using (hs ▸ hi.nodup)
  have hms : ∀ m ∈ members, ¬ (m ∈ rest) := by
    intro m hm hr
    have hm' : m ∈ ab0 ++ [id] := by
      rcases sweep_mem hsw m hm with rfl | h
      · simp
      · exact (Treap.has_silt _ _).mp h
    exact (List.nodup_append.mp hnd2).2.2 m hm' m hr rfl
  obtain ⟨⟨r1, st2⟩, hm, e⟩ := e
  have i1 : SInv ({ st with stats := { st.stats with passes := st.stats.passes + 1 } } : SkaState M R) :=
    hi.congr rfl rfl rfl rfl
  obtain ⟨i2, s2, k2⟩ := hmem index p members _ r1 st2 (id :: rest) (· ∈ rest) i1 ⟨ab0, hs⟩
    (fun j hj => List.mem_cons_of_mem _ hj) hms hm
  have K2 : Keep (id :: rest) (· ∈ rest) st st2 := k2
  obtain ⟨l2, el2⟩ := K2.1
  simp only at e
  split at e
  · simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨_, rfl⟩ := e
    exact ⟨i2, s2, K2.weaken ⟨[id], rfl⟩ (fun _ h => h)⟩
  · split at e
    · -- no change: another pass if a reached member is dirty, else `+cull` and `+pop`
      unfold passEnd at e
      simp only [Option.bind_eq_some_iff] at e
      obtain ⟨ab2, _, ms2, _, e⟩ := e
      split at e
      · obtain ⟨i4, s4, k4⟩ := hpass id index (p + 1) st2 low st' l2 rest i2 el2 e
        exact ⟨i4, gStepsR_trans s2 s4, (K2.weaken ⟨[id], rfl⟩ (fun _ h => h)).trans k4⟩
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
        obtain ⟨st3, hc, st4, hp, e⟩ := e
        cases e
        obtain ⟨i3, s3, k3⟩ := cull_ok i2 hc el2
        have K3 : Keep (id :: rest) (· ∈ rest) st st3 := K2.trans (k3.mono (fun j hj => List.mem_cons_of_mem _ hj))
        obtain ⟨l3, el3⟩ := K3.1
        obtain ⟨i4, s4, k4⟩ := pop_ok i3 hp el3
        exact ⟨i4, gStepsR_trans s2 (gStepsR_trans s3 s4), (K3.weaken ⟨[id], rfl⟩ (fun _ h => h)).trans k4⟩
    · obtain ⟨i4, s4, k4⟩ := hpass id index (p + 1) st2 low st' l2 rest i2 el2 e
      exact ⟨i4, gStepsR_trans s2 s4, (K2.weaken ⟨[id], rfl⟩ (fun _ h => h)).trans k4⟩

/-- The cull before the first pass, then the pass loop, keep the invariant. -/
theorem cullPass_ok {n : Nat} {pass : PassGo M R} (hpass : PassP pass) {id : Ident} {index : Nat}
    {st st' : SkaState M R} {low : Nat} {ab0 rest : List Ident} (hi : SInv st)
    (hs : st.stk = ab0 ++ id :: rest) (h : cullPass n pass id index st = some (low, st')) :
    SInv st' ∧ GStepsR (gCore st.g) (gCore st'.g) ∧ Keep rest (· ∈ rest) st st' := by
  unfold cullPass at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨st1, hc, h⟩ := h
  obtain ⟨i1, s1, k1⟩ := cull_ok hi hc hs
  obtain ⟨l1, el1⟩ := k1.1
  obtain ⟨i2, s2, k2⟩ := hpass id index 1 st1 low st' l1 rest i1 el1 h
  exact ⟨i2, gStepsR_trans s1 s2,
    (k1.weaken ⟨[id], rfl⟩ (fun _ h => List.mem_cons_of_mem _ h)).trans k2⟩

theorem analyzeStep_ok {n : Nat} {memoF : Memo M} (hmF : MemoWF memoF) {run : RunGo M R} {pass : PassGo M R}
    (hrun : RunP run) (hpass : PassP pass) : AnaP (analyzeStep n memoF run pass) := by
  intro id st low st' hi hw hg e
  unfold analyzeStep at e
  split at e
  · cases e
  · rename_i hit hh
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨_, rfl⟩ := e
    exact hit_ok hmF hi hw hg hh
  · obtain ⟨i1, s1, k1⟩ := push_ok hi hw hg st.next
    simp only [Option.bind_eq_some_iff] at e
    obtain ⟨⟨r1, st2⟩, hr, e⟩ := e
    obtain ⟨i2, s2, k2⟩ := hrun id st.next _ _ st2 i1 List.mem_cons_self hr
    have hn := hi.not_mem hg
    have K2 : Keep st.stk (· ∈ st.stk) st st2 :=
      k1.trans (k2.weaken ⟨[id], rfl⟩ (fun j hj => ⟨List.mem_cons_of_mem _ hj, fun e => hn (e ▸ hj)⟩))
    have S2 := gStepsR_trans s1 s2
    obtain ⟨l2, el2⟩ := k2.1
    have el2' : st2.stk = l2 ++ id :: st.stk := el2
    simp only at e
    split at e
    · simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨_, rfl⟩ := e
      exact ⟨i2, S2, K2⟩
    · split at e
      · obtain ⟨i3, s3, k3⟩ := cullPass_ok hpass i2 el2' e
        exact ⟨i3, gStepsR_trans S2 s3, K2.trans k3⟩
      · simp only [Option.bind_eq_some_iff] at e
        obtain ⟨ab, _, e⟩ := e
        split at e
        · obtain ⟨i3, s3, k3⟩ := cullPass_ok hpass i2 el2' e
          exact ⟨i3, gStepsR_trans S2 s3, K2.trans k3⟩
        · simp only [Option.map_eq_some_iff] at e
          obtain ⟨st3, hp, e⟩ := e
          cases e
          obtain ⟨i3, s3, k3⟩ := pop_ok i2 hp el2'
          exact ⟨i3, gStepsR_trans S2 s3, K2.trans k3⟩

/-! ## The induction -/

theorem resolve_zero (env : Env R) (memoF : Memo M) : resolve env memoF 0 = fun _ _ _ _ _ => none := by
  unfold resolve; rfl
theorem analyze_zero (env : Env R) (memoF : Memo M) : analyze env memoF 0 = fun _ _ => none := by
  unfold analyze; rfl
theorem run_zero (env : Env R) (memoF : Memo M) : run env memoF 0 = fun _ _ _ => none := by
  unfold run; rfl
theorem passLoop_zero (env : Env R) (memoF : Memo M) : passLoop env memoF 0 = fun _ _ _ _ => none := by
  unfold passLoop; rfl
theorem memberLoop_zero (env : Env R) (memoF : Memo M) : memberLoop env memoF 0 = fun _ _ _ _ => none := by
  unfold memberLoop; rfl

/-- The arms at the fuel `n` keep the invariant. -/
def AllP (env : Env R) (memoF : Memo M) (n : Nat) : Prop :=
  (∀ cx kok orig, ResPL orig (resolve env memoF n cx kok orig)) ∧ AnaP (analyze env memoF n) ∧ RunP (run env memoF n) ∧
    PassP (passLoop env memoF n) ∧ MemP (memberLoop env memoF n)

theorem allP_zero (env : Env R) (memoF : Memo M) : AllP env memoF 0 := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ h => ?_, fun _ _ _ _ _ _ _ h => ?_, fun _ _ _ _ _ _ _ h => ?_,
    fun _ _ _ _ _ _ _ _ _ _ h => ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ h => ?_⟩
  · rw [resolve_zero] at h; cases h
  · rw [analyze_zero] at h; cases h
  · rw [run_zero] at h; cases h
  · rw [passLoop_zero] at h; cases h
  · rw [memberLoop_zero] at h; cases h

/-- **Every arm of the analysis keeps the construction invariant**, at every
fuel, for a persistent memo with well-formed products. -/
theorem allP (env : Env R) (memoF : Memo M) (hmF : MemoWF memoF) : ∀ n, ∀ k, k ≤ n → AllP env memoF k
  | 0 => fun k hk => by rw [Nat.le_zero.mp hk]; exact allP_zero env memoF
  | n + 1 => fun k hk => by
    rcases Nat.lt_or_ge k (n + 1) with hl | hl
    · exact allP env memoF hmF n k (Nat.le_of_lt_succ hl)
    · have e : k = n + 1 := Nat.le_antisymm hk hl
      subst e
      obtain ⟨r, a, u, p, m⟩ := allP env memoF hmF n n (Nat.le_refl n)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro cx kok orig; rw [resolve_succ]; exact resolveStep_ok env (r cx kok orig) a
      · rw [analyze_succ]; exact analyzeStep_ok hmF u p
      · rw [run_succ]
        exact runStep_ok env memoF (fun k hk => resP_resolveR (allP env memoF hmF n k (Nat.le_of_lt hk)).1)
      · rw [passLoop_succ]; exact passStep_ok m p
      · rw [memberLoop_succ]; exact memberStep_ok u m

/-! ## `+ska-callgraph` -/

theorem gCore_empty : gCore (Treap.empty : Callgraph M) = fun _ => none := by
  funext i; simp [gCore, Treap.get_empty]

/-- **Every run of `+run` in the analysis is a run with answers in `PWF`**
(well-formed products at well-formed subject socks), and its write is a
`GStepR.run`; this is `run_folTopR` and `runEnd_gStepR` with their
hypotheses discharged. -/
theorem run_ok (env : Env R) (memoF : Memo M) (hmF : MemoWF memoF) (n : Nat) :
    RunP (run env memoF n) :=
  (allP env memoF hmF n n (Nat.le_refl n)).2.2.1

end Ana
end SkaModel
end Formalization
