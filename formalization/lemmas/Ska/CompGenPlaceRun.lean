import lemmas.Ska.CompGenPlace
import lemmas.Ska.CompGenJump
import lemmas.Ska.CompNaryTopDone
import lemmas.Ska.CompGenAnnot0

/-!
# The places at run level (track B18, 2026-12-09)

`DirFragLabs` (`Glue/DirFrag.lean`) asks the labels of a run's result apart.  Track B17 proved that
the node-level steps keep the places (`CompGenPlace.lean`); here the run invariant over `runLC`, on
the class `placeOK` (`shapeOK` and cold `%6` tests at every depth, inside call subjects too).

* `labsOf l` (the entries' labels), `rfLabs l` (those under the root's forks).
* **`placed_extend`**: a tree whose labels are apart, with its labels in `K` where a ghost `P` puts
  them, is placed by a ghost equal to `P` on `K`.  The run invariant needs no ghost in its result:
  the caller extends its ghost over each tree it meets.
* **`labUniq_of_nodup`**: labels apart give track D's `LabUniq`.
* `rf_fresh`: a result of a run from a goal without a root fork has its root forks' labels fresh
  (from the places: a goal label sits at its goal place, under a bond).
* The steps: `pastL_place` (parking keeps the places of the labels below a bound when the root
  forks' labels are above it), `copyL_place`, `copyAll_place`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## The class: `shapeOK` at every depth, cold `%6` tests -/

/-- **`shapeOK` at every depth** (track B18): `shapeOK`'s clause at every `[7 p q]` (`p` of
`consShape`, or `q` without `%6`), inside the calls' subjects and formulas too, and `q` without `%6`
counted inside its calls (`sixCount`: a call's result keeps its subject's root fork).  `shapeOK`
stops at a call and its `noSix` does not count a call's `%6`; both gaps let a root fork reach a
hinted `p` that parks it, and the labels repeat (`checks/Glue/BakeDirHot.lean`, section `The shape
inside calls`).  The 84 members have it (same file). -/
def shapeDeep : Nomm → Bool
  | Nomm.cons p q | Nomm.n5 p q | Nomm.n10 _ p q | Nomm.n2 p q _ => shapeDeep p && shapeDeep q
  | Nomm.n7 p q => shapeDeep p && shapeDeep q && (consShape p || decide (sixCount q = 0))
  | Nomm.n3 p | Nomm.n4 p => shapeDeep p
  | Nomm.n6 c a b => shapeDeep c && shapeDeep a && shapeDeep b
  | _ => true

/-- **Every `%6` test of the nomm is cold** (track B17, moved here from `Glue/DirFrag.lean` by B18):
not hinted at `env.cod`, so `+past-fork` is the identity there (`pastFork`: at a hinted test each
branch `[o laz]` becomes the shell `[o [*sure ~ [o laz]~]]`, which repeats the label `o`). -/
def sixCold (env : CallEnv) : Nomm → Bool
  | Nomm.cons p q | Nomm.n5 p q | Nomm.n7 p q | Nomm.n10 _ p q => sixCold env p && sixCold env q
  | Nomm.n3 p | Nomm.n4 p => sixCold env p
  | Nomm.n6 c a b => decide (hinted env.cod c = some false) && sixCold env c && sixCold env a && sixCold env b
  | Nomm.n2 p q _ => sixCold env p && sixCold env q
  | _ => true

theorem shapeOK_of_deep : ∀ {nm : Nomm}, shapeDeep nm = true → shapeOK nm = true
  | Nomm.cons p q, h | Nomm.n5 p q, h | Nomm.n10 _ p q, h => by
    simp only [shapeDeep, Bool.and_eq_true] at h
    simp only [shapeOK, shapeOK_of_deep h.1, shapeOK_of_deep h.2, Bool.and_self]
  | Nomm.n7 p q, h => by
    simp only [shapeDeep, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    simp only [shapeOK, shapeOK_of_deep h.1.1, shapeOK_of_deep h.1.2, Bool.true_and, Bool.or_eq_true]
    rcases h.2 with h | h
    · exact Or.inl h
    · exact Or.inr (noSix_of_sixCount q h)
  | Nomm.n3 p, h | Nomm.n4 p, h => by simp only [shapeDeep] at h; simp only [shapeOK, shapeOK_of_deep h]
  | Nomm.n6 c a b, h => by
    simp only [shapeDeep, Bool.and_eq_true] at h
    simp only [shapeOK, shapeOK_of_deep h.1.1, shapeOK_of_deep h.1.2, shapeOK_of_deep h.2, Bool.and_self]
  | Nomm.n0 _, _ | Nomm.n1 _, _ | Nomm.n2 _ _ _, _ | Nomm.n11s _ _ _, _ | Nomm.n11d _ _ _ _, _
  | Nomm.n12 _ _, _ | Nomm.mean _ _ _ _ _, _ => rfl

/-- On a pure nomm `shapeOK` is `shapeDeep` (no call; `noSix` is `sixCount = 0`). -/
theorem shapeDeep_of_pure : ∀ {nm : Nomm}, nm.pure = true → shapeOK nm = true → shapeDeep nm = true
  | Nomm.cons p q, hp, h | Nomm.n5 p q, hp, h | Nomm.n10 _ p q, hp, h => by
    simp only [Nomm.pure, shapeOK, Bool.and_eq_true] at hp h
    simp only [shapeDeep, shapeDeep_of_pure hp.1 h.1, shapeDeep_of_pure hp.2 h.2, Bool.and_self]
  | Nomm.n7 p q, hp, h => by
    simp only [Nomm.pure, Bool.and_eq_true] at hp
    simp only [shapeOK, Bool.and_eq_true, Bool.or_eq_true] at h
    simp only [shapeDeep, shapeDeep_of_pure hp.1 h.1.1, shapeDeep_of_pure hp.2 h.1.2, Bool.true_and,
      Bool.or_eq_true, decide_eq_true_eq]
    rcases h.2 with h | h
    · exact Or.inl h
    · exact Or.inr (sixCount_pure_noSix q hp.2 h)
  | Nomm.n3 p, hp, h | Nomm.n4 p, hp, h => by
    simp only [Nomm.pure, shapeOK] at hp h; simp only [shapeDeep, shapeDeep_of_pure hp h]
  | Nomm.n6 c a b, hp, h => by
    simp only [Nomm.pure, shapeOK, Bool.and_eq_true] at hp h
    simp only [shapeDeep, shapeDeep_of_pure hp.1.1 h.1.1, shapeDeep_of_pure hp.1.2 h.1.2,
      shapeDeep_of_pure hp.2 h.2, Bool.and_self]
  | Nomm.n2 _ _ _, hp, _ => by simp [Nomm.pure] at hp
  | Nomm.n0 _, _, _ | Nomm.n1 _, _, _ | Nomm.n11s _ _ _, _, _ | Nomm.n11d _ _ _ _, _, _
  | Nomm.n12 _ _, _, _ | Nomm.mean _ _ _ _ _, _, _ => rfl

/-! ## Labels and ghosts -/

/-- The labels of a tree's entries. -/
abbrev labsOf (l : Lazy S) : List Nat := (entries l).map Prod.fst

/-- The labels under the root's forks (the forks' labels included). -/
abbrev rfLabs (l : Lazy S) : List Nat := (forkEntries l.fork).map Prod.fst

theorem labsOf_mk (s : Sure S) (f : List (ForkE S)) (b : List (Nat × Lazy S)) :
    labsOf (mk s f b) = (bondEntries b).map Prod.fst ++ (forkEntries f).map Prod.fst := by
  simp [labsOf, entries]

theorem lookup_of_mem {β : Type} : ∀ {L : List (Nat × β)} {z : Nat × β}, (L.map Prod.fst).Nodup → z ∈ L →
    L.lookup z.1 = some z.2
  | [], _, _, h => absurd h List.not_mem_nil
  | (a, v) :: r, z, hn, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp h with rfl | h
    · simp [List.lookup]
    · have hne : z.1 ≠ a := fun e => hn.1 (List.mem_map.mpr ⟨z, h, e⟩)
      have := lookup_of_mem hn.2 h
      have hb : (z.1 == a) = false := by simpa using hne
      simp [List.lookup, hb, this]

/-- **Extending a ghost**: a tree whose labels are apart, and whose labels in `K` sit where `P`
places them, is placed by a ghost equal to `P` on `K`. -/
theorem placed_extend (P : Nat → Place) (K : Nat → Prop) {π : List Nat} {l : Lazy S}
    (hnd : (labsOf l).Nodup) (hK : ∀ z ∈ placesL π l, K z.1 → P z.1 = z.2) :
    ∃ P' : Nat → Place, PlacedL P' π l ∧ ∀ x, K x → P' x = P x := by
  classical
  refine ⟨fun x => if K x then P x else ((placesL π l).lookup x).getD (P x), fun z hz => ?_,
    fun x hx => if_pos hx⟩
  have hn : ((placesL π l).map Prod.fst).Nodup := by rw [placesL_fst]; exact hnd
  by_cases hk : K z.1
  · simp only [if_pos hk]; exact hK z hz hk
  · simp only [if_neg hk, lookup_of_mem hn hz, Option.getD_some]

/-- A placed tree's labels in `placesL` are its labels. -/
theorem mem_labsOf_of_places {π : List Nat} {l : Lazy S} {z : Nat × Place} (h : z ∈ placesL π l) :
    z.1 ∈ labsOf l := by
  rw [labsOf, ← placesL_fst π l]; exact List.mem_map_of_mem h

theorem exists_places_of_mem {π : List Nat} {l : Lazy S} {x : Nat} (h : x ∈ labsOf l) :
    ∃ z ∈ placesL π l, z.1 = x := by
  rw [labsOf, ← placesL_fst π l] at h; exact List.mem_map.mp h

/-! ## Labels apart give `LabUniq` -/

theorem bondLabs_sub : ∀ (b : List (Nat × Lazy S)), (b.map Prod.fst).Sublist ((bondEntries b).map Prod.fst)
  | [] => List.Sublist.slnil
  | (o, l) :: r => by
    simp only [bondEntries, List.map_cons, List.map_append, List.cons_append]
    exact (List.Sublist.append (List.nil_sublist _) (bondLabs_sub r)).cons_cons o

theorem forkLabs_sub : ∀ (f : List (ForkE S)), (f.map (·.1.1)).Sublist ((forkEntries f).map Prod.fst)
  | [] => List.Sublist.slnil
  | ((oy, y), (on, n)) :: r => by
    simp only [forkEntries, List.map_cons, List.map_append, List.cons_append, List.append_assoc]
    exact ((forkLabs_sub r).trans ((List.sublist_append_right _ _).trans ((List.sublist_cons_self _ _).trans
      (List.sublist_append_right _ _)))).cons_cons oy

mutual
/-- **Labels apart give `LabUniq`.** -/
theorem labUniq_of_nodup : ∀ (l : Lazy S), (labsOf l).Nodup → Raw.LabUniq l
  | mk s f b, h => by
    rw [labsOf_mk, List.nodup_append] at h
    rw [Raw.labUniq_mk]
    exact ⟨(bondLabs_sub b).nodup h.1, (forkLabs_sub f).nodup h.2.1, labUniq_of_nodupB b h.1,
      labUniq_of_nodupF f h.2.1⟩

theorem labUniq_of_nodupB : ∀ (b : List (Nat × Lazy S)), ((bondEntries b).map Prod.fst).Nodup →
    ∀ e ∈ b, Raw.LabUniq e.2
  | [], _, e, he => absurd he List.not_mem_nil
  | (o, l) :: r, h, e, he => by
    simp only [bondEntries, List.map_append, List.map_cons, List.cons_append] at h
    rcases List.mem_cons.mp he with rfl | he
    · exact labUniq_of_nodup l (h.sublist ((List.sublist_append_left _ _).cons o))
    · exact labUniq_of_nodupB r (h.sublist ((List.sublist_append_right _ _).cons o)) e he

theorem labUniq_of_nodupF : ∀ (f : List (ForkE S)), ((forkEntries f).map Prod.fst).Nodup →
    ∀ x ∈ f, Raw.LabUniq x.1.2 ∧ Raw.LabUniq x.2.2
  | [], _, x, hx => absurd hx List.not_mem_nil
  | ((oy, y), (on, n)) :: r, h, x, hx => by
    simp only [forkEntries, List.map_append, List.map_cons, List.cons_append, List.append_assoc] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨labUniq_of_nodup y (h.sublist ((List.sublist_append_left _ _).cons oy)),
        labUniq_of_nodup n (h.sublist ((((List.sublist_append_left _ _).cons on).trans
          (List.sublist_append_right _ _)).cons oy))⟩
    · exact labUniq_of_nodupF r (h.sublist ((((List.sublist_append_right _ _).cons on).trans
          (List.sublist_append_right _ _)).cons oy)) x hx
end

/-! ## The heads of places -/

theorem placesB_head : ∀ (π : List Nat) (b : List (Nat × Lazy S)) (z : Nat × Place), z ∈ placesB π b →
    z.2 = (π, 0, 0) ∨ ∃ y, (y, ((π, 0, 0) : Place)) ∈ placesB π b ∧ (π ++ [y]) <+: z.2.1
  | π, [], z, h => by simp [placesB] at h
  | π, (o, l) :: r, z, h => by
    rw [placesB] at h
    simp only [List.cons_append, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact Or.inl rfl
    · exact Or.inr ⟨o, by rw [placesB]; simp, placesL_pre _ l z h⟩
    · rcases placesB_head π r z h with h | ⟨y, hy, hp⟩
      · exact Or.inl h
      · exact Or.inr ⟨y, by rw [placesB]; simp [hy], hp⟩

theorem placesF_head : ∀ (π : List Nat) (f : List (ForkE S)) (z : Nat × Place), z ∈ placesF π f →
    (z.2.1 = π ∧ z.2.2.1 ≠ 0) ∨ ∃ y r s, (y, ((π, r, s) : Place)) ∈ placesF π f ∧ r ≠ 0 ∧ (π ++ [y]) <+: z.2.1
  | π, [], z, h => by simp [placesF] at h
  | π, ((oy, y), (on, n)) :: rest, z, h => by
    rw [placesF] at h
    simp only [List.cons_append, List.append_assoc, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | rfl | h | h
    · exact Or.inl ⟨rfl, by simp⟩
    · exact Or.inr ⟨oy, 1, on, by rw [placesF]; simp, by simp, placesL_pre _ y z h⟩
    · exact Or.inl ⟨rfl, by simp⟩
    · exact Or.inr ⟨on, 2, oy, by rw [placesF]; simp, by simp, placesL_pre _ n z h⟩
    · rcases placesF_head π rest z h with h | ⟨w, r, s, hw, hr, hp⟩
      · exact Or.inl h
      · exact Or.inr ⟨w, r, s, by rw [placesF]; simp [hw], hr, hp⟩

theorem head_eq {y y' : Nat} {p : List Nat} (h : [y] <+: p) (h' : [y'] <+: p) : y = y' := by
  obtain ⟨t, rfl⟩ := h
  obtain ⟨t', h'⟩ := h'
  simp at h'
  exact h'.1.symm

/-- **A run's root forks hold fresh labels** when its goal has no root fork: a label of the result
below `b` is a goal label (`prov`) at its goal place (`pl`), which lies under a root bond of the
goal, never under a root fork. -/
theorem rf_fresh {P : Nat → Place} {b : Nat} {R G : Lazy S} (hG : PlacedL P [] G) (hGf : G.fork = [])
    (hGb : LabsLt G b) (hpl : ∀ z ∈ placesL [] R, z.1 < b → P z.1 = z.2)
    (hprov : ∀ e ∈ entries R, e.1 < b → e.1 ∈ labsOf G) : ∀ x ∈ rfLabs R, b ≤ x := by
  intro x hx
  rcases R with ⟨sR, fR, bR⟩
  rcases G with ⟨sG, fG, bG⟩
  subst hGf
  change x ∈ (forkEntries fR).map Prod.fst at hx
  rw [← placesF_fst [] fR] at hx
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
  have hzR : z ∈ placesL [] (mk sR fR bR) := by rw [placesL]; exact List.mem_append_right _ hz
  refine Nat.le_of_not_lt fun hlt => ?_
  obtain ⟨e, he, hez⟩ := List.mem_map.mp (mem_labsOf_of_places hzR)
  have hxG := hprov e he (hez ▸ hlt)
  rw [hez] at hxG
  obtain ⟨z', hz', hzz⟩ := exists_places_of_mem (π := []) hxG
  have hz'B : z' ∈ placesB [] bG := by rw [placesL] at hz'; simpa [placesF] using hz'
  have e2 : z.2 = z'.2 := by rw [← hpl z hzR hlt, ← hzz]; exact hG z' hz'
  rcases placesF_head [] fR z hz with ⟨h1, h2⟩ | ⟨y, r, s, hy, hr, hp⟩ <;>
    rcases placesB_head [] bG z' hz'B with h' | ⟨y', hy', hp'⟩
  · rw [e2, h'] at h2; exact h2 rfl
  · rw [e2] at h1; rw [h1] at hp'; simp at hp'
  · rw [e2, h'] at hp; simp at hp
  · rw [e2] at hp
    have hyy := head_eq (by simpa using hp) (by simpa using hp')
    subst hyy
    have hyG : y ∈ labsOf (mk sG [] bG) :=
      mem_labsOf_of_places (π := []) (z := (y, (([] : List Nat), 0, 0))) (by rw [placesL]; simp [hy'])
    have hyb : y < b := by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hyG; exact hGb e he
    have c1 := hpl (y, ([], r, s)) (by rw [placesL]; exact List.mem_append_right _ hy) hyb
    have c2 := hG (y, ([], 0, 0)) (by rw [placesL]; simp [hy'])
    simp only at c1 c2
    rw [c1] at c2
    simp at c2
    exact hr c2.1

/-! ## The steps -/

/-- **`+past` keeps the places below `c`** when, at a hinted `nom`, the root forks' labels lie at `c`
or above: the identity, or a fresh root bond with the root forks moved under it. -/
theorem pastL_place {cod : Bell → Option Bool} {nex nex' : NextL S} {nom : Nomm} {region : List Nat}
    {g g' : Gen Map} {c : Nat} (e : (pastL cod nex nom region : CM Map (NextL S)) g = some (nex', g'))
    (hnd : (labsOf nex.laz).Nodup) (hlt : LabsLt nex.laz g.bo) (hc : c ≤ g.bo)
    (hrf : hinted cod nom = some true → ∀ x ∈ rfLabs nex.laz, c ≤ x) :
    (labsOf nex'.laz).Nodup ∧ (∀ z ∈ placesL [] nex'.laz, z.1 < c → z ∈ placesL [] nex.laz) ∧
      (∀ x ∈ labsOf nex'.laz, x ∈ labsOf nex.laz ∨ g.bo ≤ x) ∧ (nex'.laz.fork = [] ∨ nex'.laz = nex.laz) := by
  have hlab : ∀ x ∈ labsOf nex'.laz, x ∈ labsOf nex.laz ∨ g.bo ≤ x := by
    intro x hx
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
    exact Raw.pastL_lab (Q := fun n => n ∈ labsOf nex.laz ∨ g.bo ≤ n) e
      (fun e he => Or.inl (List.mem_map_of_mem he)) (fun _ => Or.inr (Nat.le_refl _)) e' he'
  have idt : nex' = nex → (labsOf nex'.laz).Nodup ∧ (∀ z ∈ placesL [] nex'.laz, z.1 < c → z ∈ placesL [] nex.laz) ∧
      (∀ x ∈ labsOf nex'.laz, x ∈ labsOf nex.laz ∨ g.bo ≤ x) ∧ (nex'.laz.fork = [] ∨ nex'.laz = nex.laz) :=
    fun h => by subst h; exact ⟨hnd, fun z hz _ => hz, hlab, Or.inr rfl⟩
  unfold pastL at e
  split at e
  · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    exact idt e.1.symm
  · rcases hh : hinted cod nom with _ | _ | _
    · rw [hh] at e; cases e
    · rw [hh] at e
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
      exact idt e.1.symm
    · rw [hh] at e
      obtain ⟨o, g1, e1, e⟩ := bind_some e
      obtain ⟨rfl, rfl⟩ := Raw.emit_lab e1
      obtain ⟨_, g2, e2, e⟩ := bind_some e
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rcases nex with ⟨⟨s, f, bd⟩, th⟩
      have hrf' := hrf hh
      simp only [sure_mk, fork_mk, bond_mk] at hnd hlt hrf' ⊢
      refine ⟨?_, ?_, hlab, by simp⟩
      · rw [labsOf_mk] at hnd
        simp only [labsOf_mk, bondEntries, entries, forkEntries, List.map_append, List.map_cons, List.map_nil,
          List.append_nil, List.cons_append, List.nil_append, List.nodup_cons]
        refine ⟨fun hm => ?_, ?_⟩
        · have : g.bo ∈ labsOf (mk s f bd) := by
            rw [labsOf_mk]; rcases List.mem_append.mp hm with h | h
            · exact List.mem_append_right _ h
            · exact List.mem_append_left _ h
          obtain ⟨e, he, he'⟩ := List.mem_map.mp this
          have := hlt e he; omega
        · exact List.perm_append_comm.nodup_iff.mp hnd
      · intro z hz hzc
        simp only [placesL, placesB, placesF, List.mem_append, List.mem_cons, List.append_nil,
          List.nil_append, List.not_mem_nil, or_false] at hz
        rw [placesL]
        rcases hz with (rfl | hz) | hz
        · simp only at hzc; omega
        · have := mem_labsOf_of_places (π := [g.bo]) (l := mk s f []) (by rw [placesL]; simpa [placesB] using hz)
          rw [labsOf_mk] at this
          simp only [bondEntries, List.map_nil, List.nil_append] at this
          have := hrf' _ this; omega
        · exact List.mem_append_left _ hz

theorem copyLazyL_fork_nil {o : Nat} {a b l : Lazy S} {g g' : Gen Map} (h : copyLazyL o a b g = some (l, g'))
    (ha : a.fork = []) (hb : b.fork = []) : l.fork = [] := by
  rcases a with ⟨s1, f1, b1⟩
  have ha' : f1 = [] := ha
  subst ha'
  rw [copyLazyL] at h
  obtain ⟨⟨ned, ops⟩, g1, h1, h⟩ := bind_some h
  obtain ⟨_, g2, h2, h⟩ := bind_some h
  obtain ⟨fork, g3, h3, h⟩ := bind_some h
  obtain ⟨bond, g4, h4, h⟩ := bind_some h
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rw [hb] at h3
  simp only [List.isEmpty_nil, if_true, pure_apply, Option.some.injEq, Prod.mk.injEq] at h3
  exact h3.1.symm

/-- **`+copy` of two trees one ghost places**: placed by it, labels apart, labels from the two. -/
theorem copyL_place {P : Nat → Place} {first nex : NextL S} {second : Lazy S} {g g' : Gen Map}
    (e : (copyL first second : CM Map (NextL S)) g = some (nex, g')) (ha : PlacedL P [] first.laz)
    (hb : PlacedL P [] second) (na : (labsOf first.laz).Nodup) (nb : (labsOf second).Nodup) :
    (labsOf nex.laz).Nodup ∧ PlacedL P [] nex.laz ∧
      (∀ x ∈ labsOf nex.laz, x ∈ labsOf first.laz ∨ x ∈ labsOf second) ∧
      (first.laz.fork = [] → second.fork = [] → nex.laz.fork = []) := by
  unfold copyL at e
  obtain ⟨o, g1, e1, e⟩ := bind_some e
  obtain ⟨laz, g2, e2, e⟩ := bind_some e
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  refine ⟨nodup_copyLazyL e2 ha hb (labUniq_of_nodup _ na) (labUniq_of_nodup _ nb),
    placed_copyLazyL P o [] _ _ _ _ laz e2 ha hb, fun x hx => ?_, fun h1 h2 => copyLazyL_fork_nil e2 h1 h2⟩
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
  exact copyLazyL_lab (Q := fun n => n ∈ labsOf first.laz ∨ n ∈ labsOf second) o _ _ _ _ laz e2
    (fun e he => Or.inl (List.mem_map_of_mem he)) (fun e he => Or.inr (List.mem_map_of_mem he)) e' he'

/-- **`+copy` of each `by` in turn**, all placed by one ghost. -/
theorem copyAll_place {P : Nat → Place} : ∀ (nex : NextL S) (bys : List (Lazy S)) {g g' : Gen Map} {r : NextL S},
    (copyAll nex bys : CM Map (NextL S)) g = some (r, g') → PlacedL P [] nex.laz → (labsOf nex.laz).Nodup →
    (∀ b ∈ bys, PlacedL P [] b ∧ (labsOf b).Nodup) →
    (labsOf r.laz).Nodup ∧ PlacedL P [] r.laz ∧ (∀ x ∈ labsOf r.laz, x ∈ labsOf nex.laz ∨ ∃ b ∈ bys, x ∈ labsOf b)
  | nex, [], g, g', r, e, hp, hn, _ => by
    unfold copyAll at e
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨hn, hp, fun x hx => Or.inl hx⟩
  | nex, b :: rest, g, g', r, e, hp, hn, hb => by
    unfold copyAll at e
    obtain ⟨nex1, g1, e1, e⟩ := bind_some e
    obtain ⟨n1, p1, l1, -⟩ := copyL_place e1 hp (hb b List.mem_cons_self).1 hn (hb b List.mem_cons_self).2
    obtain ⟨n2, p2, l2⟩ := copyAll_place nex1 rest e p1 n1 (fun c hc => hb c (List.mem_cons_of_mem _ hc))
    refine ⟨n2, p2, fun x hx => ?_⟩
    rcases l2 x hx with h | ⟨c, hc, h⟩
    · rcases l1 x h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨b, List.mem_cons_self, h⟩
    · exact Or.inr ⟨c, List.mem_cons_of_mem _ hc, h⟩

#check @pastL_place
#check @copyL_place
#check @copyAll_place
#check @shapeDeep
#check @sixCold
#check @shapeOK_of_deep
#check @shapeDeep_of_pure
#check @labsOf
#check @rfLabs
#check @placed_extend
#check @labUniq_of_nodup
#check @placesB_head
#check @placesF_head
#check @rf_fresh

end Comp
end SkaModel
end Formalization
