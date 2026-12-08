import lemmas.Ska.MeanRunStep
import lemmas.Ska.MeanRunAsk

/-!
# `+soft-bond` and `%mean`'s prologue at `MI` and `OS` (track W28u)

`+soft-bond` emits three hops `l = bo`, `o = bo + 1`, `h = bo + 2`, tags `o`, and moves the entry `c` at the
goal's target `call` to `o` with head `h`; the new top is the bond `(o, ofSure laz.sure)` under a bunt root at
`h`.  What the moved entry needs at `o` is the root clause of `c` against `laz.sure` (`hroot`): for the call
paths it is the old tree clause at `(call, laz)` once `c` is bonded (`hbond`), for `%mean`'s prologue
(`+soft-new` then `+soft-bond`) the root of `subNed` at a pure path of `subNed` itself.  No OLD entry of the
stack is at `o` or `h` (`MI.elt`: every entry label is below the old `bo`), so the moved entry meets only the
new bond.

* **`mi_bondMove`**, **`os_bondMove`**: the move, after any step that keeps what `MI` reads.
* **`mo_softBond`**: the whole of `+soft-bond`.
* **`mo_softBondK`**, **`mo_meanBondK`**: the fields `hsoftBond` (from `hbond`) and `hmeanBond` of
  `kuStepsGS_DMO`, in its relative form.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- The entries of the bond `+soft-bond` leaves: the bond at `o`, the root and the riders at `h`, the riders'
entries. -/
theorem elEs_bondTop {Γ : Type} {R : List (Lazy S)} {γ : Γ} {o h : Nat} {sur : Sure S} {p : Nat × Lazy S}
    (hp : p ∈ elEs ((CGoalL.next (mk Sure.bunt [] [(o, ofSure sur)]) (jmp0 h), R, γ) : GEl S Γ)) :
    p = (o, ofSure sur) ∨ p.1 = h ∨ ∃ r ∈ R, p ∈ entries r := by
  rw [elEs_nextF, fEs] at hp
  obtain ⟨l, hl, hpl⟩ := List.mem_flatMap.mp hp
  rw [treeEs, List.mem_cons] at hpl
  rcases hpl with rfl | hpe
  · exact Or.inr (Or.inl rfl)
  rcases List.mem_cons.mp hl with rfl | hl
  · simp only [entries, bondEntries, forkEntries, entries_ofSure, List.append_nil, List.mem_singleton] at hpe
    exact Or.inl hpe
  · exact Or.inr (Or.inr ⟨l, hl, hpe⟩)

/-- An entry of a rider of a `%next` element is an entry of the element. -/
theorem mem_elEs_rider {Γ : Type} {laz : Lazy S} {th : Jmp} {R : List (Lazy S)} {γ : Γ} {r : Lazy S} (hr : r ∈ R)
    {p : Nat × Lazy S} (hp : p ∈ entries r) : p ∈ elEs ((CGoalL.next laz th, R, γ) : GEl S Γ) := by
  rw [elEs_nextF, fEs]
  exact List.mem_flatMap.mpr ⟨r, List.mem_cons_of_mem _ hr, List.mem_cons_of_mem _ hp⟩

/-- **The soft map after the move**: away from the new key `o`, an entry is the old one at that key. -/
theorem get_bondMove {sf : Map SoftCall} {call o k : Nat} {c c0 : SoftCall} (hk : k ≠ o)
    (h : HoonMap.get (HoonMap.put (HoonMap.del sf call) o c) k = some c0) : HoonMap.get sf k = some c0 := by
  rw [HoonMap.get_put, if_neg hk, HoonMap.get_del] at h
  split at h
  · cases h
  · exact h

/-- **The move of `+soft-bond` at `MI`**: from `MI` before the three hops (any step that keeps what `MI`
reads, with `o` and `h` from the old `bo` on and below the new one), the entry `c` at the target moves to `o`
with head `h`; the new top is the bond at `o` under a bunt root at `h`.  At `o` only the bond is, which
`hroot` covers; at `h` no moved entry is (`klt`); every other entry is old (`elt`). -/
theorem mi_bondMove {Γ : Type} {laz : Lazy S} {th : Jmp} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)}
    {s : GenSf Map} {g' : Comp.Gen Map} {o h l : Nat} {c : SoftCall} (D : MI ((CGoalL.next laz th, R, γ) :: Gs) s)
    (hk : TieKeep s.g g') (hl : LabLt g') (hbo : s.g.bo ≤ g'.bo) (ho : s.g.bo ≤ o) (ho' : o < g'.bo)
    (hh : s.g.bo ≤ h) (hh' : h < g'.bo) (hho : h ≠ o) (hc : HoonMap.get s.soft th.there = some c)
    (hroot : c.kin = 2 → ∀ r, NRoot c.ned r → SureRoot laz.sure r ∨ r ∈ reqRegsC c ∨ OpDefd g'.blocks r) :
    MI ((CGoalL.next (mk Sure.bunt [] [(o, ofSure laz.sure)]) (jmp0 h), R, γ) :: Gs)
      ⟨g', HoonMap.put (HoonMap.del s.soft th.there) o { c with head := h, last := l }⟩ := by
  have hput : ∀ k c0, HoonMap.get (HoonMap.put (HoonMap.del s.soft th.there) o { c with head := h, last := l }) k =
      some c0 → (k = o ∧ c0 = { c with head := h, last := l }) ∨ (k ≠ o ∧ HoonMap.get s.soft k = some c0) :=
    fun k c0 hk0 => by
      by_cases e : k = o
      · subst e; rw [HoonMap.get_put, if_pos rfl] at hk0; cases hk0; exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨e, get_bondMove e hk0⟩
  have old : ∀ e ∈ (CGoalL.next laz th, R, γ) :: Gs, ∀ p ∈ elEs e,
      MeanSureAt g' (HoonMap.put (HoonMap.del s.soft th.there) o { c with head := h, last := l }) p.1 p.2.sure :=
    fun e he p hp c0 hc0 hkin hh0 r hr => by
      rcases hput _ c0 hc0 with ⟨e1, -⟩ | ⟨-, hc1⟩
      · exact absurd (D.elt e he p hp) (by rw [e1]; exact Nat.not_lt.mpr ho)
      · exact (D.tree e he p hp c0 hc1 hkin hh0 r hr).imp_right (Or.imp_right (hk.ops r))
  have oldTop : ∀ e ∈ Gs, e ∈ (CGoalL.next laz th, R, γ) :: Gs := fun e he => List.mem_cons_of_mem _ he
  refine ⟨fun k c0 hc0 hkin hreq => ?_, fun k c0 hc0 => ?_, fun e he p hp => ?_, hl, fun k c0 hc0 hh0 => ?_,
    fun e he p hp => ?_⟩
  · rcases hput k c0 hc0 with ⟨-, rfl⟩ | ⟨-, hc1⟩
    · exact (D.tie _ c hc hkin hreq).mono hk
    · exact (D.tie k c0 hc1 hkin hreq).mono hk
  · rcases hput k c0 hc0 with ⟨-, rfl⟩ | ⟨-, hc1⟩
    · exact D.out _ c hc
    · exact D.out k c0 hc1
  · rcases List.mem_cons.mp he with rfl | he
    · rcases elEs_bondTop hp with rfl | hph | ⟨r, hr, hpr⟩
      · intro c0 hc0 hkin hh0 r hr
        rcases hput _ c0 hc0 with ⟨-, rfl⟩ | ⟨e1, -⟩
        · exact hroot hkin r hr
        · exact absurd rfl e1
      · intro c0 hc0 hkin hh0 r hr
        rcases hput _ c0 hc0 with ⟨e1, -⟩ | ⟨-, hc1⟩
        · exact absurd (hph.symm.trans e1) hho
        · exact absurd (D.klt _ c0 hc1 hh0) (by rw [hph]; exact Nat.not_lt.mpr hh)
      · exact old _ (List.mem_cons_self ..) p (mem_elEs_rider hr hpr)
    · exact old e (oldTop e he) p hp
  · rcases hput k c0 hc0 with ⟨rfl, -⟩ | ⟨-, hc1⟩
    · exact ho'
    · exact Nat.lt_of_lt_of_le (D.klt k c0 hc1 hh0) hbo
  · rcases List.mem_cons.mp he with rfl | he
    · rcases elEs_bondTop hp with rfl | hph | ⟨r, hr, hpr⟩
      · exact ho'
      · rw [hph]; exact hh'
      · exact D.ltAt (List.mem_cons_self ..) (mem_elEs_rider hr hpr) hbo
    · exact D.ltAt (oldTop e he) hp hbo

/-- **The move of `+soft-bond` at `OS`**: at the new key `o` no old tree has an entry (`MI.elt`) and the new
tree's only entry is there; at every other key the soft map is the old one there or has no entry, and the new
tree has no entry. -/
theorem os_bondMove {Γ : Type} {laz : Lazy S} {th : Jmp} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)}
    {s : GenSf Map} {g' : Comp.Gen Map} {o h l : Nat} {c : SoftCall} (D : MI ((CGoalL.next laz th, R, γ) :: Gs) s)
    (O : OS ((CGoalL.next laz th, R, γ) :: Gs) s) (hk : TieKeep s.g g') (ho : s.g.bo ≤ o) (sur : Sure S) :
    OS ((CGoalL.next (mk Sure.bunt [] [(o, ofSure sur)]) (jmp0 h), R, γ) :: Gs)
      ⟨g', HoonMap.put (HoonMap.del s.soft th.there) o { c with head := h, last := l }⟩ := by
  rw [os_cons, elTrees_next] at O ⊢
  have hT : AllOneSide s (R ++ Gs.flatMap elTrees) := allOneSide_sublist O (List.sublist_cons_self _ _)
  -- every entry of the old trees is below the old `bo`
  have lt : ∀ t ∈ R ++ Gs.flatMap elTrees, ∀ q ∈ entries t, q.1 < s.g.bo := fun t ht q hq => by
    rcases List.mem_append.mp ht with ht | ht
    · exact D.ltAt (List.mem_cons_self ..) (mem_elEs_rider ht hq) (Nat.le_refl _)
    · obtain ⟨e, he, hte⟩ := List.mem_flatMap.mp ht
      rcases e with ⟨G, R', γ'⟩
      refine D.ltAt (List.mem_cons_of_mem _ he) ?_ (Nat.le_refl _)
      cases G with
      | next l0 th0 =>
        rw [elEs_nextF, fEs]
        exact List.mem_flatMap.mpr ⟨t, hte, List.mem_cons_of_mem _ hq⟩
      | pick y n =>
        simp only [elTrees, gLaz, List.nil_append] at hte
        unfold elEs riderEs
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, hte, List.mem_append_right _ hq⟩)
      | done =>
        simp only [elTrees, gLaz, List.nil_append] at hte
        unfold elEs riderEs
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, hte, List.mem_append_right _ hq⟩)
  have newE : entries (mk Sure.bunt [] [(o, ofSure sur)] : Lazy S) = [(o, ofSure sur)] := by
    simp [entries, bondEntries, forkEntries, entries_ofSure]
  refine ⟨fun k c0 hc0 hkin hh0 r hr hnd hnq => ?_, fun t ht => ?_⟩
  · by_cases hko : k = o
    · refine List.pairwise_cons.mpr ⟨fun b hb x hx y hy hxk hyk => ?_,
        List.pairwise_of_forall_mem_list fun a ha b hb x hx y hy hxk hyk => ?_⟩
      · exact absurd (lt b hb y hy) (by rw [hyk, hko]; exact Nat.not_lt.mpr ho)
      · exact absurd (lt a ha x hx) (by rw [hxk, hko]; exact Nat.not_lt.mpr ho)
    · refine List.pairwise_cons.mpr ⟨fun b hb x hx y hy hxk hyk => ?_,
        hT.1 k c0 (get_bondMove hko hc0) hkin hh0 r hr (fun d => hnd (hk.ops r d)) hnq⟩
      rw [newE, List.mem_singleton] at hx
      subst hx
      exact absurd hxk.symm hko
  · rcases List.mem_cons.mp ht with rfl | ht
    · rw [newE]; intro k c0 _ _ _ r _ _ _; exact List.pairwise_singleton _ _
    · intro k c0 hc0 hkin hh0 r hr hnd hnq
      by_cases hko : k = o
      · exact List.pairwise_of_forall_mem_list fun x hx y hy hxk hyk =>
          absurd (lt t ht x hx) (by rw [hxk, hko]; exact Nat.not_lt.mpr ho)
      · exact hT.2 t ht k c0 (get_bondMove hko hc0) hkin hh0 r hr (fun d => hnd (hk.ops r d)) hnq

/-- **`+soft-bond` at `MI` and `OS`**: three hops at `bo`, `bo + 1`, `bo + 2` and a tag (what `MI` reads grows),
then the move (`mi_bondMove`, `os_bondMove`), given the moved entry's root clause against the goal's sure need. -/
theorem mo_softBond {Γ : Type} (nex : NextL S) (region : List Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (s : GenSf Map) (x : NextL S) (s' : GenSf Map) (e : Comp.softBond nex region s = some (x, s'))
    (D : MI ((nex.goal, R, γ) :: Gs) s) (O : OS ((nex.goal, R, γ) :: Gs) s)
    (hroot : ∀ c, HoonMap.get s.soft nex.th.there = some c → c.kin = 2 → ∀ r, NRoot c.ned r →
      SureRoot nex.laz.sure r ∨ r ∈ reqRegsC c ∨ OpDefd s.g.blocks r) :
    MI ((x.goal, R, γ) :: Gs) s' ∧ OS ((x.goal, R, γ) :: Gs) s' := by
  unfold Comp.softBond at e
  obtain ⟨l, s1, e1, e⟩ := sbind_some e
  obtain ⟨o, s2, e2, e⟩ := sbind_some e
  obtain ⟨h, s3, e3, e⟩ := sbind_some e
  obtain ⟨u, s4, e4, e⟩ := sbind_some e
  obtain ⟨c, hc, e⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨g1, f1, rfl⟩ := liftS_some e1
  obtain ⟨g2, f2, rfl⟩ := liftS_some e2
  obtain ⟨g3, f3, rfl⟩ := liftS_some e3
  obtain ⟨g4, f4, rfl⟩ := liftS_some e4
  dsimp only at f2 f3 f4 hc
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨T1, L1, B1⟩ := tieKeep_emit_lab f1 D.lab
  obtain ⟨T2, L2, B2⟩ := tieKeep_emit_lab f2 L1
  obtain ⟨T3, L3, B3⟩ := tieKeep_emit_lab f3 L2
  have T4 := (NC.setTag' o region).tg g3 u g4 L3 f4
  have F4 := (NC.setTag' o region).fnj g3 u g4 L3 f4
  have lo := emit_lt f2
  have lh := emit_lt f3
  obtain ⟨rfl, -⟩ := emit_lab f1
  obtain ⟨rfl, -⟩ := emit_lab f2
  obtain ⟨rfl, -⟩ := emit_lab f3
  have T : TieKeep s.g g4 := T1.trans (T2.trans (T3.trans T4))
  have hb4 : g3.bo ≤ g4.bo := F4.1
  exact ⟨mi_bondMove (laz := nex.laz) (th := nex.th) D T F4.2.1 (by omega) B1 (by omega) (by omega) (by omega)
    (by omega) hc (fun hkin r hr => (hroot c hc hkin r hr).imp_right (Or.imp_right (T.ops r))),
    os_bondMove (laz := nex.laz) (th := nex.th) D O T B1 _⟩

/-- **`hsoftBond` of `kuStepsGS_DMO`** (its relative form), from `hbond`: a `%mean` entry at the target is
bonded (its head is not its key), so the old tree clause at `(call, laz)` gives the moved entry's root. -/
theorem mo_softBondK {Γ : Type}
    (hbond : ∀ (Gs : List (GEl S Γ)) (s : GenSf Map), AndI (DI (Map := Map)) (AndI (MI (Map := Map)) OS) Gs s →
      ∀ k, Bonded s.soft k)
    (nex : NextL S) (region : List Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) :
    KeepI GenSf.g (AndI (DI (Map := Map)) (AndI (MI (Map := Map)) OS) ((nex.goal, R, γ) :: Gs)) (fun _ => True)
      (sarR nex.laz) (Comp.softBond (Map := Map) nex region) noD (softX fun _ => [])
      (fun x => ThenI DI (AndI (MI (Map := Map)) OS) ((x.goal, R, γ) :: Gs)) :=
  fun s x s' _ e i _ _ => mo_softBond nex region R γ Gs s x s' e i.2.1 i.2.2 fun c hc hkin r hr =>
    i.2.1.tree _ (List.mem_cons_self ..) (nex.th.there, nex.laz)
      (by rw [show nex.goal = CGoalL.next nex.laz nex.th from rfl, elEs_nextF, fEs]
          exact List.mem_flatMap.mpr ⟨_, List.mem_cons_self .., List.mem_cons_self ..⟩)
      c hc hkin (hbond _ s i _ c hc hkin) r hr

/-- The root of a need is at a pure path of it. -/
theorem proot_of_nroot : ∀ {n : Need} {r : Nat}, NRoot n r → PRoot n r
  | Need.this _, _, h => h ▸ PRoot.this _
  | Need.both _ _ _, _, h => h ▸ PRoot.both _ _ _
  | Need.pair _ _, _, h => h.elim
  | Need.none, _, h => h.elim

/-- **`hmeanBond` of `kuStepsGS_DMO`** (its relative form, no premise): `+soft-new` puts the `%mean` entry at the
prologue with its head its key and no `req` (`mi_new`, `allOneSide_new`), then `+soft-bond` moves it; its root
is the root of `subNed`, at a pure path of the bond's sure need `⟨subNed, ∅⟩`. -/
theorem mo_meanBondK {Γ : Type} (prol : Nat) (b : Bell) (subNed : Need) (t : Nat) (aux : Option (Nat × Noun))
    (region : List Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) :
    KeepI GenSf.g (AndI (DI (Map := Map)) (AndI (MI (Map := Map)) OS)
        ((CGoalL.next (ofSure ⟨subNed, HoonSet.empty⟩) (jmp0 prol), R, γ) :: Gs)) (fun _ => True)
      (sarR (ofSure (⟨subNed, HoonSet.empty⟩ : Sure S))) (meanBondS (S := S) (Map := Map) prol b subNed t aux region)
      noD (softX fun _ => []) (fun x => ThenI DI (AndI (MI (Map := Map)) OS) ((x.goal, R, γ) :: Gs)) := by
  intro s x s' _ e i _ _
  unfold meanBondS at e
  obtain ⟨u, s1, e1, e⟩ := sbind_some e
  simp only [softNew, Option.some.injEq, Prod.mk.injEq] at e1
  obtain ⟨-, rfl⟩ := e1
  refine mo_softBond (⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 prol⟩ : NextL S) region R γ Gs _ x s' e
    (mi_new rfl rfl i.2.1) (allOneSide_new rfl i.2.2) fun c hc hkin r hr => ?_
  simp only [jmp0, HoonMap.get_put, if_pos, Option.some.injEq] at hc
  subst hc
  exact Or.inl ⟨Or.inr (proot_of_nroot hr), toList_empty⟩

/-- **Every soft entry is bonded at the hop after its key** (track C9s): its head is `k + 1` (`+soft-bond` moves
the entry to its second hop, the head the third).  At `Nw = true` an invariant of the run (`kuStepsGS_DMO`). -/
def HeadNext (sf : Map SoftCall) : Prop := ∀ k c, HoonMap.get sf k = some c → c.head = k + 1

theorem HeadNext.bonded {sf : Map SoftCall} (h : HeadNext sf) (k : Nat) : Bonded sf k :=
  fun c hc _ => by rw [h k c hc]; exact Nat.succ_ne_self k

theorem HeadNext.mono {sf0 sf : Map SoftCall} (h : HeadNext sf0) (hm : SoftMono sf0 sf) : HeadNext sf :=
  fun k c hc => by
    obtain ⟨c0, h0, -, eh, -, -⟩ := hm k c hc
    rw [eh]; exact h k c0 h0

/-- **`+soft-bond` leaves `HeadNext`** (track C9s) when every key but its target had it: the moved entry's head is
the third hop, its new key the second; every other entry is one of the map before, at a key other than the
target. -/
theorem headNext_softBond {nex : NextL S} {region : List Nat} {s : GenSf Map} {x : NextL S} {s' : GenSf Map}
    (e : Comp.softBond nex region s = some (x, s'))
    (hB : ∀ k c, k ≠ nex.th.there → HoonMap.get s.soft k = some c → c.head = k + 1) : HeadNext s'.soft := by
  unfold Comp.softBond at e
  obtain ⟨l, s1, e1, e⟩ := sbind_some e
  obtain ⟨o, s2, e2, e⟩ := sbind_some e
  obtain ⟨h, s3, e3, e⟩ := sbind_some e
  obtain ⟨u, s4, e4, e⟩ := sbind_some e
  obtain ⟨c, hc, e⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨g1, f1, rfl⟩ := liftS_some e1
  obtain ⟨g2, f2, rfl⟩ := liftS_some e2
  obtain ⟨g3, f3, rfl⟩ := liftS_some e3
  obtain ⟨g4, f4, rfl⟩ := liftS_some e4
  dsimp only at f2 f3 f4 hc
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨rfl, hg2⟩ := emit_lab f2
  obtain ⟨rfl, -⟩ := emit_lab f3
  intro k c0 hc0
  dsimp only at hc0 ⊢
  by_cases hko : k = g1.bo
  · subst hko
    rw [HoonMap.get_put, if_pos rfl] at hc0
    cases hc0
    show g2.bo = g1.bo + 1
    rw [hg2, emitted_bo]
  · rw [HoonMap.get_put, if_neg hko, HoonMap.get_del] at hc0
    split at hc0
    · cases hc0
    · rename_i hne
      exact hB k c0 (fun h' => hne (by first | exact h' | exact h'.symm)) hc0

/-- **The combined call step at `MI` and `OS`, and `HeadNext`** (track C9s, W28v 7.1): the block (`mo_tail`), the
entry `+soft-new` puts at it (`mi_new`, `allOneSide_new`: no `req`, its head its key), then `+soft-bond` there
(`mo_softBond`): a `%mean` entry's root is the root of its need, at a pure path of the bond's sure need
(`NewSur`); with no entry, an old one at the fresh label is no `%mean` entry (`MI.noMeanAt`).  The entry put is
bonded in the same step (`headNext_softBond`), so `HeadNext` is kept. -/
theorem mo_tailBond {Γ : Type} (b : Blob) (c : Option SoftCall) (sur : Sure S) (region : List Nat) (G : CGoalL S)
    (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (hs : NewSur c sur) (s : GenSf Map) (x : NextL S)
    (s' : GenSf Map) (e : tailBondS (Map := Map) b c sur region s = some (x, s')) (M : MI ((G, R, γ) :: Gs) s)
    (O : OS ((G, R, γ) :: Gs) s) (hB : HeadNext s.soft) :
    (MI ((x.goal, R, γ) :: Gs) s' ∧ OS ((x.goal, R, γ) :: Gs) s') ∧ HeadNext s'.soft := by
  rcases c with _ | e0
  · -- no entry: the block, then the bond when the block is soft (no `%mean` entry at the fresh label)
    unfold tailBondS at e
    obtain ⟨o, s1, e1, e⟩ := sbind_some e
    obtain ⟨u, s2, e2, e⟩ := sbind_some e
    have W1 := mo_tail b (fun _ => sur) (fun _ => []) G R γ Gs s o s1 e1 M O
    simp only [List.map_nil, List.nil_append] at W1
    obtain ⟨g1, e1', rfl⟩ := liftS_some e1
    obtain ⟨rfl, -⟩ := emit_lab e1'
    simp only [pureS_apply, Option.some.injEq, Prod.mk.injEq] at e2
    obtain ⟨-, rfl⟩ := e2
    simp only [withSoft] at e
    by_cases hso : GenSf.isSoft (⟨g1, s.soft⟩ : GenSf Map) s.g.bo = true
    · rw [if_pos hso] at e
      exact ⟨mo_softBond (⟨ofSure sur, jmp0 s.g.bo⟩ : NextL S) region R γ Gs _ x s' e W1.1 W1.2
        fun c0 hc0 hkin => absurd hkin (M.noMeanAt hB.bonded (Nat.le_refl _) c0 hc0),
        headNext_softBond e fun k c _ hc => hB k c hc⟩
    · rw [if_neg hso] at e
      simp only [pureS_apply, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨W1, hB⟩
  · -- an entry: the block, `+soft-new` at it, `+soft-bond` there; a `%mean` entry's root is at a pure path of
    -- the bond's sure need (`NewSur`)
    rw [tailBondS_some] at e
    obtain ⟨o, s1, e1, e⟩ := sbind_some e
    obtain ⟨u, s2, e2, e⟩ := sbind_some e
    have W1 := mo_tail b (fun _ => sur) (fun _ => []) G R γ Gs s o s1 e1 M O
    simp only [List.map_nil, List.nil_append] at W1
    obtain ⟨g1, e1', rfl⟩ := liftS_some e1
    obtain ⟨rfl, -⟩ := emit_lab e1'
    simp only [softNew, Option.some.injEq, Prod.mk.injEq] at e2
    obtain ⟨-, rfl⟩ := e2
    have M2 := mi_new (o := s.g.bo) (c := ⟨e0.kin, e0.b, e0.rin, e0.ned, e0.sur, s.g.bo, s.g.bo, s.g.bo, e0.pro, e0.out,
      e0.aux, []⟩) rfl rfl W1.1
    have O2 := allOneSide_new (o := s.g.bo) (c := ⟨e0.kin, e0.b, e0.rin, e0.ned, e0.sur, s.g.bo, s.g.bo, s.g.bo, e0.pro,
      e0.out, e0.aux, []⟩) rfl W1.2
    refine ⟨mo_softBond (⟨ofSure sur, jmp0 s.g.bo⟩ : NextL S) region R γ Gs _ x s' e M2 O2
      fun c0 hc0 hkin r hr => Or.inl ?_, headNext_softBond e fun k c0 hk hc0 => ?_⟩
    · simp only [jmp0, HoonMap.get_put, if_pos, Option.some.injEq] at hc0
      subst hc0
      rw [hs e0 rfl hkin]
      exact ⟨Or.inr (proot_of_nroot hr), toList_empty⟩
    · dsimp only at hc0
      rw [HoonMap.get_put, if_neg (show ¬ k = s.g.bo from hk)] at hc0
      exact hB k c0 hc0

#check @elEs_bondTop
#check @mem_elEs_rider
#check @get_bondMove
#check @mi_bondMove
#check @os_bondMove
#check @mo_softBond
#check @mo_softBondK
#check @proot_of_nroot
#check @mo_meanBondK
#check @HeadNext
#check @HeadNext.bonded
#check @HeadNext.mono
#check @headNext_softBond
#check @mo_tailBond
#print axioms mo_tailBond

end Raw
end SkaModel
end Formalization
