import lemmas.Total.Scc
import lemmas.Total.SccLoopRet

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (T-FLAG) is a theorem: the flags of a whole code table (track TOT, run fifteen, task 3)

The model `LongB` of `long-ska` has no flags, and the scan model `skaPokeB` has no SCC loop.  The flags of an
entry are written once, by the SCC loop of the poke that makes the entry, from the flags of its callees; the old
layer executed (`lemmas/Ska/PokeFlagsCheck.lean`) that the loop run over the SCCs of the WHOLE table, callees
first, from no flags, gives every key the flags the compiler wrote.  So the flags are read here as a function of
the code table:

* `keysByRank code`: the bells of the table sorted by the rank `rkOf` (`Scc.lean`);
* `sccAll code scc`: the SCC of each, in that order: a list with callees first;
* `flagsAll code scc`: `sccLoop` (`lemmas/Ska/PokeFlags.lean`) over that list from no flags;
* `flagOf code scc`: the flag `pure` of a bell, as the driver's table reads it.

**`flagsAll_ret`**: the loop returns on that list and gives flags to exactly the bells of the code table, from
`InvB` (no `%10` at the axis 0, the callees of a nomm have code), (CALLS-COVER) and `SccIs`.  **`scan_flag`**:
(T-FLAG) at `flagOf`.

NOT here: that the loop of ONE poke (over `(flop (tarjan ..))` of the new code, Hoon 1865 to 1910) returns.  It
is `sccLoop_ret` (`SccLoopRet.lean`) once the list of `+tarjan` is known to have callees first; the scan model
of the poke (`anaArm`) does not run the loop at all.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeF

variable {M : Type → Type → Type} [Treap M]

/-- The bells of the code table, sorted by the rank. -/
noncomputable def keysByRank (code : M Bell (VarEntry M)) : List Bell :=
  ((Treap.tap code).map Prod.fst).mergeSort fun a b => decide (rkOf code a ≤ rkOf code b)

/-- **The SCCs of the whole table, callees first**: the SCC of each bell, in the order of the rank. -/
noncomputable def sccAll (code : M Bell (VarEntry M)) (scc : Bell → List Bell) : List (List Bell) :=
  (keysByRank code).map scc

/-- **The flags of a code table**: the SCC loop over the whole table from no flags. -/
noncomputable def flagsAll (code : M Bell (VarEntry M)) (scc : Bell → List Bell) : FlagTab :=
  (sccLoop (realOf code) (fun _ => none) (sccAll code scc)).getD fun _ => none

/-- The flag `pure` of a bell, as the driver's table reads it. -/
noncomputable def flagOf (code : M Bell (VarEntry M)) (scc : Bell → List Bell) : Bell → Option Bool :=
  fun b => (flagsAll code scc b).map (·.1)

theorem mem_keysByRank (code : M Bell (VarEntry M)) (b : Bell) :
    b ∈ keysByRank code ↔ ∃ m, realOf code b = some m := by
  unfold keysByRank
  rw [List.mem_mergeSort]
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    exact ⟨p.2.nomm, by simp [realOf, (Treap.mem_tap code p.1 p.2).mp hp]⟩
  · rintro ⟨m, hm⟩
    have hb' : (Treap.get code b).map (·.nomm) = some m := hm
    obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.mp hb'
    exact List.mem_map.mpr ⟨(b, e), (Treap.mem_tap code b e).mpr he, rfl⟩

theorem keysByRank_sorted (code : M Bell (VarEntry M)) :
    (keysByRank code).Pairwise fun a b => rkOf code a ≤ rkOf code b := by
  have h := List.pairwise_mergeSort (le := fun a b => decide (rkOf code a ≤ rkOf code b))
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at h1 h2 ⊢; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) ((Treap.tap code).map Prod.fst)
  exact h.imp (fun h => by simpa using h)

/-- **The SCC loop returns on the whole table from no flags**, and gives flags to exactly the bells of the code
table. -/
theorem flagsAll_ret {lib : Lib} {L : LongB M} (hI : InvB lib L) (hcov : CallsCover L.code)
    {scc : Bell → List Bell} (hs : SccIs L.code scc) :
    ∃ G, sccLoop (realOf L.code) (fun _ => none) (sccAll L.code scc) = some G ∧
      ∀ c, (∃ p, G c = some p) ↔ ∃ m, realOf L.code c = some m := by
  obtain ⟨G, hG, hd⟩ := sccLoop_ret (realOf L.code) (sccAll L.code scc) (fun _ => none) (by
    intro D S rest e b hb
    obtain ⟨l1, l2', el, rfl, e2⟩ := List.map_eq_append_iff.mp e
    obtain ⟨x, l2, rfl, rfl, -⟩ := List.map_eq_cons_iff.mp e2
    have hx : ∃ m, realOf L.code x = some m :=
      (mem_keysByRank L.code x).mp (by rw [el]; exact List.mem_append_right _ List.mem_cons_self)
    obtain ⟨n, hn⟩ := sccIs_code hs x hx b hb
    refine ⟨n, hn, annot_noAx0' (hI.codeOK b n hn), fun c hc => ?_⟩
    by_cases hcs : c ∈ scc x
    · exact Or.inr (Or.inl hcs)
    · refine Or.inr (Or.inr ?_)
      have hxb := (hs.1 x b).mp hb
      have hxc : CReach L.code x c := hxb.1.trans (CReach.one (calls_of_callB hcov hn hc))
      have hlt : rkOf L.code c < rkOf L.code x := rkOf_lt hxc (fun hcx => hcs ((hs.1 x c).mpr ⟨hxc, hcx⟩))
      have hck : c ∈ keysByRank L.code := (mem_keysByRank L.code c).mpr (scan_closed hI b n hn c hc)
      have hp := keysByRank_sorted L.code
      rw [el] at hck hp
      obtain ⟨-, hp2, -⟩ := List.pairwise_append.mp hp
      rcases List.mem_append.mp hck with h1 | h2
      · exact List.mem_flatten.mpr ⟨scc c, List.mem_map.mpr ⟨c, h1, rfl⟩, sccIs_self hs c⟩
      · exfalso
        rcases List.mem_cons.mp h2 with rfl | h3
        · exact Nat.lt_irrefl _ hlt
        · have := (List.pairwise_cons.mp hp2).1 c h3
          omega)
  refine ⟨G, hG, fun c => ?_⟩
  rw [hd c]
  constructor
  · rintro (⟨p, hp⟩ | h)
    · cases hp
    · obtain ⟨S, hS, hc⟩ := List.mem_flatten.mp h
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hS
      exact sccIs_code hs x ((mem_keysByRank L.code x).mp hx) c hc
  · intro h
    exact Or.inr (List.mem_flatten.mpr ⟨scc c, List.mem_map.mpr ⟨c, (mem_keysByRank L.code c).mpr h, rfl⟩,
      sccIs_self hs c⟩)

/-- **(T-FLAG) is a theorem**: every bell of the code table has its flag in `flagOf`. -/
theorem scan_flag {lib : Lib} {L : LongB M} (hI : InvB lib L) (hcov : CallsCover L.code)
    {scc : Bell → List Bell} (hs : SccIs L.code scc) :
    ∀ b m, realOf L.code b = some m → ∃ pu, flagOf L.code scc b = some pu := by
  intro b m hb
  obtain ⟨G, hG, hd⟩ := flagsAll_ret hI hcov hs
  obtain ⟨p, hp⟩ := (hd b).mpr ⟨m, hb⟩
  exact ⟨p.1, by simp [flagOf, flagsAll, hG, hp]⟩

end Formalization.SkaModel.Total
