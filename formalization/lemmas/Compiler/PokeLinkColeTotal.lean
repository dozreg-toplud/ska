import lemmas.Compiler.PokeLinkColeMatch
import lemmas.Compiler.Lib
import lemmas.Ska.RunNest

/-!
# `+cole-match` returns (track P, README Gaps 23)

`Compiler/PokeLinkColeMatch.lean` proves the SHAPE of the answer of `+cole-match` (a crash,
`~` or `[~ ring]`) on the cut of `tools/gen/cmcut.py`, without running a test.  Here its
TOTALITY, on the inputs the pokes give it:

* the bell's code requirement `less.b` is `Tidy` (`Ska/PassMeasureK.lean`);
* `seek` is a cape;
* `core` is a jug of sets whose elements are tidy sock cells (`JugSets`, `JugElems TidyCell`:
  clauses of `RegsOK`);
* `arms` is a jug of sets, `hot` a set.

`+cole-match` can crash only in `huge:so` (lines 215 to 240 of the library: a cape that is a
cell over an atom, or the cape `|` over a cell against an atom), and `huge:so` returns on tidy
socks (`huge_tidy`).  Every other gate it calls is total on these nouns: `get:ju`, `has:in`,
`int:ca`, `yea:ca`, `jibe:so`, `hed:so`, `tel:so`, `all:ca`, `peg`.

* `FolRun`, `folRun_of`: what the formula loop runs, in its context;
* `cmFl_some`: the formula loop returns (induction on the data of `template-fol`);
* `cmBody_some`: the work on one tidy template returns;
* `cmTl_some`: the template loop returns (induction on the set);
* `cmPl_some`: the path loop returns (induction on the map);
* **`coleMatchP_some`**: `+cole-match` returns; **`coleMatchP_ans`**: `~` or `[~ ring]`.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Ana FinMap

/-- What the formula loop runs in the rest `K` of its subject `[bat axis template-fol K]`, on
a `template-fol` that is a sock: `hed:so`, `tel:so`, `all:ca` on its cape, and `fol.b`. -/
structure FolRun (K fol : Noun) : Prop where
  hed : ∀ (s : Sock) ax, nock (C cmFlBat (C ax (C s.toNoun K))) cmFHed = some (So.hed s).toNoun
  tel : ∀ (s : Sock) ax hh, nock (C hh (C cmFlBat (C ax (C s.toNoun K)))) cmFTel = some (So.tel s).toNoun
  all : ∀ (c : Cape) d ax, nock (C cmFlBat (C ax (C (C c.toNoun d) K))) cmAll = some (loob (Ca.all c))
  fol : ∀ ax tf, slot? 0x3ff9 (C cmFlBat (C ax (C tf K))) = some fol

set_option maxHeartbeats 2000000 in
/-- The context of the formula loop inside `+cole-match` runs it. -/
theorem folRun_of (nest tmp Tb tps Pb cands Q less fol rest : Noun) :
    FolRun (C nest (C tmp (C Tb (C tps (C Pb (C cands (C Q (C (C (C less fol) rest) ana)))))))) fol := by
  refine ⟨fun s ax => ?_, fun s ax hh => ?_, fun c d ax => ?_, fun ax tf => ?_⟩
  · rw [cmFHed_eq]
    simp [nock_exec, so.lib.arm_at, so_lib_arm, so.hed.arm_at, so_hed_arm, so_hed_gate]
  · rw [cmFTel_eq]
    simp [nock_exec, so.lib.arm_at, so_lib_arm, so.tel.arm_at, so_tel_arm, so_tel_gate]
  · rw [cmAll_eq]
    simp [nock_exec, ca.lib.arm_at, ca_lib_arm, ca.all.arm_at, ca_all_arm, ca_all_gate]
  · simp [nock_exec]

/-- `hed:so` of a sock whose cape is all known, over a cell. -/
theorem so_hed_all {c : Cape} (h : Ca.all c = true) (x y : Noun) :
    ∃ c', So.hed (Sock.mk c (C x y)) = Sock.mk c' x := by
  cases c with
  | yes => exact ⟨_, rfl⟩
  | no => simp [Ca.all] at h
  | cell a b => exact ⟨_, rfl⟩

/-- `tel:so` of a sock whose cape is all known, over a cell. -/
theorem so_tel_all {c : Cape} (h : Ca.all c = true) (x y : Noun) :
    ∃ c', So.tel (Sock.mk c (C x y)) = Sock.mk c' y := by
  cases c with
  | yes => exact ⟨_, rfl⟩
  | no => simp [Ca.all] at h
  | cell a b => exact ⟨_, rfl⟩

set_option maxHeartbeats 4000000 in
/-- **The formula loop returns** on a `template-fol` that is a sock `[c d]` (induction on
`d`). -/
theorem cmFl_some {K fol : Noun} (hK : FolCtx K) (hR : FolRun K fol) (d : Noun) :
    ∀ (c : Cape) (n : Nat), 1 ≤ n → ∃ v, nock (C cmFlBat (C (A n) (C (C c.toNoun d) K))) cmFlBat = some v := by
  induction d with
  | atom a =>
    intro c n _
    rw [← Option.isSome_iff_exists]
    conv => lhs; arg 1; arg 2; rw [cmFlBat_eq]
    cases hall : Ca.all c <;> by_cases e : A a = fol <;>
      simp [nock_exec, hR.all, hR.fol, hall, e, eqCode, loob]
  | cell dh dt ihh iht =>
    intro c n hn
    have hn2 := pegF_pos n hn 2 (by omega)
    have hn3 := pegF_pos n hn 3 (by omega)
    rw [← Option.isSome_iff_exists]
    conv => lhs; arg 1; arg 2; rw [cmFlBat_eq]
    cases hall : Ca.all c
    · simp [nock_exec, hR.all, hall, loob]
    by_cases e : C dh dt = fol
    · simp [nock_exec, hR.all, hR.fol, hall, e, eqCode, loob]
    cases dh with
    | atom a => simp [nock_exec, hR.all, hR.fol, hall, e, eqCode, loob]
    | cell x y =>
      obtain ⟨c1, hc1⟩ := so_hed_all hall (C x y) dt
      obtain ⟨c2, hc2⟩ := so_tel_all hall (C x y) dt
      have eH := hR.hed (Sock.mk c (C (C x y) dt)) (A n)
      have eT := fun hh => hR.tel (Sock.mk c (C (C x y) dt)) (A n) hh
      rw [hc1] at eH
      simp only [hc2] at eT
      simp only [Sock.toNoun] at eH eT
      obtain ⟨v1, h1⟩ := ihh c1 (pegF n 2) hn2
      obtain ⟨v2, h2⟩ := iht c2 (pegF n 3) hn3
      cases v1 <;>
        simp [nock_exec, hR.all, hR.fol, hall, e, eqCode, loob, eH, eT, hK.2.2.1 n hn, hK.2.2.2 n hn, h1, h2]

/-- The subject of the path loop of `+cole-match` at the subtree `co` of `core`. -/
def cmPS (cands Q : Noun) (b : Bell) (sek : Cape) (co ar hot : Noun) : Noun :=
  C cmPlBat (C cands (C Q (C (C (C b.less.toNoun b.fol) (C sek.toNoun (C co (C ar hot)))) ana)))

/-- A set of tidy sock cells. -/
def TplSet (q : Noun) : Prop := Tree q ∧ ∀ x ∈ preorder q, TidyCell x

set_option maxHeartbeats 8000000 in
/-- **The work on one tidy template returns**, at a node `[[p q] l r]` of `core`. -/
theorem cmBody_some (cands Q : Noun) (b : Bell) (sek : Cape) (p q l r ar hot tps : Noun) (hb : Tidy b.less)
    (hhot : IsSet mugF hot) (c : Cape) (d : Noun) (ht : TidyC c d) :
    ∃ v, nock (C (C c.toNoun d) (C cmTlBat (C tps (cmPS cands Q b sek (C (C p q) (C l r)) ar hot)))) cmBody
      = some v ∧ UnitAtom v := by
  suffices h : ∃ v, nock (C (C c.toNoun d) (C cmTlBat (C tps (cmPS cands Q b sek (C (C p q) (C l r)) ar hot))))
      cmBody = some v from by
    obtain ⟨v, hv⟩ := h
    exact ⟨v, hv, cmBody_ans (fun nest tmp tps => folCtx_of nest tmp cmTlBat tps cmPlBat cands Q _) hv⟩
  have hint := ca_int_pill sek c
  have hyea := ca_yea_pill (Ca.int sek c)
  obtain ⟨nx, hnx⟩ := Ana.huge_tidy (a := b.less) (b := Sock.mk c d) hb ht
  have hhuge := so_huge_gate (C so.battery lib) b.less (Sock.mk c d)
  rw [hnx] at hhuge
  have hjibe := so_jibe_gate (C so.battery lib) b.less (Sock.mk c d)
  have hhed := so_hed_gate (C so.battery lib) (Sock.mk c d)
  obtain ⟨c', d', hcd⟩ := Comp.so_hed_mk c d
  rw [hcd] at hhed
  have esk : (Sock.mk c d).toNoun = C c.toNoun d := rfl
  have esk' : (Sock.mk c' d').toNoun = C c'.toNoun d' := rfl
  rw [esk] at hhuge hjibe hhed
  rw [esk'] at hhed
  simp only [Option.map_some] at hhuge
  have hK := fun ns => folCtx_of ns (C c.toNoun d) cmTlBat tps cmPlBat cands Q
    (C (C b.less.toNoun b.fol) (C sek.toNoun (C (C (C p q) (C l r)) (C ar hot))))
  have hR := fun ns => folRun_of ns (C c.toNoun d) cmTlBat tps cmPlBat cands Q b.less.toNoun b.fol
    (C sek.toNoun (C (C (C p q) (C l r)) (C ar hot)))
  have hfl := fun ns => cmFl_some (hK ns) (hR ns) d' c' 2 (by omega)
  have hfa := fun ns v h => cmFl_ans (hK ns) (C c'.toNoun d') 2 v (by omega) h
  rw [← Option.isSome_iff_exists]
  unfold cmPS
  rw [cmBody_eq, cmTmplTest_eq, cmNest_eq, cmJibe_eq, cmHed_eq]
  cases hy : Ca.yea (Ca.int sek c) with
  | cons y ys =>
    rw [hy] at hyea
    simp [nock_exec, ca.lib.arm_at, ca_lib_arm, ca.yea.arm_at, ca_yea_arm, ca.int.arm_at, ca_int_arm, hint, hyea,
      listN, eqCode]
  | nil =>
    rw [hy] at hyea
    obtain ⟨axe, hax⟩ := hfl (loob nx)
    have ha := hfa (loob nx) axe hax
    cases nx with
    | true =>
      simp only [loob, if_true] at hax hhuge
      simp [nock_exec, ca.lib.arm_at, ca_lib_arm, ca.yea.arm_at, ca_yea_arm, ca.int.arm_at, ca_int_arm, hint, hyea,
        listN, eqCode, so.lib.arm_at, so_lib_arm, so.huge.arm_at, so_huge_arm, hhuge, so.hed.arm_at, so_hed_arm,
        hhed, hax]
    | false =>
      simp only [loob, Bool.false_eq_true, if_false] at hax hhuge
      cases hj : So.jibe b.less (Sock.mk c d) with
      | false =>
        rw [hj] at hjibe
        simp [nock_exec, ca.lib.arm_at, ca_lib_arm, ca.yea.arm_at, ca_yea_arm, ca.int.arm_at, ca_int_arm, hint,
          hyea, listN, eqCode, so.lib.arm_at, so_lib_arm, so.huge.arm_at, so_huge_arm, hhuge, so.jibe.arm_at,
          so_jibe_arm, hjibe, loob]
      | true =>
        rw [hj] at hjibe
        rcases ha with rfl | ⟨m, rfl⟩
        · simp [nock_exec, ca.lib.arm_at, ca_lib_arm, ca.yea.arm_at, ca_yea_arm, ca.int.arm_at, ca_int_arm, hint,
            hyea, listN, eqCode, so.lib.arm_at, so_lib_arm, so.huge.arm_at, so_huge_arm, hhuge, so.jibe.arm_at,
            so_jibe_arm, hjibe, loob, so.hed.arm_at, so_hed_arm, hhed, hax]
        · obtain ⟨t, hev, -⟩ := has_in_pill hot (C p (A m)) hhot
          have hhas := nock_of_eval hev
          rw [cmHot_eq]
          cases t <;>
            simp [nock_exec, ca.lib.arm_at, ca_lib_arm, ca.yea.arm_at, ca_yea_arm, ca.int.arm_at, ca_int_arm, hint,
              hyea, listN, eqCode, so.lib.arm_at, so_lib_arm, so.huge.arm_at, so_huge_arm, hhuge, so.jibe.arm_at,
              so_jibe_arm, hjibe, loob, so.hed.arm_at, so_hed_arm, hhed, hax, ana_l2, in.arm_at, in_arm,
              in.has.arm_at, has_in_arm, hhas]

set_option maxHeartbeats 4000000 in
/-- **The template loop returns** on a set of tidy sock cells (induction on the set). -/
theorem cmTl_some (cands Q : Noun) (b : Bell) (sek : Cape) (p q l r ar hot : Noun) (hb : Tidy b.less)
    (hhot : IsSet mugF hot) {tps : Noun} (ht : Tree tps) :
    (∀ x ∈ preorder tps, TidyCell x) →
    ∃ v, nock (C cmTlBat (C tps (cmPS cands Q b sek (C (C p q) (C l r)) ar hot))) cmTlBat = some v := by
  induction ht with
  | nil =>
    intro _
    rw [← Option.isSome_iff_exists]
    conv => lhs; arg 1; arg 2; rw [cmTlBat_eq]
    simp [nock_exec, eqCode]
  | @node n tl tr _ _ ihl ihr =>
    intro hx
    obtain ⟨c, d, rfl, hcd⟩ := hx n (by simp [preorder])
    obtain ⟨ma, hma, hua⟩ := cmBody_some cands Q b sek p q l r ar hot (C (C c.toNoun d) (C tl tr)) hb hhot c d hcd
    obtain ⟨vl, hl⟩ := ihl (fun x hm => hx x (by simp [preorder, hm]))
    obtain ⟨vr, hr⟩ := ihr (fun x hm => hx x (by simp [preorder, hm]))
    rw [← Option.isSome_iff_exists]
    conv => lhs; arg 1; arg 2; rw [cmTlBat_eq]
    rcases hua with rfl | ⟨m, rfl⟩
    · cases vl <;> simp [nock_exec, eqCode, hma, hl, hr]
    · simp [nock_exec, eqCode, hma]

set_option maxHeartbeats 4000000 in
/-- **The path loop returns** on a map whose values are sets of tidy sock cells, with `cands`
a set (induction on the map). -/
theorem cmPl_some (cands Q : Noun) (b : Bell) (sek : Cape) (ar hot : Noun) (hb : Tidy b.less)
    (hhot : IsSet mugF hot) (hc : IsSet mugF cands) {co : Noun} (hm : IsMap mugF co) :
    (∀ k v, Get co k v → TplSet v) →
    ∃ v, nock (cmPS cands Q b sek co ar hot) cmPlBat = some v := by
  induction hm with
  | nil =>
    intro _
    rw [← Option.isSome_iff_exists]
    unfold cmPS
    conv => lhs; arg 1; arg 2; rw [cmPlBat_eq]
    simp [nock_exec, eqCode]
  | @node p q l r _ _ _ _ ihl ihr =>
    intro hq
    obtain ⟨vl, hl⟩ := ihl (fun k v hg => hq k v (Get.left hg))
    obtain ⟨vr, hr⟩ := ihr (fun k v hg => hq k v (Get.right hg))
    obtain ⟨hqt, hqe⟩ := hq p q Get.here
    obtain ⟨mx, hmx⟩ := cmTl_some cands Q b sek p q l r ar hot hb hhot hqt hqe
    obtain ⟨t, hev, -⟩ := has_in_pill cands p hc
    have hhas := nock_of_eval hev
    rw [← Option.isSome_iff_exists]
    unfold cmPS at hl hr hmx ⊢
    conv => lhs; arg 1; arg 2; rw [cmPlBat_eq, cmAny_eq, cmHasC_eq]
    cases t with
    | false =>
      cases vl <;>
        simp [nock_exec, eqCode, ana_l2, in.arm_at, in_arm, in.has.arm_at, has_in_arm, hhas, loob, hl, hr]
    | true =>
      cases mx <;> cases vl <;>
        simp [nock_exec, eqCode, ana_l2, in.arm_at, in_arm, in.has.arm_at, has_in_arm, hhas, loob, hmx, hl, hr]

/-- `get:by` answers on a jug of sets, and the set under the key is a set. -/
theorem jugSets_getF {a b : Noun} (h : JugSets a) : ∃ g, getF mugF b a = some g ∧ IsSet mugF (unUnit g) := by
  by_cases hx : ∃ s, Get a b s
  · obtain ⟨s, hs⟩ := hx
    exact ⟨_, getF_some h.1 hs, h.2 _ _ hs⟩
  · exact ⟨_, getF_none h.1 (fun v hv => hx ⟨v, hv⟩), IsMap.nil⟩

/-- The sets of a jug whose elements are tidy sock cells. -/
theorem tplSet_of {co : Noun} (hs : JugSets co) (he : JugElems TidyCell co) : ∀ k v, Get co k v → TplSet v :=
  fun k v hg => ⟨Tree.of_isSet (hs.2 k v hg), fun x hx =>
    he k v x (A 0) hg (((mem_preorder_tapList v x).trans (mem_tapList_set (hs.2 k v hg) x)).1 hx)⟩

set_option maxHeartbeats 4000000 in
/-- **`+cole-match` returns** on a bell with a tidy code requirement, a cape, a `core` that is
a jug of sets of tidy sock cells, an `arms` that is a jug of sets, and a set `hot`. -/
theorem coleMatchP_some (b : Bell) (sek : Cape) (co ar hot : Noun) (hb : Tidy b.less) (hco : JugSets co)
    (hte : JugElems TidyCell co) (har : JugSets ar) (hhot : IsSet mugF hot) :
    ∃ v, coleMatchP b.toNoun sek.toNoun co ar hot = some v := by
  obtain ⟨g, hg, hgs⟩ := jugSets_getF (b := b.fol) har
  have hget := ju_get_gate layer2 juIn_layer2 ju.battery b.fol ar g hg
  obtain ⟨v, hv⟩ := cmPl_some (unUnit g) cmBat b sek ar hot hb hhot hgs hco.1 (tplSet_of hco hte)
  rw [← Option.isSome_iff_exists]
  unfold coleMatchP coleMatchCall Bell.toNoun
  unfold cmPS at hv
  by_cases e : unUnit g = A 0
  · rw [e] at hget
    simp [nock_exec, ana_cmArm, cmArm_eq]
    conv => lhs; arg 1; arg 2; rw [cmBat_eq, cmGet_eq]
    simp [nock_exec, ana_l2, ju.arm_at, ju_arm, ju.get.arm_at, ju_get_arm, hget, eqCode]
  · have e' : ¬ A 0 = unUnit g := fun h => e h.symm
    simp [nock_exec, ana_cmArm, cmArm_eq]
    conv => lhs; arg 1; arg 2; rw [cmBat_eq, cmGet_eq]
    simp [nock_exec, ana_l2, ju.arm_at, ju_arm, ju.get.arm_at, ju_get_arm, hget, eqCode, e', hv]

/-- **`+cole-match` answers `~` or `[~ ring]`** on such inputs, where the keys of `core` are
paths. -/
theorem coleMatchP_ans (b : Bell) (sek : Cape) (co ar hot : Noun) (hb : Tidy b.less) (hco : JugSets co)
    (hk : PathKeys co) (hte : JugElems TidyCell co) (har : JugSets ar) (hhot : IsSet mugF hot) :
    coleMatchP b.toNoun sek.toNoun co ar hot = some (A 0) ∨
      ∃ n : Ring, coleMatchP b.toNoun sek.toNoun co ar hot = some (C (A 0) n.toNoun) := by
  obtain ⟨v, hv⟩ := coleMatchP_some b sek co ar hot hb hco hte har hhot
  rcases coleMatchP_ring b.toNoun sek.toNoun co ar hot hco.1 hk with h | h | h
  · rw [h] at hv; cases hv
  · exact Or.inl h
  · exact Or.inr h

end Compiler
end Formalization
