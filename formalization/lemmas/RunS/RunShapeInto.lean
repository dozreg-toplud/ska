import lemmas.RunS.RunSoftInto
import lemmas.RunS.RunShapeStep

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (ENT-SHAPE): the pieces of `+soft-into` (track RN1, thirty-third run, Fable 5.2, 2026-12-21)

`+soft-into` (Hoon line 5368) makes of an entry at a soft label: the piece of the new part, at the place down
the halves along the way to the axis (`wayPl`), with the need that `+into-need` gives the new part; one piece
for every sibling of the way, asked of the whole edited noun with the need at its axis (`+need-from`), at the
place of the sibling with the prefix grown by its axis; and a piece for the looks of the edited noun, at no
node.  Every step of the way is a step of `+split-need` (`IntoN`), so each piece meets `ShapeTr`
(`softInto_shape`): the halves by `ShapeE.split`, the growth of the prefix by `ShapeE.from`. -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- A piece of a run of `+soft-make`s that has an entry asks something. -/
theorem Mk.nonempty {j : Nat} {way : LazyWay} {s s2 : GenSf TM} {L : PieceL} (h : Mk j way s L s2) :
    ∀ x ∈ L, ∀ b ∈ x.2.2, sureEmpty x.2.1 = false := by
  induction h with
  | nil s => intro x hx; cases hx
  | @cons s s1 s2 d sur b L hm _ ih =>
    intro x hx b' hb'
    rcases List.mem_cons.1 hx with rfl | hx
    · unfold mkPiece at hm
      by_cases he : sureEmpty sur = true
      · rw [if_pos he] at hm
        cases hm
        cases hb'
      · exact Bool.eq_false_iff.2 he
    · exact ih x hx b' hb'

/-- `+into-need` at the axis 1 changes nothing. -/
theorem IntoN.stop_nd {N M axe : Nat} {ned nd : Need} {sibs : List (Bool × Need)} {K : List Pole}
    (I : IntoN N M axe ned nd sibs K) (h : axe ≤ 1) : nd = ned ∧ sibs = [] := by
  cases I with
  | stop _ _ _ _ => exact ⟨rfl, rfl⟩
  | step _ _ _ _ _ _ _ _ _ _ _ _ h2 _ _ _ _ _ _ _ _ => omega

/-- **The need of the new part is of (ENT-SHAPE) at the place down the way.** -/
theorem IntoN.wayShape {cn : Need} : ∀ {N M axe : Nat} {ned nd : Need} {sibs : List (Bool × Need)} {K : List Pole},
    IntoN N M axe ned nd sibs K → ∀ np : Nat × Nat, ShapeE cn np.1 ned np.2 →
    ShapeE cn (wayPl np sibs).1 nd (wayPl np sibs).2 := by
  intro N M axe ned nd sibs K I
  induction I with
  | stop N axe ned h1 => intro np hs; unfold wayPl; exact hs
  | step N N1 M axe h ned nh nt K0 nd sibs K h2 eh S hN hnd' hregs l1 l2 I ih =>
    intro np hs
    obtain ⟨S0, S1⟩ := ShapeE.split (node := np.1) (pre := np.2) hs S
    rw [wayPl]
    apply ih
    cases h
    · exact S1
    · exact S0

/-- **The pieces of the siblings of the way are of (ENT-SHAPE)**: the need of a sibling at its half of the
place (`ShapeE.split`), then asked of the whole edited noun at the prefix grown by its axis (`ShapeE.from`). -/
theorem IntoN.sibShape {cn : Need} {p : SoftPart} :
    ∀ {N M axe : Nat} {ned nd : Need} {sibs : List (Bool × Need)} {K : List Pole},
    IntoN N M axe ned nd sibs K → ∀ (s : Nat) (np : Nat × Nat) (L : PieceL), 1 ≤ s → Jp p.node p.pre s np →
    SibL p s sibs L → ShapeE cn np.1 ned np.2 →
    ∀ x ∈ L, sureEmpty x.2.1 = false → ShapeE cn x.1.1 x.2.1.ned x.1.2 := by
  intro N M axe ned nd sibs K I
  induction I with
  | stop N axe ned h1 =>
    intro s np L _ _ hL _ x hx
    cases hL
    cases hx
  | step N N1 M axe h ned nh nt K0 nd sibs K h2 eh S hN hnd' hregs l1 l2 I ih =>
    intro s np L hs hJ hL hsh x hx he
    obtain ⟨S0, S1⟩ := ShapeE.split (node := np.1) (pre := np.2) hsh S
    cases hL with
    | cons _ _ _ _ L' pl b hpl hrest =>
      rcases List.mem_cons.1 hx with rfl | hx
      · have hoff : (if h then nt else nh) ≠ Need.none := by
          intro e0
          have he' : sureEmpty (⟨if (if h then nt else nh) = Need.none then Need.none
              else fromPath (if h then nt else nh) (2 * s + (if h then 1 else 0)), HoonSet.empty⟩ : Sure LS) =
              false := he
          rw [if_pos e0, sureEmpty_none] at he'
          cases he'
        obtain ⟨node, pre, hr, epl⟩ := hpl hoff
        show ShapeE cn pl.1 (if (if h then nt else nh) = Need.none then Need.none
          else fromPath (if h then nt else nh) (2 * s + (if h then 1 else 0))) pl.2
        rw [if_neg hoff, epl]
        show ShapeE cn node _ (if node = 0 then 1 else Hoon.pegF (2 * s + (if h then 1 else 0)) pre)
        by_cases hn0 : node = 0
        · subst hn0; exact ShapeE.zero _ _ _
        rw [if_neg hn0]
        by_cases hp0 : pre = 0
        · subst hp0; rw [zpeg_zero]; exact ShapeE.pre0 _ _ _
        have hd := hJ (if h then 1 else 0) (by cases h <;> decide) (node, pre) hr
        have hoffS : ShapeE cn node (if h then nt else nh) pre := by
          cases h
          · have e1 : (node, pre) = descend np 0 := hd
            have a1 : node = (descend np 0).1 := congrArg Prod.fst e1
            have a2 : pre = (descend np 0).2 := congrArg Prod.snd e1
            show ShapeE cn node nh pre
            rw [a1, a2]; exact S0
          · have e1 : (node, pre) = descend np 1 := hd
            have a1 : node = (descend np 1).1 := congrArg Prod.fst e1
            have a2 : pre = (descend np 1).2 := congrArg Prod.snd e1
            show ShapeE cn node nt pre
            rw [a1, a2]; exact S1
        exact ShapeE.from (by omega) hoffS _ (by cases h <;> simp <;> omega)
      · refine ih (2 * s + (if h then 0 else 1)) (descend np (if h then 0 else 1)) L' (by omega)
          (Jp.step hJ hs (by cases h <;> decide)) hrest ?_ x hx he
        cases h
        · exact S1
        · exact S0

set_option maxHeartbeats 800000 in
/-- **The pieces of `+soft-into`** (Hoon line 5368) meet `ShapeTr`. -/
theorem softInto_shape {e : LazyEnt LS} {axe : Nat} {s s' : GenSf TM} {bd out : List (LazyEnt LS)}
    (h : softInto e axe s = some ((bd, out), s')) (hok : StOK s) (hnl : noLax e.sure.ned = true)
    (hnd : (flattenNeed e.sure.ned).Nodup) (hreg : ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re) :
    ∀ p, HoonMap.get s.sofp e.o = some p → ∀ b ∈ bd ++ out, ∀ q, HoonMap.get s'.sofp b.o = some q →
      ShapeTr p e.sure.ned q b.sure.ned := by
  obtain ⟨p, don, rec, g1, dd, dl, bd', bl, s3, sl, hg, hl, hs, e3, hdd, e4, hdl, hloop⟩ := softInto_eq h
  unfold intoSure at hs
  cases hk : intoLok axe e.sure.lok with
  | none => rw [hk] at hs; cases hs
  | some ll =>
    obtain ⟨ld, lr⟩ := ll
    rw [hk] at hs
    simp only [Option.bind_some] at hs
    cases hn : intoNeed axe e.sure.ned p.o s.g with
    | none => rw [hn] at hs; cases hs
    | some rr =>
      obtain ⟨⟨nd, nr⟩, g2⟩ := rr
      rw [hn] at hs
      simp only [Option.map_some] at hs
      cases hs
      obtain ⟨ha, sibs, K, I, enr, hprep⟩ := intoNeed_spec hn hok.nodrop hnl hnd hreg
      have hloop' : softIntoLoop p e.way bd' (rollSibs sibs) 1 axe bl sl = some ((bd, out), s') := by
        rw [← enr]; exact hloop
      obtain ⟨L, eres, mL, sL⟩ := softIntoLoop_spec p e.way bd' I 1 bl sl s' (bd, out) (Nat.le_refl 1) hloop'
      cases eres
      have hbo1 : g1.bo = s.g.bo := by rw [hprep.rest]
      have hlabB : ∀ l q, HoonMap.get (HoonMap.del s.sofp e.o) l = some q → l < g1.bo := by
        intro l q hq
        rw [HoonMap.get_del] at hq
        by_cases hl' : l = e.o
        · rw [if_pos hl'] at hq; cases hq
        · rw [if_neg hl'] at hq; rw [hbo1]; exact (hok.soft.lab l q hq).1
      have hmk : Mk p.o e.way ⟨g1, s.soft, HoonMap.del s.sofp e.o⟩
          ((dd, (⟨nd, ld⟩ : Sure LS), bd) ::
            (dl, (⟨Need.none, if axe = 1 then lr else HoonSet.put lr axe⟩ : Sure LS), bl) :: L) s' :=
        Mk.cons e3 (Mk.cons e4 mL)
      obtain ⟨_, _, _, _, _, hP, _⟩ := hmk.st hlabB
      have hNE := hmk.nonempty
      intro p0 hp0 b hb q hq cn hsh
      rw [hg] at hp0; cases hp0
      -- a piece with an entry: the entry is at the label of the piece, with the need of the piece
      have key : ∀ x ∈ ((dd, (⟨nd, ld⟩ : Sure LS), bd) ::
            (dl, (⟨Need.none, if axe = 1 then lr else HoonSet.put lr axe⟩ : Sure LS), bl) :: L), b ∈ x.2.2 →
          (sureEmpty x.2.1 = false → ShapeE cn x.1.1 x.2.1.ned x.1.2) →
          ShapeE cn q.node b.sure.ned q.pre := by
        intro x hx hbx hX
        have hX' := hX (hNE x hx b hbx)
        rcases hP x hx with ⟨e0, _⟩ | ⟨l, e1, _, _, hl1⟩
        · rw [e0] at hbx; cases hbx
        · rw [e1] at hbx
          have hbe := List.mem_singleton.1 hbx
          subst hbe
          have hq' : HoonMap.get s'.sofp l = some q := hq
          rw [hl1] at hq'
          cases hq'
          exact hX'
      rcases List.mem_append.1 hb with hb | hb
      · -- the new part
        refine key _ List.mem_cons_self hb (fun he => ?_)
        obtain ⟨node, pre, hr, edd⟩ := hdd he
        show ShapeE cn dd.1 nd dd.2
        rw [edd]
        show ShapeE cn node nd (if node = 0 then 1 else Hoon.pegF 1 pre)
        by_cases hn0 : node = 0
        · subst hn0; exact ShapeE.zero _ _ _
        rw [if_neg hn0, zpeg_one_left]
        by_cases h1 : axe = 1
        · subst h1
          obtain ⟨end', _⟩ := I.stop_nd (Nat.le_refl 1)
          rw [end']
          rcases softRel_one hr with ⟨_, h0, _⟩ | ⟨_, a1, a2⟩
          · exact absurd h0 hn0
          · rw [a1, a2]; exact hsh
        · obtain ⟨e1, _⟩ := wayPl_rel I (by omega) 1 (p.node, p.pre) (Nat.le_refl 1) (Jp.base _ _) (node, pre)
            (by rw [zpeg_one_left]; exact hr)
          have W := I.wayShape (cn := cn) (p.node, p.pre) hsh
          rw [← e1] at W
          exact W
      · rcases List.mem_append.1 hb with hb | hb
        · -- a sibling of the way
          obtain ⟨x, hx, hbx⟩ := List.mem_flatMap.1 hb
          have hxL : x ∈ L := List.mem_reverse.1 hx
          exact key x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hxL)) hbx
            (I.sibShape (cn := cn) 1 (p.node, p.pre) L (Nat.le_refl 1) (Jp.base _ _) sL hsh x hxL)
        · -- the looks of the edited noun
          refine key _ (List.mem_cons_of_mem _ List.mem_cons_self) hb (fun he => ?_)
          rw [hdl he]
          exact ShapeE.zero _ _ _

end Formalization.SkaModel.RunSpec
