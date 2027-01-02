import proofs.Sound.Analysis.KnowSound

/-!
# A nomm of the pure shape: `+mink` on its formula takes one path

The trap `nomm-loop` of `+eval-finalized` answers `pure` only on a nomm with no branch, no `%4`, no `%12`, no
indirect call and no static hint, whose callees are flagged pure already (`efGo`, `FinPureStatic.lean`).  For
(PURE-UM), the fuel half of the purity that the walk of `+mink` reads (`FinDetMink.lean`), that shape is all that
matters:

* `PurN Ok nm`: the shape: `nm` is built of cons, `%0`, `%1`, direct calls of bells of `Ok`, `%3`, `%5`, `%7`,
  `%10`, dynamic hints and `%mean`.
* `RetG lib P f`: `+mink` on `f` returns a product on every subject of `P`, THE SAME at every scry gate.
* **`annot_pure_fuel`**: where the nomm of an annotated formula has the shape, the callees of `Ok` return a
  gate-free product at the same fuels on every subject that fits them, and the formula returns a product on
  every subject of `P`, it returns a gate-free product, at the same fuels on every subject of `P`
  ((FUEL-SAME)).  By induction on the annotation: every part of the formula is run on every subject (no branch,
  and a product everywhere), the parts the nomm drops by the premises (FUEL-SAME) of the constructors, and the
  subjects of a tail (`Img`) are the gate-free products of the head.

The gate-free product is in the statement because the subjects of a tail are the products of the head AT SOME
gate (`Img`): without it the tail need not return on them at another gate.
-/

namespace Formalization
namespace SkaModel

open Nock

namespace Bake

/-- **The pure shape of a nomm**, over the bells `Ok` that it may call. -/
inductive PurN (Ok : Bell → Prop) : Nomm → Prop where
  | cons {p q : Nomm} : PurN Ok p → PurN Ok q → PurN Ok (Nomm.cons p q)
  | n0 (a : Nat) : PurN Ok (Nomm.n0 a)
  | n1 (k : Noun) : PurN Ok (Nomm.n1 k)
  | call {p q : Nomm} {bl : Bell} {k : Option Noun} {ka : SiteK} : PurN Ok p → PurN Ok q → Ok bl →
      PurN Ok (Nomm.n2 p q (some (bl, k, ka)))
  | n3 {p : Nomm} : PurN Ok p → PurN Ok (Nomm.n3 p)
  | n5 {p q : Nomm} : PurN Ok p → PurN Ok q → PurN Ok (Nomm.n5 p q)
  | n7 {p q : Nomm} : PurN Ok p → PurN Ok q → PurN Ok (Nomm.n7 p q)
  | n10 {a : Nat} {p q : Nomm} : PurN Ok p → PurN Ok q → PurN Ok (Nomm.n10 a p q)
  | n11d {tag : Nat} {p q : Nomm} {body : Noun} : PurN Ok p → PurN Ok q → PurN Ok (Nomm.n11d tag p q body)
  | mean {p q : Nomm} {b : Bell} {body : Noun} {k : Option Noun} : PurN Ok p → PurN Ok q →
      PurN Ok (Nomm.mean p b q body k)

/-- `+mink` on `f` returns a product on every subject of `P`, the same at every scry gate. -/
def RetG (lib : Lib) (P : Noun → Prop) (f : Noun) : Prop :=
  ∀ x, P x → ∃ v, ∀ gul, Mink lib gul [] x f (Tone.zero v)

variable {lib : Lib}

theorem RetG.rets {P : Noun → Prop} {f : Noun} (h : RetG lib P f) : RetsOn lib P f :=
  fun x gul px => let ⟨v, hv⟩ := h x px; ⟨v, hv gul⟩

/-- The product at one gate is the gate-free product. -/
theorem zero_eq {gul : Noun} {x f v w : Noun} (h1 : Mink lib gul [] x f (Tone.zero v))
    (h2 : Mink lib gul [] x f (Tone.zero w)) : v = w := by
  cases Mink.det h1 h2
  rfl

section Inv
variable {gul : Noun}

theorem mink_inv_n3 {x b p : Noun} (h : Mink lib gul [] x (n2 (A 3) b) (Tone.zero p)) :
    ∃ a, Mink lib gul [] x b (Tone.zero a) := by
  obtain ⟨n, hn⟩ := mink_succ h
  simp only [minkStep] at hn
  obtain ⟨a, h1, -⟩ := tbind_zero_inv hn
  exact ⟨a, ⟨n, h1⟩⟩

theorem mink_inv_n5 {x b c p : Noun} (h : Mink lib gul [] x (n3 (A 5) b c) (Tone.zero p)) :
    ∃ u w, Mink lib gul [] x b (Tone.zero u) ∧ Mink lib gul [] x c (Tone.zero w) := by
  obtain ⟨n, hn⟩ := mink_succ h
  simp only [minkStep] at hn
  obtain ⟨u, h1, hn⟩ := tbind_zero_inv hn
  obtain ⟨w, h2, -⟩ := tbind_zero_inv hn
  exact ⟨u, w, ⟨n, h1⟩, ⟨n, h2⟩⟩

end Inv

/-- **A formula whose nomm has the pure shape takes one path**: a gate-free product, at the same fuels on every
subject, where it returns a product on every subject and its callees do the same on the subjects that fit
them. -/
theorem annot_pure_fuel {code : Bell → Option Nomm} {Ok : Bell → Prop}
    (hok : ∀ b nb, Ok b → code b = some nb → RetG lib (Fits b.less) b.fol ∧ FuelSame lib (Fits b.less) b.fol) :
    ∀ {P f nm}, Annot lib code P f nm → PurN Ok nm → RetsOn lib P f → RetG lib P f ∧ FuelSame lib P f := by
  intro P f nm h
  induction h with
  | cons _ _ ih1 ih2 =>
    intro hs hr
    cases hs with
    | cons s1 s2 =>
      obtain ⟨g1, f1⟩ := ih1 s1 hr.cons_left
      obtain ⟨g2, f2⟩ := ih2 s2 hr.cons_right
      refine ⟨fun x px => ?_, FuelSame.cons hr.cons_left f1 f2⟩
      obtain ⟨v1, hv1⟩ := g1 x px
      obtain ⟨v2, hv2⟩ := g2 x px
      exact ⟨_, fun gul => mink_mk_cons (hv1 gul) (hv2 gul)⟩
  | n0 =>
    intro _ hr
    refine ⟨fun x px => ?_, FuelSame.slot _⟩
    obtain ⟨v, hv⟩ := hr x (A 0) px
    exact ⟨v, fun gul => mink_mk_n0 (mink_inv_n0 hv)⟩
  | n1 =>
    intro _ _
    exact ⟨fun x _ => ⟨_, fun gul => mink_mk_n1 x _⟩, FuelSame.quote _⟩
  | direct _ _ hcode hy hg _ ih1 ih2 =>
    intro hs hr
    cases hs with
    | call s1 s2 hb =>
      have r1 : RetsOn lib _ _ := fun x gul px =>
        let ⟨_, hp⟩ := hr x gul px
        let ⟨y, _, h1, _, _⟩ := mink_inv_n2 hp
        ⟨y, h1⟩
      have r2 : RetsOn lib _ _ := fun x gul px =>
        let ⟨_, hp⟩ := hr x gul px
        let ⟨_, g, _, h2, _⟩ := mink_inv_n2 hp
        ⟨g, h2⟩
      obtain ⟨g1, f1⟩ := ih1 s1 r1
      obtain ⟨g2, f2⟩ := ih2 s2 r2
      obtain ⟨gb, fb⟩ := hok _ _ hb hcode
      have hc : ∀ x gul, _ → Mink lib gul [] x _ (Tone.zero _) := fun x gul px => by
        obtain ⟨g, hg1⟩ := r2 x gul px
        have e := hg x gul g px hg1
        rw [e] at hg1
        exact hg1
      refine ⟨fun x px => ?_, FuelSame.twoConst r1 f1 hc f2 (fb.mono fun z ⟨x, gul, px, hm⟩ => hy x gul z px hm)⟩
      obtain ⟨y, hy1⟩ := g1 x px
      obtain ⟨v, hv⟩ := gb y (hy x (A 0) y px (hy1 (A 0)))
      exact ⟨v, fun gul => mink_mk_n2 (hy1 gul) (hc x gul px) (hv gul)⟩
  | @foldKeep P b c g p q v _ _ hg hv hfs ih1 ih2 =>
    intro hs hr
    cases hs with
    | n7 s1 _ =>
      cases s1 with
      | cons s1 s2 =>
        have r1 : RetsOn lib _ _ := fun x gul px =>
          let ⟨_, hp⟩ := hr x gul px
          let ⟨y, _, h1, _, _⟩ := mink_inv_n2 hp
          ⟨y, h1⟩
        have r2 : RetsOn lib _ _ := fun x gul px =>
          let ⟨_, hp⟩ := hr x gul px
          let ⟨_, g, _, h2, _⟩ := mink_inv_n2 hp
          ⟨g, h2⟩
        obtain ⟨g1, f1⟩ := ih1 s1 r1
        obtain ⟨_, f2⟩ := ih2 s2 r2
        refine ⟨fun x px => ⟨v, fun gul => ?_⟩,
          FuelSame.call r1 f1 r2 f2 hg (fun x gul y px hm => ⟨x, gul, px, hm⟩) hfs⟩
        obtain ⟨y, hy⟩ := g1 x px
        obtain ⟨g', hg'⟩ := r2 x gul px
        cases hg x gul g' px hg'
        exact mink_mk_n2 (hy gul) hg' (hv y gul ⟨x, gul, px, hy gul⟩)
  | @inline P b c g p q _ htot _ hfs ih1 ih2 =>
    intro hs hr
    cases hs with
    | n7 s1 s2 =>
      have r1 : RetsOn lib _ _ := fun x gul px =>
        let ⟨_, hp⟩ := hr x gul px
        let ⟨y, _, h1, _, _⟩ := mink_inv_n2 hp
        ⟨y, h1⟩
      obtain ⟨g1, f1⟩ := ih1 s1 r1
      have rI : RetsOn lib (Img lib P b) g := by
        intro z gul hz
        obtain ⟨x, gul0, px, hm⟩ := hz
        obtain ⟨v, hv⟩ := g1 x px
        cases zero_eq hm (hv gul0)
        obtain ⟨p, hp⟩ := hr x gul px
        obtain ⟨y, g', h1, h2, h3⟩ := mink_inv_n2 hp
        cases zero_eq h1 (hv gul)
        cases zero_eq h2 (htot x gul px)
        exact ⟨p, h3⟩
      obtain ⟨g2, f2⟩ := ih2 s2 rI
      refine ⟨fun x px => ?_, FuelSame.twoConst r1 f1 htot hfs f2⟩
      obtain ⟨v, hv⟩ := g1 x px
      obtain ⟨w, hw⟩ := g2 v ⟨x, A 0, px, hv (A 0)⟩
      exact ⟨w, fun gul => mink_mk_n2 (hv gul) (htot x gul px) (hw gul)⟩
  | n3 _ ih =>
    intro hs hr
    cases hs with
    | n3 s =>
      have r1 : RetsOn lib _ _ := fun x gul px =>
        let ⟨_, hp⟩ := hr x gul px
        mink_inv_n3 hp
      obtain ⟨g1, f1⟩ := ih s r1
      refine ⟨fun x px => ?_, FuelSame.three f1⟩
      obtain ⟨v, hv⟩ := g1 x px
      exact ⟨_, fun gul => mink_mk_n3 (hv gul)⟩
  | n5 _ _ ih1 ih2 =>
    intro hs hr
    cases hs with
    | n5 s1 s2 =>
      have r1 : RetsOn lib _ _ := fun x gul px =>
        let ⟨_, hp⟩ := hr x gul px
        let ⟨u, _, h1, _⟩ := mink_inv_n5 hp
        ⟨u, h1⟩
      have r2 : RetsOn lib _ _ := fun x gul px =>
        let ⟨_, hp⟩ := hr x gul px
        let ⟨_, w, _, h2⟩ := mink_inv_n5 hp
        ⟨w, h2⟩
      obtain ⟨g1, f1⟩ := ih1 s1 r1
      obtain ⟨g2, f2⟩ := ih2 s2 r2
      refine ⟨fun x px => ?_, FuelSame.five r1 f1 f2⟩
      obtain ⟨u, hu⟩ := g1 x px
      obtain ⟨w, hw⟩ := g2 x px
      exact ⟨_, fun gul => mink_mk_n5 (hu gul) (hw gul)⟩
  | @n7 P b c p q _ _ ih1 ih2 =>
    intro hs hr
    cases hs with
    | n7 s1 s2 =>
      have r1 : RetsOn lib _ _ := fun x gul px =>
        let ⟨_, hp⟩ := hr x gul px
        let ⟨y, h1, _⟩ := mink_inv_n7 hp
        ⟨y, h1⟩
      obtain ⟨g1, f1⟩ := ih1 s1 r1
      have rI : RetsOn lib (Img lib P b) c := by
        intro z gul hz
        obtain ⟨x, gul0, px, hm⟩ := hz
        obtain ⟨v, hv⟩ := g1 x px
        cases zero_eq hm (hv gul0)
        obtain ⟨p, hp⟩ := hr x gul px
        obtain ⟨y, h1, h3⟩ := mink_inv_n7 hp
        cases zero_eq h1 (hv gul)
        exact ⟨p, h3⟩
      obtain ⟨g2, f2⟩ := ih2 s2 rI
      refine ⟨fun x px => ?_, FuelSame.seven r1 f1 f2⟩
      obtain ⟨v, hv⟩ := g1 x px
      obtain ⟨w, hw⟩ := g2 v ⟨x, A 0, px, hv (A 0)⟩
      exact ⟨w, fun gul => mink_mk_n7 (hv gul) (hw gul)⟩
  | @n8 P b c p q _ _ ih1 ih2 =>
    intro hs hr
    cases hs with
    | n7 s0 s2 =>
      cases s0 with
      | cons s1 _ =>
        have r1 : RetsOn lib _ _ := fun x gul px =>
          let ⟨_, hp⟩ := hr x gul px
          let ⟨y, h1, _⟩ := mink_inv_n8 hp
          ⟨y, h1⟩
        obtain ⟨g1, f1⟩ := ih1 s1 r1
        have rI : RetsOn lib (Img8 lib P b) c := by
          intro z gul hz
          obtain ⟨x, y0, gul0, px, hm, rfl⟩ := hz
          obtain ⟨v, hv⟩ := g1 x px
          cases zero_eq hm (hv gul0)
          obtain ⟨p, hp⟩ := hr x gul px
          obtain ⟨y, h1, h3⟩ := mink_inv_n8 hp
          cases zero_eq h1 (hv gul)
          exact ⟨p, h3⟩
        obtain ⟨g2, f2⟩ := ih2 s2 rI
        refine ⟨fun x px => ?_, FuelSame.eight r1 f1 f2⟩
        obtain ⟨v, hv⟩ := g1 x px
        obtain ⟨w, hw⟩ := g2 (C v x) ⟨x, v, A 0, px, hv (A 0), rfl⟩
        exact ⟨w, fun gul => mink_mk_n8 (hv gul) (hw gul)⟩
  | @n9 P axis c q r _ _ ih1 ih2 =>
    intro hs hr
    cases hs with
    | n7 s1 s2 =>
      have r1 : RetsOn lib _ _ := fun x gul px =>
        let ⟨_, hp⟩ := hr x gul px
        let ⟨core, _, h1, _, _⟩ := mink_inv_n9 hp
        ⟨core, h1⟩
      obtain ⟨g1, f1⟩ := ih1 s1 r1
      have rI : RetsOn lib (Img lib P c) (n3 (A 2) (slot 1) (slot axis)) := by
        intro z gul hz
        obtain ⟨x, gul0, px, hm⟩ := hz
        obtain ⟨v, hv⟩ := g1 x px
        cases zero_eq hm (hv gul0)
        obtain ⟨p, hp⟩ := hr x gul px
        obtain ⟨core, arm, h1, hsl, h3⟩ := mink_inv_n9 hp
        cases zero_eq h1 (hv gul)
        exact ⟨p, mink_mk_n2 (mink_mk_n0 (slot?_one _)) (mink_mk_n0 hsl) h3⟩
      obtain ⟨g2, f2⟩ := ih2 s2 rI
      refine ⟨fun x px => ?_, FuelSame.nine _ r1 f1 f2⟩
      obtain ⟨v, hv⟩ := g1 x px
      obtain ⟨w, hw⟩ := g2 v ⟨x, A 0, px, hv (A 0)⟩
      exact ⟨w, fun gul => mink_mk_n9 (hv gul) (hw gul)⟩
  | n10 hax _ _ ih1 ih2 =>
    intro hs hr
    cases hs with
    | n10 s1 s2 =>
      have rv : RetsOn lib _ _ := fun x gul px =>
        let ⟨_, hp⟩ := hr x gul px
        let ⟨_, vv, _, h2, _⟩ := mink_inv_n10 hp
        ⟨vv, h2⟩
      have rt : RetsOn lib _ _ := fun x gul px =>
        let ⟨_, hp⟩ := hr x gul px
        let ⟨tg, _, h1, _, _⟩ := mink_inv_n10 hp
        ⟨tg, h1⟩
      obtain ⟨g1, f1⟩ := ih1 s1 rv
      obtain ⟨g2, f2⟩ := ih2 s2 rt
      refine ⟨fun x px => ?_, FuelSame.ten _ rt f2 f1⟩
      obtain ⟨vv, hvv⟩ := g1 x px
      obtain ⟨tg, htg⟩ := g2 x px
      obtain ⟨p, hp⟩ := hr x (A 0) px
      obtain ⟨tg', vv', h1, h2, he⟩ := mink_inv_n10 hp
      cases zero_eq h1 (htg (A 0))
      cases zero_eq h2 (hvv (A 0))
      exact ⟨p, fun gul => mink_mk_n10 hax (hvv gul) (htg gul) he⟩
  | n11d _ _ ih1 ih2 =>
    intro hs hr
    cases hs with
    | n11d s1 s2 =>
      obtain ⟨g1, f1⟩ := ih1 s1 hr.hintD_clue
      obtain ⟨g2, f2⟩ := ih2 s2 hr.hintD_body
      refine ⟨fun x px => ?_, FuelSame.hintD _ hr.hintD_clue f1 f2⟩
      obtain ⟨c, hc⟩ := g1 x px
      obtain ⟨v, hv⟩ := g2 x px
      exact ⟨v, fun gul => mink_mk_n11d _ (hc gul) (hv gul)⟩
  | n11c _ _ ih1 ih2 =>
    intro hs hr
    cases hs with
    | n11d s1 s2 =>
      obtain ⟨g1, f1⟩ := ih1 s1 hr.hintC_clue
      obtain ⟨g2, f2⟩ := ih2 s2 hr.hintC_body
      refine ⟨fun x px => ?_, FuelSame.hintC _ _ hr.hintC_clue f1 f2⟩
      obtain ⟨c, hc⟩ := g1 x px
      obtain ⟨v, hv⟩ := g2 x px
      exact ⟨v, fun gul => mink_ctag_iff.mpr (mink_mk_n11d _ (hc gul) (hv gul))⟩
  | mean _ _ _ _ _ _ ih1 ih2 =>
    intro hs hr
    cases hs with
    | mean s1 s2 =>
      obtain ⟨g1, f1⟩ := ih1 s1 hr.hintD_clue
      obtain ⟨g2, f2⟩ := ih2 s2 hr.hintD_body
      refine ⟨fun x px => ?_, FuelSame.mean hr.hintD_clue f1 f2⟩
      obtain ⟨c, hc⟩ := g1 x px
      obtain ⟨v, hv⟩ := g2 x px
      exact ⟨v, fun gul => mink_mk_n11d _ (hc gul) (hv gul)⟩
  | memo hh _ hfs ih =>
    intro hs hr
    obtain ⟨g1, f1⟩ := ih hs hr.memo_call
    refine ⟨fun x px => ?_, FuelSame.memo hh hfs f1⟩
    obtain ⟨v, hv⟩ := g1 x px
    exact ⟨v, fun gul => (mink_memo_iff (hh x gul px)).mpr (hv gul)⟩
  | crash hcr hfs =>
    intro _ hr
    refine ⟨fun x px => ?_, hfs⟩
    obtain ⟨v, hv⟩ := hr x (A 0) px
    cases Mink.det hv (hcr (A 0) [] x)
  | fold hv hfs =>
    intro _ _
    exact ⟨fun x px => ⟨_, fun gul => hv x gul px⟩, hfs⟩
  | six0 hb _ hfs ih =>
    intro hs hr
    obtain ⟨g1, f1⟩ := ih hs (hr.six0_branch hb)
    refine ⟨fun x px => ?_, FuelSame.six0 _ hb hfs f1⟩
    obtain ⟨v, hv⟩ := g1 x px
    exact ⟨v, fun gul => mink_mk_six0 (hb x gul px) (hv gul)⟩
  | six1 hb _ hfs ih =>
    intro hs hr
    obtain ⟨g1, f1⟩ := ih hs (hr.six1_branch hb)
    refine ⟨fun x px => ?_, FuelSame.six1 _ hb hfs f1⟩
    obtain ⟨v, hv⟩ := g1 x px
    exact ⟨v, fun gul => mink_mk_six1 (hb x gul px) (hv gul)⟩
  | @n8g P b c p r q _ _ _ ih1 _ ih2 =>
    intro hs hr
    cases hs with
    | n7 s0 s2 =>
      cases s0 with
      | cons s1 _ =>
        have r1 : RetsOn lib _ _ := fun x gul px =>
          let ⟨_, hp⟩ := hr x gul px
          let ⟨y, h1, _⟩ := mink_inv_n8 hp
          ⟨y, h1⟩
        obtain ⟨g1, f1⟩ := ih1 s1 r1
        have rI : RetsOn lib (Img8 lib P b) c := by
          intro z gul hz
          obtain ⟨x, y0, gul0, px, hm, rfl⟩ := hz
          obtain ⟨v, hv⟩ := g1 x px
          cases zero_eq hm (hv gul0)
          obtain ⟨p, hp⟩ := hr x gul px
          obtain ⟨y, h1, h3⟩ := mink_inv_n8 hp
          cases zero_eq h1 (hv gul)
          exact ⟨p, h3⟩
        obtain ⟨g2, f2⟩ := ih2 s2 rI
        refine ⟨fun x px => ?_, FuelSame.eight r1 f1 f2⟩
        obtain ⟨v, hv⟩ := g1 x px
        obtain ⟨w, hw⟩ := g2 (C v x) ⟨x, v, A 0, px, hv (A 0), rfl⟩
        exact ⟨w, fun gul => mink_mk_n8 (hv gul) (hw gul)⟩
  | @n8l P b c y d q hb _ ih =>
    intro hs hr
    cases hs with
    | n7 _ s2 =>
      have rI : RetsOn lib (Img8 lib P b) c := by
        intro z gul hz
        obtain ⟨x, y0, gul0, px, hm, rfl⟩ := hz
        cases zero_eq hm (hb x gul0 px).1
        obtain ⟨p, hp⟩ := hr x gul px
        obtain ⟨y, h1, h3⟩ := mink_inv_n8 hp
        cases zero_eq h1 (hb x gul px).1
        exact ⟨p, h3⟩
      obtain ⟨g2, -⟩ := ih s2 rI
      refine ⟨fun x px => ?_, FuelSame.one fun x px => (hb x (A 0) px).2⟩
      obtain ⟨w, hw⟩ := g2 (C _ x) ⟨x, _, A 0, px, (hb x (A 0) px).1, rfl⟩
      exact ⟨w, fun gul => mink_mk_n8 (hb x gul px).1 (hw gul)⟩
  | _ => intro hs _; cases hs

end Bake

end SkaModel
end Formalization
