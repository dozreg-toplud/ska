import proofs.Sound.Analysis.AnaInv
import proofs.Sound.Analysis.PassTidy

/-!
# The writes of the state-passing analysis keep `Tidy` and `TidyLoose`

`proofs/Sound/Analysis/PassTidy.lean` proves that every write of the abstract step
`GStepT` keeps `GraphTP` (every identity's subject sock and `less-code` tidy,
its product loosely tidy, every map `PiNorm`).  Here the state-passing analysis of
`Analysis.lean` is shown to keep `GraphTP` and a tidy memo (`TInv`) in every
arm, from a tidy root and a tidy memo of earlier pokes, and every write of
`+run` is a `GStepT.run` from a graph with `GraphTP`.

## 1. A bridge over any predicate of the subject

`Bridge.lean` asks `resolve` to keep the invariant at every well-formed
subject sock.  A tidy invariant cannot be kept at an untidy subject (`resolve`
would push it), so the bridge is restated over a predicate `QA` of the
subject (here: well formed, loosely tidy, with a normal map), kept by `FolR P`
(`QPres`), and `QS` of the sock `resolve` gets.  The proofs are those of
`Bridge.lean` with `WellFormed` replaced (`bridge_stepQ`, `folLoop_goOKQ`,
`run_folTopRQ`).

## 2. The arms

`TInv` (the graph `GraphTP`, the memo `MemoTP`) is kept by every arm
(`allPT`), given `SInv` (`AnaInv.lean`) and a tidy subject.  A call asks
`resolve` at the sock of its site, which is loosely tidy; the loop looks the
identity up at that sock through `+fold-dark`, which is tidy (`foldDark_tidy`).
The answers have loosely tidy products: from the graph (`GraphTP`), from the
memo (`MemoTP` and `annoTP_patchProd` with the tidy identity), from `%rec`
(`annoTP_patchProd` with the loosely tidy sock of the site, `orig`), from `%he`
(`tidy_msgSock` with a tidy stack member, then the loop again).
-/

namespace Formalization
namespace SkaModel
namespace Ana

open Nock

variable {M : Type → Type → Type} [Treap M] {R : Type} {cx : RunCtx} {kok : Cape}

/-! ## 1. The bridge over `QA` and `QS` -/

/-- `FolR P` keeps `QA` from the subject to the product. -/
def QPres (QA : Anno → Prop) (P : Sock → Noun → TabEntry → Prop) : Prop :=
  ∀ (n : Nat) {fol : Noun} {sub : Anno} {mk : Option Noun} {bc df : Bool} {gen gen' : Gen}
    {out : FolOut}, QA sub → FolR P n fol sub mk bc df gen out gen' → QA out.prod

section StepQ

variable {P : Sock → Noun → TabEntry → Prop} {QA : Anno → Prop} {QS : Sock → Prop}
variable {Inv : GenS M R → Prop} {res : Cape → ResGo M R} {go : FolGoS M R} {n : Nat}

/-- What the bridge asks of `resolve` on a subject sock in `QS`: its
answers are in `P`, it keeps `Inv`, and it leaves the capes of `gen` alone. -/
def ResOKQ (QS : Sock → Prop) (P : Sock → Noun → TabEntry → Prop) (Inv : GenS M R → Prop) (res : ResGo M R) : Prop :=
  ∀ idT gs r gs', Inv gs → QS idT.1 → res idT gs = some (r, gs') → P idT.1 idT.2 r.2.core.tab ∧ Inv gs' ∧ gs'.gen = gs.gen

/-- What the bridge gives of a recursion on a subject in `QA`: it
keeps `Inv`, and its results, projected, are in `FolR P n` with any ghost. -/
def GoOKQ (QA : Anno → Prop) (P : Sock → Noun → TabEntry → Prop) (Inv : GenS M R → Prop) (n : Nat) (go : FolGoS M R) : Prop :=
  ∀ fol sub seat mk bc df gs out gs', Inv gs → QA sub → go fol sub seat mk bc df gs = some (out, gs') →
    Inv gs' ∧ ∀ γ, FolR P n fol sub mk bc df (gs.at γ) out gs'.gen

theorem GoOKQ.ch (hgo : GoOKQ QA P Inv n go) {fol : Noun} {sub : Anno} {seat mk : Option Noun} {bc df : Bool}
    {gs gs' : GenS M R} {out : FolOut} (hi : Inv gs) (hs : QA sub)
    (h : go fol sub seat mk bc df gs = some (out, gs'))
    (γ γ' : Nat) : FolR P n fol sub mk bc df (gs.at γ) out (gs'.at γ') :=
  folR_reghost ((hgo _ _ _ _ _ _ _ _ _ hi hs h).2 γ) rfl

/-- **One level of the state-passing `fol-loop` is in `FolR`.** -/
theorem bridge_stepQ (env : Env R) (hAS : ∀ a, QA a → a.sock ≠ Sock.void → QS a.sock) (hQ : QPres QA P) (hL : LocalStable Inv)
    (hres : ∀ kok, ResOKQ QS P Inv (res kok)) (hgo : GoOKQ QA P Inv n go)
    {fol : Noun} {sub : Anno} {seat mk : Option Noun} {bc df : Bool} {gs gs' : GenS M R} {out : FolOut}
    (hi : Inv gs) (hsub : QA sub) (h : folStep env cx res go fol sub seat mk bc df gs = some (out, gs')) :
    Inv gs' ∧ ∀ γ, FolR P (n + 1) fol sub mk bc df (gs.at γ) out gs'.gen := by
  cases hs : shape fol with
  | cons a b q =>
    simp only [folStep, hs, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨l, g1⟩, h1, ⟨r, g2⟩, h2, rfl, rfl⟩ := h
    have i1 := (hgo _ _ _ _ _ _ _ _ _ hi hsub h1).1
    refine ⟨(hgo _ _ _ _ _ _ _ _ _ i1 hsub h2).1, fun γ => ?_⟩
    refine folR_of_calls (calls := [((C a b, sub, mk, bc, df, gs.at γ), (l, g1.at (γ + 1))),
        ((q, sub, mk, bc, df, g1.at (γ + 1)), (r, g2.at (γ + 2)))]) (g' := g2.at (γ + 2)) tabIn_none ?_ ?_ rfl
    · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hgo.ch hi hsub h1 _ _, hgo.ch i1 hsub h2 _ _⟩
    · simp only [SkaModel.folStep, hs]
      rw [goL_hd]; simp only [Option.bind_some]
      rw [goL_tl (by simp [GenS.at]), goL_hd]; rfl
  | op0 p =>
    simp only [folStep, hs, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨pr, hpr, rfl, rfl⟩ := h
    refine ⟨hi, fun γ => folR_of_calls (calls := []) (g' := gs.at γ) tabIn_none (by simp) ?_ rfl⟩
    simp only [SkaModel.folStep, hs, hpr, Option.map_some]
  | op1 p =>
    simp only [folStep, hs, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hi, fun γ => folR_of_calls (calls := []) (g' := gs.at γ) tabIn_none (by simp)
      (by simp only [SkaModel.folStep, hs]) rfl⟩
  | op2 a b q =>
    simp only [folStep, hs, Option.bind_eq_some_iff] at h
    obtain ⟨⟨s1, g1⟩, h1, ⟨f1, g2⟩, h2, h3⟩ := h
    dsimp only at h2 h3
    have i1 := (hgo _ _ _ _ _ _ _ _ _ hi hsub h1).1
    have ws1 : QA s1.prod := hQ n hsub ((hgo _ _ _ _ _ _ _ _ _ hi hsub h1).2 0)
    have i2 := (hgo _ _ _ _ _ _ _ _ _ i1 hsub h2).1
    obtain ⟨ev, ok, h3⟩ := foldStep_cases h3
    rcases h3 with ⟨hn, hc⟩ | ⟨fa, fb, i, gp, hn, h4, hc⟩ | ⟨fa, fb, r, gp, g3, hn, h4, hnv4, el, eb, est, _, hc⟩
    · refine ⟨hL.near i2 hn, fun γ => ?_⟩
      refine folR_of_calls (calls := [((C a b, sub, mk, bc, df, gs.at γ), (s1, g1.at (γ + 1))),
          ((q, sub, mk, bc, df, g1.at (γ + 1)), (f1, g2.at (γ + 2)))]) (g' := gs'.at (γ + 2)) (tabIn_noans (ev := ev) (ok := ok)) ?_ ?_ rfl
      · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨hgo.ch hi hsub h1 _ _, hgo.ch i1 hsub h2 _ _⟩
      · simp only [SkaModel.folStep, hs]
        rw [goL_hd]; simp only [Option.bind_some]
        rw [goL_tl (by simp [GenS.at]), goL_hd]; simp only [Option.bind_some]
        exact hc _ _ _
    · have i2' := hL.near i2 hn
      have i3 := (hgo _ _ _ _ _ _ _ _ _ i2' ws1 h4).1
      refine ⟨i3, fun γ => ?_⟩
      refine folR_of_calls (calls := [((C a b, sub, mk, bc, df, gs.at γ), (s1, g1.at (γ + 1))),
          ((q, sub, mk, bc, df, g1.at (γ + 1)), (f1, g2.at (γ + 2))),
          ((C fa fb, s1.prod, mk, bc, df,
            gp.at (γ + 2)),
            (i, gs'.at (γ + 3)))]) (g' := gs'.at (γ + 3)) (tabIn_noans (ev := ev) (ok := ok)) ?_ ?_ rfl
      · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨hgo.ch hi hsub h1 _ _, hgo.ch i1 hsub h2 _ _,
          hgo.ch i2' ws1 h4 _ _⟩
      · simp only [SkaModel.folStep, hs]
        rw [goL_hd]; simp only [Option.bind_some]
        rw [goL_tl (by simp [GenS.at]), goL_hd]; simp only [Option.bind_some]
        refine hc _ _ _ _ ?_
        rw [goL_tl (by simp [GenS.at]), goL_tl (by simp [GenS.at]), goL_hd]
    · obtain ⟨hp, i3, hg3⟩ := hres _ _ _ _ _ (hL.near i2 hn) (hAS _ ws1 hnv4) h4
      refine ⟨hL.app i3 el eb (by rw [est]) (by rw [est]) (by rw [est]) (by rw [est]) (by rw [est])
        (by rw [est]) (by rw [est]) (by rw [est]) (by rw [est]) (by rw [est]), fun γ => ?_⟩
      refine folR_of_calls (calls := [((C a b, sub, mk, bc, df, gs.at γ), (s1, g1.at (γ + 1))),
          ((q, sub, mk, bc, df, g1.at (γ + 1)), (f1, g2.at (γ + 2)))]) (g' := gs'.at (γ + 2))
          (tabIn_one (ev := ev) (ok := ok) hp) ?_ ?_ rfl
      · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨hgo.ch hi hsub h1 _ _, hgo.ch i1 hsub h2 _ _⟩
      · simp only [SkaModel.folStep, hs]
        rw [goL_hd]; simp only [Option.bind_some]
        rw [goL_tl (by simp [GenS.at]), goL_hd]; simp only [Option.bind_some]
        exact hc hg3 _ _
  | op3 a b =>
    simp only [folStep, hs, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨p1, g1⟩, h1, rfl, rfl⟩ := h
    refine ⟨(hgo _ _ _ _ _ _ _ _ _ hi hsub h1).1, fun γ => ?_⟩
    refine folR_of_calls (calls := [((C a b, sub, mk, bc, df, gs.at γ), (p1, g1.at (γ + 1)))])
      (g' := g1.at (γ + 1)) tabIn_none (by simpa using hgo.ch hi hsub h1 _ _) ?_ rfl
    simp only [SkaModel.folStep, hs]
    rw [goL_hd]; rfl
  | op4 a b =>
    simp only [folStep, hs, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨p1, g1⟩, h1, rfl, rfl⟩ := h
    refine ⟨(hgo _ _ _ _ _ _ _ _ _ hi hsub h1).1, fun γ => ?_⟩
    refine folR_of_calls (calls := [((C a b, sub, mk, bc, df, gs.at γ), (p1, g1.at (γ + 1)))])
      (g' := g1.at (γ + 1)) tabIn_none (by simpa using hgo.ch hi hsub h1 _ _) ?_ rfl
    simp only [SkaModel.folStep, hs]
    rw [goL_hd]; rfl
  | op5 a b q =>
    simp only [folStep, hs, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨p1, g1⟩, h1, ⟨q1, g2⟩, h2, rfl, rfl⟩ := h
    have i1 := (hgo _ _ _ _ _ _ _ _ _ hi hsub h1).1
    refine ⟨(hgo _ _ _ _ _ _ _ _ _ i1 hsub h2).1, fun γ => ?_⟩
    refine folR_of_calls (calls := [((C a b, sub, mk, bc, df, gs.at γ), (p1, g1.at (γ + 1))),
        ((q, sub, mk, bc, df, g1.at (γ + 1)), (q1, g2.at (γ + 2)))]) (g' := g2.at (γ + 2)) tabIn_none ?_ ?_ rfl
    · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hgo.ch hi hsub h1 _ _, hgo.ch i1 hsub h2 _ _⟩
    · simp only [SkaModel.folStep, hs]
      rw [goL_hd]; simp only [Option.bind_some]
      rw [goL_tl (by simp [GenS.at]), goL_hd]; rfl
  | op6 a b q r =>
    simp only [folStep, hs, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨p1, g1⟩, h1, ⟨q1, g2⟩, h2, ⟨r1, g3⟩, h3, rfl, rfl⟩ := h
    have i1 := (hgo _ _ _ _ _ _ _ _ _ hi hsub h1).1
    have i2 := (hgo _ _ _ _ _ _ _ _ _ i1 hsub h2).1
    refine ⟨(hgo _ _ _ _ _ _ _ _ _ i2 hsub h3).1, fun γ => ?_⟩
    refine folR_of_calls (calls := [((C a b, sub, mk, bc, df, gs.at γ), (p1, g1.at (γ + 1))),
        ((q, sub, mk, bc, df, g1.at (γ + 1)), (q1, g2.at (γ + 2))),
        ((r, sub, mk, bc, df, g2.at (γ + 2)), (r1, g3.at (γ + 3)))]) (g' := g3.at (γ + 3)) tabIn_none ?_ ?_ rfl
    · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hgo.ch hi hsub h1 _ _, hgo.ch i1 hsub h2 _ _, hgo.ch i2 hsub h3 _ _⟩
    · simp only [SkaModel.folStep, hs]
      rw [goL_hd]; simp only [Option.bind_some]
      rw [goL_tl (by simp [GenS.at]), goL_hd]; simp only [Option.bind_some]
      rw [goL_tl (by simp [GenS.at]), goL_tl (by simp [GenS.at]), goL_hd]; rfl
  | op7 a b q =>
    simp only [folStep, hs, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨p1, g1⟩, h1, ⟨q1, g2⟩, h2, rfl, rfl⟩ := h
    have i1 := (hgo _ _ _ _ _ _ _ _ _ hi hsub h1).1
    have wp1 : QA p1.prod := hQ n hsub ((hgo _ _ _ _ _ _ _ _ _ hi hsub h1).2 0)
    refine ⟨(hgo _ _ _ _ _ _ _ _ _ i1 wp1 h2).1, fun γ => ?_⟩
    refine folR_of_calls (calls := [((C a b, sub, mk, bc, df, gs.at γ), (p1, g1.at (γ + 1))),
        ((q, p1.prod, mk, bc, df, g1.at (γ + 1)), (q1, g2.at (γ + 2)))]) (g' := g2.at (γ + 2)) tabIn_none ?_ ?_ rfl
    · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hgo.ch hi hsub h1 _ _, hgo.ch i1 wp1 h2 _ _⟩
    · simp only [SkaModel.folStep, hs]
      rw [goL_hd]; simp only [Option.bind_some]
      rw [goL_tl (by simp [GenS.at]), goL_hd]; rfl
  | op8 a b q =>
    simp only [folStep, hs] at h
    refine ⟨(hgo _ _ _ _ _ _ _ _ _ hi hsub h).1, fun γ => ?_⟩
    refine folR_of_calls (calls := [((n3 (A 7) (C (C a b) (slot 1)) q, sub, mk, bc, df, gs.at γ),
        (out, gs'.at (γ + 1)))]) (g' := gs'.at (γ + 1)) tabIn_none (by simpa using hgo.ch hi hsub h _ _) ?_ rfl
    simp only [SkaModel.folStep, hs]
    rw [goL_hd]
  | op9 p a b =>
    simp only [folStep, hs] at h
    refine ⟨(hgo _ _ _ _ _ _ _ _ _ hi hsub h).1, fun γ => ?_⟩
    refine folR_of_calls (calls := [((n3 (A 7) (C a b) (n3 (A 2) (slot 1) (slot p)), sub, mk, bc, df, gs.at γ),
        (out, gs'.at (γ + 1)))]) (g' := gs'.at (γ + 1)) tabIn_none (by simpa using hgo.ch hi hsub h _ _) ?_ rfl
    simp only [SkaModel.folStep, hs]
    rw [goL_hd]
  | op10 ax don r1 r2 =>
    simp only [folStep, hs] at h
    split at h
    · rename_i hx
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨hi, fun γ => folR_of_calls (calls := []) (g' := gs.at γ) tabIn_none (by simp) ?_ rfl⟩
      simp only [SkaModel.folStep, hs, ite_eq_left hx]
    · rename_i hx
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨⟨dn, g1⟩, h1, ⟨rc, g2⟩, h2, s', hd, rfl, rfl⟩ := h
      have i1 := (hgo _ _ _ _ _ _ _ _ _ hi hsub h1).1
      refine ⟨(hgo _ _ _ _ _ _ _ _ _ i1 hsub h2).1, fun γ => ?_⟩
      refine folR_of_calls (calls := [((don, sub, mk, bc, df, gs.at γ), (dn, g1.at (γ + 1))),
          ((C r1 r2, sub, mk, bc, df, g1.at (γ + 1)), (rc, g2.at (γ + 2)))]) (g' := g2.at (γ + 2))
          tabIn_none ?_ ?_ rfl
      · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨hgo.ch hi hsub h1 _ _, hgo.ch i1 hsub h2 _ _⟩
      · simp only [SkaModel.folStep, hs, ite_eq_right hx]
        rw [goL_hd]; simp only [Option.bind_some]
        rw [goL_tl (by simp [GenS.at]), goL_hd]; simp only [Option.bind_some, hd, Option.map_some]
  | op11s p a b =>
    simp only [folStep, hs] at h
    split at h
    · rename_i hp
      refine ⟨(hgo _ _ _ _ _ _ _ _ _ hi hsub h).1, fun γ => ?_⟩
      refine folR_of_calls (calls := [((n3 (A 2) (slot 1) (quote (C (A 11) (C (A p) (C a b)))), sub, mk, true,
          df, gs.at γ), (out, gs'.at (γ + 1)))]) (g' := gs'.at (γ + 1)) tabIn_none
          (by simpa using hgo.ch hi hsub h _ _) ?_ rfl
      simp only [SkaModel.folStep, hs, ite_eq_left hp]
      rw [goL_hd]
    · rename_i hp
      simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨q1, g1⟩, h1, rfl, rfl⟩ := h
      refine ⟨(hgo _ _ _ _ _ _ _ _ _ hi hsub h1).1, fun γ => ?_⟩
      refine folR_of_calls (calls := [((C a b, sub, mk, bc, df, gs.at γ), (q1, g1.at (γ + 1)))])
        (g' := g1.at (γ + 1)) tabIn_none (by simpa using hgo.ch hi hsub h1 _ _) ?_ rfl
      simp only [SkaModel.folStep, hs, ite_eq_right hp]
      rw [goL_hd]; rfl
  | op11d tag h1 h2 f =>
    simp only [folStep, hs, Option.bind_eq_some_iff] at h
    obtain ⟨⟨hh, g1⟩, e1, h⟩ := h
    have i0 := spotHint_inv hL env tag h1 h2 seat hi
    have hat0 : ∀ γ, (spotHint env tag h1 h2 seat gs).2.at γ = gs.at γ :=
      fun γ => GenS.at_eq (spotHint_gen env tag h1 h2 seat gs) γ
    have i1 := (hgo _ _ _ _ _ _ _ _ _ i0 hsub e1).1
    have whh : QA hh.prod := hQ n hsub ((hgo _ _ _ _ _ _ _ _ _ i0 hsub e1).2 0)
    have F1 : ∀ γ γ', FolR P n (C h1 h2) sub mk bc df (gs.at γ) hh (g1.at γ') := fun γ γ' => by
      rw [← hat0 γ]; exact hgo.ch i0 hsub e1 _ _
    split at h
    · rename_i hc
      refine ⟨(hgo _ _ _ _ _ _ _ _ _ i1 hsub h).1, fun γ => ?_⟩
      refine folR_of_calls (calls := [((C h1 h2, sub, mk, bc, df, gs.at γ), (hh, g1.at (γ + 1))),
          ((n3 (A 2) (slot 1) (quote f), sub, some hh.prod.sock.data, bc, df, g1.at (γ + 1)),
            (out, gs'.at (γ + 2)))]) (g' := gs'.at (γ + 2)) tabIn_none ?_ ?_ rfl
      · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨F1 _ _, hgo.ch i1 hsub h _ _⟩
      · simp only [SkaModel.folStep, hs]
        rw [goL_hd]; simp only [Option.bind_some]
        rw [ite_eq_left hc, goL_tl (by simp [GenS.at]), goL_hd]
    · rename_i hc
      simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨arm, g2⟩, harm, ⟨fr, g3⟩, h3, g4, h4, rfl, rfl⟩ := h
      have iA : Inv g2 := by
        rcases meanArm_cases harm with ⟨rfl, _⟩ | ⟨cg, hcg, rfl, _⟩
        · exact i1
        · exact (hgo _ _ _ _ _ _ _ _ _ i1 whh hcg).1
      obtain ⟨i4, hg4⟩ := fastHint_inv hL ((hgo _ _ _ _ _ _ _ _ _ iA hsub h3).1) h4
      refine ⟨i4, fun γ => ?_⟩
      rcases meanArm_cases harm with ⟨rfl, hm⟩ | ⟨cg, hcg, rfl, hm⟩
      · refine folR_of_calls (calls := [((C h1 h2, sub, mk, bc, df, gs.at γ), (hh, g2.at (γ + 1))),
            ((f, sub, mk, bc, df, g2.at (γ + 1)), (fr, g3.at (γ + 2)))]) (g' := g3.at (γ + 2)) tabIn_none ?_ ?_
            (by rw [GenS.at_erase, hg4])
        · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨F1 _ _, hgo.ch i1 hsub h3 _ _⟩
        · simp only [SkaModel.folStep, hs]
          rw [goL_hd]; simp only [Option.bind_some]
          rw [ite_eq_right hc, hm]; simp only [Option.bind_some]
          rw [goL_tl (by simp [GenS.at]), goL_hd]; rfl
      · have icg := (hgo _ _ _ _ _ _ _ _ _ i1 whh hcg).1
        refine folR_of_calls (calls := [((C h1 h2, sub, mk, bc, df, gs.at γ), (hh, g1.at (γ + 1))),
            ((n3 (A 2) (slot 1) (slot 2), hh.prod, mk, bc, true, g1.at (γ + 1)), (cg.1, cg.2.at (γ + 2))),
            ((f, sub, mk, bc, df, cg.2.at (γ + 2)), (fr, g3.at (γ + 3)))]) (g' := g3.at (γ + 3)) tabIn_none ?_ ?_
            (by rw [GenS.at_erase, hg4])
        · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨F1 _ _, hgo.ch i1 whh hcg _ _, hgo.ch icg hsub h3 _ _⟩
        · simp only [SkaModel.folStep, hs]
          rw [goL_hd]; simp only [Option.bind_some]
          rw [ite_eq_right hc, hm _ _ _ (by rw [goL_tl (by simp [GenS.at]), goL_hd])]
          simp only [Option.bind_some]
          rw [goL_tl (by simp [GenS.at]), goL_tl (by simp [GenS.at]), goL_hd]; rfl
  | op11c x y h1 h2 f =>
    simp only [folStep, hs] at h
    refine ⟨(hgo _ _ _ _ _ _ _ _ _ hi hsub h).1, fun γ => ?_⟩
    refine folR_of_calls (calls := [((C (A 11) (C (C (A 0) (C h1 h2)) f), sub, mk, bc, df, gs.at γ),
        (out, gs'.at (γ + 1)))]) (g' := gs'.at (γ + 1)) tabIn_none (by simpa using hgo.ch hi hsub h _ _) ?_ rfl
    simp only [SkaModel.folStep, hs]
    rw [goL_hd]
  | op12 a b q =>
    simp only [folStep, hs, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨p1, g1⟩, h1, ⟨q1, g2⟩, h2, rfl, rfl⟩ := h
    have i1 := (hgo _ _ _ _ _ _ _ _ _ hi hsub h1).1
    refine ⟨(hgo _ _ _ _ _ _ _ _ _ i1 hsub h2).1, fun γ => ?_⟩
    refine folR_of_calls (calls := [((C a b, sub, mk, bc, df, gs.at γ), (p1, g1.at (γ + 1))),
        ((q, sub, mk, bc, df, g1.at (γ + 1)), (q1, g2.at (γ + 2)))]) (g' := g2.at (γ + 2)) tabIn_none ?_ ?_ rfl
    · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hgo.ch hi hsub h1 _ _, hgo.ch i1 hsub h2 _ _⟩
    · simp only [SkaModel.folStep, hs]
      rw [goL_hd]; simp only [Option.bind_some]
      rw [goL_tl (by simp [GenS.at]), goL_hd]; rfl
  | other =>
    simp only [folStep, hs, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hi, fun γ => folR_of_calls (calls := []) (g' := gs.at γ) tabIn_none (by simp)
      (by simp only [SkaModel.folStep, hs]) rfl⟩


end StepQ

section RunQ

variable {P : Sock → Noun → TabEntry → Prop} {QA : Anno → Prop} {QS : Sock → Prop}

/-- **The state-passing `fol-loop` is in `FolR P`**, for an invariant `Inv`
that `resolve` keeps with answers in `P` at every fuel below `n`. -/
theorem folLoop_goOKQ {Inv : GenS M R → Prop} (env : Env R) (memoF : Memo M)
    (hAS : ∀ a, QA a → a.sock ≠ Sock.void → QS a.sock) (hQ : QPres QA P) (hL : LocalStable Inv) :
    ∀ n, (∀ k, k < n → ∀ cx kok, ResOKQ QS P Inv (resolveR env memoF k cx kok)) → ∀ cx, GoOKQ QA P Inv n (folLoop env memoF n cx)
  | 0 => fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => by rw [folLoop_zero] at h; cases h
  | n + 1 => fun hres cx _ _ _ _ _ _ _ _ _ hi hs h => by
    rw [folLoop_succ] at h
    exact bridge_stepQ env hAS hQ hL (hres n (Nat.lt_succ_self n) cx)
      (folLoop_goOKQ env memoF hAS hQ hL n (fun k hk => hres k (Nat.lt_succ_of_lt hk)) cx) hi hs h

/-- **The run of `+run` on `id` is a run with answers in `P`.** -/
theorem run_folTopRQ {Inv : GenS M R → Prop} (env : Env R) (memoF : Memo M)
    (hAS : ∀ a, QA a → a.sock ≠ Sock.void → QS a.sock) (hQ : QPres QA P) (hL : LocalStable Inv) {n index : Nat}
    (hres : ∀ k, k < n → ∀ cx kok, ResOKQ QS P Inv (resolveR env memoF k cx kok)) {id : Ident} {st : SkaState M R}
    {out : FolOut} {gs' : GenS M R} (hi : Inv (genInit index st)) (hw : QA ⟨id.1, A 1⟩)
    (h : folLoop env memoF n cx id.2 ⟨id.1, A 1⟩ none none false false (genInit index st) = some (out, gs')) :
    Inv gs' ∧ FolTopR P n id.1 id.2 out gs'.gen := by
  obtain ⟨i', F⟩ := folLoop_goOKQ env memoF hAS hQ hL n hres _ _ _ _ _ _ _ _ _ _ hi hw h
  exact ⟨i', F 0⟩

end RunQ

/-! ## 2. The tidy invariant of the state -/

/-- The memo's entries have a tidy `less-code`, a loosely tidy product (a
product may hold `[| |]`, the cell of two unknown nouns that a cons of the
formula made), a normal map, and a tidy subject sock (the key's identity,
which `+hit-test` reads). -/
def MemoTP (m : Memo M) : Prop :=
  ∀ f ms s e, Treap.get m f = some ms → Treap.get ms s = some e →
    Tidy e.2.less ∧ TidyLoose e.2.prod ∧ PiNorm e.2.map ∧ Tidy e.1.1

theorem MemoTP.empty : MemoTP (Treap.empty : Memo M) := by
  intro f ms s e h; rw [Treap.get_empty] at h; cases h

theorem MemoTP.putMi {m : Memo M} (hm : MemoTP m) {i : Ident} {d : FDatum M} (hi : Tidy i.1)
    (hd : Tidy d.less ∧ TidyLoose d.prod ∧ PiNorm d.map) : MemoTP (putMi m i d) := by
  intro f ms s e h1 h2
  unfold Ana.putMi at h1
  rw [Treap.get_put] at h1
  split at h1
  · cases h1
    rw [Treap.get_put] at h2
    split at h2
    · cases h2; exact ⟨hd.1, hd.2.1, hd.2.2, hi⟩
    · unfold gutMi Treap.gut at h2
      rename_i hf _
      subst hf
      cases e' : Treap.get m i.2 with
      | none => rw [e'] at h2; simp [Treap.get_empty] at h2
      | some ms' => rw [e'] at h2; exact hm _ _ _ _ e' h2
  · exact hm _ _ _ _ h1 h2

/-- **A hit of `+git:mi` on a tidy memo at a loosely tidy subject sock** has a
tidy `less-code` and a loosely tidy product: the product is patched for the
subject (`annoTP_patchProd`). -/
theorem gitMi_tp {m : Memo M} (hm : MemoTP m) {f : Noun} {s : Sock} {hit : Ident × FDatum M}
    (hs : TidyLoose s) (h : gitMi m f s = some (some hit)) :
    Tidy hit.2.less ∧ TidyLoose hit.2.prod ∧ PiNorm hit.2.map := by
  obtain ⟨k, d0, hk, _, hd⟩ := gitLoop_hit (i := hit.1) (d := hit.2) h
  rw [hd]
  have hk' : Treap.get (gutMi m f) k = some (hit.1, d0) := (Treap.mem_tap _ _ _).mp hk
  have hd0 : Tidy d0.less ∧ TidyLoose d0.prod ∧ PiNorm d0.map := by
    have hg' : Treap.get m f = some (gutMi m f) ∨ gutMi m f = Treap.empty := by
      unfold gutMi Treap.gut
      cases e : Treap.get m f <;> simp
    rcases hg' with hg' | hg'
    · obtain ⟨a, b, c, _⟩ := hm f _ k _ hg' hk'; exact ⟨a, b, c⟩
    · rw [hg', Treap.get_empty] at hk'; cases hk'
  have hp := annoTP_patchProd hs d0.map d0.prod ⟨hd0.2.1, hd0.2.2⟩
  exact ⟨hd0.1, hp.1, hp.2⟩

/-- The finders that `kith` names have tidy subject socks. -/
def KithT (kith : M Ident (Kith M)) : Prop :=
  ∀ i k, Treap.get kith i = some k → (∀ v, k.up = some v → Tidy v.1) ∧ ∀ f v, Treap.get k.near f = some v → Tidy v.1

theorem KithT.del {kith : M Ident (Kith M)} (h : KithT kith) (i : Ident) : KithT (Treap.del kith i) := by
  intro j k hk
  rw [Treap.get_del] at hk
  split at hk
  · cases hk
  · exact h j k hk

/-- The nearest finder of a formula is tidy. -/
theorem KithT.near {kith : M Ident (Kith M)} (h : KithT kith) (i : Ident) {f : Noun} {v : Ident}
    (hv : Treap.get (Treap.gut kith i Kith.bunt).near f = some v) : Tidy v.1 := by
  unfold Treap.gut at hv
  cases e : Treap.get kith i with
  | none => rw [e] at hv; simp [Kith.bunt, Treap.get_empty] at hv
  | some k => rw [e] at hv; exact (h i k e).2 f v hv

/-- **The tidy invariant**: the graph is `GraphTP`, the memo of the poke `MemoTP`, and the finders are tidy. -/
structure TInv (st : SkaState M R) : Prop where
  g_tp : GraphTP (gCore st.g)
  done_tp : MemoTP st.done
  kith_tp : KithT st.kith

theorem TInv.congr {st st' : SkaState M R} (h : TInv st) (h1 : st'.g = st.g) (h2 : st'.done = st.done)
    (h3 : st'.kith = st.kith := by rfl) :
    TInv st' := ⟨by rw [h1]; exact h.g_tp, by rw [h2]; exact h.done_tp, by rw [h3]; exact h.kith_tp⟩

/-- A new function with a tidy subject becomes a finder. -/
theorem TInv.find {st : SkaState M R} (h : TInv st) (id : Ident) (f : Noun) {idT : Ident} (ht : Tidy idT.1) (kok : Cape) :
    TInv (findNew st id f idT kok) := by
  refine ⟨h.g_tp, h.done_tp, fun j k hk => ?_⟩
  simp only [findNew, Treap.get_put] at hk
  split at hk
  · cases hk
    refine ⟨fun v hv => h.kith_tp.near id hv, fun f' v hv => ?_⟩
    simp only [Treap.get_put] at hv
    split at hv
    · cases hv; exact ht
    · exact h.kith_tp.near id hv
  · exact h.kith_tp j k hk

theorem TInv.init (env : Env R) (root : Ident) (ht : Tidy root.1) (reg : R) :
    TInv (SkaState.init env root reg : SkaState M R) := by
  refine ⟨?_, MemoTP.empty, fun j k hk => ?_⟩
  · intro i d h
    simp [gCore, SkaState.init, Treap.get_empty] at h
  · simp only [SkaState.init, Treap.get_put, Treap.get_empty] at hk
    split at hk
    · cases hk
      refine ⟨fun v hv => (by cases hv), fun f v hv => ?_⟩
      simp only [Treap.get_put, Treap.get_empty] at hv
      split at hv
      · cases hv; exact ht
      · cases hv
    · cases hk

theorem TInv.mem {st : SkaState M R} (h : TInv st) {i : Ident} {d : FDatum M} (hd : Treap.get st.g i = some d) :
    Tidy i.1 ∧ Tidy d.less ∧ TidyLoose d.prod ∧ PiNorm d.map :=
  h.g_tp i d.core (by simp [gCore, hd])

theorem TInv.stk {st : SkaState M R} (hi : SInv st) (h : TInv st) {i : Ident} (hj : i ∈ st.stk) : Tidy i.1 := by
  obtain ⟨d, hd⟩ := hi.mem_g hj
  exact (h.mem hd).1

theorem TInv.gitG {st : SkaState M R} (h : TInv st) (i : Ident) :
    Tidy (gitG st.g i).less ∧ AnnoTP ⟨(gitG st.g i).prod, (gitG st.g i).map⟩ := by
  unfold Ana.gitG Treap.gut
  cases e : Treap.get st.g i with
  | none => exact ⟨tidy_dunno, tidyLoose_void, trivial⟩
  | some d => obtain ⟨_, a, b, c⟩ := h.mem e; exact ⟨a, b, c⟩

theorem graphTP_sub {g g' : Graph} (hg : GraphTP g) (h : ∀ k d, g' k = some d → g k = some d) :
    GraphTP g' := fun k d hk => hg k d (h k d hk)

/-! ## The writes -/

/-- The fields that `+cull` does not touch. -/
theorem cullFold_rest : ∀ (l : List (Ident × Unit)) (st : SkaState M R), (l.foldl cullStep st).bud = st.bud ∧
    (l.foldl cullStep st).kith = st.kith ∧ (l.foldl cullStep st).regs = st.regs ∧ (l.foldl cullStep st).sta = st.sta ∧
    (l.foldl cullStep st).eva = st.eva
  | [], _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  | _ :: l, _ => cullFold_rest l _

theorem cull_rest {n : Nat} {id : Ident} {st st' : SkaState M R} (h : cull n id st = some st') :
    st'.bud = st.bud ∧ st'.kith = st.kith ∧ st'.regs = st.regs ∧ st'.sta = st.sta ∧ st'.eva = st.eva := by
  rw [cull_eq] at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨_, _, _, _, e⟩ := h
  split at e
  · cases e; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · subst e; exact cullFold_rest _ _

/-- What `+pop` keeps of the fields beside the graph: a property that a deletion from `kith` keeps. -/
theorem popGo_rest {P : SkaState M R → Prop}
    (hP : ∀ (st st' : SkaState M R) i, P st → st'.bud = st.bud → st'.kith = Treap.del st.kith i → st'.regs = st.regs →
      st'.sta = st.sta → st'.eva = st.eva → P st') {id : Ident} :
    ∀ (l : List Ident) (st st' : SkaState M R), P st → popGo id l st = some st' → P st'
  | [], _, _, _, h => by simp [popGo] at h
  | top :: rest, st, st', hp, h => by
    unfold popGo at h
    simp only at h
    split at h
    · cases h; exact hP st _ top hp rfl rfl rfl rfl rfl
    · refine popGo_rest hP rest _ st' ?_ h
      exact hP st _ top hp rfl rfl rfl rfl rfl

theorem runEnd_rest {id : Ident} {data : FDatum M} {out : FolOut} {gs : GenS M R}
    {r : (Nat × Bool × Bool) × SkaState M R} (h : runEnd id data out gs = some r) : r.2.bud = gs.st.bud ∧
      r.2.kith = gs.st.kith ∧ r.2.regs = gs.st.regs ∧ r.2.sta = gs.st.sta ∧ r.2.eva = gs.st.eva := by
  unfold runEnd at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨rd, _, rfl⟩ := h
  simp only
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩


theorem hit_tp {memoF : Memo M} (hmT : MemoTP memoF) {st : SkaState M R} (ht : TInv st) {id : Ident}
    {hit : Ident × FDatum M} (htd : Tidy id.1) (h : gitMi memoF id.2 id.1 = some (some hit)) :
    TInv { st with g := Treap.put st.g id hit.2, done := putMi st.done id hit.2, kons := Treap.del st.kons id, kith := Treap.del st.kith id } := by
  obtain ⟨hl, hp, hm⟩ := gitMi_tp hmT (tidy_loose htd) h
  exact ⟨by show GraphTP (gCore (Treap.put st.g id hit.2)); rw [gCore_put]; exact graphTP_put ht.g_tp htd hl hp hm,
    ht.done_tp.putMi htd ⟨hl, hp, hm⟩, ht.kith_tp.del id⟩

theorem push_tp {st : SkaState M R} (ht : TInv st) {id : Ident} (htd : Tidy id.1) (index : Nat) :
    TInv { st with next := index + 1, order := Treap.put st.order id index, stk := id :: st.stk, fam := famPush st.fam id,
                   g := Treap.put st.g id FDatum.bunt } :=
  ⟨by show GraphTP (gCore (Treap.put st.g id FDatum.bunt)); rw [gCore_put, FDatum.bunt_core]
      exact graphTP_put ht.g_tp htd tidy_dunno tidyLoose_void trivial, ht.done_tp, ht.kith_tp⟩

/-- **The write of `+run` is a `GStepT.run`**, where the end of `+run` returns. -/
theorem runEnd_gStepT {P : Sock → Noun → TabEntry → Prop} (hP : ∀ tab, TabIn P tab → TabTP tab)
    {n : Nat} {id : Ident} {data : FDatum M} {out : FolOut} {gs : GenS M R}
    (hF : FolTopR P n id.1 id.2 out gs.gen) (hold : gCore gs.st.g id = some data.core)
    {r : (Nat × Bool × Bool) × SkaState M R} (hr : runEnd id data out gs = some r) :
    GStepT (gCore gs.st.g) (gCore r.2.g) := by
  obtain ⟨rd, hrd, e, _⟩ := runEnd_some hr
  rw [e]
  exact GStepT.run hP hF hold hrd

/-- The graph after the end of `+run`, where it returns: the graph before with
the identity set to the datum that `runDatum` returned. -/
theorem runEnd_core {id : Ident} {data : FDatum M} {out : FolOut} {gs : GenS M R}
    {r : (Nat × Bool × Bool) × SkaState M R} (hr : runEnd id data out gs = some r) :
    ∃ rd, runDatum (Treap.has gs.st.moved id) id.1 out gs.gen data.core = some rd ∧
      gCore r.2.g = Graph.put (gCore gs.st.g) id rd.1 := by
  obtain ⟨rd, hrd, e, _⟩ := runEnd_some hr
  exact ⟨rd, hrd, e⟩

theorem runEnd_get {id : Ident} {data : FDatum M} {out : FolOut} {gs : GenS M R}
    {r : (Nat × Bool × Bool) × SkaState M R} (hr : runEnd id data out gs = some r) :
    ∃ rd, runDatum (Treap.has gs.st.moved id) id.1 out gs.gen data.core = some rd ∧
      gCore r.2.g id = some rd.1 := by
  obtain ⟨rd, hrd, e⟩ := runEnd_core hr
  exact ⟨rd, hrd, by rw [e]; simp [Graph.put]⟩

theorem popGo_tp {id : Ident} : ∀ (l : List Ident) (st st' : SkaState M R),
    (∀ j ∈ l, ∃ d, Treap.get st.g j = some d) → TInv st → popGo id l st = some st' → TInv st'
  | [], _, _, _, _, h => by simp [popGo] at h
  | top :: rest, st, st', hl, ht, h => by
    unfold popGo at h
    simp only at h
    obtain ⟨d0, hd0⟩ := hl top List.mem_cons_self
    have hgit : gitG st.g top = d0 := by simp [gitG, Treap.gut, hd0]
    simp only [hgit] at h
    obtain ⟨h1, h2, h3, h4⟩ := ht.mem hd0
    let d' : FDatum M := if d0.prod = Sock.void then { d0 with prod := Sock.dunno } else d0
    have hd' : Tidy d'.less ∧ TidyLoose d'.prod ∧ PiNorm d'.map := by
      show Tidy (if d0.prod = Sock.void then { d0 with prod := Sock.dunno } else d0).less ∧
        TidyLoose (if d0.prod = Sock.void then { d0 with prod := Sock.dunno } else d0).prod ∧
        PiNorm (if d0.prod = Sock.void then { d0 with prod := Sock.dunno } else d0).map
      split
      · exact ⟨h2, tidyLoose_dunno, h4⟩
      · exact ⟨h2, h3, h4⟩
    let st2 : SkaState M R :=
      { st with stk := rest, order := Treap.del st.order top, ticks := Treap.del st.ticks top, kons := Treap.del st.kons top, kith := Treap.del st.kith top, fam := famDrop st.fam [top],
                g := Treap.put st.g top d', done := putMi st.done top d' }
    have t2 : TInv st2 :=
      ⟨by show GraphTP (gCore (Treap.put st.g top d')); rw [gCore_put]
          exact graphTP_put ht.g_tp h1 hd'.1 hd'.2.1 hd'.2.2, ht.done_tp.putMi h1 hd', ht.kith_tp.del top⟩
    have hl2 : ∀ j ∈ rest, ∃ d, Treap.get st2.g j = some d := by
      intro j hj
      show ∃ d, Treap.get (Treap.put st.g top d') j = some d
      rw [Treap.get_put]
      split
      · exact ⟨_, rfl⟩
      · exact hl j (List.mem_cons_of_mem _ hj)
    by_cases e : top = id
    · rw [ite_eq_left e] at h
      cases h
      exact t2
    · rw [ite_eq_right e] at h
      exact popGo_tp rest st2 st' hl2 t2 h

theorem pop_tp {id : Ident} {st st' : SkaState M R} (hi : SInv st) (ht : TInv st) (h : pop id st = some st') :
    TInv st' :=
  popGo_tp st.stk st st' (fun _ hj => hi.mem_g hj) ht h

theorem cullFold_tp (l : List (Ident × Unit)) (st : SkaState M R) (ht : TInv st) :
    TInv (l.foldl cullStep st) := by
  obtain ⟨_, a2, _, a4, _⟩ := cullFold_ok l st
  refine ⟨graphTP_sub ht.g_tp (fun k d hk => ?_), by rw [a2]; exact ht.done_tp, by rw [(cullFold_rest l st).2.1]; exact ht.kith_tp⟩
  simp only [gCore] at hk ⊢
  rw [a4] at hk
  split at hk
  · simp at hk
  · exact hk

theorem cull_tp {n : Nat} {id : Ident} {st st' : SkaState M R} (ht : TInv st) (h : cull n id st = some st') :
    TInv st' := by
  rw [cull_eq] at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨ab, _, live, _, hst⟩ := h
  split at hst
  · subst hst; exact ht
  · subst hst; exact cullFold_tp _ _ (ht.congr rfl rfl)

/-! ## The arms, by induction on the fuel -/

/-- The answers of `resolve`: well formed at a well-formed subject sock,
loosely tidy at a loosely tidy one. -/
def PWT : Sock → Noun → TabEntry → Prop :=
  fun s _ a => (WellFormed s → WellFormed a.prod) ∧ (TidyLoose s → TidyLoose a.prod)

theorem pwt_wf : ∀ tab, TabIn PWT tab → TabWF tab := fun _ ht s f a hs h => (ht s f a h).1 hs

theorem pwt_tp : ∀ tab, TabIn PWT tab → TabTP tab := fun _ ht s f a hs h => (ht s f a h).2 hs

/-- The subjects of the bridge: well formed, loosely tidy, with a normal map. -/
def QAT : Anno → Prop := fun a => WellFormed a.sock ∧ AnnoTP a

/-- The subject socks `resolve` is asked at: the sock of a call site as it
is, which may hold `[| |]`. -/
def QST : Sock → Prop := fun s => (WellFormed s ∧ TidyLoose s) ∧ s ≠ Sock.void

theorem qAS : ∀ a, QAT a → a.sock ≠ Sock.void → QST a.sock := fun _ h hv => ⟨⟨h.1, h.2.1⟩, hv⟩

theorem qpres : QPres QAT PWT := fun n _ _ _ _ _ _ _ _ hs h =>
  ⟨folR_wf pwt_wf n hs.1 h, folR_tp pwt_tp n hs.2 h⟩

/-- `+msg-sock` of a tidy sock that is not `%void` is tidy, whatever the second sock. -/
theorem tidy_msgSock_left {a b m : Sock} (hv : a ≠ Sock.void) (ha : Tidy a) (hm : msgSock a b = some m) : Tidy m :=
  msgSock_keeps (P := Tidy) tidy_dunno (fun h => tidy_hed h) (fun h => tidy_tel h)
    (fun h1 h2 => tidy_knitFold h1 h2) hv ha hm

/-- What the `resolve` loop begun with `orig` keeps, for a loosely tidy
`orig` (the sock of the call site, which the `%rec` branch patches with) and a
tidy current identity (the site's sock through `+fold-dark`, or a `%he`
generalization of it). -/
def ResPT (orig : Ident) (res : ResGo M R) : Prop :=
  ∀ idT gs r gs', WellFormed orig.1 → TidyLoose orig.1 → SInv gs.st → TInv gs.st → WellFormed idT.1 → Tidy idT.1 →
    idT.1 ≠ Sock.void → res idT gs = some (r, gs') → TInv gs'.st ∧ TidyLoose r.2.prod

/-- What `resolve` keeps, asked at the sock of a call site. -/
def ResPTop (res : ResGo M R) : Prop :=
  ∀ idT gs r gs', SInv gs.st → TInv gs.st → WellFormed idT.1 → TidyLoose idT.1 → idT.1 ≠ Sock.void → res idT gs = some (r, gs') →
    TInv gs'.st ∧ TidyLoose r.2.prod

/-- The lookup of a call (`resolveR`: `+fold-dark` of the site sock, then the
`resolve` loop begun with the site's own identity) keeps what the loop keeps:
the folded sock of a loosely tidy sock is tidy (`foldDark_tidy`). -/
theorem resPTop_resolveR {env : Env R} {memoF : Memo M} {n : Nat}
    (h : ∀ cx kok orig, ResPT orig (resolve env memoF n cx kok orig)) : ∀ cx kok, ResPTop (resolveR env memoF n cx kok) := by
  intro cx kok idT gs r gs' hi ht hw htd hv e
  simp only [resolveR, Option.bind_eq_some_iff] at e
  obtain ⟨s, hs, e⟩ := e
  exact h cx kok idT (s, idT.2) gs r gs' hw htd hi ht (wf_foldDark hw hs) (foldDark_tidy htd hs)
    (foldDark_ne_void hv hs) e

/-- What `+analyze` keeps. -/
def AnaPT (ana : AnaGo M R) : Prop :=
  ∀ id st low st', SInv st → TInv st → WellFormed id.1 → Tidy id.1 → Treap.get st.g id = none →
    ana id st = some (low, st') → TInv st'

/-- What `+run` keeps. -/
def RunPT (run : RunGo M R) : Prop :=
  ∀ id index st r st', SInv st → TInv st → id ∈ st.stk → run id index st = some (r, st') → TInv st'

/-- What the member loop keeps. -/
def MemPT (mem : MemGo M R) : Prop :=
  ∀ index pass ms st r st', SInv st → TInv st → mem index pass ms st = some (r, st') → TInv st'

/-- What the pass loop keeps. -/
def PassPT (pass : PassGo M R) : Prop :=
  ∀ id index p st low st' (ab0 rest : List Ident), SInv st → TInv st → st.stk = ab0 ++ id :: rest →
    pass id index p st = some (low, st') → TInv st'

/-- The invariant of a run of `fol-loop` begun in `st0`. -/
def RInvT (st0 : SkaState M R) (gs : GenS M R) : Prop := RInv st0 gs ∧ TInv gs.st

theorem rInvT_stable (st0 : SkaState M R) : LocalStable (RInvT (M := M) st0) := by
  intro gs gs' h a b e1 e2 e3 e4 c d f g' e5 e6
  exact ⟨rInv_stable st0 gs gs' h.1 a b e1 e2 e3 e4 c d f g' e5 e6, h.2.congr e1 e2 e6⟩

theorem resOKQ_of {res : ResGo M R} (h : ResP res) (hT : ResPTop res) (st0 : SkaState M R) :
    ResOKQ QST PWT (RInvT st0) res := by
  intro idT gs r gs' hi hw e
  obtain ⟨⟨i1, s1, k1⟩, t1⟩ := hi
  obtain ⟨i2, s2, k2, g2, w2⟩ := h idT gs r gs' i1 hw.1.1 hw.2 e
  obtain ⟨t2, p2⟩ := hT idT gs r gs' i1 t1 hw.1.1 hw.1.2 hw.2 e
  refine ⟨⟨fun _ => w2, fun _ => p2⟩, ⟨⟨i2, gStepsR_trans s1 s2, k1.trans (k2.weaken k1.1 (fun j hj => ?_))⟩, t2⟩, g2⟩
  obtain ⟨l, el⟩ := k1.1
  rw [el]; exact List.mem_append_right _ hj

theorem resolveStep_tp (env : Env R) {orig : Ident} {resolve : ResGo M R} {analyze : AnaGo M R}
    (hres : ResPT orig resolve) (hana : AnaPT analyze) : ResPT orig (resolveStep env cx kok resolve analyze orig) := by
  intro idT gs r gs' hwo hto hi ht hw htd hv e
  unfold resolveStep at e
  cases hg : Treap.get gs.st.g idT with
  | some d =>
    simp only [hg] at e
    have hp := (ht.mem hg).2.2.1
    cases ho : Treap.get gs.st.order idT with
    | none =>
      simp only [ho, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨ht, hp⟩
    | some o =>
      simp only [ho, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨ht, hp⟩
  | none =>
    rw [hg] at e
    simp only at e
    split at e
    · cases e
    · rename_i m hm
      cases e
      exact ⟨ht, (gitMi_tp ht.done_tp (tidy_loose htd) hm).2.1⟩
    · split at e
      · cases e
      · rename_i i hrc
        have hwi : WellFormed i.1 := by
          rcases recursiveCall_cases hrc with ⟨hb, _⟩ | ⟨_, j, _, _, hm, _⟩
          · cases hb
          · exact wf_msgSock_left hv hw hm
        have hti : Tidy i.1 := by
          rcases recursiveCall_cases hrc with ⟨hb, _⟩ | ⟨_, j, _, _, hm, _⟩
          · cases hb
          · exact tidy_msgSock_left hv htd hm
        have hvi : i.1 ≠ Sock.void := by
          rcases recursiveCall_cases hrc with ⟨hb, _⟩ | ⟨_, j, _, _, hm, _⟩
          · cases hb
          · exact msgSock_ne_void hv hm
        exact hres i gs r gs' hwo hto hi ht hwi hti hvi e
      · rename_i i hrc
        simp only [Option.map_eq_some_iff] at e
        obtain ⟨o, _, e⟩ := e
        cases e
        refine ⟨ht, ?_⟩
        exact (annoTP_patchProd hto _ _ (ht.gitG i).2).1
      · simp only [Option.map_eq_some_iff] at e
        obtain ⟨⟨low, st'⟩, ha, e⟩ := e
        cases e
        have t' := hana idT (findNew gs.st cx.id orig.2 idT kok) low st' (hi.congr rfl rfl rfl rfl) (ht.find cx.id orig.2 htd kok) hw htd hg ha
        exact ⟨t', (t'.gitG idT).2.1⟩

theorem runStep_tp (env : Env R) (memoF : Memo M) {n : Nat}
    (hres : ∀ k, k < n → ∀ cx kok, ResP (resolveR env memoF k cx kok)) (hresT : ∀ k, k < n → ∀ cx kok, ResPTop (resolveR env memoF k cx kok)) :
    RunPT (runStep (folLoop env memoF n)) := by
  intro id index st r st' hi ht hid e
  unfold runStep at e
  simp only [Option.bind_eq_some_iff] at e
  obtain ⟨⟨out, gs⟩, hf, e⟩ := e
  let st0 : SkaState M R := { st with stats := { st.stats with runs := st.stats.runs + 1 } }
  have i0 : SInv st0 := hi.congr rfl rfl rfl rfl
  have r0 : RInvT st0 (genInit index st0) := ⟨⟨i0, GStepsR.refl _, Keep.refl' _ rfl rfl rfl⟩, ht.congr rfl rfl⟩
  obtain ⟨d0, hd0⟩ := hi.mem_g hid
  have hti := (ht.mem hd0).1
  obtain ⟨⟨⟨_, _, k1⟩, t1⟩, hF⟩ := run_folTopRQ env memoF qAS qpres (rInvT_stable st0)
    (fun k hk cx kok => resOKQ_of (hres k hk cx kok) (hresT k hk cx kok) st0) r0 ⟨hi.wf_stk hid, tidy_loose hti, trivial⟩ hf
  have hold : gCore gs.st.g id = some (gitG st0.g id).core := by
    have e1 : Treap.get gs.st.g id = Treap.get st0.g id := k1.2.2 id hid
    simp only [gCore, e1]
    show Option.map FDatum.core (Treap.get st.g id) = some (gitG st.g id).core
    simp [hd0, gitG, Treap.gut]
  have hstep := runEnd_gStepT pwt_tp hF hold e
  obtain ⟨_, _, hd, _⟩ := runEnd_fields e
  have hd' : st'.done = gs.st.done := hd
  exact ⟨hstep.tp t1.g_tp, by rw [hd']; exact t1.done_tp, by rw [(runEnd_rest e).2.1]; exact t1.kith_tp⟩

theorem member_tailT {run : RunGo M R} {mem : MemGo M R} (hrun : RunP run) (hrunT : RunPT run)
    (hmemT : MemPT mem) {index pass : Nat} {m : Ident} {ms : List Ident} {st st1 st' : SkaState M R}
    {r : Nat × Bool} (hi : SInv st) (ht : TInv st) (h1 : st1.g = st.g) (h2 : st1.done = st.done)
    (h3 : st1.order = st.order) (h4 : st1.stk = st.stk) (h5 : st1.fam = st.fam) (h6 : st1.kith = st.kith)
    (e : ((Treap.get st.order m).bind fun o => (run m o st1).bind fun r =>
      if r.1.1 < index then some ((r.1.1, r.1.2.2), r.2) else
      (mem index pass ms r.2).map fun t => ((min r.1.1 t.1.1, r.1.2.2 || t.1.2), t.2)) = some (r, st')) :
    TInv st' := by
  simp only [Option.bind_eq_some_iff] at e
  obtain ⟨o, ho, ⟨r1, st2⟩, hr, e⟩ := e
  have i1 : SInv st1 := hi.congr h1 h2 h3 h4 h5
  have t1 : TInv st1 := ht.congr h1 h2 h6
  have hm1 : m ∈ st1.stk := (i1.ord_stk m).mp ⟨o, by rw [h3]; exact ho⟩
  have t2 := hrunT m o st1 r1 st2 i1 t1 hm1 hr
  split at e
  · simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨_, rfl⟩ := e
    exact t2
  · simp only [Option.map_eq_some_iff] at e
    obtain ⟨⟨t1', st3⟩, ht', e⟩ := e
    cases e
    exact hmemT index pass ms st2 t1' st3 (hrun m o st1 r1 st2 i1 hm1 hr).1 t2 ht'

theorem memberStep_tp {run : RunGo M R} {mem : MemGo M R} (hrun : RunP run) (hrunT : RunPT run)
    (hmemT : MemPT mem) : MemPT (memberStep run mem) := by
  intro index pass ms st r st' hi ht e
  cases ms with
  | nil =>
    simp only [memberStep, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨_, rfl⟩ := e
    exact ht
  | cons m ms =>
    simp only [memberStep] at e
    split at e
    · exact hmemT index pass ms st r st' hi ht e
    · by_cases hp : pass > 1
      · simp only [hp, ite_true] at e
        exact member_tailT (st1 := { st with stats := { st.stats with lateRuns := st.stats.lateRuns + 1 } })
          hrun hrunT hmemT hi ht rfl rfl rfl rfl rfl rfl e
      · simp only [hp, ite_false] at e
        exact member_tailT (st1 := st) hrun hrunT hmemT hi ht rfl rfl rfl rfl rfl rfl e

theorem passStep_tp {n : Nat} {mem : MemGo M R} {pass : PassGo M R} (hmem : MemP mem) (hmemT : MemPT mem)
    (hpassT : PassPT pass) : PassPT (passStep n mem pass) := by
  intro id index p st low st' ab0 rest hi ht hs e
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
  have t1 : TInv ({ st with stats := { st.stats with passes := st.stats.passes + 1 } } : SkaState M R) :=
    ht.congr rfl rfl
  obtain ⟨i2, _, k2⟩ := hmem index p members _ r1 st2 (id :: rest) (· ∈ rest) i1 ⟨ab0, hs⟩
    (fun j hj => List.mem_cons_of_mem _ hj) hms hm
  have t2 := hmemT index p members _ r1 st2 i1 t1 hm
  have K2 : Keep (id :: rest) (· ∈ rest) st st2 := k2
  simp only at e
  split at e
  · simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨_, rfl⟩ := e
    exact t2
  · obtain ⟨l2, el2⟩ := K2.1
    split at e
    · unfold passEnd at e
      simp only [Option.bind_eq_some_iff] at e
      obtain ⟨_, _, _, _, e⟩ := e
      split at e
      · exact hpassT id index (p + 1) st2 low st' l2 rest i2 t2 el2 e
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
        obtain ⟨st3, hc, st4, hp, e⟩ := e
        cases e
        obtain ⟨i3, _, _⟩ := cull_ok i2 hc el2
        exact pop_tp i3 (cull_tp t2 hc) hp
    · exact hpassT id index (p + 1) st2 low st' l2 rest i2 t2 el2 e

theorem cullPass_tp {n : Nat} {pass : PassGo M R} (hpassT : PassPT pass) {id : Ident} {index : Nat}
    {st st' : SkaState M R} {low : Nat} {ab0 rest : List Ident} (hi : SInv st) (ht : TInv st)
    (hs : st.stk = ab0 ++ id :: rest) (h : cullPass n pass id index st = some (low, st')) : TInv st' := by
  unfold cullPass at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨st1, hc, h⟩ := h
  obtain ⟨i1, _, k1⟩ := cull_ok hi hc hs
  obtain ⟨l1, el1⟩ := k1.1
  exact hpassT id index 1 st1 low st' l1 rest i1 (cull_tp ht hc) el1 h

theorem analyzeStep_tp {n : Nat} {memoF : Memo M} (hmT : MemoTP memoF) {run : RunGo M R}
    {pass : PassGo M R} (hrun : RunP run) (hrunT : RunPT run) (hpassT : PassPT pass) :
    AnaPT (analyzeStep n memoF run pass) := by
  intro id st low st' hi ht hw htd hg e
  unfold analyzeStep at e
  split at e
  · cases e
  · rename_i hit hh
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨_, rfl⟩ := e
    exact hit_tp hmT ht htd hh
  · obtain ⟨i1, _, _⟩ := push_ok hi hw hg st.next
    have t1 := push_tp ht htd st.next
    simp only [Option.bind_eq_some_iff] at e
    obtain ⟨⟨r1, st2⟩, hr, e⟩ := e
    obtain ⟨i2, _, k2⟩ := hrun id st.next _ _ st2 i1 List.mem_cons_self hr
    have t2 := hrunT id st.next _ _ st2 i1 t1 List.mem_cons_self hr
    obtain ⟨l2, el2⟩ := k2.1
    have el2' : st2.stk = l2 ++ id :: st.stk := el2
    simp only at e
    split at e
    · simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨_, rfl⟩ := e
      exact t2
    · split at e
      · exact cullPass_tp hpassT i2 t2 el2' e
      · simp only [Option.bind_eq_some_iff] at e
        obtain ⟨ab, _, e⟩ := e
        split at e
        · exact cullPass_tp hpassT i2 t2 el2' e
        · simp only [Option.map_eq_some_iff] at e
          obtain ⟨st3, hp, e⟩ := e
          cases e
          exact pop_tp i2 t2 hp

/-- The arms at the fuel `n` keep the tidy invariant. -/
def AllPT (env : Env R) (memoF : Memo M) (n : Nat) : Prop :=
  (∀ cx kok orig, ResPT orig (resolve env memoF n cx kok orig)) ∧ AnaPT (analyze env memoF n) ∧ RunPT (run env memoF n) ∧
    PassPT (passLoop env memoF n) ∧ MemPT (memberLoop env memoF n)

theorem allPT_zero (env : Env R) (memoF : Memo M) : AllPT env memoF 0 := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => ?_, fun _ _ _ _ _ _ _ _ _ h => ?_, fun _ _ _ _ _ _ _ _ h => ?_,
    fun _ _ _ _ _ _ _ _ _ _ _ h => ?_, fun _ _ _ _ _ _ _ _ h => ?_⟩
  · rw [resolve_zero] at h; cases h
  · rw [analyze_zero] at h; cases h
  · rw [run_zero] at h; cases h
  · rw [passLoop_zero] at h; cases h
  · rw [memberLoop_zero] at h; cases h

/-- **Every arm of the analysis keeps the tidy invariant** (`TInv`), at every
fuel, for a persistent memo with well-formed and tidy entries. -/
theorem allPT (env : Env R) (memoF : Memo M) (hmF : MemoWF memoF) (hmT : MemoTP memoF) :
    ∀ n, ∀ k, k ≤ n → AllPT env memoF k
  | 0 => fun k hk => by rw [Nat.le_zero.mp hk]; exact allPT_zero env memoF
  | n + 1 => fun k hk => by
    rcases Nat.lt_or_ge k (n + 1) with hl | hl
    · exact allPT env memoF hmF hmT n k (Nat.le_of_lt_succ hl)
    · have e : k = n + 1 := Nat.le_antisymm hk hl
      subst e
      obtain ⟨r, a, u, p, m⟩ := allPT env memoF hmF hmT n n (Nat.le_refl n)
      obtain ⟨_, _, u0, _, m0⟩ := allP env memoF hmF n n (Nat.le_refl n)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro cx kok orig; rw [resolve_succ]; exact resolveStep_tp env (r cx kok orig) a
      · rw [analyze_succ]; exact analyzeStep_tp hmT u0 u p
      · rw [run_succ]
        exact runStep_tp env memoF
          (fun k hk => resP_resolveR (allP env memoF hmF n k (Nat.le_of_lt hk)).1)
          (fun k hk => resPTop_resolveR (allPT env memoF hmF hmT n k (Nat.le_of_lt hk)).1)
      · rw [passLoop_succ]; exact passStep_tp m0 m p
      · rw [memberLoop_succ]; exact memberStep_tp u0 u m

/-! ## 3. `+ska-callgraph` -/

/-- **The graph of `+ska-callgraph` is `GraphTP`**: from a tidy root and a
persistent memo with well-formed and tidy entries. -/
theorem skaCallgraph_tp (env : Env R) (memoF : Memo M) (hmF : MemoWF memoF) (hmT : MemoTP memoF) {n : Nat}
    {root : Ident} {reg reg' : R} {g : Callgraph M} (hw : WellFormed root.1) (htd : Tidy root.1)
    (h : skaCallgraph env n root memoF reg = some (g, reg')) : GraphTP (gCore g) := by
  unfold skaCallgraph at h
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨⟨low, st⟩, ha, rfl, _⟩ := h
  exact ((allPT env memoF hmF hmT n n (Nat.le_refl n)).2.1 root (SkaState.init env root reg) low st
    (SInv.init env root reg) (TInv.init env root htd reg) hw htd (by simp [SkaState.init, Treap.get_empty]) ha).g_tp

/-- **A run of `+run` in the analysis**: on a state with `SInv`, the entry of
`id` goes from `old` to the datum `rd.1` that `runDatum` returns of `old` and
the run. -/
theorem run_entry (env : Env R) (memoF : Memo M) (n : Nat) {id : Ident} {index : Nat}
    {st st' : SkaState M R} {r : Nat × Bool × Bool} (hi : SInv st) (hid : id ∈ st.stk)
    (h : run env memoF n id index st = some (r, st')) :
    ∃ old moved out gen' rd, gCore st.g id = some old ∧ runDatum moved id.1 out gen' old = some rd ∧
      gCore st'.g id = some rd.1 := by
  cases n with
  | zero => rw [run_zero] at h; cases h
  | succ n =>
    rw [run_succ] at h
    unfold runStep at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨out, gs⟩, _, e⟩ := h
    obtain ⟨d0, hd0⟩ := hi.mem_g hid
    have hgit : gitG ({ st with stats := { st.stats with runs := st.stats.runs + 1 } } : SkaState M R).g id = d0 := by
      simp [gitG, Treap.gut, hd0]
    obtain ⟨rd, hrd, hg⟩ := runEnd_get e
    have hrd' : runDatum (Treap.has gs.st.moved id) id.1 out gs.gen d0.core = some rd := by
      rw [← hgit]; exact hrd
    exact ⟨d0.core, Treap.has gs.st.moved id, out, gs.gen, rd, by simp [gCore, hd0], hrd', hg⟩

end Ana
end SkaModel
end Formalization
