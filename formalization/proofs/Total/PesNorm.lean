import proofs.Total.ColPes

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The shape that `member` hands back is strictly normal

`memberDone_snorm`: the need of the straight that `member` at `%done` returns is strictly normal (`SNormO`: no
`%lax`, no cell and no `%both` of two `%none`) when the previous shape is.  This is the hypothesis `hp` of
`memberDone_pes_ret` on the next round: the previous shape there is `need.u.s-previous`, the need of a straight
that an earlier round put into `map-local` (Hoon 4266 to 4273).

* `toStraightF_need`: `+to-straight` keeps the shape of the need it is given (`+rewrite-input` renames the
  registers only);
* `coerceSoftM_shape`: the entry need of `+coerce-soft` has the pessimized shape;
* at a shape that is not pessimized the need is the baked one (`bakeNeed_norm`); at a pessimized one its shape is
  what `+msg-need-ord-kept` returned (`msgOrdKept_pesW`, `pesW_norm`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

variable {mine : Formalization.SkaModel.Rets}

theorem st_bind_inv {σ α β : Type} {m : StateT σ Option α} {f : α → StateT σ Option β} {s : σ} {b : β} {s'' : σ}
    (h : (m >>= f) s = some (b, s'')) : ∃ a s', m s = some (a, s') ∧ f a s' = some (b, s'') := by
  have h' : (m s).bind (fun p => f p.1 p.2) = some (b, s'') := h
  cases hm : m s with
  | none => rw [hm] at h'; cases h'
  | some p => rw [hm] at h'; exact ⟨p.1, p.2, rfl, h'⟩

theorem st_pure_inv {σ α : Type} {a b : α} {s s' : σ} (h : (Pure.pure a : StateT σ Option α) s = some (b, s')) :
    b = a := by
  have h' : some (a, s) = some (b, s') := h
  cases h'; rfl

/-! ## `+to-straight` keeps the shape -/

theorem rewriteInputGo_shape (rr : Nat → RM TM Nat) : ∀ (ned : Need) (st : Nat × TM Nat) (inp : NeedOrd)
    (st' : Nat × TM Nat), rewriteInputGo rr ned st = some (inp, st') → inp = needToOrd ned
  | Need.none, st, inp, st', h => by rw [rewriteInputGo] at h; exact st_pure_inv h
  | Need.lax _ _ _ _, st, inp, st', h => by rw [rewriteInputGo] at h; cases h
  | Need.this r, st, inp, st', h => by
    rw [rewriteInputGo] at h
    obtain ⟨a, s1, -, h1⟩ := st_bind_inv h
    exact st_pure_inv h1
  | Need.pair p q, st, inp, st', h => by
    rw [rewriteInputGo] at h
    obtain ⟨l, s1, hl, h1⟩ := st_bind_inv h
    obtain ⟨r, s2, hr, h2⟩ := st_bind_inv h1
    rw [st_pure_inv h2, rewriteInputGo_shape rr p _ _ _ hl, rewriteInputGo_shape rr q _ _ _ hr]
    rfl
  | Need.both x p q, st, inp, st', h => by
    rw [rewriteInputGo] at h
    obtain ⟨a, s0, -, h0⟩ := st_bind_inv h
    obtain ⟨l, s1, hl, h1⟩ := st_bind_inv h0
    obtain ⟨r, s2, hr, h2⟩ := st_bind_inv h1
    rw [st_pure_inv h2, rewriteInputGo_shape rr p _ _ _ hl, rewriteInputGo_shape rr q _ _ _ hr]
    rfl

/-- **The need of the straight that `+to-straight` returns is the shape of the need it was given.** -/
theorem toStraightF_need {cond : TM (Nat × List Nat)} {blocks : TM Blob} {ned : Need} {o : Nat} {str : Straight TM}
    (h : toStraightF cond blocks ned o = some str) : str.need = needToOrd ned := by
  unfold toStraightF at h
  cases hs : HoonMap.get blocks o with
  | none => rw [hs] at h; cases h
  | some start =>
    simp only [hs, Option.bind_some] at h
    cases hin : rewriteInput (rer cond (hasProxies cond) (isRun (flattenNeed ned) ((flattenNeed ned).headD 0) 0)
        (renReg ((flattenNeed ned).headD 0) (flattenNeed ned).length)) ned (0, HoonMap.empty) with
    | none => rw [hin] at h; cases h
    | some x =>
      have hx : x.1 = needToOrd ned := by
        unfold rewriteInput at hin
        simp only [ite_true] at hin
        exact rewriteInputGo_shape _ ned _ x.1 x.2 hin
      rw [hin] at h
      simp only [Option.bind_some] at h
      cases hc : countArgs x.1 with
      | none => rw [hc] at h; cases h
      | some nargs =>
        rw [hc] at h
        simp only [Option.bind_some] at h
        split at h
        · obtain ⟨new, -, rfl⟩ := Option.map_eq_some_iff.mp h
          exact hx
        · obtain ⟨new, -, rfl⟩ := Option.map_eq_some_iff.mp h
          exact hx

/-! ## The entry need of `+coerce-soft` has the pessimized shape -/

theorem go_shape {p q s : NeedOrd}
    {m1 : CM TM (Need × List (Nat × Need) × List Pole)}
    {m2 : List (Nat × Need) → List Pole → CM TM (Need × List (Nat × Need) × List Pole)}
    {F : Need → Need → List (Nat × Need) → List Pole → CM TM (Need × List (Nat × Need) × List Pole)}
    (h1 : ∀ g out g', m1 g = some (out, g') → needToOrd out.1 = p)
    (h2 : ∀ r1 k1 g out g', m2 r1 k1 g = some (out, g') → needToOrd out.1 = q)
    (hF : ∀ hed tel r2 k2 g out g', needToOrd hed = p → needToOrd tel = q →
      F hed tel r2 k2 g = some (out, g') → needToOrd out.1 = s) :
    ∀ g out g', (do
      let (hed, req1, kon1) ← m1
      let (tel, req2, kon2) ← m2 req1 kon1
      F hed tel req2 kon2 : CM TM (Need × List (Nat × Need) × List Pole)) g = some (out, g') →
      needToOrd out.1 = s := by
  intro g out g' h
  obtain ⟨o1, g1, e1, h⟩ := st_bind_inv h
  obtain ⟨hed, r1, k1⟩ := o1
  obtain ⟨o2, g2, e2, h⟩ := st_bind_inv h
  obtain ⟨tel, r2, k2⟩ := o2
  exact hF hed tel r2 k2 g2 out g' (h1 g _ g1 e1) (h2 r1 k1 g1 _ g2 e2) h

theorem coerceSoftW_shape : ∀ (np : NeedOrd) (ned : Need) (req : List (Nat × Need)) (kon : List Pole) (g : Gen TM)
    (out : Need × List (Nat × Need) × List Pole) (g' : Gen TM), coerceSoftW np ned req kon g = some (out, g') →
    needToOrd out.1 = np := by
  intro np
  induction np with
  | none =>
    intro ned req kon g out g' h
    simp only [coerceSoftW] at h
    split at h
    · rw [st_pure_inv h]; rfl
    · cases h
  | lax a b _ _ => intro ned req kon g out g' h; simp only [coerceSoftW] at h; cases h
  | this =>
    intro ned req kon g out g' h
    cases ned with
    | this r => simp only [coerceSoftW] at h; rw [st_pure_inv h]; rfl
    | none =>
      simp only [coerceSoftW] at h
      obtain ⟨r, g1, -, h1⟩ := st_bind_inv h
      rw [st_pure_inv h1]; rfl
    | pair a b =>
      simp only [coerceSoftW] at h
      obtain ⟨r, g1, -, h1⟩ := st_bind_inv h
      rw [st_pure_inv h1]; rfl
    | both r0 a b =>
      simp only [coerceSoftW] at h
      obtain ⟨r, g1, -, h1⟩ := st_bind_inv h
      rw [st_pure_inv h1]; rfl
    | lax gg r0 a b =>
      simp only [coerceSoftW] at h
      obtain ⟨r, g1, -, h1⟩ := st_bind_inv h
      rw [st_pure_inv h1]; rfl
  | pair p q ihp ihq =>
    intro ned req kon g out g' h
    -- the end of the walk at a cell: with a register of the code the cell is consed, the entry need is the cell
    have fin : ∀ (w : Option Nat) (hed tel : Need) (r2 : List (Nat × Need)) (k2 : List Pole) (g : Gen TM)
        (out : Need × List (Nat × Need) × List Pole) (g' : Gen TM), needToOrd hed = p → needToOrd tel = q →
        (if hed = Need.none ∧ tel = Need.none then crashM else
          match w with
          | Option.none => pure (Need.pair hed tel, r2, k2)
          | some w => do
            let (bot, ops) ← wholeNeed (Need.pair hed tel)
            match bot with
            | Need.both r _ _ => pure (Need.pair hed tel, r2, k2 ++ ops ++ [Pole.mov r w])
            | _ => crashM : CM TM (Need × List (Nat × Need) × List Pole)) g = some (out, g') →
        needToOrd out.1 = NeedOrd.pair p q := by
      intro w hed tel r2 k2 g out g' e1 e2 h
      have hord : needToOrd (Need.pair hed tel) = NeedOrd.pair p q := by simp only [needToOrd, e1, e2]
      split at h
      · cases h
      · cases w with
        | none =>
          have h' : (pure (Need.pair hed tel, r2, k2) : CM TM (Need × List (Nat × Need) × List Pole)) g =
            some (out, g') := h
          rw [st_pure_inv h']; exact hord
        | some w =>
          obtain ⟨x, g3, -, h⟩ := st_bind_inv h
          obtain ⟨bot, ops⟩ := x
          cases bot with
          | both r a b =>
            have h' : (pure (Need.pair hed tel, r2, k2 ++ ops ++ [Pole.mov r w]) :
              CM TM (Need × List (Nat × Need) × List Pole)) g3 = some (out, g') := h
            rw [st_pure_inv h']; exact hord
          | none => cases h
          | this _ => cases h
          | pair _ _ => cases h
          | lax _ _ _ _ => cases h
    cases ned with
    | none =>
      simp only [coerceSoftW] at h
      exact go_shape (fun g o g' e => ihp _ _ _ g o g' e) (fun r1 k1 g o g' e => ihq _ r1 k1 g o g' e)
        (fin Option.none) g out g' h
    | pair a b =>
      simp only [coerceSoftW] at h
      exact go_shape (fun g o g' e => ihp _ _ _ g o g' e) (fun r1 k1 g o g' e => ihq _ r1 k1 g o g' e)
        (fin Option.none) g out g' h
    | this r =>
      simp only [coerceSoftW] at h
      exact go_shape (fun g o g' e => ihp _ _ _ g o g' e) (fun r1 k1 g o g' e => ihq _ r1 k1 g o g' e)
        (fin (some r)) g out g' h
    | both r a b =>
      simp only [coerceSoftW] at h
      exact go_shape (fun g o g' e => ihp _ _ _ g o g' e) (fun r1 k1 g o g' e => ihq _ r1 k1 g o g' e)
        (fin (some r)) g out g' h
    | lax gg r a b => simp only [coerceSoftW] at h; cases h
  | both p q ihp ihq =>
    intro ned req kon g out g' h
    have fin : ∀ (r : Nat) (hed tel : Need) (r2 : List (Nat × Need)) (k2 : List Pole) (g : Gen TM)
        (out : Need × List (Nat × Need) × List Pole) (g' : Gen TM), needToOrd hed = p → needToOrd tel = q →
        (if hed = Need.none ∧ tel = Need.none then crashM else pure (Need.both r hed tel, r2, k2) :
          CM TM (Need × List (Nat × Need) × List Pole)) g = some (out, g') →
        needToOrd out.1 = NeedOrd.both p q := by
      intro r hed tel r2 k2 g out g' e1 e2 h
      split at h
      · cases h
      · rw [st_pure_inv h]
        show needToOrd (Need.both r hed tel) = NeedOrd.both p q
        simp only [needToOrd, e1, e2]
    cases ned with
    | none =>
      simp only [coerceSoftW] at h
      obtain ⟨r, g1, -, h1⟩ := st_bind_inv h
      exact go_shape (fun g o g' e => ihp _ _ _ g o g' e) (fun r1 k1 g o g' e => ihq _ r1 k1 g o g' e)
        (fin r) g1 out g' h1
    | this r =>
      simp only [coerceSoftW] at h
      exact go_shape (fun g o g' e => ihp _ _ _ g o g' e) (fun r1 k1 g o g' e => ihq _ r1 k1 g o g' e)
        (fin r) g out g' h
    | pair a b =>
      simp only [coerceSoftW] at h
      obtain ⟨r, g1, -, h1⟩ := st_bind_inv h
      exact go_shape (fun g o g' e => ihp _ _ _ g o g' e) (fun r1 k1 g o g' e => ihq _ r1 k1 g o g' e)
        (fin r) g1 out g' h1
    | both r a b =>
      simp only [coerceSoftW] at h
      exact go_shape (fun g o g' e => ihp _ _ _ g o g' e) (fun r1 k1 g o g' e => ihq _ r1 k1 g o g' e)
        (fin r) g out g' h
    | lax gg r a b => simp only [coerceSoftW] at h; cases h

/-- **The entry need of `+coerce-soft` has the pessimized shape.** -/
theorem coerceSoftM_shape {b : Bell} {rin : Option Ring} {np : NeedOrd} {ned : Need} {o : Nat} {g : Gen TM}
    {out : Need × Nat} {g' : Gen TM} (h : coerceSoftM mine b rin np ned o g = some (out, g')) :
    needToOrd out.1 = np := by
  unfold coerceSoftM at h
  obtain ⟨w, g1, e1, h⟩ := st_bind_inv h
  obtain ⟨nd, req, kon⟩ := w
  have hs := coerceSoftW_shape np ned [] [] g _ g1 e1
  obtain ⟨a, g2, -, h⟩ := st_bind_inv h
  obtain ⟨body, g2', -, h⟩ := st_bind_inv h
  have h' : (if req = [] ∨ a.drop = true then pure (nd, body) else do
      let (_, kon', rub) ← softConsM [] nd 1 b.less
      let fail ← softBack mine kon' b rin rub
      let first ← req.foldlM (fun nxt (x : Nat × Need) => match x with | (r, n) => monoTryCall n nxt r fail) body
      pure (nd, first) : CM TM (Need × Nat)) g2' = some (out, g') := h
  split at h'
  · rw [st_pure_inv h']; exact hs
  · obtain ⟨kr, g3, -, h'⟩ := st_bind_inv h'
    obtain ⟨kon, rub⟩ := kr
    obtain ⟨fail, g4, -, h'⟩ := st_bind_inv h'
    obtain ⟨first, g5, -, h'⟩ := st_bind_inv h'
    rw [st_pure_inv h']; exact hs

/-! ## `member` at `%done` -/

/-- The record of `member` holds what `+bake-need` returned of its need, and the new shape is its shape. -/
theorem memberRes_bak {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {less : Sock} {r : MemRes LS}
    {st : GenSf TM} (h : memberRes env snd nm less hel fre = some (r, st)) :
    bakeNeed r.nedFinal less = some r.bak ∧ r.needNew = needToOrd r.bak.1 := by
  unfold memberRes at h
  split at h
  · cases h
  · cases h1 : runModel false env snd nm CGoalL.done [] (GenSf.ofGen gen0) with
    | none => rw [h1] at h; cases h
    | some x1 =>
      rw [h1] at h
      simp only [Option.bind_some] at h
      rename_i cape dat
      cases h2 : collapseShapeS x1.1 ⟨cape, hel⟩ fre x1.2.g with
      | none => rw [h2] at h; cases h
      | some x2 =>
        rw [h2] at h
        simp only [Option.bind_some] at h
        cases h3 : bakeNeed x2.1.1 (Sock.mk cape dat) with
        | none => rw [h3] at h; cases h
        | some bak =>
          rw [h3] at h
          simp only [Option.bind_some] at h
          obtain ⟨sur, -, e⟩ := Option.map_eq_some_iff.mp h
          cases e
          exact ⟨h3, rfl⟩

/-- **The shape that `member` at `%done` hands back is strictly normal** when the previous shape is. -/
theorem memberDone_snorm {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {b : Bell} {nm : Nomm} {keep : Bool}
    {was prev : Option NeedOrd} {topB : NeedOrd} {out : MemOut TM}
    (h : memberDone env snd b nm hel fre keep was prev topB = some out) (hp : ∀ p, prev = some p → SNormO p) :
    SNormO out.str.need := by
  have key : ∀ (cape : Cape) (r : MemRes LS) (pes : Option NeedOrd) (st : GenSf TM) (str : Straight TM),
      finishS env.ring env.mine TreapMap.tap b cape r pes st = some str → SNormN r.bak.1 →
      (∀ np, pes = some np → SNormO np) → SNormO str.need := by
    intro cape r pes st str hf hbn hpn
    unfold finishS at hf
    cases h1 : coerceLazyLS r.nedFinal cape r.o r.laz st with
    | none => rw [h1] at hf; cases hf
    | some x1 =>
      rw [h1] at hf
      simp only [Option.bind_some] at hf
      cases h2 : softDone (softEmit env.mine) TreapMap.tap x1.2 with
      | none => rw [h2] at hf; cases hf
      | some g3 =>
        rw [h2] at hf
        simp only [Option.bind_some] at hf
        cases h3 : addOps r.o (r.bak.2.map fun (x : Nat × Noun) => Pole.imm x.2 x.1) g3 with
        | none => rw [h3] at hf; cases hf
        | some x3 =>
          rw [h3] at hf
          simp only [Option.bind_some] at hf
          unfold finPes at hf
          cases pes with
          | none => rw [toStraightF_need hf]; exact snormO_of _ hbn
          | some np =>
            simp only [Option.map_some] at hf
            cases h4 : coerceSoftM env.mine b (env.ring b) np r.bak.1 r.o x3.2 with
            | none => rw [h4] at hf; cases hf
            | some x4 =>
              rw [h4] at hf
              have hf' : toStraightF x4.2.cond x4.2.blocks x4.1.1 x4.1.2 = some str := hf
              rw [toStraightF_need hf', coerceSoftM_shape h4]
              exact hpn np rfl
  unfold memberDone at h
  split at h
  · cases h
  · rename_i cape dat hless
    cases hm : memberRes env snd nm b.less hel fre with
    | none => rw [hm] at h; cases h
    | some x =>
      rw [hm] at h
      simp only [Option.bind_some] at h
      obtain ⟨hbak, hnew⟩ := memberRes_bak hm
      have hbn : SNormN x.1.bak.1 := bakeNeed_norm hbak
      cases prev with
      | none =>
        simp only at h
        cases hf : finishS env.ring env.mine TreapMap.tap b cape x.1 Option.none x.2 with
        | none => rw [hf] at h; cases h
        | some s => rw [hf] at h; cases h; exact key _ _ _ _ _ hf hbn (fun np e => by cases e)
      | some p =>
        simp only at h
        cases hk : msgOrdKept x.1.needNew p ⟨cape, hel⟩ with
        | none => rw [hk] at h; cases h
        | some k =>
          rw [hk] at h
          simp only [Option.bind_some] at h
          cases hho : heldOut k fre with
          | none => rw [hho] at h; cases h
          | some np =>
          rw [hho] at h
          simp only [Option.bind_some] at h
          have hnp : SNormO np := by
            rw [hnew] at hk
            exact heldOut_snorm k fre np (pesW_norm k _ (msgOrdKept_pesW _ p ⟨cape, hel⟩ k hbn (hp p rfl) hk)) hho
          cases hf : finishS env.ring env.mine TreapMap.tap b cape x.1
              (if np = x.1.needNew then Option.none else some np) x.2 with
          | none => rw [hf] at h; cases h
          | some s =>
            rw [hf] at h; cases h
            refine key _ _ _ _ _ hf hbn (fun np' e => ?_)
            split at e
            · cases e
            · cases e; exact hnp

end Formalization.SkaModel.Total
