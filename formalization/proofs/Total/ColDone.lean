import proofs.Total.DoxLest
import proofs.Total.ShapeNorm

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `finish` and `member` at `%done` return

`memberDone_first_ret`: the compile of a function body by `member` at `%done`, with no previous shape, returns
at every sock that is not `%void`, under the three static hypotheses of `runBody_ret_inst` ((HINTED), (CALLED),
(N10-AXIS)) and `TailHyp`, two clauses on the tail that are proved in other files:

* `soft`, (SOFT-DONE): `+soft-done` returns at the state that `+coerce-lazy` hands on (`softRet_of`,
  `SoftRetFold.lean`);
* `straight`: the block graph that `+soft-done` hands on has `StraightPre` at the block of the `next`
  (`FinStraight.lean`).

Proved here: the load of the baked registers (`addOps` at `r.o`) keeps `StraightPre` (`addOps_gkeep`,
`StraightPre.keep`), `finish` at a shape that is not pessimized returns (`finishS_none_ret`).
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

variable {mine : Formalization.SkaModel.Rets}

/-! ## The load of the baked registers keeps `StraightPre` -/

/-- From `g` to `g'` the blocks are the same labels, a block keeps its terminator, and a block that `+bypassable`
takes afterwards was one before. -/
structure GKeep (g g' : Gen TM) : Prop where
  old : ∀ k b', HoonMap.get g'.blocks k = some b' → ∃ b0, HoonMap.get g.blocks k = some b0 ∧ b'.fin = b0.fin ∧
    ∀ br, bypassable br b' = true → bypassable br b0 = true
  some : ∀ k, (HoonMap.get g.blocks k).isSome = true → (HoonMap.get g'.blocks k).isSome = true
  none : ∀ k, HoonMap.get g.blocks k = none → HoonMap.get g'.blocks k = none

theorem GKeep.refl (g : Gen TM) : GKeep g g :=
  ⟨fun _ b' h => ⟨b', h, rfl, fun _ hb => hb⟩, fun _ h => h, fun _ h => h⟩

theorem bypassable_body {br : Bool} {b : Blob} {ops : List Pole}
    (h : bypassable br { b with body := ops ++ b.body } = true) : bypassable br b = true := by
  obtain ⟨par, body, fin⟩ := b
  cases ops with
  | nil => exact h
  | cons x xs => cases par <;> cases fin <;> simp [bypassable] at h

theorem addOps_gkeep {g g' : Gen TM} {o : Nat} {ops : List Pole} (h : addOps o ops g = some ((), g')) :
    GKeep g g' := by
  unfold addOps at h
  split at h
  · cases h; exact GKeep.refl g
  · cases hb : HoonMap.get g.blocks o with
    | none => rw [hb] at h; cases h
    | some b =>
      rw [hb] at h
      cases h
      refine ⟨fun k b' hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
      · rw [HoonMap.get_put] at hk
        by_cases c : k = o
        · rw [ite_eq_left c] at hk
          cases hk
          exact ⟨b, by rw [c]; exact hb, rfl, fun _ hby => bypassable_body hby⟩
        · rw [ite_eq_right c] at hk
          exact ⟨b', hk, rfl, fun _ hby => hby⟩
      · show (HoonMap.get (HoonMap.put g.blocks o _) k).isSome = true
        rw [HoonMap.get_put]
        split
        · rfl
        · exact hk
      · show HoonMap.get (HoonMap.put g.blocks o _) k = none
        rw [HoonMap.get_put]
        split
        · rename_i c; rw [c, hb] at hk; cases hk
        · exact hk

theorem StraightPre.keep {g g' : Gen TM} {o : Nat} (h : StraightPre g o) (k : GKeep g g') : StraightPre g' o := by
  obtain ⟨rank, hr⟩ := h.chase.acyc
  refine ⟨⟨fun x b hb t ht => ?_, fun x b l hb hl => ?_, ⟨rank, fun x b hb t ht => ?_⟩⟩,
    fun x b hb bj hin b' hb' hby => ?_, fun x b hb n r z o' e => ?_, fun x b hb bj hin => ?_,
    k.none 0 h.zero, k.some o h.blk⟩
  · obtain ⟨b0, h0, e, -⟩ := k.old x b hb
    exact k.some t (h.chase.tgt x b0 h0 t (by rw [← e]; exact ht))
  · obtain ⟨b0, h0, e, -⟩ := k.old x b hb
    exact k.some l (h.chase.bom x b0 l h0 (by rw [← e]; exact hl))
  · obtain ⟨b0, h0, e, -⟩ := k.old x b hb
    exact hr x b0 h0 t (by rw [← e]; exact ht)
  · obtain ⟨b0, h0, e, -⟩ := k.old x b hb
    obtain ⟨b1, h1, -, hb1⟩ := k.old _ b' hb'
    exact h.arity x b0 h0 bj (by rw [← e]; exact hin) b1 h1 (hb1 _ hby)
  · obtain ⟨b0, h0, e', -⟩ := k.old x b hb
    exact h.nolti x b0 h0 n r z o' (by rw [← e']; exact e)
  · obtain ⟨b0, h0, e, -⟩ := k.old x b hb
    exact h.entry x b0 h0 bj (by rw [← e]; exact hin)

/-! ## `finish` -/

/-- **`finish` at a shape that is not pessimized returns**: from `+coerce-lazy` returning, (SOFT-DONE) with
`StraightPre` of the graph handed on, and a baked need with no `%lax`.  The state behind the run of `member` has the
clause of products in parts (`hi`, from `RW.memberRes_rets` where the record is in hand): `+to-straight` asks that no
end is a `%dox` of no registers. -/
theorem finishS_none_ret {Pr : RW.Par} (hm : mine = Pr.s) {ring : Bell → Option Ring} {b : Bell} {cape : Cape}
    {r : MemRes LS} {st : GenSf TM} (hi : RW.InvS Pr st)
    (hco : Ret (coerceLazyLS r.nedFinal cape r.o r.laz : CMS TM Unit) st (fun _ s' => KeepsL st s'))
    (hsoft : ∀ s3, coerceLazyLS r.nedFinal cape r.o r.laz st = some ((), s3) →
      ∃ g3, softDone (softEmit mine) TreapMap.tap s3 = some g3 ∧ StraightPre g3 r.o)
    (hn : noLax r.bak.1 = true) :
    (finishS ring mine TreapMap.tap b cape r Option.none st).isSome = true := by
  obtain ⟨u, s3, e3, -⟩ := hco
  cases u
  obtain ⟨g3, ed, sp⟩ := hsoft s3 e3
  obtain ⟨u, g4, e4, -⟩ := addOps_ret (Or.inr sp.blk : Blk g3 r.o) (r.bak.2.map fun (x : Nat × Noun) => Pole.imm x.2 x.1)
  cases u
  have sp4 := sp.keep (addOps_gkeep e4)
  unfold finishS
  simp only [e3, Option.bind_some, ed, e4, Option.map_none]
  exact finPes_none_ret sp4 (doxLest_of (finish_blocksOK hm hi e3 ed e4)) hn ring

/-! ## `member` at `%done` -/

/-- Two clauses on the tail of `member` (see the head of the file). -/
structure TailHyp (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) (cape : Cape) (dat : Noun)
    (hel fre : Cape) : Prop where
  soft : ∀ (r : MemRes LS) st s3, memberRes env snd nm (Sock.mk cape dat) hel fre = some (r, st) →
    coerceLazyLS r.nedFinal cape r.o r.laz st = some ((), s3) →
    ∃ g3, softDone (softEmit env.mine) TreapMap.tap s3 = some g3
  straight : ∀ (r : MemRes LS) st s3 g3, memberRes env snd nm (Sock.mk cape dat) hel fre = some (r, st) →
    coerceLazyLS r.nedFinal cape r.o r.laz st = some ((), s3) →
    softDone (softEmit env.mine) TreapMap.tap s3 = some g3 → StraightPre g3 r.o

theorem noLaxO_of : ∀ n : Need, noLax n = true → NoLaxO (needToOrd n)
  | Need.none, _ => trivial
  | Need.this _, _ => trivial
  | Need.pair p q, h => by
    simp only [noLax, Bool.and_eq_true] at h
    exact ⟨noLaxO_of p h.1, noLaxO_of q h.2⟩
  | Need.both _ p q, h => by
    simp only [noLax, Bool.and_eq_true] at h
    exact ⟨noLaxO_of p h.1, noLaxO_of q h.2⟩
  | Need.lax _ _ _ _, h => by simp [noLax] at h

/-- **`+msg-need-ord-kept` returns** on two shapes with no `%lax` (its crash is `%lax-in-a-shape`). -/
theorem msgOrdKept_some : ∀ (new old : NeedOrd) (less : Lore), NoLaxO new → NoLaxO old →
    (msgOrdKept new old less).isSome = true
  | NeedOrd.both h t, NeedOrd.both h' t', less, hn, ho => by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (msgOrdKept_some h h' (less.hed) hn.1 ho.1)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (msgOrdKept_some t t' (less.tel) hn.2 ho.2)
    rw [msgOrdKept.eq_def]
    split
    · rfl
    · simp [ha, hb]
  | NeedOrd.both h t, NeedOrd.pair h' t', less, hn, ho => by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (msgOrdKept_some h h' (less.hed) hn.1 ho.1)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (msgOrdKept_some t t' (less.tel) hn.2 ho.2)
    rw [msgOrdKept.eq_def]
    split
    · rfl
    · simp [ha, hb]
  | NeedOrd.pair h t, NeedOrd.both h' t', less, hn, ho => by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (msgOrdKept_some h h' (less.hed) hn.1 ho.1)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (msgOrdKept_some t t' (less.tel) hn.2 ho.2)
    rw [msgOrdKept.eq_def]
    split
    · rfl
    · simp [ha, hb]
  | NeedOrd.pair h t, NeedOrd.pair h' t', less, hn, ho => by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (msgOrdKept_some h h' (less.hed) hn.1 ho.1)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (msgOrdKept_some t t' (less.tel) hn.2 ho.2)
    rw [msgOrdKept.eq_def]
    split
    · rfl
    · simp [ha, hb]
  | NeedOrd.lax _ _, _, _, hn, _ => by simp [NoLaxO] at hn
  | NeedOrd.none, NeedOrd.lax _ _, _, _, ho => by simp [NoLaxO] at ho
  | NeedOrd.this, NeedOrd.lax _ _, _, _, ho => by simp [NoLaxO] at ho
  | NeedOrd.pair _ _, NeedOrd.lax _ _, _, _, ho => by simp [NoLaxO] at ho
  | NeedOrd.both _ _, NeedOrd.lax _ _, _, _, ho => by simp [NoLaxO] at ho
  | NeedOrd.none, NeedOrd.none, _, _, _ => by rw [msgOrdKept.eq_def]; split <;> rfl
  | NeedOrd.none, NeedOrd.this, _, _, _ => by rw [msgOrdKept.eq_def]; split <;> rfl
  | NeedOrd.none, NeedOrd.pair _ _, _, _, _ => by rw [msgOrdKept.eq_def]; split <;> rfl
  | NeedOrd.none, NeedOrd.both _ _, _, _, _ => by rw [msgOrdKept.eq_def]; split <;> rfl
  | NeedOrd.this, NeedOrd.none, _, _, _ => by rw [msgOrdKept.eq_def]; split <;> rfl
  | NeedOrd.this, NeedOrd.this, _, _, _ => by rw [msgOrdKept.eq_def]; split <;> rfl
  | NeedOrd.this, NeedOrd.pair _ _, _, _, _ => by rw [msgOrdKept.eq_def]; split <;> rfl
  | NeedOrd.this, NeedOrd.both _ _, _, _, _ => by rw [msgOrdKept.eq_def]; split <;> rfl
  | NeedOrd.pair _ _, NeedOrd.none, _, _, _ => by rw [msgOrdKept.eq_def]; split <;> rfl
  | NeedOrd.pair _ _, NeedOrd.this, _, _, _ => by rw [msgOrdKept.eq_def]; split <;> rfl
  | NeedOrd.both _ _, NeedOrd.none, _, _, _ => by rw [msgOrdKept.eq_def]; split <;> rfl
  | NeedOrd.both _ _, NeedOrd.this, _, _, _ => by rw [msgOrdKept.eq_def]; split <;> rfl

theorem noLaxO_of_count : ∀ n : NeedOrd, (countArgs n).isSome = true → NoLaxO n
  | NeedOrd.none, _ => trivial
  | NeedOrd.this, _ => trivial
  | NeedOrd.lax _ _, h => by simp [countArgs] at h
  | NeedOrd.pair p q, h => by
    rw [countArgs] at h
    cases hp : countArgs p with
    | none => rw [hp] at h; cases h
    | some a =>
      cases hq : countArgs q with
      | none => rw [hp, hq] at h; cases h
      | some b => exact ⟨noLaxO_of_count p (by rw [hp]; rfl), noLaxO_of_count q (by rw [hq]; rfl)⟩
  | NeedOrd.both p q, h => by
    rw [countArgs] at h
    cases hp : countArgs p with
    | none => rw [hp] at h; cases h
    | some a =>
      cases hq : countArgs q with
      | none => rw [hp, hq] at h; cases h
      | some b => exact ⟨noLaxO_of_count p (by rw [hp]; rfl), noLaxO_of_count q (by rw [hq]; rfl)⟩

/-- **The need of a straight has no `%lax`**: `+to-straight` counts its arguments (`+count-args`, whose crash is
`%lax-in-a-shape`).  This is the shape that `member` puts into `map-local` and reads back as the previous shape
(`need.u.s-previous`, Hoon 4266 to 4273). -/
theorem toStraightF_noLax {cond : TM (Nat × List Nat)} {blocks : TM Blob} {ned : Need} {o : Nat} {str : Straight TM}
    (h : toStraightF cond blocks ned o = some str) : NoLaxO str.need := by
  unfold toStraightF at h
  cases hs : HoonMap.get blocks o with
  | none => rw [hs] at h; cases h
  | some start =>
    simp only [hs, Option.bind_some] at h
    cases hin : rewriteInput (rer cond (hasProxies cond) (isRun (flattenNeed ned) ((flattenNeed ned).headD 0) 0)
        (renReg ((flattenNeed ned).headD 0) (flattenNeed ned).length)) ned (0, HoonMap.empty) with
    | none => rw [hin] at h; cases h
    | some x =>
      rw [hin] at h
      simp only [Option.bind_some] at h
      cases hc : countArgs x.1 with
      | none => rw [hc] at h; cases h
      | some nargs =>
        have hno : NoLaxO x.1 := noLaxO_of_count x.1 (by rw [hc]; rfl)
        rw [hc] at h
        simp only [Option.bind_some] at h
        split at h
        · obtain ⟨new, -, rfl⟩ := Option.map_eq_some_iff.mp h
          exact hno
        · obtain ⟨new, -, rfl⟩ := Option.map_eq_some_iff.mp h
          exact hno

/-- **The shape that `member` at `%done` hands back has no `%lax`**, whatever the previous shape was. -/
theorem memberDone_noLax {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {b : Bell} {nm : Nomm} {keep : Bool}
    {was prev : Option NeedOrd} {topB : NeedOrd} {out : MemOut TM}
    (h : memberDone env snd b nm hel fre keep was prev topB = some out) : NoLaxO out.str.need := by
  have key : ∀ (cape : Cape) (r : MemRes LS) (pes : Option NeedOrd) (st : GenSf TM) (str : Straight TM),
      finishS env.ring env.mine TreapMap.tap b cape r pes st = some str → NoLaxO str.need := by
    intro cape r pes st str hf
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
          | none => exact toStraightF_noLax hf
          | some np =>
            simp only [Option.map_some] at hf
            cases h4 : coerceSoftM env.mine b (env.ring b) np r.bak.1 r.o x3.2 with
            | none => rw [h4] at hf; cases hf
            | some x4 =>
              rw [h4] at hf
              exact toStraightF_noLax hf
  unfold memberDone at h
  split at h
  · cases h
  · rename_i cape dat hless
    cases hm : memberRes env snd nm b.less hel fre with
    | none => rw [hm] at h; cases h
    | some x =>
      rw [hm] at h
      simp only [Option.bind_some] at h
      cases prev with
      | none =>
        simp only at h
        cases hf : finishS env.ring env.mine TreapMap.tap b cape x.1 Option.none x.2 with
        | none => rw [hf] at h; cases h
        | some s => rw [hf] at h; cases h; exact key _ _ _ _ _ hf
      | some p =>
        simp only at h
        cases hk : (msgOrdKept x.1.needNew p ⟨cape, hel⟩).bind fun k => heldOut k fre with
        | none => rw [hk] at h; cases h
        | some np =>
          rw [hk] at h
          simp only [Option.bind_some] at h
          cases hf : finishS env.ring env.mine TreapMap.tap b cape x.1
              (if np = x.1.needNew then Option.none else some np) x.2 with
          | none => rw [hf] at h; cases h
          | some s => rw [hf] at h; cases h; exact key _ _ _ _ _ hf

/-- **`finish ~` of `member` returns** at the record `res`. -/
theorem memberFinish_ret {env : CallEnv} {code : Bell → Option Nomm}
    (he : SofOK env (sndOf code))
    {nm : Nomm} (hh : Hinted env.cod nm) (hc : Called env nm) (hx : Axis10 nm) (hdf : DoneFit env.mine nm)
    {cape : Cape} {dat : Noun}
    (H : TailHyp env (sndOf code) nm cape dat hel fre) (b : Bell) :
    ∃ r st, memberRes env (sndOf code) nm (Sock.mk cape dat) hel fre = some (r, st) ∧ NoLaxO r.needNew ∧
      (finishS env.ring env.mine TreapMap.tap b cape r Option.none st).isSome = true := by
  obtain ⟨nex, s1, nedF, g2, bak, sur, hrun, P, hcol, ho, -, rg, -, ab, -, nb, hres⟩ :=
    memberRes_ret he hh hc hx cape dat hel fre
  refine ⟨_, _, hres, noLaxO_of bak.1 nb, ?_⟩
  refine finishS_none_ret (Pr := RW.parOf false env) rfl (RW.memberRes_rets hres) (coerceLazy_member P hcol ho rg ab)
    (fun s3 e3 => ?_) nb
  obtain ⟨g3, ed⟩ := H.soft _ _ s3 hres e3
  exact ⟨g3, ed, H.straight _ _ s3 g3 hres e3 ed⟩

/-- **`member` at `%done` returns** when the function has no previous shape (`(~(get by map-local) b)` is `~`,
Hoon 4266), at a sock that is not `%void`. -/
theorem memberDone_first_ret {env : CallEnv} {code : Bell → Option Nomm}
    (he : SofOK env (sndOf code))
    {nm : Nomm} (hh : Hinted env.cod nm) (hc : Called env nm) (hx : Axis10 nm) (hdf : DoneFit env.mine nm)
    {cape : Cape} {dat : Noun}
    (H : TailHyp env (sndOf code) nm cape dat hel fre) {b : Bell} (hb : b.less = Sock.mk cape dat)
    (keep : Bool) (was : Option NeedOrd) (topB : NeedOrd) :
    (memberDone env (sndOf code) b nm hel fre keep was Option.none topB).isSome = true := by
  obtain ⟨r, st, hres, -, hf⟩ := memberFinish_ret he hh hc hx hdf H b
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hf
  unfold memberDone
  rw [hb]
  simp only [hres, Option.bind_some, hs, Option.map_some, Option.isSome_some]

/-- **`member` at `%done` returns**, with a previous shape or none: under the static hypotheses, `TailHyp`, a
previous shape with no `%lax` (`memberDone_noLax`: every shape that `member` hands back is one), and (PES): of
what `+msg-need-ord-kept` returns, `+held-out` returns, and the finish at a PESSIMIZED shape returns (`+coerce-soft`
and `+to-straight` of its product).  It is a hypothesis here; `memberDone_pes_ret` (`ColPes.lean`) and `pesHyp_of`
(`TermSoft.lean`) go without it. -/
theorem memberDone_ret {env : CallEnv} {code : Bell → Option Nomm}
    (he : SofOK env (sndOf code))
    {nm : Nomm} (hh : Hinted env.cod nm) (hc : Called env nm) (hx : Axis10 nm) (hdf : DoneFit env.mine nm)
    {cape : Cape} {dat : Noun}
    {hel fre : Cape} (H : TailHyp env (sndOf code) nm cape dat hel fre) {b : Bell} (hb : b.less = Sock.mk cape dat)
    (keep : Bool) (was prev : Option NeedOrd) (topB : NeedOrd)
    (hp : ∀ p, prev = some p → NoLaxO p)
    (hpes : ∀ (r : MemRes LS) st p k, prev = some p →
      memberRes env (sndOf code) nm (Sock.mk cape dat) hel fre = some (r, st) →
      msgOrdKept r.needNew p ⟨cape, hel⟩ = some k →
      ∃ np, heldOut k fre = some np ∧
        (np ≠ r.needNew → (finishS env.ring env.mine TreapMap.tap b cape r (some np) st).isSome = true)) :
    (memberDone env (sndOf code) b nm hel fre keep was prev topB).isSome = true := by
  cases prev with
  | none => exact memberDone_first_ret he hh hc hx hdf H hb keep was topB
  | some p =>
    obtain ⟨r, st, hres, hnl, hf⟩ := memberFinish_ret he hh hc hx hdf H b
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (msgOrdKept_some r.needNew p ⟨cape, hel⟩ hnl (hp p rfl))
    obtain ⟨np, hnp, hfin⟩ := hpes r st p k rfl hres hk
    unfold memberDone
    rw [hb]
    simp only [hres, Option.bind_some, hk, hnp]
    by_cases c : np = r.needNew
    · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hf
      rw [ite_eq_left c, hs]
      rfl
    · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (hfin c)
      rw [ite_eq_right c, hs]
      rfl

end Formalization.SkaModel.Total
