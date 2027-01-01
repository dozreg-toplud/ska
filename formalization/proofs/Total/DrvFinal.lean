import proofs.Total.DrvStatic
import proofs.Total.CalledMine
import proofs.Sound.Run.RunMine
import proofs.Sound.Compile.FinRetsKeep
import proofs.Total.TermSoft
import proofs.Total.PesNorm
import proofs.Total.UnaryDone
import proofs.Total.EntRun
import proofs.Sound.Compile.FinEnvInv
import proofs.Sound.Run.RunEmptyTable
import proofs.Total.RetsDone

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The final pass of the driver and `compileScc`, from the table

`DrvStatic.lean` gives the statics of the SWEEP compiles and brings `Drv.compileScc` to its final pass.  This file
gives the statics of the compiles of the FINAL pass (`member` at `%done`: (SOF), (HINTED), (CALLED), (N10-AXIS) in
the environment `Drv.envOf` of the driver), so that the final pass and `Drv.compileScc` return
at some fuel.  What is assumed, each named and marked:

* `TabOK T`, `Members T order` (`DrvStatic.lean`);
* (L-SAME), a statement of this proof: `scc` and `order` are two orders of one set (`~(tap in scc)` and the DFS postorder);
* `ListOrder`, (L-ORDER), a statement about the model (it takes the SCCs in a list, callees first, where the Hoon compiles a
  callee on demand): a callee whose need is asked, that is not a hot jet, is in the SCC, in one before it in the
  list, or in the cache of the start;
* `SoftRet T scc`, (SOFT-RET): the clause `soft` of `TailHyp` (`ColDone.lean`), the return of `+soft-done`, at
  every `%done` compile of a member.  An assumption here, and the theorem `softRet_of` (`SoftRetFold.lean`).  The
  clause `straight` of `TailHyp` is `tailHyp_soft` (`EntRun.lean`).

Results: `finalStatics`, `doneMember_ret`, `final_ret`, **`compileScc_ret`**.  `Drv.compileAll` is in `Plan.lean`
(`compileAll_ret'`). -/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-! ## The statics of a `%done` compile -/

theorem snormO_shapeOK : ∀ n : NeedOrd, SNormO n → ShapeOK n
  | NeedOrd.none, _ => trivial
  | NeedOrd.this, _ => trivial
  | NeedOrd.lax _ _, h => by simp only [SNormO] at h
  | NeedOrd.pair p q, h => by
    have h' := h
    simp only [SNormO] at h'
    simp only [ShapeOK]
    exact ⟨h'.1, snormO_shapeOK p h'.2.1, snormO_shapeOK q h'.2.2⟩
  | NeedOrd.both p q, h => by
    have h' := h
    simp only [SNormO] at h'
    simp only [ShapeOK]
    exact ⟨h'.1, snormO_shapeOK p h'.2.1, snormO_shapeOK q h'.2.2⟩

/-- **(HINTED) from the callees**: `+hinted` is defined at every formula inside a nomm whose callees have a flag
`pure`. -/
theorem hinted_of {cod : Bell → Option Bool} : ∀ nm : Nomm, (∀ k, k ∈ callB nm → ∃ pu, cod k = some pu) →
    Hinted cod nm := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro h
    have hp := ihp (fun k hk => h k (List.mem_append_left _ hk))
    have hq := ihq (fun k hk => h k (List.mem_append_right _ hk))
    exact ⟨orB_some hp.some hq.some, hp, hq⟩
  | n0 a => intro _; trivial
  | n1 x => intro _; trivial
  | n2 p q info ihp ihq =>
    intro h
    cases info with
    | none =>
      have hp := ihp (fun k hk => h k (List.mem_append_left _ hk))
      have hq := ihq (fun k hk => h k (List.mem_append_right _ hk))
      exact ⟨⟨true, rfl⟩, hp, hq⟩
    | some bk =>
      obtain ⟨b, key⟩ := bk
      have hp := ihp (fun k hk => h k (List.mem_cons_of_mem _ (List.mem_append_left _ hk)))
      have hq := ihq (fun k hk => h k (List.mem_cons_of_mem _ (List.mem_append_right _ hk)))
      obtain ⟨pu, epu⟩ := h b List.mem_cons_self
      exact ⟨orB_some ⟨!pu, by rw [epu]; rfl⟩ (orB_some hp.some hq.some), hp, hq⟩
  | n3 p ih => intro h; exact ih h
  | n4 p ih => intro h; exact ih h
  | n5 p q ihp ihq =>
    intro h
    have hp := ihp (fun k hk => h k (List.mem_append_left _ hk))
    have hq := ihq (fun k hk => h k (List.mem_append_right _ hk))
    exact ⟨orB_some hp.some hq.some, hp, hq⟩
  | n6 p q r ihp ihq ihr =>
    intro h
    have hp := ihp (fun k hk => h k (List.mem_append_left _ hk))
    have hq := ihq (fun k hk => h k (List.mem_append_right _ (List.mem_append_left _ hk)))
    have hr := ihr (fun k hk => h k (List.mem_append_right _ (List.mem_append_right _ hk)))
    exact ⟨orB_some hp.some (orB_some hq.some hr.some), hp, hq, hr⟩
  | n7 p q ihp ihq =>
    intro h
    have hp := ihp (fun k hk => h k (List.mem_append_left _ hk))
    have hq := ihq (fun k hk => h k (List.mem_append_right _ hk))
    exact ⟨orB_some hp.some hq.some, hp, hq⟩
  | n10 a v q ihv ihq =>
    intro h
    have hv := ihv (fun k hk => h k (List.mem_append_left _ hk))
    have hq := ihq (fun k hk => h k (List.mem_append_right _ hk))
    exact ⟨orB_some hv.some hq.some, hv, hq⟩
  | n11s tag q body ih =>
    intro h
    have hq := ih h
    exact ⟨orB_some ⟨_, rfl⟩ hq.some, hq⟩
  | n11d tag hh q body ihh ihq =>
    intro h
    have h1 := ihh (fun k hk => h k (List.mem_append_left _ hk))
    have hq := ihq (fun k hk => h k (List.mem_append_right _ hk))
    exact ⟨orB_some ⟨_, rfl⟩ (orB_some h1.some hq.some), h1, hq⟩
  | n12 p q ihp ihq =>
    intro h
    exact ⟨ihp (fun k hk => h k (List.mem_append_left _ hk)), ihq (fun k hk => h k (List.mem_append_right _ hk))⟩
  | mean p b q body k ihp ihq =>
    intro h
    exact ⟨ihp (fun k hk => h k (List.mem_cons_of_mem _ (List.mem_append_left _ hk))),
      ihq (fun k hk => h k (List.mem_cons_of_mem _ (List.mem_append_right _ hk)))⟩

/-- **(CALLED) from the callees whose need is asked** (`needB`) **and the shapes of the callees by direct call**
(`nommCallees`): the need of each is defined and is a strictly normal shape, and the table of shapes has an entry
for each (`+callee-rets`, the crash `%rets-missing-callee`).  `kon` is the test `?^ (mean-konst b)` that `needB`
reads: where the environment has no constant it does not say `&` (`+mean-konst` takes the bell alone; the
hypothesis was about the flags `pure`). -/
theorem called_of {env : CallEnv} {kon : Bell → Option Bool}
    (hko : ∀ b, env.konst b = Option.none → kon b ≠ some true) :
    ∀ nm : Nomm, (∀ k, k ∈ needB kon nm → ∃ n, env.need k = some n ∧ ShapeOK n) →
      (∀ k, k ∈ nommCallees nm → ∃ r, env.rets k = some r) → Called env nm := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro g hr
    exact ⟨ihp (fun k hk => g k (List.mem_append_left _ hk)) (fun k hk => hr k (List.mem_append_left _ hk)),
      ihq (fun k hk => g k (List.mem_append_right _ hk)) (fun k hk => hr k (List.mem_append_right _ hk))⟩
  | n0 a => intro _ _; trivial
  | n1 x => intro _ _; trivial
  | n2 p q info ihp ihq =>
    intro g hr
    have hrp : ∀ k, k ∈ nommCallees p → ∃ r, env.rets k = some r := fun k hk =>
      hr k (List.mem_append_left _ (List.mem_append_right _ hk))
    have hrq : ∀ k, k ∈ nommCallees q → ∃ r, env.rets k = some r := fun k hk =>
      hr k (List.mem_append_right _ hk)
    cases info with
    | none =>
      exact ⟨⟨(fun _ _ _ e => nomatch e), (fun _ _ e => nomatch e)⟩,
        ihp (fun k hk => g k (List.mem_append_left _ hk)) hrp,
        ihq (fun k hk => g k (List.mem_append_right _ hk)) hrq⟩
    | some bk =>
      obtain ⟨b, key, a⟩ := bk
      have hb : b ∈ nommCallees (Nomm.n2 p q (some (b, key, a))) := by simp [nommCallees]
      refine ⟨⟨fun b' k' a' e => ?_, fun b' a' e => ?_⟩,
        ihp (fun k hk => g k (List.mem_cons_of_mem _ (List.mem_append_left _ hk))) hrp,
        ihq (fun k hk => g k (List.mem_cons_of_mem _ (List.mem_append_right _ hk))) hrq⟩
      · cases e
        obtain ⟨n, hn, hs⟩ := g b List.mem_cons_self
        unfold memoNeed
        split
        · exact ⟨NeedOrd.this, rfl, trivial⟩
        · exact ⟨n, hn, hs⟩
      · cases e
        exact hr b hb
  | n3 p ih => intro g hr; exact ih g hr
  | n4 p ih => intro g hr; exact ih g hr
  | n5 p q ihp ihq =>
    intro g hr
    exact ⟨ihp (fun k hk => g k (List.mem_append_left _ hk)) (fun k hk => hr k (List.mem_append_left _ hk)),
      ihq (fun k hk => g k (List.mem_append_right _ hk)) (fun k hk => hr k (List.mem_append_right _ hk))⟩
  | n6 p q r ihp ihq ihr =>
    intro g hr
    exact ⟨ihp (fun k hk => g k (List.mem_append_left _ hk))
        (fun k hk => hr k (List.mem_append_left _ (List.mem_append_left _ hk))),
      ihq (fun k hk => g k (List.mem_append_right _ (List.mem_append_left _ hk)))
        (fun k hk => hr k (List.mem_append_left _ (List.mem_append_right _ hk))),
      ihr (fun k hk => g k (List.mem_append_right _ (List.mem_append_right _ hk)))
        (fun k hk => hr k (List.mem_append_right _ hk))⟩
  | n7 p q ihp ihq =>
    intro g hr
    exact ⟨ihp (fun k hk => g k (List.mem_append_left _ hk)) (fun k hk => hr k (List.mem_append_left _ hk)),
      ihq (fun k hk => g k (List.mem_append_right _ hk)) (fun k hk => hr k (List.mem_append_right _ hk))⟩
  | n10 a v q ihv ihq =>
    intro g hr
    exact ⟨ihv (fun k hk => g k (List.mem_append_left _ hk)) (fun k hk => hr k (List.mem_append_left _ hk)),
      ihq (fun k hk => g k (List.mem_append_right _ hk)) (fun k hk => hr k (List.mem_append_right _ hk))⟩
  | n11s tag q body ih => intro g hr; exact ih g hr
  | n11d tag hh q body ihh ihq =>
    intro g hr
    exact ⟨ihh (fun k hk => g k (List.mem_append_left _ hk)) (fun k hk => hr k (List.mem_append_left _ hk)),
      ihq (fun k hk => g k (List.mem_append_right _ hk)) (fun k hk => hr k (List.mem_append_right _ hk))⟩
  | n12 p q ihp ihq =>
    intro g hr
    exact ⟨ihp (fun k hk => g k (List.mem_append_left _ hk)) (fun k hk => hr k (List.mem_append_left _ hk)),
      ihq (fun k hk => g k (List.mem_append_right _ hk)) (fun k hk => hr k (List.mem_append_right _ hk))⟩
  | mean p b q body k ihp ihq =>
    intro g hr
    refine ⟨fun hk => g b (List.mem_append_left _ ?_),
      ihp (fun k hk => g k (List.mem_append_right _ (List.mem_append_left _ hk)))
        (fun k hk => hr k (List.mem_append_left _ hk)),
      ihq (fun k hk => g k (List.mem_append_right _ (List.mem_append_right _ hk)))
        (fun k hk => hr k (List.mem_append_right _ hk))⟩
    have hf : kon b ≠ some true := hko b hk
    simp [hf]

/-- (SOF) holds of the environment of the driver by the definition of its test `sof`. -/
theorem sofOK_envOf (T : Drv.Tab) (scc : List Bell) (ml top : Drv.Tbl NeedOrd) (c : Drv.Cache) :
    SofOK (Drv.envOf T scc ml top c) (sndOf T.code) := by
  intro a p q b nd hh
  have hh' : Drv.sofTestS T.flag (Drv.sureOf T c) a p q b nd = true := hh
  simp only [Drv.sofTestS, Bool.and_eq_true, Bool.not_eq_true'] at hh'
  exact hh'.1

/-- The needs of `nary.cache` are strictly normal. -/
def NaryOK (nary : Drv.Tbl (Straight TM)) : Prop := ∀ k s, Drv.get nary k = some s → SNormO s.need

/-- **The statics of a `%done` compile of a member**, in the environment `Drv.envOf` of the driver with an empty
`top`: the nomm that `+inlined` gives, the sock of the bell, (HINTED), (CALLED), (N10-AXIS). -/
theorem finalStatics {T : Drv.Tab} {scc order : List Bell} (ht : TabOK T) (hm : Members T order)
    {c0 : Drv.Cache} (ho : OrderOK T scc order c0.nary) {b : Bell} (hb : b ∈ order) (ml : Drv.Tbl NeedOrd)
    (c : Drv.Cache) (hml : ∀ k n, Drv.get ml k = some n → SNormO n) (hc : c.nary = c0.nary)
    (hkid : ∀ nm, T.inl b = some nm → ∀ k, k ∈ nommCallees nm → ∃ r, Drv.get c.rets k = some r) :
    ∃ nm cape dat, T.inl b = some nm ∧ b.less = Sock.mk cape dat ∧
      Hinted (Drv.envOf T scc ml [] c).cod nm ∧ Called (Drv.envOf T scc ml [] c) nm ∧ Axis10 nm := by
  obtain ⟨⟨m, hcode⟩, nm, hinl, h10, hcall⟩ := hm b hb
  have hless := ht.less b m hcode
  obtain ⟨cape, dat, hcd⟩ : ∃ cape dat, b.less = Sock.mk cape dat := by
    cases e : b.less with
    | void => exact absurd e hless
    | mk cape dat => exact ⟨cape, dat, rfl⟩
  refine ⟨nm, cape, dat, hinl, hcd, ?_, ?_, h10⟩
  · exact hinted_of nm (fun k hk => by
      obtain ⟨m', hm'⟩ := hcall k hk
      exact ht.flag k m' hm')
  · refine called_of (kon := Drv.konS T) (fun x hx e => by
      have hx' : (Drv.konstOf T x).getD Option.none = Option.none := hx
      have e' : (Drv.konstOf T x).map Option.isSome = some true := e
      cases hv : Drv.konstOf T x with
      | none => rw [hv] at e'; cases e'
      | some v =>
        rw [hv] at hx' e'
        cases v with
        | none => cases e'
        | some _ => cases hx') nm (fun k hk => ?_) (hkid nm hinl)
    show ∃ n, Drv.needOf T scc ml [] c k = some n ∧ ShapeOK n
    unfold Drv.needOf
    cases hh : T.hot k with
    | some nd => exact ⟨nd, rfl, snormO_shapeOK nd (ht.hot k nd hh)⟩
    | none =>
      by_cases hs : k ∈ scc
      · simp only [ite_eq_left hs]
        refine ⟨_, rfl, ?_⟩
        cases h1 : Drv.get ml k with
        | some n => exact snormO_shapeOK n (hml k n h1)
        | none => trivial
      · simp only [ite_eq_right hs]
        obtain ⟨s, hs', hn⟩ := ho b hb nm hinl k hk hh hs
        rw [hc, hs']
        exact ⟨s.need, rfl, snormO_shapeOK _ hn⟩

/-! ## The two static premises of the walk at the driver's environment

`SoftPre` (and with it `SoftRet`, `MemberQ`, `WalkPreN`) takes two static premises: `EnvStat` of the environment at
the flags of the code table, and normal socks at the bells of the calls and `%mean`s of the nomm.  At a compile of the
driver they follow from the invariant of the state (`Drv.StOK`, `proofs/Sound/Compile/FinEnvInv.lean`) and two statics
of the table (`TabS`); the roads below carry `Drv.CacheOK` of the cache for it.  The lemmas `*_cok` are `*_ok` without
the log of the compiles (the roads say nothing of the log). -/

/-- A strictly normal need holds no `%lax`. -/
theorem ordNoLax_of_snorm : ∀ n : NeedOrd, SNormO n → ordNoLax n = true
  | NeedOrd.pair p q, h => by
    simp only [ordNoLax, Bool.and_eq_true]
    exact ⟨ordNoLax_of_snorm p h.2.1, ordNoLax_of_snorm q h.2.2⟩
  | NeedOrd.both p q, h => by
    simp only [ordNoLax, Bool.and_eq_true]
    exact ⟨ordNoLax_of_snorm p h.2.1, ordNoLax_of_snorm q h.2.2⟩
  | NeedOrd.this, _ => rfl
  | NeedOrd.none, _ => rfl
  | NeedOrd.lax _ _, h => h.elim

/-- **The statics of the table that the two premises take**: `HotOK` (the need of a hot jet holds no `%lax`, its bell
has a sock), and (CAPE-NORM) of the bells of the code table. -/
structure TabS (T : Drv.Tab) : Prop where
  hot : Drv.HotOK T
  norm : ∀ b m, T.code b = some m → Drv.sockNorm b.less = true

/-- **`EnvStat` of the driver's environment at a state under the invariant `Drv.StOK`**. -/
theorem envStat_of_stOK {T : Drv.Tab} (hT : Drv.HotOK T) {scc : List Bell} {ml top : Drv.Tbl NeedOrd}
    {c : Drv.Cache} (h : Drv.StOK scc ml top c) : EnvStat (Drv.envOf T scc ml top c) (sndOf T.code) where
  sof := Drv.sofTestS_sof T.flag (Drv.sureOf T c)
  nolax := fun b ned hn => (Drv.stOK_need hT h b ned hn).1
  sofThis := fun ka p q b => Drv.sofTestS_this T.flag (Drv.sureOf T c) ka p q b
  surNoLax := fun b _ _ => Drv.cacheOK_sure h.c b
  bell := fun b ned hn => (Drv.stOK_need hT h b ned hn).2

/-- Every member of an SCC of members has a sock. -/
theorem mem_less {T : Drv.Tab} {scc order : List Bell} (ht : TabOK T) (hm : Members T order)
    (hsame : ∀ b, b ∈ scc → b ∈ order) : ∀ b ∈ scc, b.less ≠ Sock.void := fun b hb => by
  obtain ⟨⟨m, h⟩, -⟩ := hm b (hsame b hb)
  exact ht.less b m h

theorem tblOK_of_snorm {ml : Drv.Tbl NeedOrd} (hml : ∀ k n, Drv.get ml k = some n → SNormO n) : Drv.TblOK ml :=
  fun b nd h => ordNoLax_of_snorm nd (hml b nd h)

/-- **The two static premises at a `%done` compile of a member**, from `CacheOK` of the cache in force. -/
theorem done_stat {T : Drv.Tab} {scc order : List Bell} (ht : TabOK T) (hm : Members T order)
    (hsame : ∀ b, b ∈ scc → b ∈ order) (hts : TabS T) {b : Bell} (hb : b ∈ order) {nm : Nomm}
    (hinl : T.inl b = some nm) {ml : Drv.Tbl NeedOrd} {c : Drv.Cache}
    (hml : ∀ k n, Drv.get ml k = some n → SNormO n) (hco : Drv.CacheOK c) :
    EnvStat (Drv.envOf T scc ml [] c) (sndOf T.code) ∧ ∀ k, k ∈ callB nm → Drv.sockNorm k.less = true := by
  refine ⟨envStat_of_stOK hts.hot ⟨mem_less ht hm hsame, tblOK_of_snorm hml, Drv.tblOK_nil, hco⟩, fun k hk => ?_⟩
  obtain ⟨-, nm', hi, -, hcl⟩ := hm b hb
  rw [hinl] at hi
  cases hi
  obtain ⟨m', hm'⟩ := hcl k hk
  exact hts.norm k m' hm'

/-- One member of the `%may` sweep keeps the invariant (`mayOne_ok` without the log). -/
theorem mayOne_cok {T : Drv.Tab} {scc : List Bell} (x : Drv.SwSt) (b : Bell) (x' : Drv.SwSt)
    (hx : Drv.TblOK x.1 ∧ Drv.CacheOK x.2.1) (h : Drv.mayOne T scc x b = some x') :
    Drv.TblOK x'.1 ∧ Drv.CacheOK x'.2.1 := by
  exact Drv.mayOne_tok x b x' hx h

/-- One member of a `%must` sweep keeps the invariant (`sweepOne_ok` without the log). -/
theorem sweepOne_cok {T : Drv.Tab} {scc : List Bell} {top : Drv.Tbl NeedOrd} (x : Drv.Tick × Drv.SwSt) (b : Bell)
    (x' : Drv.Tick × Drv.SwSt) (hx : Drv.TblOK x.2.1 ∧ Drv.CacheOK x.2.2.1)
    (h : Drv.sweepOne T scc top x b = some x') : Drv.TblOK x'.2.1 ∧ Drv.CacheOK x'.2.2.1 := by
  unfold Drv.sweepOne at h
  cases hr : Drv.get x.1.ran b with
  | none =>
    simp only [hr, Bool.not_true, Bool.false_eq_true, ite_false] at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨o, ml', c'⟩, hs, rfl⟩ := h
    exact Drv.sweepMember_ok hs hx.1 hx.2
  | some r =>
    cases hd : ((Drv.kids T scc b).any fun k => decide (r ≤ (Drv.get x.1.chg k).getD 0)) with
    | false => simp only [hr, hd, Bool.not_false, ite_true] at h; cases h; exact hx
    | true =>
      simp only [hr, hd, Bool.not_true, Bool.false_eq_true, ite_false] at h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨o, ml', c'⟩, hs, rfl⟩ := h
      exact Drv.sweepMember_ok hs hx.1 hx.2

theorem sweepLoop_cok {T : Drv.Tab} {scc order : List Bell} {top : Drv.Tbl NeedOrd} :
    ∀ (k : Nat) (st : Drv.Tick) (x x' : Drv.SwSt), (Drv.TblOK x.1 ∧ Drv.CacheOK x.2.1) →
      Drv.sweepLoop T scc order top k st x = some x' → Drv.TblOK x'.1 ∧ Drv.CacheOK x'.2.1
  | 0, _, _, _, _, h => by cases h
  | k + 1, st, x, x', hx, h => by
    simp only [Drv.sweepLoop, Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, h⟩ := h
    have hr' : Drv.TblOK r.2.1 ∧ Drv.CacheOK r.2.2.1 :=
      Drv.foldlM_inv (Drv.sweepOne T scc top) (fun y => Drv.TblOK y.2.1 ∧ Drv.CacheOK y.2.2.1)
        (fun s a s' hs hh => sweepOne_cok s a s' hs hh) order (st, x) r hx hr
    by_cases ha : (!r.1.any) = true
    · rw [ite_eq_left ha] at h; cases h; exact hx
    · rw [ite_eq_right ha] at h; exact sweepLoop_cok k _ r.2 x' hr' h

/-- **The cache that the sweeps hand to the final pass is under the invariant.** -/
theorem sweeps_cok {T : Drv.Tab} {scc order : List Bell} {c : Drv.Cache} {log : List Drv.Ev}
    (hco : Drv.CacheOK c) {m : Drv.SwSt} (hm : (order ++ order).foldlM (Drv.mayOne T scc) ([], c, log) = some m)
    {fuel : Nat} {x : Drv.SwSt}
    (hx : Drv.sweepLoop T scc order m.1 fuel ⟨false, 0, 0, [], []⟩ ([], m.2.1, m.2.2) = some x) :
    Drv.TblOK x.1 ∧ Drv.CacheOK x.2.1 := by
  have h1 : Drv.TblOK m.1 ∧ Drv.CacheOK m.2.1 :=
    Drv.foldlM_inv (Drv.mayOne T scc) (fun y : Drv.SwSt => Drv.TblOK y.1 ∧ Drv.CacheOK y.2.1)
      (fun s a s' hs hh => mayOne_cok s a s' hs hh) (order ++ order) _ m ⟨Drv.tblOK_nil, hco⟩ hm
  exact sweepLoop_cok fuel _ ([], m.2.1, m.2.2) x ⟨Drv.tblOK_nil, h1.2⟩ hx

/-- The invariant of the state of the final pass, without the log. -/
abbrev FinCk (x : Drv.FinSt) : Prop := Drv.TblOK x.1 ∧ Drv.StrOK x.2.1 ∧ Drv.CacheOK x.2.2.1

theorem finalOne_cok {T : Drv.Tab} {scc : List Bell} {keep : Bool} (x : Drv.FinSt) (b : Bell) (x' : Drv.FinSt)
    (hx : FinCk x) (h : Drv.finalOne T scc keep x b = some x') : FinCk x' := by
  unfold Drv.finalOne at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨o, ml', c'⟩, hs, rfl⟩ := h
  obtain ⟨h1, h2, h3⟩ := Drv.doneMember_ok hs hx.1 hx.2.2
  exact ⟨h1, Drv.strOK_put hx.2.1 b h3 (Drv.doneMember_sock hs), h2⟩

/-- The final pass keeps the invariant (`final_ok` without the log). -/
theorem final_cok {T : Drv.Tab} {scc : List Bell} {keep : Bool} {ml : Drv.Tbl NeedOrd} {c : Drv.Cache}
    {log : List Drv.Ev} {r : Drv.Tbl (Straight TM) × Drv.Cache × List Drv.Ev} (hml : Drv.TblOK ml)
    (hc : Drv.CacheOK c) (h : Drv.final T scc keep ml c log = some r) : Drv.StrOK r.1 ∧ Drv.CacheOK r.2.1 := by
  unfold Drv.final at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨ml1, fin1, c1, log1⟩, hf, rfl⟩ := h
  have hh : FinCk (ml1, fin1, c1, log1) := Drv.foldlM_inv (Drv.finalOne T scc keep) FinCk
    (fun s a s' hs hh => finalOne_cok s a s' hs hh) scc _ _ ⟨hml, Drv.strOK_nil, hc⟩ hf
  exact ⟨hh.2.1, ⟨Drv.strOK_append hh.2.1 hh.2.2.nary, hh.2.2.sure⟩⟩

/-- **`+compile-scc-in` keeps `CacheOK`** (`compileScc_ok` without the log). -/
theorem compileScc_cok {T : Drv.Tab} {fuel : Nat} {scc order : List Bell} {c : Drv.Cache} {log : List Drv.Ev}
    {r : Drv.Tbl (Straight TM) × Drv.Cache × List Drv.Ev} (hc : Drv.CacheOK c)
    (h : Drv.compileScc T fuel scc order c log = some r) : Drv.StrOK r.1 ∧ Drv.CacheOK r.2.1 := by
  unfold Drv.compileScc at h
  by_cases hall : (scc.all fun b => (Drv.get c.nary b).isSome) = true
  · rw [ite_eq_left hall] at h
    cases h
    exact ⟨fun b s hg => hc.nary b s (Drv.get_filterMap _ scc b s hg), hc⟩
  · rw [ite_eq_right hall] at h
    by_cases hal : Drv.alone T scc = true
    · rw [ite_eq_left hal] at h; exact final_cok Drv.tblOK_nil hc h
    · rw [ite_eq_right hal] at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨m, hm, x, hx, hf⟩ := h
      have h2 := sweeps_cok hc hm hx
      exact final_cok h2.1 h2.2 hf

/-- **`Drv.compileAll` keeps `CacheOK`.** -/
theorem compileAll_cok {T : Drv.Tab} {fuel : Nat} : ∀ (l : List (List Bell × List Bell)) (c : Drv.Cache)
    (log : List Drv.Ev) (r : Drv.Cache × List Drv.Ev), Drv.CacheOK c →
    Drv.compileAll T fuel l c log = some r → Drv.CacheOK r.1
  | [], c, log, r, hc, h => by
    simp only [Drv.compileAll, Option.some.injEq] at h
    subst h
    exact hc
  | (scc, order) :: l, c, log, r, hc, h => by
    simp only [Drv.compileAll, Option.bind_eq_some_iff] at h
    obtain ⟨r1, h1, h2⟩ := h
    exact compileAll_cok l r1.2.1 r1.2.2 r (compileScc_cok hc h1).2 h2

/-- **(SOFT-RET)**, proved by `softRet_of` (`SoftRetFold.lean`): the clause `soft` of `TailHyp` (`ColDone.lean`):
`+soft-done` returns behind `+coerce-lazy`, at every `%done` compile that the driver can make of a member of the SCC:
over every `map-local` of strictly normal shapes and every cache.  It has as premises the three
statics of the compile, (HINTED), (CALLED), (N10-AXIS) at the driver's environment: the one reader, `doneMember_ret`
below, has them (`finalStatics`), and without them the clause would speak of every cache at which the walk returns.
It has also
the two static premises of `SoftPre`: `EnvStat` of the driver's environment and normal socks at the callees of the
nomm; the reader `doneMember_ret` has them from `Drv.CacheOK` of the cache in force (`done_stat`).

The environment is the one the driver compiles the member in: `Drv.envOf ..` with `mine` set to the entry `mi` of
`rets.cache` at the bell (`Drv.doneMember`, the Hoon's `=.  mine.gen  (~(got by rets.cache) b)`), and `+soft-done`
emits with that shape (`softEmit mi`). -/
def SoftRet (T : Drv.Tab) (scc : List Bell) : Prop :=
  ∀ b, b ∈ scc → ∀ nm, T.inl b = some nm → ∀ (ml : Drv.Tbl NeedOrd) (c : Drv.Cache) (cape : Cape) (dat : Noun),
    (∀ k n, Drv.get ml k = some n → SNormO n) → b.less = Sock.mk cape dat →
    ∀ mi : Rets, Drv.mineOf c b = some mi →
    EnvStat ((Drv.envOf T scc ml [] c).withMine mi) (sndOf T.code) →
    (∀ k, k ∈ callB nm → Drv.sockNorm k.less = true) →
    Hinted ((Drv.envOf T scc ml [] c).withMine mi).cod nm → Called ((Drv.envOf T scc ml [] c).withMine mi) nm →
    Axis10 nm →
    ∀ (r : MemRes LS) st s3,
      memberRes ((Drv.envOf T scc ml [] c).withMine mi) (sndOf T.code) nm (Sock.mk cape dat) (T.held b).1
          (T.held b).2 = some (r, st) →
      coerceLazyLS r.nedFinal cape r.o r.laz st = some ((), s3) →
      ∃ g3, softDone (softEmit mi) TreapMap.tap s3 = some g3

/-- **A `%done` compile of a member returns**, and hands back a strictly normal need.  `member` reads its own
entry of `rets.cache` (`Drv.mineOf`); the cover `hR` of the cache `c0` in front of the SCC has it, and the cache
in force has the `rets.cache` of `c0` (`hcr`). -/
theorem doneMember_ret {T : Drv.Tab} {scc order : List Bell} (ht : TabOK T) (hm : Members T order)
    {c0 : Drv.Cache} (ho : OrderOK T scc order c0.nary) (hR : Drv.RetsCover T c0 order) (htl : SoftRet T scc)
    {b : Bell} (hb : b ∈ order)
    (hbs : b ∈ scc) (keep : Bool) (ml : Drv.Tbl NeedOrd) (c : Drv.Cache)
    (hml : ∀ k n, Drv.get ml k = some n → SNormO n) (hc : c.nary = c0.nary) (hcr : c.rets = c0.rets)
    (hsame : ∀ b, b ∈ scc → b ∈ order) (hts : TabS T) (hco : Drv.CacheOK c) :
    ∃ r, Drv.doneMember T scc keep b ml c = some r ∧ SNormO r.1.str.need ∧
      r.2.1 = Drv.put ml b r.1.str.need ∧ r.2.2.nary = c0.nary ∧ r.2.2.rets = c0.rets := by
  obtain ⟨nm, cape, dat, hinl, hcd, hh, hca, h10⟩ := finalStatics ht hm ho hb ml c hml hc
    ((hR.of_rets hcr).kids b hb)
  obtain ⟨hst, hnorm⟩ := done_stat ht hm hsame hts hb hinl hml hco
  obtain ⟨mi, hmi⟩ := (hR.of_rets hcr).mine b hb
  have hsof : SofOK ((Drv.envOf T scc ml [] c).withMine mi) (sndOf T.code) :=
    (sofOK_withMine _ mi _).mpr (sofOK_envOf T scc ml [] c)
  have hh' : Hinted ((Drv.envOf T scc ml [] c).withMine mi).cod nm := hh
  have hca' : Called ((Drv.envOf T scc ml [] c).withMine mi) nm := hca.withMine mi
  obtain ⟨o, ho'⟩ := Option.isSome_iff_exists.mp
    (memberDone_tail_ret hsof hh' hca' h10 (doneFit_of_tail ((hR.of_rets hcr).tail b hb mi nm hmi hinl))
      (tailHyp_soft hsof hh' hca' h10 cape dat
        (htl b hbs nm hinl ml c cape dat hml hcd mi hmi (hst.withMine mi) hnorm hh' hca' h10)) hcd keep
      (Drv.get c.sure b) (Drv.get ml b) NeedOrd.none (fun p hp => hml b p hp))
  exact ⟨(o, Drv.put ml b o.str.need, { c with sure := Drv.put c.sure b o.sur }),
    Drv.doneMember_some.mpr ⟨nm, mi, o, hinl, hmi, ho', rfl⟩,
    memberDone_snorm ho' (fun p hp => hml b p hp), rfl, hc, hcr⟩

/-- The fold of the final pass returns: every member gets a straight with a strictly normal need, the straights
there before stay, `map-local` keeps strictly normal shapes, and `nary.cache` and `rets.cache` are those of the
start. -/
theorem finalFold_ret {T : Drv.Tab} {scc order : List Bell} (ht : TabOK T) (hm : Members T order)
    {c0 : Drv.Cache} (ho : OrderOK T scc order c0.nary) (hR : Drv.RetsCover T c0 order) (htl : SoftRet T scc)
    (hsame : ∀ b, b ∈ scc → b ∈ order) (hts : TabS T) (keep : Bool) :
    ∀ (l : List Bell), (∀ b, b ∈ l → b ∈ order ∧ b ∈ scc) → ∀ x : Drv.FinSt,
      (∀ k n, Drv.get x.1 k = some n → SNormO n) → x.2.2.1.nary = c0.nary → x.2.2.1.rets = c0.rets →
      Drv.CacheOK x.2.2.1 →
      (∀ k s, Drv.get x.2.1 k = some s → SNormO s.need) →
      ∃ x', l.foldlM (Drv.finalOne T scc keep) x = some x' ∧ x'.2.2.1.nary = c0.nary ∧
        x'.2.2.1.rets = c0.rets ∧
        (∀ k s, Drv.get x'.2.1 k = some s → SNormO s.need) ∧
        (∀ k, (Drv.get x.2.1 k).isSome = true ∨ k ∈ l → (Drv.get x'.2.1 k).isSome = true)
  | [], _, x, _, hc, hcr, _, hf => ⟨x, rfl, hc, hcr, hf, fun k hk => hk.elim id (fun h => nomatch h)⟩
  | b :: l, hl, x, hml, hc, hcr, hco, hf => by
    obtain ⟨hbo, hbs⟩ := hl b (List.mem_cons_self ..)
    obtain ⟨r, hr, hn, e1, e2, e3⟩ :=
      doneMember_ret ht hm ho hR htl hbo hbs keep x.1 x.2.2.1 hml hc hcr hsame hts hco
    have hco' : Drv.CacheOK r.2.2 :=
      (Drv.doneMember_ok (o := r.1) (ml' := r.2.1) (c' := r.2.2) hr (tblOK_of_snorm hml) hco).2.1
    have h1 : Drv.finalOne T scc keep x b
        = some (r.2.1, Drv.put x.2.1 b r.1.str, r.2.2,
            ⟨scc, x.1, [], x.2.2.1, b, Drv.Kind.done, keep⟩ :: x.2.2.2) := by
      unfold Drv.finalOne
      rw [hr]
      rfl
    obtain ⟨x2, h2, c2, cr2, f2, g2⟩ := finalFold_ret ht hm ho hR htl hsame hts keep l
      (fun k hk => hl k (List.mem_cons_of_mem _ hk))
      (r.2.1, Drv.put x.2.1 b r.1.str, r.2.2, ⟨scc, x.1, [], x.2.2.1, b, Drv.Kind.done, keep⟩ :: x.2.2.2)
      (by
        intro k n hk
        have hk' : Drv.get r.2.1 k = some n := hk
        rw [e1] at hk'
        by_cases e : b = k
        · subst e; rw [get_put_self] at hk'; cases hk'; exact hn
        · rw [get_put_ne _ e] at hk'; exact hml k n hk')
      e2 e3 hco'
      (by
        intro k s hk
        have hk' : Drv.get (Drv.put x.2.1 b r.1.str) k = some s := hk
        by_cases e : b = k
        · subst e; rw [get_put_self] at hk'; cases hk'; exact hn
        · rw [get_put_ne _ e] at hk'; exact hf k s hk')
    refine ⟨x2, by rw [List.foldlM_cons, h1]; exact h2, c2, cr2, f2, fun k hk => g2 k ?_⟩
    by_cases e : b = k
    · subst e
      exact Or.inl (by show (Drv.get (Drv.put x.2.1 b r.1.str) b).isSome = true; rw [get_put_self]; rfl)
    · rcases hk with hk | hk
      · exact Or.inl (by show (Drv.get (Drv.put x.2.1 b r.1.str) k).isSome = true; rw [get_put_ne _ e]; exact hk)
      · rcases List.mem_cons.mp hk with hk | hk
        · exact absurd hk.symm e
        · exact Or.inr hk

theorem get_append {α : Type} : ∀ (l m : Drv.Tbl α) (k : Bell),
    Drv.get (l ++ m) k = (Drv.get l k).or (Drv.get m k)
  | [], _, _ => rfl
  | (a, v) :: l, m, k => by
    show (if a = k then some v else Drv.get (l ++ m) k) = (if a = k then some v else Drv.get l k).or (Drv.get m k)
    by_cases e : a = k
    · simp only [ite_eq_left e]; rfl
    · simp only [ite_eq_right e]; exact get_append l m k

/-- **The final pass returns**: `nary.cache` keeps strictly normal needs, keeps its bells and gets every member
of the SCC.  (`rets.cache` behind it is that of `c1`: `Drv.final_rets`.) -/
theorem final_ret {T : Drv.Tab} {scc order : List Bell} (ht : TabOK T) (hm : Members T order)
    {c : Drv.Cache} (ho : OrderOK T scc order c.nary) (hR : Drv.RetsCover T c order) (htl : SoftRet T scc)
    (hsame : ∀ b, b ∈ scc → b ∈ order)
    (hn : NaryOK c.nary) (keep : Bool) (ml : Drv.Tbl NeedOrd) (c1 : Drv.Cache) (log : List Drv.Ev)
    (hml : ∀ k n, Drv.get ml k = some n → SNormO n) (hc : c1.nary = c.nary) (hcr : c1.rets = c.rets) (hts : TabS T)
    (hco : Drv.CacheOK c1) :
    ∃ r, Drv.final T scc keep ml c1 log = some r ∧ NaryOK r.2.1.nary ∧
      (∀ k, (Drv.get c.nary k).isSome = true ∨ k ∈ scc → (Drv.get r.2.1.nary k).isSome = true) ∧ NaryOK r.1 := by
  obtain ⟨x, hx, cx, -, fx, gx⟩ := finalFold_ret ht hm ho hR htl hsame hts keep scc (fun b hb => ⟨hsame b hb, hb⟩)
    (ml, [], c1, log) hml hc hcr hco (fun _ _ h => by cases h)
  refine ⟨(x.2.1, { x.2.2.1 with nary := x.2.1 ++ x.2.2.1.nary }, x.2.2.2), ?_, ?_, ?_, fx⟩
  · unfold Drv.final
    rw [hx]
    rfl
  · intro k s hk
    have hk' : Drv.get (x.2.1 ++ x.2.2.1.nary) k = some s := hk
    rw [get_append] at hk'
    cases h1 : Drv.get x.2.1 k with
    | some s' => rw [h1] at hk'; cases hk'; exact fx k _ h1
    | none => rw [h1, cx] at hk'; exact hn k s hk'
  · intro k hk
    show (Drv.get (x.2.1 ++ x.2.2.1.nary) k).isSome = true
    rw [get_append]
    cases h1 : Drv.get x.2.1 k with
    | some s' => rfl
    | none =>
      rcases hk with hk | hk
      · rw [cx]; exact hk
      · have := gx k (Or.inr hk)
        rw [h1] at this
        cases this

/-- The straights that `+compile-scc-in` hands back of a cached SCC are those of the cache. -/
theorem get_cached {nary : Drv.Tbl (Straight TM)} (hn : NaryOK nary) : ∀ scc : List Bell,
    NaryOK (scc.filterMap (fun b => (Drv.get nary b).map fun s => (b, s)))
  | [], _, _, h => by cases h
  | b :: l, k, s, h => by
    cases hb : Drv.get nary b with
    | none =>
      have e : (b :: l).filterMap (fun b => (Drv.get nary b).map fun s => (b, s))
          = l.filterMap (fun b => (Drv.get nary b).map fun s => (b, s)) := by
        simp [hb]
      rw [e] at h
      exact get_cached hn l k s h
    | some s0 =>
      have e : (b :: l).filterMap (fun b => (Drv.get nary b).map fun s => (b, s))
          = (b, s0) :: l.filterMap (fun b => (Drv.get nary b).map fun s => (b, s)) := by
        simp [hb]
      rw [e] at h
      have h' : (if b = k then some s0 else
          Drv.get (l.filterMap (fun b => (Drv.get nary b).map fun s => (b, s))) k) = some s := h
      by_cases ek : b = k
      · rw [ite_eq_left ek] at h'; cases h'; exact hn b _ hb
      · rw [ite_eq_right ek] at h'; exact get_cached hn l k s h'

theorem get_map {α β : Type} (f : α → β) : ∀ (l : Drv.Tbl α) (k : Bell),
    Drv.get (l.map fun e => (e.1, f e.2)) k = (Drv.get l k).map f
  | [], _ => rfl
  | (a, v) :: l, k => by
    show (if a = k then some (f v) else Drv.get (l.map fun e => (e.1, f e.2)) k)
      = (if a = k then some v else Drv.get l k).map f
    by_cases e : a = k
    · simp only [ite_eq_left e, Option.map_some]
    · simp only [ite_eq_right e]; exact get_map f l k

/-! ## `+compile-scc-in` and the list of SCCs -/

/-- **`Drv.compileScc` returns from some fuel on**, one answer: `nary.cache` keeps strictly normal needs, keeps
its bells and has every member of the SCC.  Hypotheses: `TabOK`, `Members`, (ORDER), the cover of `rets.cache`
(`Drv.RetsCover`: an entry for every member and for every callee of a member's inlined nomm, which is what
`+rets-scc` in front of the sweeps leaves), (L-SAME), and (SOFT-RET).  `rets.cache` behind it is that of `c`:
`Drv.compileScc_rets`. -/
theorem compileScc_ret {T : Drv.Tab} {scc order : List Bell} (ht : TabOK T) (hm : Members T order)
    {c : Drv.Cache} (ho : OrderOK T scc order c.nary) (hR : Drv.RetsCover T c order) (htl : SoftRet T scc)
    (hsame : ∀ b, b ∈ scc → b ∈ order)
    (hn : NaryOK c.nary) (hts : TabS T) (hco : Drv.CacheOK c) (log : List Drv.Ev) :
    ∃ fuel r, (∀ n, Drv.compileScc T (fuel + n) scc order c log = some r) ∧ NaryOK r.2.1.nary ∧
      (∀ k, (Drv.get c.nary k).isSome = true ∨ k ∈ scc → (Drv.get r.2.1.nary k).isSome = true) ∧ NaryOK r.1 := by
  cases h1 : scc.all (fun b => (Drv.get c.nary b).isSome) with
  | true =>
    refine ⟨0, (scc.filterMap (fun b => (Drv.get c.nary b).map fun s => (b, s)), c, log), fun n => ?_, hn,
      fun k hk => hk.elim id (fun hk => ?_), get_cached hn scc⟩
    · unfold Drv.compileScc
      rw [h1]
      rfl
    · exact List.all_eq_true.mp h1 k hk
  | false =>
    cases h2 : Drv.alone T scc with
    | true =>
      obtain ⟨r, hr, p1, p2, p3⟩ :=
        final_ret ht hm ho hR htl hsame hn false [] c log (fun _ _ h => by cases h) rfl rfl hts hco
      refine ⟨0, r, fun n => ?_, p1, p2, p3⟩
      unfold Drv.compileScc
      rw [h1, h2]
      simpa using hr
    | false =>
      obtain ⟨m, fuel, x, hmay, hx, hxn, hxc, hxr⟩ := compileScc_sweeps ht hm ho hR log
      obtain ⟨r, hr, p1, p2, p3⟩ := final_ret ht hm ho hR htl hsame hn true x.1 x.2.1 x.2.2 hxn hxc hxr hts
        (sweeps_cok hco hmay (hx 0)).2
      refine ⟨fuel, r, fun n => ?_, p1, p2, p3⟩
      unfold Drv.compileScc
      rw [h1, h2]
      simp only [Bool.false_eq_true, ite_false, hmay, Option.bind_some, hx n]
      exact hr

/-- **(L-ORDER)**, a statement about the model and not about the Hoon: in the list of SCCs that `Drv.compileAll` takes, a callee of a member whose
need is asked (`needB`), that is not a hot jet, is in the member's SCC, in an SCC before it in the list, or is one of
`P` (the bells in the cache of the start). -/
def ListOrder (T : Drv.Tab) : List (List Bell × List Bell) → (Bell → Prop) → Prop
  | [], _ => True
  | (scc, order) :: l, P =>
    (∀ b, b ∈ order → ∀ nm, T.inl b = some nm → ∀ k, k ∈ needB (Drv.konS T) nm → T.hot k = Option.none → k ∉ scc → P k) ∧
      ListOrder T l (fun k => P k ∨ k ∈ scc)

theorem ListOrder.mono {T : Drv.Tab} : ∀ (l : List (List Bell × List Bell)) {P Q : Bell → Prop},
    (∀ k, P k → Q k) → ListOrder T l P → ListOrder T l Q
  | [], _, _, _, _ => trivial
  | (_, _) :: l, _, _, hpq, h =>
    ⟨fun b hb nm hi k hk hh hs => hpq k (h.1 b hb nm hi k hk hh hs),
      ListOrder.mono l (fun k hk => hk.imp (hpq k) id) h.2⟩

/-! ## `+compile-unary` -/

/-- (CALLED) at mono `&` from the callees of the direct calls: the need of each is defined and strictly normal. -/
theorem calledM_of {env : CallEnv} : ∀ nm : Nomm,
    (∀ k, k ∈ infoB nm → ∃ n, env.need k = some n ∧ ShapeOK n) →
      (∀ k, k ∈ infoB nm → ∃ r, env.rets k = some r) → CalledM env nm := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro g hr
    exact ⟨ihp (fun k hk => g k (List.mem_append_left _ hk)) (fun k hk => hr k (List.mem_append_left _ hk)), ihq (fun k hk => g k (List.mem_append_right _ hk)) (fun k hk => hr k (List.mem_append_right _ hk))⟩
  | n0 a => intro _ _; trivial
  | n1 x => intro _ _; trivial
  | n2 p q info ihp ihq =>
    intro g hr
    cases info with
    | none =>
      exact ⟨⟨(fun _ _ _ e => nomatch e), (fun _ _ e => nomatch e)⟩, ihp (fun k hk => g k (List.mem_append_left _ hk)) (fun k hk => hr k (List.mem_append_left _ hk)),
        ihq (fun k hk => g k (List.mem_append_right _ hk)) (fun k hk => hr k (List.mem_append_right _ hk))⟩
    | some bk =>
      obtain ⟨b, key, a⟩ := bk
      refine ⟨⟨fun b' k' a' e => ?_, fun b' a' e => ?_⟩, ihp (fun k hk => g k (List.mem_cons_of_mem _ (List.mem_append_left _ hk))) (fun k hk => hr k (List.mem_cons_of_mem _ (List.mem_append_left _ hk))),
        ihq (fun k hk => g k (List.mem_cons_of_mem _ (List.mem_append_right _ hk))) (fun k hk => hr k (List.mem_cons_of_mem _ (List.mem_append_right _ hk)))⟩
      · cases e
        obtain ⟨n, hn, hs⟩ := g b List.mem_cons_self
        unfold memoNeed
        split
        · exact ⟨NeedOrd.this, rfl, trivial⟩
        · exact ⟨n, hn, hs⟩
      · cases e
        exact hr b List.mem_cons_self
  | n3 p ih => intro g hr; exact ih g hr
  | n4 p ih => intro g hr; exact ih g hr
  | n5 p q ihp ihq =>
    intro g hr
    exact ⟨ihp (fun k hk => g k (List.mem_append_left _ hk)) (fun k hk => hr k (List.mem_append_left _ hk)), ihq (fun k hk => g k (List.mem_append_right _ hk)) (fun k hk => hr k (List.mem_append_right _ hk))⟩
  | n6 p q r ihp ihq ihr =>
    intro g hr
    exact ⟨ihp (fun k hk => g k (List.mem_append_left _ hk)) (fun k hk => hr k (List.mem_append_left _ hk)),
      ihq (fun k hk => g k (List.mem_append_right _ (List.mem_append_left _ hk))) (fun k hk => hr k (List.mem_append_right _ (List.mem_append_left _ hk))),
      ihr (fun k hk => g k (List.mem_append_right _ (List.mem_append_right _ hk))) (fun k hk => hr k (List.mem_append_right _ (List.mem_append_right _ hk)))⟩
  | n7 p q ihp ihq =>
    intro g hr
    exact ⟨ihp (fun k hk => g k (List.mem_append_left _ hk)) (fun k hk => hr k (List.mem_append_left _ hk)), ihq (fun k hk => g k (List.mem_append_right _ hk)) (fun k hk => hr k (List.mem_append_right _ hk))⟩
  | n10 a v q ihv ihq =>
    intro g hr
    exact ⟨ihv (fun k hk => g k (List.mem_append_left _ hk)) (fun k hk => hr k (List.mem_append_left _ hk)), ihq (fun k hk => g k (List.mem_append_right _ hk)) (fun k hk => hr k (List.mem_append_right _ hk))⟩
  | n11s tag q body ih => intro g hr; exact ih g hr
  | n11d tag hh q body ihh ihq =>
    intro g hr
    exact ⟨ihh (fun k hk => g k (List.mem_append_left _ hk)) (fun k hk => hr k (List.mem_append_left _ hk)), ihq (fun k hk => g k (List.mem_append_right _ hk)) (fun k hk => hr k (List.mem_append_right _ hk))⟩
  | n12 p q ihp ihq =>
    intro g hr
    exact ⟨ihp (fun k hk => g k (List.mem_append_left _ hk)) (fun k hk => hr k (List.mem_append_left _ hk)), ihq (fun k hk => g k (List.mem_append_right _ hk)) (fun k hk => hr k (List.mem_append_right _ hk))⟩
  | mean p b q body k ihp ihq =>
    intro g hr
    exact ⟨ihp (fun k hk => g k (List.mem_append_left _ hk)) (fun k hk => hr k (List.mem_append_left _ hk)), ihq (fun k hk => g k (List.mem_append_right _ hk)) (fun k hk => hr k (List.mem_append_right _ hk))⟩

/-- **`Drv.compileUnary` returns from some fuel on**: the SCC by arguments (`compileScc_ret`), then the code by
subject of `func` at mono `&` (`unaryDone_ret`, which has no hypothesis on the tail).  Besides the hypotheses of
`compileScc_ret`: `func` is a bell of the code table, the callees of its nomm (direct calls and `%mean`s) are
bells of the code table ((U-CLOSED): (T-CLOSED) with the `%mean`s), and a callee of a direct call that is
no hot jet is in the SCC or in the cache of the start ((U-ORDER), a statement about the model).

(U-ORDER) can be FALSE at a bell whose inlined nomm is not the nomm of the code table: the code by subject
still names a callee that `+inlined` took out of the code by arguments, the list never compiles it, and the model's
compile does not return there (the Hoon compiles such a callee on demand, 5408 to 5412; (ORDER) and (INLINE) of
`proofs/Sound/Compile/FinEnvDef.lean`).  So this theorem says
nothing at a `func` with an inlined callee: that needs the compile on demand (`DemU` and `demandRun` of
`DemBySubject.lean`). -/
theorem compileUnary_ret {T : Drv.Tab} {scc order : List Bell} (ht : TabOK T) (hm : Members T order)
    {c : Drv.Cache} (ho : OrderOK T scc order c.nary) (hR : Drv.RetsCover T c order) (htl : SoftRet T scc)
    (hsame : ∀ b, b ∈ scc → b ∈ order)
    (hn : NaryOK c.nary) (hts : TabS T) (hco : Drv.CacheOK c) (log : List Drv.Ev) {func : Bell} {nm : Nomm}
    (hcode : T.code func = some nm) (hcl : ∀ k, k ∈ callB nm → ∃ m', T.code k = some m')
    (hord : ∀ k, k ∈ infoB nm → T.hot k = Option.none → k ∉ scc → (Drv.get c.nary k).isSome = true)
    (hRI : ∀ k, k ∈ infoB nm → ∃ r, Drv.get c.rets k = some r) :
    ∃ fuel, ∀ n, (Drv.compileUnary T (fuel + n) scc order func c log).isSome = true := by
  obtain ⟨fuel, r, hr, p1, p2, p3⟩ := compileScc_ret ht hm ho hR htl hsame hn hts hco log
  refine ⟨fuel, fun n => ?_⟩
  have hh : Hinted (Drv.envOf T scc (r.1.map fun e => (e.1, e.2.need)) [] r.2.1).cod nm :=
    hinted_of nm (fun k hk => by
      obtain ⟨m', hm'⟩ := hcl k hk
      exact ht.flag k m' hm')
  have hc : CalledM (Drv.envOf T scc (r.1.map fun e => (e.1, e.2.need)) [] r.2.1) nm := by
    refine calledM_of nm (fun k hk => ?_) (fun k hk => by
      show ∃ r', Drv.get r.2.1.rets k = some r'
      rw [Drv.compileScc_rets (hr 0)]
      exact hRI k hk)
    show ∃ n, Drv.needOf T scc (r.1.map fun e => (e.1, e.2.need)) [] r.2.1 k = some n ∧ ShapeOK n
    unfold Drv.needOf
    cases hhot : T.hot k with
    | some nd => exact ⟨nd, rfl, snormO_shapeOK nd (ht.hot k nd hhot)⟩
    | none =>
      by_cases hs : k ∈ scc
      · simp only [ite_eq_left hs]
        refine ⟨_, rfl, ?_⟩
        rw [get_map]
        cases h1 : Drv.get r.1 k with
        | some s => exact snormO_shapeOK _ (p3 k s h1)
        | none => trivial
      · simp only [ite_eq_right hs]
        obtain ⟨s, hs'⟩ := Option.isSome_iff_exists.mp (p2 k (Or.inl (hord k hk hhot hs)))
        rw [hs']
        exact ⟨s.need, rfl, snormO_shapeOK _ (p1 k s hs')⟩
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp
    (unaryDone_ret (code := T.code) hh hc (ht.a10 func nm hcode))
  unfold Drv.compileUnary
  rw [hr n]
  simp only [Option.bind_some, hcode, hs, Option.map_some, Option.isSome_some]

end Formalization.SkaModel.Total
