import lemmas.Total.DrvStatic
import lemmas.Total.TermSoft
import lemmas.Total.PesNorm
import lemmas.Total.UnaryDone
import lemmas.Total.EntRun

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The final pass of the driver and `compileAll`, from the table (track TOT, run thirteen, task 4)

`DrvStatic.lean` gives the statics of the SWEEP compiles and brings `Drv.compileScc` to its final pass.  This file
gives the statics of the compiles of the FINAL pass (`member` at `%done`: (SOF), (HINTED), (CALLED), (N10-AXIS) in
the environment `Drv.envOf` of the driver), so that the final pass, `Drv.compileScc` and `Drv.compileAll` return
at some fuel.  What is assumed, each named and marked:

* `TabOK T`, `Members T order` (`DrvStatic.lean`);
* (L-SAME), OURS: `scc` and `order` are two orders of one set (`~(tap in scc)` and the DFS postorder; row `lSame`);
* `ListOrder`, (L-ORDER), OURS (the model's: it takes the SCCs in a list, callees first, where the Hoon compiles a
  callee on demand): a callee whose need is asked, that is not a hot jet, is in the SCC, in one before it in the
  list, or in the cache of the start (row `lOrder` of `total/sweep/Sw3.lean`);
* `SoftRet T scc`, (SOFT-RET): the clause `soft` of `TailHyp` (`ColDone.lean`), the return of `+soft-done`, at
  every `%done` compile of a member.  NOT a theorem, and the other track's debt.  (It was `TailOK`, all of
  `TailHyp`: the clause `straight` is a theorem since `tailHyp_soft`, `EntRun.lean`.)

Results: `finalStatics`, `doneMember_ret`, `final_ret`, **`compileScc_ret`**, **`compileAll_ret`**.
No file of `lemmas/Fin` is edited; of it only the model `FinEnvDef.lean` is read. -/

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

/-- **(CALLED) from the callees whose need is asked** (`needB`): the need of each is defined and is a strictly
normal shape.  `kon` is the test `?^ (mean-konst b)` that `needB` reads: where the environment has no constant
it does not say `&` (round of 2026-12-22, track RN1: `+mean-konst` takes the bell alone; the hypothesis was about
the flags `pure`). -/
theorem called_of {env : CallEnv} {kon : Bell → Option Bool}
    (hko : ∀ b, env.konst b = Option.none → kon b ≠ some true) :
    ∀ nm : Nomm, (∀ k, k ∈ needB kon nm → ∃ n, env.need k = some n ∧ ShapeOK n) → Called env nm := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro g
    exact ⟨ihp (fun k hk => g k (List.mem_append_left _ hk)), ihq (fun k hk => g k (List.mem_append_right _ hk))⟩
  | n0 a => intro _; trivial
  | n1 x => intro _; trivial
  | n2 p q info ihp ihq =>
    intro g
    cases info with
    | none =>
      exact ⟨(fun _ _ e => nomatch e), ihp (fun k hk => g k (List.mem_append_left _ hk)),
        ihq (fun k hk => g k (List.mem_append_right _ hk))⟩
    | some bk =>
      obtain ⟨b, key⟩ := bk
      refine ⟨fun b' k' e => ?_, ihp (fun k hk => g k (List.mem_cons_of_mem _ (List.mem_append_left _ hk))),
        ihq (fun k hk => g k (List.mem_cons_of_mem _ (List.mem_append_right _ hk)))⟩
      cases e
      obtain ⟨n, hn, hs⟩ := g b List.mem_cons_self
      unfold memoNeed
      split
      · exact ⟨NeedOrd.this, rfl, trivial⟩
      · exact ⟨n, hn, hs⟩
  | n3 p ih => intro g; exact ih g
  | n4 p ih => intro g; exact ih g
  | n5 p q ihp ihq =>
    intro g
    exact ⟨ihp (fun k hk => g k (List.mem_append_left _ hk)), ihq (fun k hk => g k (List.mem_append_right _ hk))⟩
  | n6 p q r ihp ihq ihr =>
    intro g
    exact ⟨ihp (fun k hk => g k (List.mem_append_left _ hk)),
      ihq (fun k hk => g k (List.mem_append_right _ (List.mem_append_left _ hk))),
      ihr (fun k hk => g k (List.mem_append_right _ (List.mem_append_right _ hk)))⟩
  | n7 p q ihp ihq =>
    intro g
    exact ⟨ihp (fun k hk => g k (List.mem_append_left _ hk)), ihq (fun k hk => g k (List.mem_append_right _ hk))⟩
  | n10 a v q ihv ihq =>
    intro g
    exact ⟨ihv (fun k hk => g k (List.mem_append_left _ hk)), ihq (fun k hk => g k (List.mem_append_right _ hk))⟩
  | n11s tag q body ih => intro g; exact ih g
  | n11d tag hh q body ihh ihq =>
    intro g
    exact ⟨ihh (fun k hk => g k (List.mem_append_left _ hk)), ihq (fun k hk => g k (List.mem_append_right _ hk))⟩
  | n12 p q ihp ihq =>
    intro g
    exact ⟨ihp (fun k hk => g k (List.mem_append_left _ hk)), ihq (fun k hk => g k (List.mem_append_right _ hk))⟩
  | mean p b q body k ihp ihq =>
    intro g
    refine ⟨fun hk => g b (List.mem_append_left _ ?_),
      ihp (fun k hk => g k (List.mem_append_right _ (List.mem_append_left _ hk))),
      ihq (fun k hk => g k (List.mem_append_right _ (List.mem_append_right _ hk)))⟩
    have hf : kon b ≠ some true := hko b hk
    simp [hf]

/-- (SOF) holds of the environment of the driver by the definition of its test `sof`. -/
theorem sofOK_envOf (T : Drv.Tab) (scc : List Bell) (ml top : Drv.Tbl NeedOrd) (c : Drv.Cache) :
    SofOK (Drv.envOf T scc ml top c) (sndOf T.code) := by
  intro m p q b nd hh
  have hh' : Drv.sofTestS (sndOf T.code) T.flag (Drv.sureOf T c) m p q b nd = true := hh
  simp only [Drv.sofTestS, Bool.and_eq_true, Bool.not_eq_true'] at hh'
  exact hh'.1

/-- The needs of `nary.cache` are strictly normal. -/
def NaryOK (nary : Drv.Tbl (Straight TM)) : Prop := ∀ k s, Drv.get nary k = some s → SNormO s.need

/-- **The statics of a `%done` compile of a member**, in the environment `Drv.envOf` of the driver with an empty
`top`: the nomm that `+inlined` gives, the sock of the bell, (HINTED), (CALLED), (N10-AXIS). -/
theorem finalStatics {T : Drv.Tab} {scc order : List Bell} (ht : TabOK T) (hm : Members T order)
    {c0 : Drv.Cache} (ho : OrderOK T scc order c0.nary) {b : Bell} (hb : b ∈ order) (ml : Drv.Tbl NeedOrd)
    (c : Drv.Cache) (hml : ∀ k n, Drv.get ml k = some n → SNormO n) (hc : c.nary = c0.nary) :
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
        | some _ => cases hx') nm (fun k hk => ?_)
    show ∃ n, Drv.needOf T scc ml [] c k = some n ∧ ShapeOK n
    unfold Drv.needOf
    cases hh : T.hot k with
    | some nd => exact ⟨nd, rfl, snormO_shapeOK nd (ht.hot k nd hh)⟩
    | none =>
      by_cases hs : k ∈ scc
      · simp only [if_pos hs]
        refine ⟨_, rfl, ?_⟩
        cases h1 : Drv.get ml k with
        | some n => exact snormO_shapeOK n (hml k n h1)
        | none => trivial
      · simp only [if_neg hs]
        obtain ⟨s, hs', hn⟩ := ho b hb nm hinl k hk hh hs
        rw [hc, hs']
        exact ⟨s.need, rfl, snormO_shapeOK _ hn⟩

/-- **(SOFT-RET)**, a NAMED HYPOTHESIS, not a theorem, and the other track's debt: the clause `soft` of `TailHyp`
(`ColDone.lean`): `+soft-done` returns behind `+coerce-lazy`, at every `%done` compile that the driver can make of
a member of the SCC: over every `map-local` of strictly normal shapes and every cache.  (Before `tailHyp_soft`,
`EntRun.lean`, this was `TailOK`, all of `TailHyp`; its clause `straight` is a theorem under the statics.)
WEAKENED on 2026-12-23 (ruled by the coordinator) by the three statics of the compile, (HINTED), (CALLED),
(N10-AXIS) at the driver's environment: the one reader, `doneMember_ret` below, has them (`finalStatics`), and
without them the clause would speak of every cache at which the walk returns.  Since then
`softRet_of : SoftPre → WalkPreN → (half 2a) → ∀ T scc, SoftRet T scc` (`SoftRetFold.lean`). -/
def SoftRet (T : Drv.Tab) (scc : List Bell) : Prop :=
  ∀ b, b ∈ scc → ∀ nm, T.inl b = some nm → ∀ (ml : Drv.Tbl NeedOrd) (c : Drv.Cache) (cape : Cape) (dat : Noun),
    (∀ k n, Drv.get ml k = some n → SNormO n) → b.less = Sock.mk cape dat →
    Hinted (Drv.envOf T scc ml [] c).cod nm → Called (Drv.envOf T scc ml [] c) nm → Axis10 nm →
    ∀ (r : MemRes LS) st s3,
      memberRes (Drv.envOf T scc ml [] c) (sndOf T.code) nm (Sock.mk cape dat) = some (r, st) →
      coerceLazyLS r.nedFinal cape r.o r.laz st = some ((), s3) →
      ∃ g3, softDone softEmit TreapMap.tap s3 = some g3

/-- **A `%done` compile of a member returns**, and hands back a strictly normal need. -/
theorem doneMember_ret {T : Drv.Tab} {scc order : List Bell} (ht : TabOK T) (hm : Members T order)
    {c0 : Drv.Cache} (ho : OrderOK T scc order c0.nary) (htl : SoftRet T scc) {b : Bell} (hb : b ∈ order)
    (hbs : b ∈ scc) (keep : Bool) (ml : Drv.Tbl NeedOrd) (c : Drv.Cache)
    (hml : ∀ k n, Drv.get ml k = some n → SNormO n) (hc : c.nary = c0.nary) :
    ∃ r, Drv.doneMember T scc keep b ml c = some r ∧ SNormO r.1.str.need ∧
      r.2.1 = Drv.put ml b r.1.str.need ∧ r.2.2.nary = c0.nary := by
  obtain ⟨nm, cape, dat, hinl, hcd, hh, hca, h10⟩ := finalStatics ht hm ho hb ml c hml hc
  obtain ⟨o, ho'⟩ := Option.isSome_iff_exists.mp
    (memberDone_tail_ret (sofOK_envOf T scc ml [] c) hh hca h10
      (tailHyp_soft (sofOK_envOf T scc ml [] c) hh hca h10 cape dat (htl b hbs nm hinl ml c cape dat hml hcd hh hca h10)) hcd keep
      (Drv.get c.sure b) (Drv.get ml b) NeedOrd.none (fun p hp => hml b p hp))
  refine ⟨(o, Drv.put ml b o.str.need, { c with sure := Drv.put c.sure b o.sur }), ?_,
    memberDone_snorm ho' (fun p hp => hml b p hp), rfl, hc⟩
  unfold Drv.doneMember
  rw [hinl]
  simp only [Option.bind_some, ho', Option.map_some]

/-- The fold of the final pass returns: every member gets a straight with a strictly normal need, the straights
there before stay, `map-local` keeps strictly normal shapes and `nary.cache` is that of the start. -/
theorem finalFold_ret {T : Drv.Tab} {scc order : List Bell} (ht : TabOK T) (hm : Members T order)
    {c0 : Drv.Cache} (ho : OrderOK T scc order c0.nary) (htl : SoftRet T scc) (keep : Bool) :
    ∀ (l : List Bell), (∀ b, b ∈ l → b ∈ order ∧ b ∈ scc) → ∀ x : Drv.FinSt,
      (∀ k n, Drv.get x.1 k = some n → SNormO n) → x.2.2.1.nary = c0.nary →
      (∀ k s, Drv.get x.2.1 k = some s → SNormO s.need) →
      ∃ x', l.foldlM (Drv.finalOne T scc keep) x = some x' ∧ x'.2.2.1.nary = c0.nary ∧
        (∀ k s, Drv.get x'.2.1 k = some s → SNormO s.need) ∧
        (∀ k, (Drv.get x.2.1 k).isSome = true ∨ k ∈ l → (Drv.get x'.2.1 k).isSome = true)
  | [], _, x, _, hc, hf => ⟨x, rfl, hc, hf, fun k hk => hk.elim id (fun h => nomatch h)⟩
  | b :: l, hl, x, hml, hc, hf => by
    obtain ⟨hbo, hbs⟩ := hl b (List.mem_cons_self ..)
    obtain ⟨r, hr, hn, e1, e2⟩ := doneMember_ret ht hm ho htl hbo hbs keep x.1 x.2.2.1 hml hc
    have h1 : Drv.finalOne T scc keep x b
        = some (r.2.1, Drv.put x.2.1 b r.1.str, r.2.2,
            ⟨scc, x.1, [], x.2.2.1, b, Drv.Kind.done, keep⟩ :: x.2.2.2) := by
      unfold Drv.finalOne
      rw [hr]
      rfl
    obtain ⟨x2, h2, c2, f2, g2⟩ := finalFold_ret ht hm ho htl keep l
      (fun k hk => hl k (List.mem_cons_of_mem _ hk))
      (r.2.1, Drv.put x.2.1 b r.1.str, r.2.2, ⟨scc, x.1, [], x.2.2.1, b, Drv.Kind.done, keep⟩ :: x.2.2.2)
      (by
        intro k n hk
        have hk' : Drv.get r.2.1 k = some n := hk
        rw [e1] at hk'
        by_cases e : b = k
        · subst e; rw [get_put_self] at hk'; cases hk'; exact hn
        · rw [get_put_ne _ e] at hk'; exact hml k n hk')
      e2
      (by
        intro k s hk
        have hk' : Drv.get (Drv.put x.2.1 b r.1.str) k = some s := hk
        by_cases e : b = k
        · subst e; rw [get_put_self] at hk'; cases hk'; exact hn
        · rw [get_put_ne _ e] at hk'; exact hf k s hk')
    refine ⟨x2, by rw [List.foldlM_cons, h1]; exact h2, c2, f2, fun k hk => g2 k ?_⟩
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
    · simp only [if_pos e]; rfl
    · simp only [if_neg e]; exact get_append l m k

/-- **The final pass returns**: `nary.cache` keeps strictly normal needs, keeps its bells and gets every member
of the SCC. -/
theorem final_ret {T : Drv.Tab} {scc order : List Bell} (ht : TabOK T) (hm : Members T order)
    {c : Drv.Cache} (ho : OrderOK T scc order c.nary) (htl : SoftRet T scc) (hsame : ∀ b, b ∈ scc → b ∈ order)
    (hn : NaryOK c.nary) (keep : Bool) (ml : Drv.Tbl NeedOrd) (c1 : Drv.Cache) (log : List Drv.Ev)
    (hml : ∀ k n, Drv.get ml k = some n → SNormO n) (hc : c1.nary = c.nary) :
    ∃ r, Drv.final T scc keep ml c1 log = some r ∧ NaryOK r.2.1.nary ∧
      (∀ k, (Drv.get c.nary k).isSome = true ∨ k ∈ scc → (Drv.get r.2.1.nary k).isSome = true) ∧ NaryOK r.1 := by
  obtain ⟨x, hx, cx, fx, gx⟩ := finalFold_ret ht hm ho htl keep scc (fun b hb => ⟨hsame b hb, hb⟩)
    (ml, [], c1, log) hml hc (fun _ _ h => by cases h)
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
      · rw [if_pos ek] at h'; cases h'; exact hn b _ hb
      · rw [if_neg ek] at h'; exact get_cached hn l k s h'

theorem get_map {α β : Type} (f : α → β) : ∀ (l : Drv.Tbl α) (k : Bell),
    Drv.get (l.map fun e => (e.1, f e.2)) k = (Drv.get l k).map f
  | [], _ => rfl
  | (a, v) :: l, k => by
    show (if a = k then some (f v) else Drv.get (l.map fun e => (e.1, f e.2)) k)
      = (if a = k then some v else Drv.get l k).map f
    by_cases e : a = k
    · simp only [if_pos e, Option.map_some]
    · simp only [if_neg e]; exact get_map f l k

/-! ## `+compile-scc-in` and the list of SCCs -/

/-- **`Drv.compileScc` returns from some fuel on**, one answer: `nary.cache` keeps strictly normal needs, keeps
its bells and has every member of the SCC.  Hypotheses: `TabOK`, `Members`, (ORDER), (L-SAME), and (SOFT-RET). -/
theorem compileScc_ret {T : Drv.Tab} {scc order : List Bell} (ht : TabOK T) (hm : Members T order)
    {c : Drv.Cache} (ho : OrderOK T scc order c.nary) (htl : SoftRet T scc) (hsame : ∀ b, b ∈ scc → b ∈ order)
    (hn : NaryOK c.nary) (log : List Drv.Ev) :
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
      obtain ⟨r, hr, p1, p2, p3⟩ := final_ret ht hm ho htl hsame hn false [] c log (fun _ _ h => by cases h) rfl
      refine ⟨0, r, fun n => ?_, p1, p2, p3⟩
      unfold Drv.compileScc
      rw [h1, h2]
      simpa using hr
    | false =>
      obtain ⟨fuel, x, hx, hxn, hxc⟩ := compileScc_final ht hm ho log h1 h2
      obtain ⟨r, hr, p1, p2, p3⟩ := final_ret ht hm ho htl hsame hn true x.1 x.2.1 x.2.2 hxn hxc
      exact ⟨fuel, r, fun n => by rw [hx n, hr], p1, p2, p3⟩

/-- **(L-ORDER)**, OURS (the model's): in the list of SCCs that `Drv.compileAll` takes, a callee of a member whose
need is asked (`needB`), that is not a hot jet, is in the member's SCC, in an SCC before it in the list, or is one
of `P` (the bells in the cache of the start).  Row `lOrder` (`total/sweep/Sw3.lean`): 0 false of the 73 members of
the 65 SCCs of the tie table; with the list reversed, 40 false. -/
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

/-- **`Drv.compileAll` returns from some fuel on.**  Hypotheses, each named: `TabOK T`; for every SCC of the list
`Members` ((T-MEMBER)), (L-SAME) and `SoftRet` ((SOFT-RET), not a theorem, the other track's); `ListOrder`
((L-ORDER)) from the bells of
the cache of the start; the needs of the cache of the start strictly normal. -/
theorem compileAll_ret {T : Drv.Tab} (ht : TabOK T) : ∀ (l : List (List Bell × List Bell)) (c : Drv.Cache)
    (log : List Drv.Ev),
    (∀ so, so ∈ l → Members T so.2 ∧ (∀ b, b ∈ so.1 → b ∈ so.2) ∧ SoftRet T so.1) →
    ListOrder T l (fun k => (Drv.get c.nary k).isSome = true) → NaryOK c.nary →
    ∃ fuel, ∀ n, (Drv.compileAll T (fuel + n) l c log).isSome = true
  | [], _, _, _, _, _ => ⟨0, fun _ => rfl⟩
  | (scc, order) :: l, c, log, hl, hord, hn => by
    obtain ⟨hm, hsame, htl⟩ := hl (scc, order) (List.mem_cons_self ..)
    have ho : OrderOK T scc order c.nary := fun b hb nm hi k hk hh hs => by
      have := hord.1 b hb nm hi k hk hh hs
      obtain ⟨s, hs'⟩ := Option.isSome_iff_exists.mp this
      exact ⟨s, hs', hn k s hs'⟩
    obtain ⟨f1, r, hr, p1, p2, -⟩ := compileScc_ret ht hm ho htl hsame hn log
    obtain ⟨f2, h2⟩ := compileAll_ret ht l r.2.1 r.2.2 (fun so hso => hl so (List.mem_cons_of_mem _ hso))
      (ListOrder.mono l p2 hord.2) p1
    refine ⟨f1 + f2, fun n => ?_⟩
    have e1 : f1 + f2 + n = f1 + (f2 + n) := by omega
    have e2 : f1 + f2 + n = f2 + (f1 + n) := by omega
    show ((Drv.compileScc T (f1 + f2 + n) scc order c log).bind fun r =>
      Drv.compileAll T (f1 + f2 + n) l r.2.1 r.2.2).isSome = true
    rw [show Drv.compileScc T (f1 + f2 + n) scc order c log = some r from by rw [e1]; exact hr _]
    simp only [Option.bind_some]
    rw [e2]
    exact h2 _

/-! ## `+compile-unary` -/

/-- (CALLED) at mono `&` from the callees of the direct calls: the need of each is defined and strictly normal. -/
theorem calledM_of {env : CallEnv} : ∀ nm : Nomm,
    (∀ k, k ∈ infoB nm → ∃ n, env.need k = some n ∧ ShapeOK n) → CalledM env nm := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro g
    exact ⟨ihp (fun k hk => g k (List.mem_append_left _ hk)), ihq (fun k hk => g k (List.mem_append_right _ hk))⟩
  | n0 a => intro _; trivial
  | n1 x => intro _; trivial
  | n2 p q info ihp ihq =>
    intro g
    cases info with
    | none =>
      exact ⟨(fun _ _ e => nomatch e), ihp (fun k hk => g k (List.mem_append_left _ hk)),
        ihq (fun k hk => g k (List.mem_append_right _ hk))⟩
    | some bk =>
      obtain ⟨b, key⟩ := bk
      refine ⟨fun b' k' e => ?_, ihp (fun k hk => g k (List.mem_cons_of_mem _ (List.mem_append_left _ hk))),
        ihq (fun k hk => g k (List.mem_cons_of_mem _ (List.mem_append_right _ hk)))⟩
      cases e
      obtain ⟨n, hn, hs⟩ := g b List.mem_cons_self
      unfold memoNeed
      split
      · exact ⟨NeedOrd.this, rfl, trivial⟩
      · exact ⟨n, hn, hs⟩
  | n3 p ih => intro g; exact ih g
  | n4 p ih => intro g; exact ih g
  | n5 p q ihp ihq =>
    intro g
    exact ⟨ihp (fun k hk => g k (List.mem_append_left _ hk)), ihq (fun k hk => g k (List.mem_append_right _ hk))⟩
  | n6 p q r ihp ihq ihr =>
    intro g
    exact ⟨ihp (fun k hk => g k (List.mem_append_left _ hk)),
      ihq (fun k hk => g k (List.mem_append_right _ (List.mem_append_left _ hk))),
      ihr (fun k hk => g k (List.mem_append_right _ (List.mem_append_right _ hk)))⟩
  | n7 p q ihp ihq =>
    intro g
    exact ⟨ihp (fun k hk => g k (List.mem_append_left _ hk)), ihq (fun k hk => g k (List.mem_append_right _ hk))⟩
  | n10 a v q ihv ihq =>
    intro g
    exact ⟨ihv (fun k hk => g k (List.mem_append_left _ hk)), ihq (fun k hk => g k (List.mem_append_right _ hk))⟩
  | n11s tag q body ih => intro g; exact ih g
  | n11d tag hh q body ihh ihq =>
    intro g
    exact ⟨ihh (fun k hk => g k (List.mem_append_left _ hk)), ihq (fun k hk => g k (List.mem_append_right _ hk))⟩
  | n12 p q ihp ihq =>
    intro g
    exact ⟨ihp (fun k hk => g k (List.mem_append_left _ hk)), ihq (fun k hk => g k (List.mem_append_right _ hk))⟩
  | mean p b q body k ihp ihq =>
    intro g
    exact ⟨ihp (fun k hk => g k (List.mem_append_left _ hk)), ihq (fun k hk => g k (List.mem_append_right _ hk))⟩

/-- **`Drv.compileUnary` returns from some fuel on**: the SCC by arguments (`compileScc_ret`), then the code by
subject of `func` at mono `&` (`unaryDone_ret`, which has no hypothesis on the tail).  Besides the hypotheses of
`compileScc_ret`: `func` is a bell of the code table, the callees of its nomm (direct calls and `%mean`s) are
bells of the code table ((U-CLOSED), OURS: (T-CLOSED) with the `%mean`s), and a callee of a direct call that is
no hot jet is in the SCC or in the cache of the start ((U-ORDER), OURS, the model's).

EXECUTED on the table of the tie programs (83 bells, 73 with a straight, 65 SCCs; scratch `sweep/Sw4.lean`), each
bell taken as `func` with its SCC at its place in the list: (U-CLOSED) 0 false of 73.  (U-ORDER) is FALSE at 16 of
the 73, and they are exactly the 16 bells whose inlined nomm is not the nomm of the code table: the code by subject
still names a callee that `+inlined` took out of the code by arguments, the list never compiles it, and the model's
compile does not return there (the Hoon compiles such a callee on demand, 4594 to 4598; (ORDER) and (INLINE) of
`lemmas/Fin/FinEnvDef.lean`).  At the 57 bells whose two nomms are the same it is 0 false.  So this theorem says
nothing at a `func` with an inlined callee: that needs the on-demand compile in the model, which is not ours. -/
theorem compileUnary_ret {T : Drv.Tab} {scc order : List Bell} (ht : TabOK T) (hm : Members T order)
    {c : Drv.Cache} (ho : OrderOK T scc order c.nary) (htl : SoftRet T scc) (hsame : ∀ b, b ∈ scc → b ∈ order)
    (hn : NaryOK c.nary) (log : List Drv.Ev) {func : Bell} {nm : Nomm} (hcode : T.code func = some nm)
    (hcl : ∀ k, k ∈ callB nm → ∃ m', T.code k = some m')
    (hord : ∀ k, k ∈ infoB nm → T.hot k = Option.none → k ∉ scc → (Drv.get c.nary k).isSome = true) :
    ∃ fuel, ∀ n, (Drv.compileUnary T (fuel + n) scc order func c log).isSome = true := by
  obtain ⟨fuel, r, hr, p1, p2, p3⟩ := compileScc_ret ht hm ho htl hsame hn log
  refine ⟨fuel, fun n => ?_⟩
  have hh : Hinted (Drv.envOf T scc (r.1.map fun e => (e.1, e.2.need)) [] r.2.1).cod nm :=
    hinted_of nm (fun k hk => by
      obtain ⟨m', hm'⟩ := hcl k hk
      exact ht.flag k m' hm')
  have hc : CalledM (Drv.envOf T scc (r.1.map fun e => (e.1, e.2.need)) [] r.2.1) nm := by
    refine calledM_of nm (fun k hk => ?_)
    show ∃ n, Drv.needOf T scc (r.1.map fun e => (e.1, e.2.need)) [] r.2.1 k = some n ∧ ShapeOK n
    unfold Drv.needOf
    cases hhot : T.hot k with
    | some nd => exact ⟨nd, rfl, snormO_shapeOK nd (ht.hot k nd hhot)⟩
    | none =>
      by_cases hs : k ∈ scc
      · simp only [if_pos hs]
        refine ⟨_, rfl, ?_⟩
        rw [get_map]
        cases h1 : Drv.get r.1 k with
        | some s => exact snormO_shapeOK _ (p3 k s h1)
        | none => trivial
      · simp only [if_neg hs]
        obtain ⟨s, hs'⟩ := Option.isSome_iff_exists.mp (p2 k (Or.inl (hord k hk hhot hs)))
        rw [hs']
        exact ⟨s.need, rfl, snormO_shapeOK _ (p1 k s hs')⟩
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp
    (unaryDone_ret (code := T.code) hh hc (ht.a10 func nm hcode))
  unfold Drv.compileUnary
  rw [hr n]
  simp only [Option.bind_some, hcode, hs, Option.map_some, Option.isSome_some]

end Formalization.SkaModel.Total
