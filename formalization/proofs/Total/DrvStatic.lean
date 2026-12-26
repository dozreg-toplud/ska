import proofs.Total.SweepEnds
import proofs.Total.ShapeRun
import proofs.Total.KonstRet

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The statics of the driver's sweeps, from the table

`memberSweep_ret'` (`ShapeRun.lean`) takes three statics of ONE sweep compile: (S-CALLED) (every callee of the nomm
has a flag `pure`, a normal need and a sock that is not `%void`, in the environment of the compile), (SOUND-COD) at
depth 3, and "the sock of the bell is not `%void`".  This file gives them for EVERY sweep compile that
`Drv.compileScc` makes (the `%may` sweep and the sweeps of the loop), from what the table `Drv.Tab` and the cache
are assumed to satisfy.  Every assumption is named and marked:

* `TabOK T` (the table; five clauses, each marked in its comment);
* `Members T order` ((T-MEMBER): the members of the SCC are bells of the code table, and `+inlined` returns on them
  with a nomm whose callees are bells of the code table);
* `OrderOK T scc order nary` ((ORDER): a callee outside the SCC is compiled before; the model does not compile on
  demand as `+callee-need` does).

Results:

* `sweepStatics`: the three statics of a sweep compile of a member, over every `map-local` of strictly normal
  shapes, every `top` of normal shapes and every cache with the `nary.cache` of the start;
* `sweepMember_ret`, `memberRet_of`: (M-RET), the one hypothesis of `sweepLoop_ends`, is a theorem;
* `maySweep_ret`: the `%may` sweep returns;

No file of `proofs/Sound/Compile` is edited; of it only the model `FinEnvDef.lean` is read. -/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-! ## The callees of a nomm -/

theorem snormO_normO : ∀ n : NeedOrd, SNormO n → NormO n
  | NeedOrd.none, _ => trivial
  | NeedOrd.this, _ => trivial
  | NeedOrd.lax _ _, h => by simp only [SNormO] at h
  | NeedOrd.pair p q, h => by
    have h' := h
    simp only [SNormO] at h'
    simp only [NormO]
    exact ⟨h'.1, snormO_normO p h'.2.1, snormO_normO q h'.2.2⟩
  | NeedOrd.both p q, h => by
    have h' := h
    simp only [SNormO] at h'
    simp only [NormO]
    exact ⟨snormO_normO p h'.2.1, snormO_normO q h'.2.2⟩

/-- **The bells that `+run-shape` asks the tables of**: the callees of the direct calls (`infoB`) and of the
`%mean`s of a nomm. -/
def callB : Nomm → List Bell
  | Nomm.cons p q => callB p ++ callB q
  | Nomm.n0 _ => []
  | Nomm.n1 _ => []
  | Nomm.n2 p q (some (b, _)) => b :: (callB p ++ callB q)
  | Nomm.n2 p q Option.none => callB p ++ callB q
  | Nomm.n3 p => callB p
  | Nomm.n4 p => callB p
  | Nomm.n5 p q => callB p ++ callB q
  | Nomm.n6 p q r => callB p ++ (callB q ++ callB r)
  | Nomm.n7 p q => callB p ++ callB q
  | Nomm.n10 _ v q => callB v ++ callB q
  | Nomm.n11s _ q _ => callB q
  | Nomm.n11d _ h q _ => callB h ++ callB q
  | Nomm.n12 p q => callB p ++ callB q
  | Nomm.mean p b q _ _ => b :: (callB p ++ callB q)

theorem infoB_sub_callB : ∀ (nm : Nomm) (b : Bell), b ∈ infoB nm → b ∈ callB nm := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro b hb
    simp only [infoB, callB, List.mem_append] at hb ⊢
    exact hb.imp (ihp b) (ihq b)
  | n0 a => intro b hb; simp [infoB] at hb
  | n1 x => intro b hb; simp [infoB] at hb
  | n2 p q info ihp ihq =>
    intro b hb
    cases info with
    | none =>
      simp only [infoB, callB, List.mem_append] at hb ⊢
      exact hb.imp (ihp b) (ihq b)
    | some bk =>
      obtain ⟨b', k⟩ := bk
      simp only [infoB, callB, List.mem_cons, List.mem_append] at hb ⊢
      exact hb.imp id (Or.imp (ihp b) (ihq b))
  | n3 p ih => intro b hb; exact ih b hb
  | n4 p ih => intro b hb; exact ih b hb
  | n5 p q ihp ihq =>
    intro b hb
    simp only [infoB, callB, List.mem_append] at hb ⊢
    exact hb.imp (ihp b) (ihq b)
  | n6 p q r ihp ihq ihr =>
    intro b hb
    simp only [infoB, callB, List.mem_append] at hb ⊢
    exact hb.imp (ihp b) (Or.imp (ihq b) (ihr b))
  | n7 p q ihp ihq =>
    intro b hb
    simp only [infoB, callB, List.mem_append] at hb ⊢
    exact hb.imp (ihp b) (ihq b)
  | n10 a v q ihv ihq =>
    intro b hb
    simp only [infoB, callB, List.mem_append] at hb ⊢
    exact hb.imp (ihv b) (ihq b)
  | n11s tag q body ih => intro b hb; exact ih b hb
  | n11d tag h q body ihh ihq =>
    intro b hb
    simp only [infoB, callB, List.mem_append] at hb ⊢
    exact hb.imp (ihh b) (ihq b)
  | n12 p q ihp ihq =>
    intro b hb
    simp only [infoB, callB, List.mem_append] at hb ⊢
    exact hb.imp (ihp b) (ihq b)
  | mean p b' q body k ihp ihq =>
    intro b hb
    simp only [infoB, callB, List.mem_cons, List.mem_append] at hb ⊢
    exact Or.inr (hb.imp (ihp b) (ihq b))

/-- **The bells whose need `+run-shape` asks for**: the callees of the direct calls, and of the `%mean`s where
`+mean-konst` gives nothing.  `kon`: whether `+mean-konst` gives a constant for a bell (`+mean-konst` takes the bell
alone; the parameter was the table of the flags `pure`, read with the field `k` of the nomm). -/
def needB (kon : Bell → Option Bool) : Nomm → List Bell
  | Nomm.cons p q => needB kon p ++ needB kon q
  | Nomm.n0 _ => []
  | Nomm.n1 _ => []
  | Nomm.n2 p q (some (b, _)) => b :: (needB kon p ++ needB kon q)
  | Nomm.n2 p q Option.none => needB kon p ++ needB kon q
  | Nomm.n3 p => needB kon p
  | Nomm.n4 p => needB kon p
  | Nomm.n5 p q => needB kon p ++ needB kon q
  | Nomm.n6 p q r => needB kon p ++ (needB kon q ++ needB kon r)
  | Nomm.n7 p q => needB kon p ++ needB kon q
  | Nomm.n10 _ v q => needB kon v ++ needB kon q
  | Nomm.n11s _ q _ => needB kon q
  | Nomm.n11d _ h q _ => needB kon h ++ needB kon q
  | Nomm.n12 p q => needB kon p ++ needB kon q
  | Nomm.mean p b q _ _ =>
    (if kon b == some true then [] else [b]) ++ (needB kon p ++ needB kon q)

/-- **(S-CALLED) from its callees**: a flag, a return of `+mean-konst` and a sock that is not `%void` for every
callee of the nomm, a normal need for those whose need is asked. -/
theorem calledS_of {env : ShapeEnv} : ∀ nm : Nomm,
    (∀ k, k ∈ callB nm → ((∃ pu, env.pure k = some pu) ∧ ∃ kon, env.konst k = some kon) ∧ k.less ≠ Sock.void) →
    (∀ k, k ∈ needB env.konst nm → ∃ n, env.need k = some n ∧ NormO n) → CalledS env nm := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro h g
    exact ⟨ihp (fun k hk => h k (List.mem_append_left _ hk)) (fun k hk => g k (List.mem_append_left _ hk)),
      ihq (fun k hk => h k (List.mem_append_right _ hk)) (fun k hk => g k (List.mem_append_right _ hk))⟩
  | n0 a => intro _ _; trivial
  | n1 x => intro _ _; trivial
  | n2 p q info ihp ihq =>
    intro h g
    cases info with
    | none =>
      exact ⟨(fun _ _ _ e => nomatch e),
        ihp (fun k hk => h k (List.mem_append_left _ hk)) (fun k hk => g k (List.mem_append_left _ hk)),
        ihq (fun k hk => h k (List.mem_append_right _ hk)) (fun k hk => g k (List.mem_append_right _ hk))⟩
    | some bk =>
      obtain ⟨b, key, a⟩ := bk
      exact ⟨(fun b' k' a' e => by
          cases e
          exact ⟨(h _ List.mem_cons_self).1.1, g _ List.mem_cons_self, (h _ List.mem_cons_self).2⟩),
        ihp (fun k hk => h k (List.mem_cons_of_mem _ (List.mem_append_left _ hk)))
          (fun k hk => g k (List.mem_cons_of_mem _ (List.mem_append_left _ hk))),
        ihq (fun k hk => h k (List.mem_cons_of_mem _ (List.mem_append_right _ hk)))
          (fun k hk => g k (List.mem_cons_of_mem _ (List.mem_append_right _ hk)))⟩
  | n3 p ih => intro h g; exact ih h g
  | n4 p ih => intro h g; exact ih h g
  | n5 p q ihp ihq =>
    intro h g
    exact ⟨ihp (fun k hk => h k (List.mem_append_left _ hk)) (fun k hk => g k (List.mem_append_left _ hk)),
      ihq (fun k hk => h k (List.mem_append_right _ hk)) (fun k hk => g k (List.mem_append_right _ hk))⟩
  | n6 p q r ihp ihq ihr =>
    intro h g
    exact ⟨ihp (fun k hk => h k (List.mem_append_left _ hk)) (fun k hk => g k (List.mem_append_left _ hk)),
      ihq (fun k hk => h k (List.mem_append_right _ (List.mem_append_left _ hk)))
        (fun k hk => g k (List.mem_append_right _ (List.mem_append_left _ hk))),
      ihr (fun k hk => h k (List.mem_append_right _ (List.mem_append_right _ hk)))
        (fun k hk => g k (List.mem_append_right _ (List.mem_append_right _ hk)))⟩
  | n7 p q ihp ihq =>
    intro h g
    exact ⟨ihp (fun k hk => h k (List.mem_append_left _ hk)) (fun k hk => g k (List.mem_append_left _ hk)),
      ihq (fun k hk => h k (List.mem_append_right _ hk)) (fun k hk => g k (List.mem_append_right _ hk))⟩
  | n10 a v q ihv ihq =>
    intro h g
    exact ⟨ihv (fun k hk => h k (List.mem_append_left _ hk)) (fun k hk => g k (List.mem_append_left _ hk)),
      ihq (fun k hk => h k (List.mem_append_right _ hk)) (fun k hk => g k (List.mem_append_right _ hk))⟩
  | n11s tag q body ih => intro h g; exact ih h g
  | n11d tag hh q body ihh ihq =>
    intro h g
    exact ⟨ihh (fun k hk => h k (List.mem_append_left _ hk)) (fun k hk => g k (List.mem_append_left _ hk)),
      ihq (fun k hk => h k (List.mem_append_right _ hk)) (fun k hk => g k (List.mem_append_right _ hk))⟩
  | n12 p q ihp ihq =>
    intro h g
    exact ⟨ihp (fun k hk => h k (List.mem_append_left _ hk)) (fun k hk => g k (List.mem_append_left _ hk)),
      ihq (fun k hk => h k (List.mem_append_right _ hk)) (fun k hk => g k (List.mem_append_right _ hk))⟩
  | mean p b q body k ihp ihq =>
    intro h g
    refine ⟨⟨(h b List.mem_cons_self).1.2, fun hk => g b ?_, (h b List.mem_cons_self).2⟩,
      ihp (fun k hk => h k (List.mem_cons_of_mem _ (List.mem_append_left _ hk)))
        (fun k hk => g k (List.mem_append_right _ (List.mem_append_left _ hk))),
      ihq (fun k hk => h k (List.mem_cons_of_mem _ (List.mem_append_right _ hk)))
        (fun k hk => g k (List.mem_append_right _ (List.mem_append_right _ hk)))⟩
    refine List.mem_append_left _ ?_
    simp only [Comp.meanKonstS] at hk
    simp [hk]

/-! ## What is assumed of the table and of the cache -/

/-- **What the sweeps take of the table** (`long-ska`, `jets-hot`, and `+inlined`).  Each clause says
whether a line of the Hoon (of the compiler or of the analysis) states it, or it is a statement of this proof. -/
structure TabOK (T : Drv.Tab) : Prop where
  /-- (T-A10), from the Hoon: no `%10` at the axis 0 in a nomm of the code table (the comment of `+$  nomm`). -/
  a10 : ∀ b m, T.code b = some m → Axis10 m
  /-- (T-CLOSED), a statement of this proof (the closedness of the code table): the callee of a direct call of a nomm of the code table
  is a bell of the code table. -/
  closed : ∀ b m, T.code b = some m → ∀ k, k ∈ infoB m → ∃ m', T.code k = some m'
  /-- (T-FLAG), a statement about the model: `code` and `flag` are read off one entry of `code.long-ska`. -/
  flag : ∀ b m, T.code b = some m → ∃ pu, T.flag b = some pu
  /-- (T-LESS), from the Hoon (the assert `?>  ?=(^ less.b)`, line 3591, and `%void` is what the analysis gives a crash):
  the sock of a bell of the code table is not `%void`. -/
  less : ∀ b m, T.code b = some m → b.less ≠ Sock.void
  /-- (T-HOT), a statement of this proof about an input of the compile (`jets-hot`): the need of a hot jet is strictly normal (no `%lax`, no
  cell and no `%both` of two `%none`: what `+need-ord-alloc-regs` of the call case takes).  -/
  hot : ∀ b nd, T.hot b = some nd → SNormO nd
  /-- (T-WF), a statement of this proof about the socks of the scan: the sock of a bell of the code table is well
  formed, that is, no part of it is a cell cape over atom data (`WellFormed`; for example `[[& |] 7 0]` is well
  formed and `[[& |] 5]` is not).  `+mean-konst` needs it: `+eval-finalized` passes the join of a `%6` and the edit
  of a `%10` through `+fold-dark`, which crashes on a cell cape over an atom. -/
  wf : ∀ b m, T.code b = some m → WellFormed b.less

/-- **(T-MEMBER)**: every member of the SCC is a bell of the code table (`+scc-of` walks `calls.long-ska` from a bell
of the table), and `+inlined` returns on it, with a nomm that has no `%10` at the axis 0 and whose callees (direct
calls and `%mean`s) are bells of the code table.  `T.inl` is what the model reads of `+inlined`: it is asked of the
members only. -/
def Members (T : Drv.Tab) (order : List Bell) : Prop :=
  ∀ b, b ∈ order → (∃ m, T.code b = some m) ∧
    ∃ nm, T.inl b = some nm ∧ Axis10 nm ∧ ∀ k, k ∈ callB nm → ∃ m', T.code k = some m'

/-- **(ORDER)**, a statement about the model and not about the Hoon: a callee of a member whose need is asked (`needB`),
that is not a hot jet and is not in the SCC, has its straight in `nary.cache`, with a strictly normal need
(`compileAll_ret'` of `Plan.lean` derives the clause from the order of the list of SCCs).  In the Hoon
`+callee-need` compiles such a callee on demand; the model takes the SCCs in a list, callees first.  Over ALL
callees (`callB`) the statement is false (the bell of a `%mean` with a constant is never compiled), which is why `MeanOK` asks the need of such a bell
only when `+mean-konst` gives nothing. -/
def OrderOK (T : Drv.Tab) (scc order : List Bell) (nary : Drv.Tbl (Straight TM)) : Prop :=
  ∀ b, b ∈ order → ∀ nm, T.inl b = some nm → ∀ k, k ∈ needB (Drv.konS T) nm →
    T.hot k = Option.none → k ∉ scc → ∃ s, Drv.get nary k = some s ∧ SNormO s.need

/-- (SOUND-COD) at every depth for a nomm of the code table. -/
theorem sndD_code {T : Drv.Tab} (h : TabOK T) : ∀ (d : Nat) (b : Bell) (m : Nomm), T.code b = some m →
    SndD T.code d m
  | 0, b, m, hm => h.a10 b m hm
  | d + 1, b, m, hm => ⟨h.a10 b m hm, fun k hk => by
      obtain ⟨m', hm'⟩ := h.closed b m hm k hk
      exact ⟨m', hm', sndD_code h d k m' hm'⟩⟩

/-! ## The statics of a sweep compile -/

/-- **The three statics of a sweep compile of a member**, in the environment `Drv.senvOf` of the driver: the
nomm that `+inlined` gives, the sock of the bell not `%void`, (S-CALLED), (SOUND-COD) at depth 3. -/
theorem sweepStatics {T : Drv.Tab} {scc order : List Bell} (ht : TabOK T) (hm : Members T order)
    {c0 : Drv.Cache} (ho : OrderOK T scc order c0.nary) {b : Bell} (hb : b ∈ order) (top ml : Drv.Tbl NeedOrd)
    (c : Drv.Cache) (htop : ∀ k n, Drv.get top k = some n → NormO n)
    (hml : ∀ k n, Drv.get ml k = some n → SNormO n) (hc : c.nary = c0.nary) :
    ∃ nm, T.inl b = some nm ∧ b.less ≠ Sock.void ∧ CalledS (Drv.senvOf T scc ml top c) nm ∧
      SndD (Drv.senvOf T scc ml top c).cod 3 nm := by
  obtain ⟨⟨m, hcode⟩, nm, hinl, h10, hcall⟩ := hm b hb
  refine ⟨nm, hinl, ht.less b m hcode, ?_, ?_⟩
  · refine calledS_of nm (fun k hk => ?_) (fun k hk => ?_)
    · obtain ⟨m', hm'⟩ := hcall k hk
      obtain ⟨r, hr⟩ := konstOf_ret ht.a10 ht.closed ht.flag hm' (ht.wf k m' hm')
      exact ⟨⟨ht.flag k m' hm', r.isSome, by show Drv.konS T k = _; unfold Drv.konS; rw [hr]; rfl⟩,
        ht.less k m' hm'⟩
    show ∃ n, Drv.needOf T scc ml top c k = some n ∧ NormO n
    unfold Drv.needOf
    cases hh : T.hot k with
    | some nd => exact ⟨nd, rfl, snormO_normO nd (ht.hot k nd hh)⟩
    | none =>
      by_cases hs : k ∈ scc
      · simp only [ite_eq_left hs]
        refine ⟨_, rfl, ?_⟩
        cases h1 : Drv.get ml k with
        | some n => exact snormO_normO n (hml k n h1)
        | none =>
          cases h2 : Drv.get top k with
          | some n => exact htop k n h2
          | none => trivial
      · simp only [ite_eq_right hs]
        obtain ⟨s, hs', hn⟩ := ho b hb nm hinl k hk hh hs
        rw [hc, hs']
        exact ⟨s.need, rfl, snormO_normO _ hn⟩
  · exact ⟨h10, fun k hk => by
      obtain ⟨m', hm'⟩ := hcall k (infoB_sub_callB nm k hk)
      exact ⟨m', hm', sndD_code ht 2 k m' hm'⟩⟩

/-- **A sweep compile of a member returns** (`%may` or `%must`). -/
theorem sweepMember_ret {T : Drv.Tab} {scc order : List Bell} (ht : TabOK T) (hm : Members T order)
    {c0 : Drv.Cache} (ho : OrderOK T scc order c0.nary) {b : Bell} (hb : b ∈ order) (must keep : Bool)
    (top ml : Drv.Tbl NeedOrd) (c : Drv.Cache) (htop : ∀ k n, Drv.get top k = some n → NormO n)
    (hml : ∀ k n, Drv.get ml k = some n → SNormO n) (hc : c.nary = c0.nary) :
    (Drv.sweepMember T scc must keep top b ml c).isSome = true := by
  obtain ⟨nm, hinl, hless, hcs, hsd⟩ := sweepStatics ht hm ho hb top ml c htop hml hc
  obtain ⟨o, ho'⟩ := memberSweep_ret' (senv := Drv.senvOf T scc ml top c) (b := b) (nm := nm) must keep
    (Drv.get c.sure b) (Drv.get ml b) ((Drv.get top b).getD NeedOrd.none) hless hcs hsd
    (fun p hp => snormO_noLaxO p (hml b p hp))
  unfold Drv.sweepMember
  rw [hinl]
  simp only [Option.bind_some, ho', Option.map_some, Option.isSome_some]

/-- **(M-RET) is a theorem**: every member compile of the sweep loop returns, from `TabOK`, `Members`, (ORDER)
and a `top` of normal shapes. -/
theorem memberRet_of {T : Drv.Tab} {scc order : List Bell} (ht : TabOK T) (hm : Members T order)
    {c0 : Drv.Cache} (ho : OrderOK T scc order c0.nary) {top : Drv.Tbl NeedOrd}
    (htop : ∀ k n, Drv.get top k = some n → NormO n) : MemberRet T scc order top c0 :=
  fun _ hb keep ml c hml hc => sweepMember_ret ht hm ho hb true keep top ml c htop hml hc

/-- **The `%may` sweep returns**, with a `map-local` of strictly normal shapes and the `nary.cache` of the
start. -/
theorem maySweep_ret {T : Drv.Tab} {scc order : List Bell} (ht : TabOK T) (hm : Members T order)
    {c0 : Drv.Cache} (ho : OrderOK T scc order c0.nary) : ∀ (l : List Bell), (∀ b, b ∈ l → b ∈ order) →
    ∀ x : Drv.SwSt, (∀ k n, Drv.get x.1 k = some n → SNormO n) → x.2.1.nary = c0.nary →
    ∃ x', l.foldlM (Drv.mayOne T scc) x = some x' ∧ (∀ k n, Drv.get x'.1 k = some n → SNormO n) ∧
      x'.2.1.nary = c0.nary
  | [], _, x, hml, hc => ⟨x, rfl, hml, hc⟩
  | b :: l, hl, x, hml, hc => by
    have hb := hl b (List.mem_cons_self ..)
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp
      (sweepMember_ret ht hm ho hb false false [] x.1 x.2.1 (fun _ _ h => by cases h) hml hc)
    obtain ⟨nm, hms, e1, e2⟩ := sweepMember_inv hr
    obtain ⟨f1, _, _⟩ := memberSweep_step hms (fun p hp => hml b p hp)
    have h1 : Drv.mayOne T scc x b
        = some (r.2.1, r.2.2, ⟨scc, x.1, [], x.2.1, b, Drv.Kind.may, false⟩ :: x.2.2) := by
      unfold Drv.mayOne
      rw [hr]
      rfl
    obtain ⟨x2, h2, i2, c2⟩ := maySweep_ret ht hm ho l (fun k hk => hl k (List.mem_cons_of_mem _ hk))
      (r.2.1, r.2.2, ⟨scc, x.1, [], x.2.1, b, Drv.Kind.may, false⟩ :: x.2.2)
      (by
        intro k n hk
        have hk' : Drv.get r.2.1 k = some n := hk
        rw [e1] at hk'
        by_cases e : b = k
        · subst e; rw [get_put_self] at hk'; cases hk'; exact f1
        · rw [get_put_ne _ e] at hk'; exact hml k n hk')
      (by show r.2.2.nary = c0.nary; rw [e2]; exact hc)
    exact ⟨x2, by rw [List.foldlM_cons, h1]; exact h2, i2, c2⟩

/-- More fuel, any amount, does not change what the loop returns. -/
theorem sweepLoop_mono' (T : Drv.Tab) (scc order : List Bell) (top : Drv.Tbl NeedOrd) (k : Nat) (st : Drv.Tick)
    (x r : Drv.SwSt) (h : Drv.sweepLoop T scc order top k st x = some r) :
    ∀ n, Drv.sweepLoop T scc order top (k + n) st x = some r
  | 0 => h
  | n + 1 => sweepLoop_mono T scc order top (k + n) st x r (sweepLoop_mono' T scc order top k st x r h n)

/-- **The sweeps of `+compile-scc-in` end**: the `%may` sweep returns, and from some fuel on the sweep loop
returns one state, with a `map-local` of strictly normal shapes and the `nary.cache` of the start. -/
theorem compileScc_sweeps {T : Drv.Tab} {scc order : List Bell} (ht : TabOK T) (hm : Members T order)
    {c : Drv.Cache} (ho : OrderOK T scc order c.nary) (log : List Drv.Ev) :
    ∃ m fuel x, order.foldlM (Drv.mayOne T scc) ([], c, log) = some m ∧
      (∀ n, Drv.sweepLoop T scc order m.1 (fuel + n) ⟨false, 0, 0, [], []⟩ ([], m.2.1, m.2.2) = some x) ∧
      (∀ k s, Drv.get x.1 k = some s → SNormO s) ∧ x.2.1.nary = c.nary := by
  obtain ⟨m, hmay, hmn, hmc⟩ := maySweep_ret ht hm ho order (fun _ h => h) ([], c, log)
    (fun _ _ h => by cases h) rfl
  have ho' : OrderOK T scc order m.2.1.nary := by rw [hmc]; exact ho
  have hret : MemberRet T scc order m.1 m.2.1 :=
    memberRet_of ht hm ho' (fun k n h => snormO_normO n (hmn k n h))
  have hinv : SwInv m.2.1 ((⟨false, 0, 0, [], []⟩ : Drv.Tick), (([], m.2.1, m.2.2) : Drv.SwSt)) :=
    ⟨(fun _ _ h => by cases h), Nat.le_refl 0, (fun _ _ h => by cases h), rfl⟩
  obtain ⟨fuel, hf⟩ := sweepLoop_ends hret _ _ rfl hinv
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hf
  obtain ⟨hxn, hxc⟩ := sweepLoop_inv hret fuel _ _ x hinv hx
  exact ⟨m, fuel, x, hmay, sweepLoop_mono' T scc order m.1 fuel _ _ x hx, hxn, by rw [hxc, hmc]⟩

end Formalization.SkaModel.Total
