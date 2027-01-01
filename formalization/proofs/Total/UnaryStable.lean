import proofs.Total.ScanUnary

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `+compile-unary` past its fuel bound: one result, and a cache with strictly normal needs

`compileUnaryAll_stable`, `compileUnaryTop_stable`, `compileUnaryScan_stable`: the driver RETURNS at every fuel past a
bound, and past the bound the result of `+compile-unary`
is ONE value `u`, and the `nary` cache it leaves has strictly normal needs (`NaryOK`).  This is what the write-back
of `unaryArmX` needs to keep the clause `nary` of the invariant of the state.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake

/-- The compile by subject behind `Drv.compileAll` returns, with one result past the bound and `NaryOK` of the cache it leaves. -/
theorem compileUnaryAll_stable {T : Drv.Tab} {S : Bell → List Bell × List Bell} {rk : Bell → Nat} (ht : TabOK T)
    (hr : AskRank T S rk) (hg : ∀ k, (∃ m, T.code k = some m) → SccOK T (S k)) {func : Bell} {nm : Nomm}
    (hcode : T.code func = some nm) (hcl : ∀ k, k ∈ callB nm → ∃ m', T.code k = some m') {n : Nat}
    (hn : rk func ≤ n) (c : Drv.Cache) (log : List Drv.Ev) (hc : NaryOK c.nary) (hts : TabS T)
    (hco : Drv.CacheOK c) (hRA : Drv.RetsCoverAll T c) :
    ∃ fuel r u, NaryOK u.2.1.nary ∧ ∀ j, Drv.compileAll T (fuel + j) (planU T S n func) c log = some r ∧
      Drv.compileUnary T (fuel + j) (S func).1 (S func).2 func r.1 r.2 = some u := by
  have hfg := hg func ⟨nm, hcode⟩
  have hrank : ∀ k, k ∈ asksU T S func ++ asksOf T (S func) → rk k ≤ n := fun k hk => by
    rcases List.mem_append.mp hk with hk | hk
    · have := hr.downU func k hk; omega
    · have := hr.down func k hk; omega
  have hcodeK : ∀ k, k ∈ asksU T S func ++ asksOf T (S func) → ∃ m, T.code k = some m := fun k hk => by
    rcases List.mem_append.mp hk with hk | hk
    · obtain ⟨nm', hc', hki, -, -⟩ := asksU_mem hk
      rw [hcode] at hc'
      cases hc'
      exact hcl k (infoB_sub_callB nm k hki)
    · exact asksOf_code hfg.1 hk
  obtain ⟨f1, r, h1, h2, h3⟩ := compileAll_ret' ht hts (planU T S n func) c log
    (fun so hso => by
      obtain ⟨k, hk, hso⟩ := List.mem_flatMap.mp hso
      exact plan_code hg n (hcodeK k hk) hso)
    (fun so hso => by
      obtain ⟨k, hk, hso⟩ := List.mem_flatMap.mp hso
      exact hRA so.2 (fun b hb => ((plan_code hg n (hcodeK k hk) hso).1 b hb).1))
    (listOrder_flatMap _ _ (fun k hk P => plan_order hr n k (hrank k hk) P) _) hc hco
  have hcr : Drv.CacheOK r.1 := compileAll_cok _ _ _ _ hco (h1 0)
  have hRU : Drv.RetsCover T r.1 (S func).2 :=
    (hRA (S func).2 (fun b hb => (hfg.1 b hb).1)).of_rets (Drv.compileAll_rets _ _ _ _ (h1 0))
  have hin : ∀ k, k ∈ asksU T S func ++ asksOf T (S func) → (Drv.get r.1.nary k).isSome = true := fun k hk =>
    h3 k (Or.inr ⟨S k, List.mem_flatMap.mpr ⟨k, hk, plan_last T S n k⟩, hr.self k⟩)
  have ho : OrderOK T (S func).1 (S func).2 r.1.nary := fun b hb nm' hi k hk hh hs => by
    obtain ⟨s, hs'⟩ := Option.isSome_iff_exists.mp
      (hin k (List.mem_append_right _ (mem_asksOf hb hi hk hh hs)))
    exact ⟨s, hs', h2 k s hs'⟩
  obtain ⟨f2, h4⟩ := compileUnary_ret ht hfg.1 ho hRU hfg.2.2 hfg.2.1 h2 hts hcr r.2 hcode hcl
    (fun k hk hh hs => hin k (List.mem_append_left _ (mem_asksU hcode hk hh hs)))
    (fun k hk => by
      obtain ⟨rr, hrr⟩ := (hRA [k] (fun b hb => by
        cases List.mem_singleton.mp hb
        exact hcl k (infoB_sub_callB nm k hk))).mine k (List.mem_singleton.mpr rfl)
      refine ⟨rr, ?_⟩
      rw [Drv.compileAll_rets _ _ _ _ (h1 0)]
      exact hrr)
  obtain ⟨f3, r3, h5, p1, -, -⟩ := compileScc_ret ht hfg.1 ho hRU hfg.2.2 hfg.2.1 h2 hts hcr r.2
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (h4 (f1 + f3))
  have key : ∀ m, Drv.compileUnary T (f3 + m) (S func).1 (S func).2 func r.1 r.2 =
      Drv.compileUnary T (f3 + 0) (S func).1 (S func).2 func r.1 r.2 := fun m => by
    unfold Drv.compileUnary
    rw [h5 m, h5 0]
  have hu0 : Drv.compileUnary T (f3 + 0) (S func).1 (S func).2 func r.1 r.2 = some u := by
    rw [← key (f1 + f2)]
    have e : f3 + (f1 + f2) = f2 + (f1 + f3) := by omega
    rw [e]
    exact hu
  have hn' : NaryOK u.2.1.nary := by
    have h := hu0
    unfold Drv.compileUnary at h
    rw [h5 0] at h
    simp only [Option.bind_some, hcode, Option.map_eq_some_iff] at h
    obtain ⟨s, -, rfl⟩ := h
    exact p1
  refine ⟨f1 + f2 + f3, r, u, hn', fun j => ⟨?_, ?_⟩⟩
  · have e : f1 + f2 + f3 + j = f1 + (f2 + f3 + j) := by omega
    rw [e]
    exact h1 _
  · have e : f1 + f2 + f3 + j = f3 + (f1 + f2 + j) := by omega
    rw [e, key]
    exact hu0

/-- The compile by subject on the table with `+inlined` filled in returns, with one result past the bound and `NaryOK` of the cache it leaves. -/
theorem compileUnaryTop_stable {T : Drv.Tab} {scc : Bell → List Bell} {rk : Bell → Nat}
    (ht : TabOK (withInl T (sccOrd T scc) rk)) (hr : AskRank (withInl T (sccOrd T scc) rk) (sccOrd T scc) rk)
    (hi : InlOK T (sccOrd T scc))
    (hcode : ∀ b, (∃ m, T.code b = some m) → ∀ x, x ∈ scc b → ∃ m, T.code x = some m)
    (hsoft : ∀ b, (∃ m, T.code b = some m) → SoftRet (withInl T (sccOrd T scc) rk) (scc b))
    {func : Bell} {nm : Nomm} (hfunc : T.code func = some nm) {n : Nat} (hn : rk func ≤ n) (c : Drv.Cache)
    (log : List Drv.Ev) (hc : NaryOK c.nary) (hts : TabS (withInl T (sccOrd T scc) rk)) (hco : Drv.CacheOK c)
    (hRA : Drv.RetsCoverAll (withInl T (sccOrd T scc) rk) c) :
    ∃ fuel r u, NaryOK u.2.1.nary ∧ ∀ j,
      Drv.compileAll (withInl T (sccOrd T scc) rk) (fuel + j)
          (planU (withInl T (sccOrd T scc) rk) (sccOrd T scc) n func) c log = some r ∧
        Drv.compileUnary (withInl T (sccOrd T scc) rk) (fuel + j) (scc func)
          ((orderM T (scc func)).getD []) func r.1 r.2 = some u := by
  have hdU : ∀ b k, k ∈ asksU T (sccOrd T scc) b → rk k < rk b := fun b k hk => hr.downU b k hk
  exact compileUnaryAll_stable ht hr
    (fun k hk => sccOK_inl (T := T) (scc := scc) (fun b m h => ht.a10 b m h) hr.self hdU hi (hcode k hk)
      (hsoft k hk)) hfunc (hi.closed func nm hfunc) hn c log hc hts hco hRA

variable {M : Type → Type → Type} [Treap M]

/-- The compile by subject on the table of a scan returns, with one result past the bound and `NaryOK` of the cache it leaves. -/
theorem compileUnaryScan_stable {lib : Lib} {L : LongB M} (hI : InvB lib L) (hcov : CallsCover L.code)
    {fl : Bell → Option Bool} {cole : Bell → Option Ring} {scc : Bell → List Bell} {rk : Bell → Nat}
    (hflag : ∀ b m, realOf L.code b = some m → ∃ pu, fl b = some pu)
    (hr : AskRank (withInl (scanTab L fl cole held) (sccOrd (scanTab L fl cole held) scc) rk)
      (sccOrd (scanTab L fl cole held) scc) rk)
    (hcls : ∀ b k, k ∈ scc b → scc k = scc b)
    (hcode : ∀ b, (∃ m, realOf L.code b = some m) → ∀ x, x ∈ scc b → ∃ m, realOf L.code x = some m)
    (hsoft : ∀ b, (∃ m, realOf L.code b = some m) →
      SoftRet (withInl (scanTab L fl cole held) (sccOrd (scanTab L fl cole held) scc) rk) (scc b))
    {func : Bell} {nm : Nomm} (hfunc : realOf L.code func = some nm) {n : Nat} (hn : rk func ≤ n) (c : Drv.Cache)
    (log : List Drv.Ev) (hc : NaryOK c.nary) (hco : Drv.CacheOK c)
    (hRA : Drv.RetsCoverAll (withInl (scanTab L fl cole held) (sccOrd (scanTab L fl cole held) scc) rk) c) :
    ∃ fuel r u, NaryOK u.2.1.nary ∧ ∀ j,
      Drv.compileAll (withInl (scanTab L fl cole held) (sccOrd (scanTab L fl cole held) scc) rk) (fuel + j)
          (planU (withInl (scanTab L fl cole held) (sccOrd (scanTab L fl cole held) scc) rk)
            (sccOrd (scanTab L fl cole held) scc) n func) c log = some r ∧
        Drv.compileUnary (withInl (scanTab L fl cole held) (sccOrd (scanTab L fl cole held) scc) rk) (fuel + j) (scc func)
          ((orderM (scanTab L fl cole held) (scc func)).getD []) func r.1 r.2 = some u := by
  have ht : TabOK (withInl (scanTab L fl cole held) (sccOrd (scanTab L fl cole held) scc) rk) :=
    { a10 := scan_a10 hI
      closed := fun b m hb k hk => scan_closed hI b m hb k (infoB_sub_callB _ _ hk)
      flag := hflag
      less := scan_less hI
      wf := scan_wf hI
      hot := fun b nd h => by simp [withInl, scanTab] at h }
  have hi : InlOK (scanTab L fl cole held) (sccOrd (scanTab L fl cole held) scc) :=
    { cls := fun b k hk => hcls b k hk
      self := by
        intro b m hb hin
        have hb' : (Treap.get L.code b).map (·.nomm) = some m := hb
        obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hb'
        show b ∈ ((Treap.get L.code b).map fun e => (Treap.tap e.calls).map Prod.fst).getD []
        rw [he]
        exact (mem_tap_keys e.calls b).mpr (scan_self hcov b e he hin)
      closed := scan_closed hI }
  exact compileUnaryTop_stable ht hr hi hcode hsoft hfunc hn c log hc (scan_tabS hI _ _ _ _) hco hRA

end Formalization.SkaModel.Total
