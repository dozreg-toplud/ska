import lemmas.Total.DireKeys
import lemmas.Total.InstanceXRet

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `+compile-scc` of the instance (track TOT, run twenty, task 1)

The `%dire` poke by arguments (`[%dire b |]`, Hoon 10021 to 10030) goes `+scc-of`, then `+compiled-nary` (Hoon
9889): a hit of `nary.cache`, else `+compile-scc` (Hoon 3448, which is `+compile-scc-in`, 3461, on a road of its
own).  Up to run nineteen the arm `compileScc` of the instance was the one of the parameter `A0`: no `%full` and no
`%fast` poke calls it.  The interpreter's steps do (`+eval-mook` at a `%meaf` frame issues `[%dire b |]`, Hoon
10358; `+eval-blob` at a `%caf` and at a tail call, Hoon 10112, 10127, 10256, 10287).

* `demandScc`, `sccRunX`: the driver on the plan of the SCC (the SCCs its compile asks, callees first, then the
  SCC), and of the cache what was asked (`pruneC`, `wanted`: the device of `demandRun`, `Demand.lean`);
* **`sccArmX`**: the arm, in the shape `Arms.compileScc` asks: the straights of the members of the set it was
  handed, and the cache with what was compiled.  The driver takes one member to name the plan (the first of
  `~(tap in scc)`); the plan of an SCC does not depend on which member names it (`ordX` at a member is the set and
  its `order`);
* `sccCFuelX`: the fuel of its sweeps, chosen as `unaFuelX` is (a fuel past which the result does not move);
* **`sccArmX_spec`**: on a state of the scan, at the class of a bell with code, the arm returns, the bell asked has
  a straight in the map it hands back, `nary.cache` keeps strictly normal needs, `inl.cache` keeps `InlInv`,
  `sccs.cache` and `mono.cache` are not written;
* **`sccArmX_keys`**, **`unaryArmX_keys`**: with NO hypothesis but `InlInv` (and one witness of the classes): a key
  of the `nary.cache` the arm leaves was a key before or has code; an entry of the map `+compile-scc` hands back is
  an entry of the `nary.cache` it leaves; `+compile-unary` returns only at a bell with code.

Premise of `sccArmX_spec`: (SOFT-RET) on the tables of the instance, as for `unaryArmX_spec`. -/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.Tarjan Formalization.Hoon

/-! ## The driver on the plan of one SCC, with the cache that was asked -/

/-- **`+compile-scc` with the cache the Hoon leaves**: the list `pl` compiled callees first (its last SCC is the
one asked), and of the cache only the SCCs that were asked (`wanted`, from the members `roots`) beside the cache of
the start. -/
def demandScc (T : Drv.Tab) (n : Nat) (pl : List (List Bell × List Bell)) (roots : List Bell) (c : Drv.Cache) :
    Option (Drv.Cache × List Drv.Ev) :=
  (compileAllD T n pl c []).map fun q => (pruneC c q.1.1 (wanted q.2 roots), q.1.2)

theorem evC_demandScc (T : Drv.Tab) (pl : List (List Bell × List Bell)) (roots : List Bell) (c : Drv.Cache) :
    EvC (fun n => demandScc T n pl roots c) := by
  unfold demandScc
  exact EvC.map _ (evC_compileAllD T pl c [])

/-- **Where the driver on the list returns one result from some fuel on, so does `demandScc`**: the same log, and
of the cache what was asked; the roots are kept. -/
theorem demandScc_stable {T : Drv.Tab} {pl : List (List Bell × List Bell)} {roots : List Bell} {c : Drv.Cache}
    {N0 : Nat} {r : Drv.Cache × List Drv.Ev} (h : ∀ j, Drv.compileAll T (N0 + j) pl c [] = some r) :
    ∃ N keep, (∀ x, x ∈ roots → x ∈ keep) ∧ ∀ j, demandScc T (N + j) pl roots c = some (pruneC c r.1 keep, r.2) := by
  obtain ⟨N, v, hv⟩ := evC_demandScc T pl roots c
  have h0 : demandScc T (N + N0) pl roots c = v := hv N0
  have h1 := h N
  rw [show N0 + N = N + N0 from by omega] at h1
  have h3 := compileAllD_fst T (N + N0) pl c []
  rw [h1] at h3
  obtain ⟨q, hq, hq1⟩ := Option.map_eq_some_iff.mp h3
  subst hq1
  unfold demandScc at h0
  rw [hq] at h0
  simp only [Option.map_some] at h0
  exact ⟨N, wanted q.2 roots, fun x hx => mem_wanted_roots hx q.2, fun j => (hv j).trans h0.symm⟩

theorem demandScc_keys {T : Drv.Tab} {n : Nat} {pl : List (List Bell × List Bell)} {roots : List Bell}
    {c : Drv.Cache} {u : Drv.Cache × List Drv.Ev} (h : demandScc T n pl roots c = some u) :
    KeysIn T c.nary u.1.nary := by
  unfold demandScc at h
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
  exact fun k hk => compileAllD_keys hq k (pruneC_keys hk)

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-- The straights of the bells `l`, read off a table of the driver: the map `+compile-scc-in` hands back (Hoon
3470 to 3472 for a cached SCC, `n-ary-map` else). -/
def readMembers {α : Type} (t : Drv.Tbl α) (l : List Bell) : M Bell α :=
  l.foldl (fun acc b => match Drv.get t b with
    | some s => Treap.put acc b s
    | none => acc) Treap.empty

theorem get_foldl_read {α : Type} (t : Drv.Tbl α) : ∀ (l : List Bell) (acc : M Bell α) (k : Bell) (s : α),
    Treap.get (l.foldl (fun acc b => match Drv.get t b with
      | some s => Treap.put acc b s
      | none => acc) acc) k = some s → Drv.get t k = some s ∨ Treap.get acc k = some s
  | [], _, _, _, h => Or.inr h
  | b :: l, acc, k, s, h => by
    rw [List.foldl_cons] at h
    rcases get_foldl_read t l _ k s h with h1 | h1
    · exact Or.inl h1
    · cases hb : Drv.get t b with
      | none =>
        simp only [hb] at h1
        exact Or.inr h1
      | some v =>
        simp only [hb, Treap.get_put] at h1
        by_cases e : k = b
        · rw [if_pos e] at h1
          cases h1
          subst e
          exact Or.inl hb
        · rw [if_neg e] at h1
          exact Or.inr h1

theorem get_foldl_read_some {α : Type} (t : Drv.Tbl α) : ∀ (l : List Bell) (acc : M Bell α) (k : Bell) (s : α),
    (k ∈ l ∨ Treap.get acc k = some s) → Drv.get t k = some s →
    Treap.get (l.foldl (fun acc b => match Drv.get t b with
      | some s => Treap.put acc b s
      | none => acc) acc) k = some s
  | [], _, _, _, h, _ => h.elim (fun h => nomatch h) id
  | b :: l, acc, k, s, h, ht => by
    rw [List.foldl_cons]
    apply get_foldl_read_some t l _ k s _ ht
    by_cases e : k = b
    · subst e
      right
      simp only [ht, Treap.get_put, if_true]
    · rcases h with h | h
      · exact Or.inl ((List.mem_cons.mp h).resolve_left e)
      · right
        cases hb : Drv.get t b with
        | none => exact h
        | some v =>
          show Treap.get (Treap.put acc b v) k = some s
          rw [Treap.get_put, if_neg e]
          exact h

/-- An entry of `readMembers` is an entry of the table. -/
theorem readMembers_get {α : Type} {t : Drv.Tbl α} {l : List Bell} {k : Bell} {s : α}
    (h : Treap.get (readMembers (M := M) t l) k = some s) : Drv.get t k = some s := by
  rcases get_foldl_read t l _ k s h with h1 | h1
  · exact h1
  · simp [Treap.get_empty] at h1

/-- **The driver at the fuel `n` of its sweeps, for `+compile-scc`**: the plan of the SCC of `func` (callees
first, the SCC last), and of the cache what was asked. -/
def sccRunX (fS : SccFuel M) (L : LongB M) (j : JX M R) (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit)
    (inl : M Bell Nomm) (func : Bell) (c : Drv.Cache) (n : Nat) : Option (Drv.Cache × List Drv.Ev) :=
  demandScc (tabX fS L j sccs scc inl) n
    (plan (tabX fS L j sccs scc inl) (ordX fS L j sccs scc) (Treap.tap L.code).length func) (tapKeys scc) c

/-- **`+compile-scc`** (Hoon 3448, 3461) in the poke model: the straights of the members of the set it was handed,
and the cache with what was compiled: `nary.cache`, `sure.cache`, and `inl.cache` with the bells `+inlined` was
entered at from the members compiled.  Of an empty set: the empty map and the cache as it was (Hoon 3469). -/
def sccArmX (fS : SccFuel M) (fC : UnaFuel M R) :
    M Bell Unit → LongB M → JX M R → H → PokeM.Cache M TM (CRX M) →
      Option (M Bell (Straight TM) × PokeM.Cache M TM (CRX M)) :=
  fun scc L j _ c =>
    match (tapKeys scc).head? with
    | none => some (Treap.empty, c)
    | some func =>
      (sccRunX fS L j c.sccs scc c.rest.inl func ⟨Treap.tap c.nary, Treap.tap c.rest.sure⟩
          (fC func scc L j c)).map fun u =>
        (readMembers u.1.nary (tapKeys scc),
          { c with
            nary := writeBack u.1.nary c.nary
            rest :=
              { sure := writeBack u.1.sure c.rest.sure
                inl := inlWrite (tabX fS L j c.sccs scc c.rest.inl) (ordX fS L j c.sccs scc)
                  ((Treap.tap L.code).length + 1) (newBells u.1.nary c.nary) c.rest.inl } })

/-- **`+compile-scc` with the cut keeps `CacheOK`.** -/
theorem demandScc_cacheOK {T : Drv.Tab} {n : Nat} {pl : List (List Bell × List Bell)} {roots : List Bell}
    {c : Drv.Cache} {u : Drv.Cache × List Drv.Ev} (hc : Drv.CacheOK c)
    (h : demandScc T n pl roots c = some u) : Drv.CacheOK u.1 := by
  unfold demandScc at h
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
  have h3 := compileAllD_fst T n pl c []
  rw [hq] at h3
  have hall : Drv.compileAll T n pl c [] = some q.1 := h3.symm
  obtain ⟨hc1, -⟩ := Drv.compileAll_ok pl c [] q.1.1 q.1.2 hc (fun _ h => by cases h) hall
  exact cacheOK_prune _ hc1

/-- **`+compile-scc` of the instance keeps "no `%lax` in `sure.cache`"**, from a cache with `CacheOK`. -/
theorem sccArmX_sure {fS : SccFuel M} {fC : UnaFuel M R} {L : LongB M} {j : JX M R} {scc : M Bell Unit}
    {c : PokeM.Cache M TM (CRX M)} {h : H} (hc : Drv.CacheOK (cacheOf c))
    (hs : ∀ b nd, Treap.get c.rest.sure b = some nd → ordNoLax nd = true)
    {u : M Bell (Straight TM) × PokeM.Cache M TM (CRX M)} (hu : sccArmX fS fC scc L j h c = some u) :
    ∀ b nd, Treap.get u.2.rest.sure b = some nd → ordNoLax nd = true := by
  unfold sccArmX at hu
  cases hh : (tapKeys scc).head? with
  | none =>
    simp only [hh, Option.some.injEq] at hu
    subst hu
    exact hs
  | some func =>
    simp only [hh] at hu
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hu
    unfold sccRunX at hw
    exact writeBack_p hs (demandScc_cacheOK hc hw).sure


/-- **`+compile-scc` of the instance keeps `CacheOK` of the cache of the driver** (run twenty-six). -/
theorem sccArmX_cok {fS : SccFuel M} {fC : UnaFuel M R} {L : LongB M} {j : JX M R} {scc : M Bell Unit}
    {c : PokeM.Cache M TM (CRX M)} {h : H} (hc : Drv.CacheOK (cacheOf c))
    {u : M Bell (Straight TM) × PokeM.Cache M TM (CRX M)} (hu : sccArmX fS fC scc L j h c = some u) :
    Drv.CacheOK (cacheOf u.2) := by
  unfold sccArmX at hu
  cases hh : (tapKeys scc).head? with
  | none =>
    simp only [hh, Option.some.injEq] at hu
    subst hu
    exact hc
  | some func =>
    simp only [hh] at hu
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hu
    unfold sccRunX at hw
    have hd := demandScc_cacheOK hc hw
    refine ⟨fun k s hk => ?_, fun k nd hk => ?_⟩
    · exact writeBack_p (P := fun b (s : Straight TM) => ordNoLax s.need = true ∧ b.less ≠ Sock.void)
        (fun k s hg => hc.nary k s (tap_get hg)) hd.nary k s ((Treap.mem_tap _ k s).mp (tbl_get_mem _ k s hk))
    · exact writeBack_p (P := fun _ (nd : NeedOrd) => ordNoLax nd = true)
        (fun k s hg => hc.sure k s (tap_get hg)) hd.sure k nd ((Treap.mem_tap _ k nd).mp (tbl_get_mem _ k nd hk))

/-! ## A nomm of `+inlined` is the nomm of a bell with code -/

theorem inlinedM_code {L : LongB M} {j : JX M R} {S : Bell → List Bell × List Bell} {n : Nat} {k : Bell}
    (h : (inlinedM (tab0X L j) S (n + 1) k).isSome = true) : ∃ e, Treap.get L.code k = some e := by
  have h' : ((realOf L.code k).bind (inlWalk (tab0X L j) S (inlinedM (tab0X L j) S n))).isSome = true := h
  cases hg : Treap.get L.code k with
  | some e => exact ⟨e, rfl⟩
  | none =>
    have e0 : realOf L.code k = none := by
      unfold realOf
      rw [hg]
      rfl
    rw [e0] at h'
    cases h'

/-- **A bell that the table of the instance gives a nomm of `+inlined` has code**: by the model of the arm, or by
`InlInv` of the entry of `inl.cache`.  `sc` is any witness of the classes. -/
theorem tabX_inl_code {fS : SccFuel M} {L : LongB M} {j : JX M R} {sccs : M Bell (M Bell Unit)}
    {scc : M Bell Unit} {inl : M Bell Nomm} {sc : Bell → List Bell} (hinl : InlInv L j inl)
    (hT : SccT L.code sc) {k : Bell} (h : ((tabX fS L j sccs scc inl).inl k).isSome = true) :
    ∃ e, Treap.get L.code k = some e := by
  have h' : ((Treap.get inl k).or ((tabX0 fS L j sccs scc).inl k)).isSome = true := h
  cases hg : Treap.get inl k with
  | some n =>
    have h1 := hinl sc hT k n hg
    exact inlinedM_code (by rw [h1]; rfl)
  | none =>
    rw [hg] at h'
    have h2 : (inlinedM (tab0X L j) (ordX fS L j sccs scc) ((Treap.tap L.code).length + 1) k).isSome = true := h'
    exact inlinedM_code h2

/-- **A key of the written `nary.cache` was a key or has code.** -/
theorem writeBack_keys {fS : SccFuel M} {L : LongB M} {j : JX M R} {sccs : M Bell (M Bell Unit)}
    {scc : M Bell Unit} {inl : M Bell Nomm} {sc : Bell → List Bell} (hinl : InlInv L j inl)
    (hT : SccT L.code sc) {m : M Bell (Straight TM)} {l : Drv.Tbl (Straight TM)}
    (hk : KeysIn (tabX fS L j sccs scc inl) (Treap.tap m) l) :
    ∀ k s, Treap.get (writeBack l m) k = some s →
      (∃ s', Treap.get m k = some s') ∨ ∃ e, Treap.get L.code k = some e := by
  intro k s h
  unfold writeBack at h
  rw [get_foldr_put] at h
  cases hg : Drv.get l k with
  | none =>
    rw [hg] at h
    exact Or.inl ⟨s, h⟩
  | some v =>
    rcases hk k (by rw [hg]; rfl) with h1 | h1
    · obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp h1
      exact Or.inl ⟨s', (Treap.mem_tap _ k s').mp (tbl_get_mem _ k s' hs')⟩
    · exact Or.inr (tabX_inl_code hinl hT h1)

/-- **`+compile-unary` of the instance returns only at a bell with code, and a key of the `nary.cache` it leaves
was a key or has code.**  No hypothesis but `InlInv`. -/
theorem unaryArmX_keys {fS : SccFuel M} {fU : UnaFuel M R} {L : LongB M} {j : JX M R} {scc : M Bell Unit}
    {func : Bell} {c : PokeM.Cache M TM (CRX M)} {h : H} {sc : Bell → List Bell}
    (hinl : InlInv L j c.rest.inl) (hT : SccT L.code sc)
    {u : (Straight TM × M Bell (Straight TM)) × PokeM.Cache M TM (CRX M)}
    (hu : unaryArmX fS fU func scc L j h c = some u) :
    (∃ e, Treap.get L.code func = some e) ∧
      ∀ k s, Treap.get u.2.nary k = some s →
        (∃ s', Treap.get c.nary k = some s') ∨ ∃ e, Treap.get L.code k = some e := by
  unfold unaryArmX at hu
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hu
  unfold unaryRunX at hw
  obtain ⟨hk, hc⟩ := demandRun_keys hw
  refine ⟨?_, writeBack_keys hinl hT hk⟩
  have hc' : ((Treap.get L.code func).map (·.nomm)).isSome = true := hc
  cases hg : Treap.get L.code func with
  | some e => exact ⟨e, rfl⟩
  | none =>
    rw [hg] at hc'
    cases hc'

/-- **A key of the `nary.cache` that `+compile-scc` of the instance leaves was a key or has code; an entry of the
map it hands back is an entry of that `nary.cache`.**  No hypothesis but `InlInv`. -/
theorem sccArmX_keys {fS : SccFuel M} {fC : UnaFuel M R} {L : LongB M} {j : JX M R} {scc : M Bell Unit}
    {c : PokeM.Cache M TM (CRX M)} {h : H} {sc : Bell → List Bell}
    (hinl : InlInv L j c.rest.inl) (hT : SccT L.code sc)
    {u : M Bell (Straight TM) × PokeM.Cache M TM (CRX M)} (hu : sccArmX fS fC scc L j h c = some u) :
    (∀ k s, Treap.get u.2.nary k = some s →
        (∃ s', Treap.get c.nary k = some s') ∨ ∃ e, Treap.get L.code k = some e) ∧
      ∀ k s, Treap.get u.1 k = some s → Treap.get u.2.nary k = some s := by
  unfold sccArmX at hu
  cases hh : (tapKeys scc).head? with
  | none =>
    simp only [hh, Option.some.injEq] at hu
    subst hu
    exact ⟨fun k s hk => Or.inl ⟨s, hk⟩, fun k s hk => by simp [Treap.get_empty] at hk⟩
  | some func =>
    simp only [hh] at hu
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hu
    unfold sccRunX at hw
    refine ⟨writeBack_keys hinl hT (demandScc_keys hw), fun k s hk => ?_⟩
    have h1 := readMembers_get hk
    show Treap.get (writeBack w.1.nary c.nary) k = some s
    unfold writeBack
    rw [get_foldr_put, h1]
    rfl

/-! ## The arm returns -/

/-- **`Drv.compileAll` returns on the plan of a bell of the code table that the scan leaves**, with one result past
a bound; the `nary` it leaves has strictly normal needs and every member of the SCC of the bell. -/
theorem compilePlanScan_stable {lib : Lib} {L : LongB M} (hI : InvB lib L) (hcov : CallsCover L.code)
    {fl : Bell → Option Bool} {cole : Bell → Option Noun} {scc : Bell → List Bell} {rk : Bell → Nat}
    (hflag : ∀ b m, realOf L.code b = some m → ∃ pu, fl b = some pu)
    (hr : AskRank (withInl (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) rk)
      (sccOrd (scanTab L fl cole) scc) rk)
    (hcls : ∀ b k, k ∈ scc b → scc k = scc b)
    (hcode : ∀ b, (∃ m, realOf L.code b = some m) → ∀ x, x ∈ scc b → ∃ m, realOf L.code x = some m)
    (hsoft : ∀ b, (∃ m, realOf L.code b = some m) →
      SoftRet (withInl (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) rk) (scc b))
    {func : Bell} {nm : Nomm} (hfunc : realOf L.code func = some nm) {n : Nat} (hn : rk func ≤ n) (c : Drv.Cache)
    (log : List Drv.Ev) (hc : NaryOK c.nary) (hco : Drv.CacheOK c) :
    ∃ fuel r, NaryOK r.1.nary ∧ (∀ k, k ∈ scc func → (Drv.get r.1.nary k).isSome = true) ∧ ∀ j,
      Drv.compileAll (withInl (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) rk) (fuel + j)
        (plan (withInl (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) rk)
          (sccOrd (scanTab L fl cole) scc) n func) c log = some r := by
  have ht : TabOK (withInl (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) rk) :=
    { a10 := scan_a10 hI
      closed := fun b m hb k hk => scan_closed hI b m hb k (infoB_sub_callB _ _ hk)
      flag := hflag
      less := scan_less hI
      hot := fun b nd h => by simp [withInl, scanTab] at h }
  have hi : InlOK (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) :=
    { cls := fun b k hk => hcls b k hk
      self := by
        intro b m hb hin
        have hb' : (Treap.get L.code b).map (·.nomm) = some m := hb
        obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hb'
        show b ∈ ((Treap.get L.code b).map fun e => (Treap.tap e.calls).map Prod.fst).getD []
        rw [he]
        exact (mem_tap_keys e.calls b).mpr (scan_self hcov b e he hin)
      closed := scan_closed hI }
  have hdU : ∀ b k, k ∈ asksU (scanTab L fl cole) (sccOrd (scanTab L fl cole) scc) b → rk k < rk b :=
    fun b k hk => hr.downU b k hk
  obtain ⟨fuel, r, h1, h2, h3⟩ := compilePlan_ret ht hr
    (fun k hk => sccOK_inl (T := scanTab L fl cole) (scc := scc) (fun b m h => ht.a10 b m h) hr.self hdU hi
      (hcode k hk) (hsoft k hk)) (b := func) ⟨nm, hfunc⟩ hn c log hc (scan_tabS hI _ _ _ _) hco
  exact ⟨fuel, r, h2, h3, h1⟩

/-- **The driver on the plan of the SCC returns, and past a bound its result does not depend on the fuel**; the
`nary` it leaves has strictly normal needs and every member of the SCC. -/
theorem sccRunP_parts {lib : Lib} {fS : SccFuel M} (hfS : SccFuelOK fS) {L : LongB M} {j : JX M R}
    (hI : InvB lib L) (hcov : CallsCover L.code) (hin : CallsIn L.code) (hfl : FlagsOK L.code j.flags)
    {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit} {func : Bell} {nm : Nomm}
    (hfunc : realOf L.code func = some nm) (hS : SccsOK L.code sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    (hsoft : ∀ b, (∃ m, realOf L.code b = some m) → SoftRet (tabX0 fS L j sccs scc) (sccX fS L sccs scc b))
    {inl : M Bell Nomm} (hinl : InlInv L j inl) (c0 : Drv.Cache) (hc : NaryOK c0.nary) (hco : Drv.CacheOK c0) :
    ∃ fuel r, NaryOK r.1.nary ∧ (∀ x, x ∈ tapKeys scc → (Drv.get r.1.nary x).isSome = true) ∧ ∀ k,
      Drv.compileAll (tabX fS L j sccs scc inl) (fuel + k)
        (plan (tabX fS L j sccs scc inl) (ordX fS L j sccs scc) (Treap.tap L.code).length func) c0 [] = some r := by
  rw [tabX_eq hinl (sccX_sccT hfS hS hin hscc)]
  have hs : SccIs L.code (sccX fS L sccs scc) := sccX_is hfS hS hin hscc
  have e : tabX0 fS L j sccs scc =
      withInl (scanTab L (flagX j) (fun b => Treap.get j.cole b))
        (sccOrd (scanTab L (flagX j) (fun b => Treap.get j.cole b)) (sccX fS L sccs scc)) (rkOf L.code) :=
    withInl_const hI hcov hs _ _ (Nat.le_refl _)
  have hflag : ∀ b m, realOf L.code b = some m → ∃ pu, flagX j b = some pu := by
    intro b m hb
    obtain ⟨en, hen, -⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨p, hp⟩ := hfl b en hen
    exact ⟨p.1, by simp [flagX, hp]⟩
  have hsoft' : ∀ b, (∃ m, realOf L.code b = some m) →
      SoftRet (withInl (scanTab L (flagX j) (fun b => Treap.get j.cole b))
        (sccOrd (scanTab L (flagX j) (fun b => Treap.get j.cole b)) (sccX fS L sccs scc)) (rkOf L.code))
        (sccX fS L sccs scc b) := by
    intro b hb
    have h := hsoft b hb
    rw [e] at h
    exact h
  obtain ⟨fuel, r, hn, hmem, hr⟩ := compilePlanScan_stable hI hcov (fl := flagX j)
    (cole := fun b => Treap.get j.cole b) (scc := sccX fS L sccs scc) (rk := rkOf L.code) hflag
    (askRank_scan hI hcov hs _ _) (sccIs_cls hs) (sccIs_code hs) hsoft' hfunc (rkOf_le L.code func) c0 [] hc hco
  have hfm : func ∈ tapKeys scc :=
    (mem_tapKeys scc func).mpr ((has_iff scc func).mp ((hscc func).mpr ⟨CReach.refl _, CReach.refl _⟩))
  have ef : sccX fS L sccs scc func = tapKeys scc := by simp [sccX, hfm]
  refine ⟨fuel, r, hn, fun x hx => hmem x (by rw [ef]; exact hx), fun k => ?_⟩
  unfold ordX tab0X
  rw [e]
  exact hr k

/-- **The driver of `+compile-scc` returns, and past a bound its result does not depend on the fuel**; the `nary`
it leaves has strictly normal needs and every member of the SCC. -/
theorem sccRunX_stable {lib : Lib} {fS : SccFuel M} (hfS : SccFuelOK fS) {L : LongB M} {j : JX M R}
    (hI : InvB lib L) (hcov : CallsCover L.code) (hin : CallsIn L.code) (hfl : FlagsOK L.code j.flags)
    {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit} {func : Bell} {nm : Nomm}
    (hfunc : realOf L.code func = some nm) (hS : SccsOK L.code sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    (hsoft : ∀ b, (∃ m, realOf L.code b = some m) → SoftRet (tabX0 fS L j sccs scc) (sccX fS L sccs scc b))
    {inl : M Bell Nomm} (hinl : InlInv L j inl) (c0 : Drv.Cache) (hc : NaryOK c0.nary) (hco : Drv.CacheOK c0) :
    ∃ fuel u, NaryOK u.1.nary ∧ (∀ x, x ∈ tapKeys scc → (Drv.get u.1.nary x).isSome = true) ∧
      ∀ k, sccRunX fS L j sccs scc inl func c0 (fuel + k) = some u := by
  obtain ⟨N0, r, hn, hmem, hr⟩ := sccRunP_parts hfS hI hcov hin hfl hfunc hS hscc hsoft hinl c0 hc hco
  obtain ⟨N, keep, hroots, hd⟩ := demandScc_stable (roots := tapKeys scc) hr
  refine ⟨N, _, naryOK_prune keep hn, fun x hx => ?_, hd⟩
  show (Drv.get (pruneC c0 r.1 keep).nary x).isSome = true
  rw [pruneC_get_keep (hroots x hx)]
  exact hmem x hx

/-- The fuel `n` of the sweeps is enough: the driver returns at `n`, and more fuel changes nothing. -/
def SccFuelC (fS : SccFuel M) (L : LongB M) (j : JX M R) (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit)
    (inl : M Bell Nomm) (func : Bell) (c0 : Drv.Cache) (n : Nat) : Prop :=
  (sccRunX fS L j sccs scc inl func c0 n).isSome = true ∧
    ∀ k, sccRunX fS L j sccs scc inl func c0 (n + k) = sccRunX fS L j sccs scc inl func c0 n

/-- **The fuel of the sweeps of the driver, for `+compile-scc`**: one that is enough (`SccFuelC`), when there is
one. -/
noncomputable def sccCFuelX (fS : SccFuel M) : UnaFuel M R := fun func scc L j c =>
  fuelOf (SccFuelC fS L j c.sccs scc c.rest.inl func ⟨Treap.tap c.nary, Treap.tap c.rest.sure⟩)

/-- **`+compile-scc` of the instance returns** on a state of the scan, at the class `scc` of a bell `b` with code,
at the fuel `sccCFuelX`: `b` has a straight in the map it hands back; the `nary.cache` it leaves has strictly
normal needs, the `inl.cache` it leaves satisfies `InlInv`; it does not write `sccs.cache` nor `mono.cache`. -/
theorem sccArmX_spec {lib : Lib} {fS : SccFuel M} (hfS : SccFuelOK fS) {L : LongB M} {j : JX M R}
    (hI : InvB lib L) (hcov : CallsCover L.code) (hin : CallsIn L.code) (hfl : FlagsOK L.code j.flags)
    {scc : M Bell Unit} {b : Bell} {nm : Nomm} (hb : realOf L.code b = some nm)
    (c : PokeM.Cache M TM (CRX M)) (hS : SccsOK L.code c.sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code b x ∧ CReach L.code x b)
    (hsoft : ∀ b, (∃ m, realOf L.code b = some m) → SoftRet (tabX0 fS L j c.sccs scc) (sccX fS L c.sccs scc b))
    (hinl : InlInv L j c.rest.inl) (hc : NaryOK (Treap.tap c.nary))
    (hco : Drv.CacheOK ⟨Treap.tap c.nary, Treap.tap c.rest.sure⟩) (h : H) :
    ∃ u, sccArmX fS (sccCFuelX fS) scc L j h c = some u ∧ NaryOK (Treap.tap u.2.nary) ∧
      InlInv L j u.2.rest.inl ∧ u.2.sccs = c.sccs ∧ u.2.mono = c.mono ∧ ∃ s, Treap.get u.1 b = some s := by
  have hbm : b ∈ tapKeys scc :=
    (mem_tapKeys scc b).mpr ((has_iff scc b).mp ((hscc b).mpr ⟨CReach.refl _, CReach.refl _⟩))
  cases htk : tapKeys scc with
  | nil =>
    rw [htk] at hbm
    cases hbm
  | cons func rest =>
    have hh : (tapKeys scc).head? = some func := by
      rw [htk]
      rfl
    have hfm : func ∈ tapKeys scc := by
      rw [htk]
      exact List.mem_cons_self ..
    obtain ⟨hf1, hf2⟩ := (hscc func).mp ((has_iff scc func).mpr ((mem_tapKeys scc func).mp hfm))
    have hscc' : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func := fun x => by
      rw [hscc x]
      exact ⟨fun h => ⟨hf2.trans h.1, h.2.trans hf1⟩, fun h => ⟨hf1.trans h.1, h.2.trans hf2⟩⟩
    have hs := sccX_is hfS hS hin hscc
    have ef : sccX fS L c.sccs scc b = tapKeys scc := by simp [sccX, hbm]
    obtain ⟨nf, hfunc⟩ := sccIs_code hs b ⟨nm, hb⟩ func (by rw [ef]; exact hfm)
    obtain ⟨fuel, u, hn, hmem, hrun⟩ := sccRunX_stable hfS hI hcov hin hfl hfunc hS hscc' hsoft hinl
      ⟨Treap.tap c.nary, Treap.tap c.rest.sure⟩ hc hco
    have hP : ∃ n, SccFuelC fS L j c.sccs scc c.rest.inl func ⟨Treap.tap c.nary, Treap.tap c.rest.sure⟩ n :=
      ⟨fuel + 0, by rw [hrun 0]; rfl, fun k => by rw [Nat.add_assoc, hrun, hrun]⟩
    have hsp := fuelOf_spec hP
    have hu : sccRunX fS L j c.sccs scc c.rest.inl func ⟨Treap.tap c.nary, Treap.tap c.rest.sure⟩
        (fuelOf (SccFuelC fS L j c.sccs scc c.rest.inl func ⟨Treap.tap c.nary, Treap.tap c.rest.sure⟩)) =
          some u := by
      rw [← hsp.2 fuel, Nat.add_comm]
      exact hrun _
    obtain ⟨s, hs'⟩ := Option.isSome_iff_exists.mp (hmem b hbm)
    unfold sccArmX sccCFuelX
    simp only [hh, hu, Option.map_some]
    exact ⟨_, rfl, naryOK_write hc hn, inlInv_write hinl (sccX_sccT hfS hS hin hscc') _ _ _, rfl, rfl, s,
      get_foldl_read_some _ _ _ _ _ (Or.inl hbm) hs'⟩

end Formalization.SkaModel.Total
