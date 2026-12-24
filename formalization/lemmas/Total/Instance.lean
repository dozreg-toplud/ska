import lemmas.Total.ScanFlags
import lemmas.Total.UnaryStable
import lemmas.Total.Glue
import lemmas.Ska.TarjanSccOfSem
import lemmas.Ska.PokeAna

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The two instances: `+scc-of` and `+compile-unary` in the poke model (track TOT, run fifteen, task 4)

`fullAnswers_of_parts` (`Glue.lean`) gives `FullAnswers (pokeS A) InvC` from `SccAnswers` and `UnaryAnswers`, two
statements on the arms `A.sccOf` and `A.compileUnary` of the poke model.  This file gives the two arms:

* **`sccArm`**: `+scc-of` (Hoon 3265 to 3288).  A hit of `sccs` is handed back; a miss is `scoMiss`
  (`lemmas/Ska/TarjanSccOf.lean`, the model over nouns that the old layer linked) on the nouns of `calls.long-ska`
  and `sccs.cache`, built from the treaps of the state by the model's own `+put:by` and `+put:in` (`jugN`,
  `setN`), at the fuel `scoFuel`, and decoded (`decSet`, `decJug`).  `sccArm_ret`: it returns, on every state:
  the nouns are maps of sets by construction (`scoOK_enc`), so `scoMiss_total` applies.
* **`unaryArm`**: `+compile-unary` (Hoon 3416): `Drv.compileAll` on `planU`, then `Drv.compileUnary`, on the
  table read off the state (`tabOf`: `scanTab` with the flags `flagOf`, the model of `+inlined`, the DFS postorder
  of `order`), from the `nary.cache` and `sure.cache` of the state.  `unaryArm_ret`: it returns at every bell
  with code, from `compileUnaryScan_ret` with (T-FLAG), (T-RANK), (S-CLASS), (T-SCC-CODE) discharged
  (`scan_flag`, `askRank_scan`, `sccIs_cls`, `sccIs_code`).

WHAT THE INSTANCE DOES NOT FOLLOW IN THE HOON, each a statement for the linking:

1. `unaryArm` takes the SCC of every bell from the table (`sccF`: the bells that reach each other in `calls`),
   NOT from its argument `scc` nor from `sccs.cache`.  The Hoon passes the set that `+scc-of` gave and asks
   `+scc-of` again for every callee it compiles on demand.  The two agree when `sccs.cache` holds classes of the
   table and its keys are closed under `calls` (`scoMiss_spec` then gives the class); that invariant of
   `sccs.cache` is not stated here, and its stability across pokes needs "every member of `calls` has code".
2. The fuels (`rkOf` for `+inlined` and the plan, `fuelOf` for the driver) are chosen, not computed.
3. The list `planU` in place of the compile on demand (run fourteen, 17.2: the Hoon's cache is the model's
   restricted to the bells asked).
4. The flags are read as a function of the table (`flagOf`, `ScanFlags.lean`), the Hoon reads `code.long-ska`.

**`fullAnswers_inst`**: `FullAnswers (pokeS (armsOf ..)) (InvC lib regOf RG)`, under the scan premises
`env.he = heSock`, `FastOK env RG`, and (SOFT-RET) (`SoftRetAll`).  `InvC` is the invariant it needs of the state.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {J H CR R : Type}

/-! ## The nouns of `calls` and `sccs` -/

/-- The set noun of a list of bells: `+put:in` from `~`. -/
def setN (l : List Bell) : Noun := (scoSetN (l.map Bell.toNoun)).getD (A 0)

theorem setN_isSet (l : List Bell) : IsSet mugF (setN l) := by
  obtain ⟨S, h, hs, -⟩ := scoSetN_spec (l.map Bell.toNoun)
  simp [setN, h, hs]

/-- `+put:by` of a list of pairs into a map noun. -/
def jugFold (l : List (Noun × Noun)) (acc : Noun) : Option Noun := l.foldlM (fun a p => putF mugF p.1 p.2 a) acc

theorem jugFold_ok : ∀ (l : List (Noun × Noun)) (acc : Noun), IsMap mugF acc → (∀ p ∈ l, IsSet mugF p.2) →
    (∀ k v, Get acc k v → IsSet mugF v) →
    ∃ out, jugFold l acc = some out ∧ IsMap mugF out ∧ ∀ k v, Get out k v → IsSet mugF v
  | [], acc, h, _, hv => ⟨acc, rfl, h, hv⟩
  | p :: l, acc, h, hl, hv => by
    obtain ⟨o, ho, hom, hog⟩ := putF_spec mugF acc p.1 p.2 h
    obtain ⟨out, h1, h2, h3⟩ := jugFold_ok l o hom (fun q hq => hl q (List.mem_cons_of_mem _ hq)) (fun k v hg => by
      rcases (hog k v).mp hg with ⟨-, rfl⟩ | ⟨-, hg'⟩
      · exact hl p List.mem_cons_self
      · exact hv k v hg')
    refine ⟨out, ?_, h2, h3⟩
    unfold jugFold at h1 ⊢
    simp [List.foldlM_cons, ho, h1]

/-- The jug noun (a map of sets) of a list of bells with their lists. -/
def jugN (l : List (Bell × List Bell)) : Noun :=
  (jugFold (l.map fun p => (p.1.toNoun, setN p.2)) (A 0)).getD (A 0)

theorem jugN_ok (l : List (Bell × List Bell)) : IsMap mugF (jugN l) ∧ ∀ k v, Get (jugN l) k v → IsSet mugF v := by
  obtain ⟨out, h1, h2, h3⟩ := jugFold_ok (l.map fun p => (p.1.toNoun, setN p.2)) (A 0) IsMap.nil
    (fun p hp => by obtain ⟨q, -, rfl⟩ := List.mem_map.mp hp; exact setN_isSet q.2) (fun k v h => absurd h Get_atom)
  simp only [jugN, h1, Option.getD_some]
  exact ⟨h2, h3⟩

/-- The noun of `calls.long-ska`, from the entries of the code table. -/
def callsN (code : M Bell (VarEntry M)) : Noun :=
  jugN ((Treap.tap code).map fun p => (p.1, (Treap.tap p.2.calls).map Prod.fst))

/-- The noun of `sccs.cache`. -/
def sccsN (sccs : M Bell (M Bell Unit)) : Noun :=
  jugN ((Treap.tap sccs).map fun p => (p.1, (Treap.tap p.2).map Prod.fst))

/-- The two nouns are maps of sets: the hypothesis of `scoMiss_total` and `scoMiss_spec`. -/
theorem scoOK_enc (code : M Bell (VarEntry M)) (sccs : M Bell (M Bell Unit)) : ScoOK (callsN code) (sccsN sccs) :=
  ⟨(jugN_ok _).1, (jugN_ok _).2, (jugN_ok _).1⟩

/-- A set noun as a set of bells. -/
def decSet (S : Noun) : M Bell Unit := Treap.silt ((preorder S).filterMap Bell.ofNoun?)

/-- A jug noun as a map of sets of bells. -/
def decJug (SC : Noun) : M Bell (M Bell Unit) :=
  (preorder SC).foldl (fun acc n => match n with
    | Noun.cell k v => match Bell.ofNoun? k with
      | some b => Treap.put acc b (decSet v)
      | none => acc
    | Noun.atom _ => acc) Treap.empty

/-! ## `+scc-of` -/

/-- **`+scc-of`** (Hoon 3265 to 3288): the set found before, or `scoMiss` on the nouns of `calls` and `sccs`. -/
noncomputable def sccArm (b : Bell) (L : LongB M) (sccs : M Bell (M Bell Unit)) :
    Option (M Bell Unit × M Bell (M Bell Unit)) :=
  match Treap.get sccs b with
  | some s => some (s, sccs)
  | none =>
    (scoMiss b.toNoun (callsN L.code) (sccsN sccs) (scoFuel (callsN L.code) (sccsN sccs) b.toNoun)).bind fun r =>
      match r with
      | Noun.cell S SC' => some (decSet S, decJug SC')
      | Noun.atom _ => none

/-- **`+scc-of` returns**, at every bell and on every state. -/
theorem sccArm_ret (b : Bell) (L : LongB M) (sccs : M Bell (M Bell Unit)) : ∃ q, sccArm b L sccs = some q := by
  unfold sccArm
  cases hg : Treap.get sccs b with
  | some s => exact ⟨_, rfl⟩
  | none =>
    obtain ⟨r, hr⟩ := scoMiss_total (B := b.toNoun) (scoOK_enc L.code sccs)
    obtain ⟨S, SC', rfl, -⟩ := scoMiss_spec (scoOK_enc L.code sccs) hr
    rw [hr]
    exact ⟨_, rfl⟩

/-! ## The SCCs of the table -/

open Classical in
/-- **The SCC of a bell, read off the table**: the bells of the table that it reaches and that reach it (itself
alone when it has no entry). -/
noncomputable def sccF (code : M Bell (VarEntry M)) (b : Bell) : List Bell :=
  if (Treap.get code b).isSome then
    ((Treap.tap code).map Prod.fst).filter fun x => decide (CReach code b x ∧ CReach code x b)
  else [b]

theorem mem_keys (code : M Bell (VarEntry M)) (x : Bell) :
    x ∈ (Treap.tap code).map Prod.fst ↔ ∃ e, Treap.get code x = some e := by
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    exact ⟨p.2, (Treap.mem_tap code p.1 p.2).mp hp⟩
  · rintro ⟨e, he⟩
    exact List.mem_map.mpr ⟨(x, e), (Treap.mem_tap code x e).mpr he, rfl⟩

theorem sccF_is (code : M Bell (VarEntry M)) : SccIs code (sccF code) := by
  classical
  have h1 : ∀ b x, x ∈ sccF code b ↔ CReach code b x ∧ CReach code x b := by
    intro b x
    unfold sccF
    cases hb : Treap.get code b with
    | some e =>
      simp only [Option.isSome_some, if_true, List.mem_filter, decide_eq_true_eq]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨(mem_keys code x).mpr ?_, h⟩
        by_cases e' : x = b
        · subst e'; exact ⟨e, hb⟩
        · exact h.2.code_of_ne e'
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, if_false, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨CReach.refl _, CReach.refl _⟩
      · intro h
        by_cases e' : b = x
        · exact e'.symm
        · obtain ⟨e, he⟩ := h.1.code_of_ne e'
          rw [hb] at he; cases he
  refine ⟨h1, fun b k hbk hkb => ?_⟩
  by_cases e : b = k
  · subst e; rfl
  · obtain ⟨eb, heb⟩ := hbk.code_of_ne e
    obtain ⟨ek, hek⟩ := hkb.code_of_ne (fun x => e x.symm)
    unfold sccF
    simp only [heb, hek, Option.isSome_some, if_true]
    apply List.filter_congr
    intro x _
    apply decide_eq_decide.mpr
    exact ⟨fun h => ⟨hbk.trans h.1, h.2.trans hkb⟩, fun h => ⟨hkb.trans h.1, h.2.trans hbk⟩⟩

/-! ## `+compile-unary` -/

open Classical in
/-- A fuel at which `P` holds, when there is one. -/
noncomputable def fuelOf (P : Nat → Prop) : Nat := if h : ∃ n, P n then Classical.choose h else 0

theorem fuelOf_spec {P : Nat → Prop} (h : ∃ n, P n) : P (fuelOf P) := by
  unfold fuelOf
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- **The table of the driver, read off the state**: the code and `calls` of `long-ska` (`scanTab`, no hot jet),
the flags of the SCC loop (`flagOf`), `call.cole.jets` as `coleOf` reads it, the model of `+inlined` and the DFS
postorder of the members. -/
noncomputable def tabOf (coleOf : J → Bell → Option Noun) (L : LongB M) (j : J) : Drv.Tab :=
  withInl (scanTab L (flagOf L.code (sccF L.code)) (coleOf j))
    (sccOrd (scanTab L (flagOf L.code (sccF L.code)) (coleOf j)) (sccF L.code)) (rkOf L.code)

/-- The SCC and the order of a bell, as the driver takes them. -/
noncomputable def sccOf (coleOf : J → Bell → Option Noun) (L : LongB M) (j : J) : Bell → List Bell × List Bell :=
  sccOrd (scanTab L (flagOf L.code (sccF L.code)) (coleOf j)) (sccF L.code)

/-- The driver at the fuel `n`: the plan, then `+compile-unary` of `func`. -/
noncomputable def unaryRun (coleOf : J → Bell → Option Noun) (L : LongB M) (j : J) (func : Bell) (c : Drv.Cache)
    (n : Nat) : Option (Straight TM × Drv.Cache × List Drv.Ev) :=
  (Drv.compileAll (tabOf coleOf L j) n (planU (tabOf coleOf L j) (sccOf coleOf L j) (rkOf L.code func) func) c
    []).bind fun r =>
    Drv.compileUnary (tabOf coleOf L j) n (sccF L.code func) (sccOf coleOf L j func).2 func r.1 r.2

/-- **The fuel `n` is enough**: the driver returns at `n`, and more fuel changes nothing. -/
def UnaryFuel (coleOf : J → Bell → Option Noun) (L : LongB M) (j : J) (func : Bell) (c : Drv.Cache) (n : Nat) : Prop :=
  (unaryRun coleOf L j func c n).isSome = true ∧ ∀ k, unaryRun coleOf L j func c (n + k) = unaryRun coleOf L j func c n

/-- **`+compile-unary`** (Hoon 3416) in the poke model: the driver on the table of the state, from `nary.cache`
and `sure.cache` (`sureOf` reads it out of the rest of the cache, `setSure` writes it back), at a fuel that is
enough (`UnaryFuel`).  The straight by subject, the straights of the SCC, the cache with what was compiled. -/
noncomputable def unaryArm (coleOf : J → Bell → Option Noun) (sureOf : CR → Drv.Tbl NeedOrd)
    (setSure : CR → Drv.Tbl NeedOrd → CR) :
    Bell → M Bell Unit → LongB M → J → H → PokeM.Cache M TM CR →
      Option ((Straight TM × M Bell (Straight TM)) × PokeM.Cache M TM CR) :=
  fun func _ L j _ c =>
    let c0 : Drv.Cache := ⟨Treap.tap c.nary, sureOf c.rest⟩
    (unaryRun coleOf L j func c0 (fuelOf (UnaryFuel coleOf L j func c0))).map fun u =>
      ((u.1, (sccF L.code func).foldl (fun acc b => match Drv.get u.2.1.nary b with
          | some s => Treap.put acc b s
          | none => acc) Treap.empty),
        { c with nary := u.2.1.nary.foldr (fun p acc => Treap.put acc p.1 p.2) c.nary
                 rest := setSure c.rest u.2.1.sure })

/-- **The driver at the fuel of `unaryArm`**: it returns, and the `nary` cache it leaves has strictly normal
needs. -/
theorem unaryRun_stable {lib : Lib} {L : LongB M} (hI : InvB lib L) (hcov : CallsCover L.code)
    (coleOf : J → Bell → Option Noun) (j : J)
    (hsoft : ∀ b, (∃ m, realOf L.code b = some m) → SoftRet (tabOf coleOf L j) (sccF L.code b))
    {func : Bell} {nm : Nomm} (hfunc : realOf L.code func = some nm)
    (c0 : Drv.Cache) (hc : NaryOK c0.nary) (hco : Drv.CacheOK c0) :
    ∃ u, NaryOK u.2.1.nary ∧
      unaryRun coleOf L j func c0 (fuelOf (UnaryFuel coleOf L j func c0)) = some u := by
  have hs := sccF_is L.code
  obtain ⟨fuel, r, u, hn, hr⟩ := compileUnaryScan_stable hI hcov (fl := flagOf L.code (sccF L.code))
    (cole := coleOf j) (scc := sccF L.code) (rk := rkOf L.code) (scan_flag hI hcov hs) (askRank_scan hI hcov hs _ _)
    (sccIs_cls hs) (sccIs_code hs) hsoft hfunc (Nat.le_refl _) c0 [] hc hco
  have hrun : ∀ k, unaryRun coleOf L j func c0 (fuel + k) = some u := fun k => by
    unfold unaryRun
    have e1 : Drv.compileAll (tabOf coleOf L j) (fuel + k)
        (planU (tabOf coleOf L j) (sccOf coleOf L j) (rkOf L.code func) func) c0 [] = some r := (hr k).1
    rw [e1]
    exact (hr k).2
  have hP : ∃ n, UnaryFuel coleOf L j func c0 n :=
    ⟨fuel + 0, by rw [hrun 0]; rfl, fun k => by rw [Nat.add_assoc, hrun, hrun]⟩
  have hsp := fuelOf_spec hP
  refine ⟨u, hn, ?_⟩
  rw [← hsp.2 fuel, Nat.add_comm]
  exact hrun _

/-- **`+compile-unary` returns** at every bell of the code table of a state of the scan, from `InvB`,
(CALLS-COVER), (SOFT-RET) and strictly normal needs in `nary.cache`. -/
theorem unaryArm_ret {lib : Lib} {L : LongB M} (hI : InvB lib L) (hcov : CallsCover L.code)
    (coleOf : J → Bell → Option Noun) (sureOf : CR → Drv.Tbl NeedOrd) (setSure : CR → Drv.Tbl NeedOrd → CR)
    (j : J) (h : H)
    (hsoft : ∀ b, (∃ m, realOf L.code b = some m) → SoftRet (tabOf coleOf L j) (sccF L.code b))
    {func : Bell} {nm : Nomm} (hfunc : realOf L.code func = some nm) (scc : M Bell Unit)
    (c : PokeM.Cache M TM CR) (hc : NaryOK (Treap.tap c.nary))
    (hco : Drv.CacheOK ⟨Treap.tap c.nary, sureOf c.rest⟩) :
    ∃ u, unaryArm coleOf sureOf setSure func scc L j h c = some u := by
  obtain ⟨u, -, hu⟩ := unaryRun_stable hI hcov coleOf j hsoft hfunc ⟨Treap.tap c.nary, sureOf c.rest⟩ hc hco
  unfold unaryArm
  simp only [hu, Option.map_some]
  exact ⟨_, rfl⟩

/-! ## The write-back keeps `NaryOK` -/

theorem get_foldr_put {α : Type} (m : M Bell α) : ∀ (l : Drv.Tbl α) (k : Bell),
    Treap.get (l.foldr (fun p acc => Treap.put acc p.1 p.2) m) k = (Drv.get l k).or (Treap.get m k)
  | [], _ => rfl
  | (k0, v) :: l, k => by
    simp only [List.foldr_cons, Treap.get_put, Drv.get]
    by_cases e : k = k0
    · subst e
      simp
    · have e' : ¬ k0 = k := fun h => e h.symm
      simp only [if_neg e, if_neg e']
      exact get_foldr_put m l k

theorem tbl_get_mem {α : Type} : ∀ (l : Drv.Tbl α) (k : Bell) (v : α), Drv.get l k = some v → (k, v) ∈ l
  | [], _, _, h => by cases h
  | (k0, v0) :: l, k, v, h => by
    simp only [Drv.get] at h
    by_cases e : k0 = k
    · rw [if_pos e] at h
      cases h
      subst e
      exact List.mem_cons_self ..
    · rw [if_neg e] at h
      exact List.mem_cons_of_mem _ (tbl_get_mem l k v h)

theorem tbl_get_of_mem {α : Type} : ∀ (l : Drv.Tbl α) (k : Bell) (v : α), (k, v) ∈ l →
    (∀ v', (k, v') ∈ l → v' = v) → Drv.get l k = some v
  | [], _, _, h, _ => by cases h
  | (k0, v0) :: l, k, v, h, hu => by
    simp only [Drv.get]
    by_cases e : k0 = k
    · subst e
      rw [if_pos rfl, hu v0 (List.mem_cons_self ..)]
    · rw [if_neg e]
      rcases List.mem_cons.mp h with h | h
      · cases h
        exact absurd rfl e
      · exact tbl_get_of_mem l k v h (fun v' hv' => hu v' (List.mem_cons_of_mem _ hv'))

/-- **The write-back of the driver's `nary` into the treap of the state keeps `NaryOK`.** -/
theorem naryOK_write {m : M Bell (Straight TM)} {l : Drv.Tbl (Straight TM)} (hm : NaryOK (Treap.tap m))
    (hl : NaryOK l) : NaryOK (Treap.tap (l.foldr (fun p acc => Treap.put acc p.1 p.2) m)) := by
  intro k s hk
  have h1 := (Treap.mem_tap _ k s).mp (tbl_get_mem _ k s hk)
  rw [get_foldr_put] at h1
  cases hg : Drv.get l k with
  | some v =>
    rw [hg] at h1
    cases h1
    exact hl k _ hg
  | none =>
    rw [hg] at h1
    have h2 : Treap.get m k = some s := h1
    exact hm k s (tbl_get_of_mem _ k s ((Treap.mem_tap m k s).mpr h2) (fun v' hv' => by
      have h3 := (Treap.mem_tap m k v').mp hv'
      rw [h2] at h3
      cases h3
      rfl))

/-- **`+compile-unary` keeps `NaryOK` of `nary.cache`**: the clause `nary` of `InvC`, kept by the compile. -/
theorem unaryArm_nary {lib : Lib} {L : LongB M} (hI : InvB lib L) (hcov : CallsCover L.code)
    (coleOf : J → Bell → Option Noun) (sureOf : CR → Drv.Tbl NeedOrd) (setSure : CR → Drv.Tbl NeedOrd → CR)
    (j : J) (h : H)
    (hsoft : ∀ b, (∃ m, realOf L.code b = some m) → SoftRet (tabOf coleOf L j) (sccF L.code b))
    {func : Bell} {nm : Nomm} (hfunc : realOf L.code func = some nm) (scc : M Bell Unit)
    (c : PokeM.Cache M TM CR) (hc : NaryOK (Treap.tap c.nary))
    (hco : Drv.CacheOK ⟨Treap.tap c.nary, sureOf c.rest⟩)
    {out : (Straight TM × M Bell (Straight TM)) × PokeM.Cache M TM CR}
    (hout : unaryArm coleOf sureOf setSure func scc L j h c = some out) : NaryOK (Treap.tap out.2.nary) := by
  obtain ⟨u, hn, hu⟩ := unaryRun_stable hI hcov coleOf j hsoft hfunc ⟨Treap.tap c.nary, sureOf c.rest⟩ hc hco
  unfold unaryArm at hout
  simp only [hu, Option.map_some, Option.some.injEq] at hout
  subst hout
  exact naryOK_write hc hn

/-! ## The arms, the invariant, `FullAnswers` -/

/-- **The arms of the poke model**: the scan `anaArm` at the fuels `anaFuel`, `bakeFuel`; `+scc-of` is `sccArm`;
`+compile-unary` is `unaryArm`; the other arms (`jetRoot`, `compileScc`, `optimize`, `jetsPoke`, `fastPoke`) are
those of `A0`. -/
noncomputable def armsOf (A0 : Arms M TM J H CR) (env : Env R)
    (jet : H → J → (Bell → Option Datum) → R → Bell → Bool) (fold frozen : Bool) (regOf : J → R)
    (jetsOf : J → R → J) (newOf : R → Noun) (coleOf : J → Bell → Option Noun) (sureOf : CR → Drv.Tbl NeedOrd)
    (setSure : CR → Drv.Tbl NeedOrd → CR) : Arms M TM J H CR :=
  { A0 with
    skaPoke := anaArm env jet fold frozen (anaFuel env regOf) bakeFuel regOf jetsOf newOf
    sccOf := sccArm
    compileUnary := unaryArm coleOf sureOf setSure }

/-- **The invariant that `FullAnswers` needs of the state**, clause by clause.

* `scan` (`ScanInv`): `InvB` of `long-ska` (holds of the empty state: `InvB.init`; kept by the scan:
  `skaPokeB_sound`; the compile does not write `long-ska`), a memo with no callees (`MemoNoCallees`: holds of the
  empty memo; kept by the scan: OPEN on this head, the old `lemmas/Glue` proof does not build), registrations in
  `RG` (kept by the scan: `FastOK`, a premise on `Env`).
* `cover` (CALLS-COVER): holds of the empty table (`callsCover_empty`); kept by the scan (`skaPokeB_cover`); the
  compile does not write `long-ska`.
* `nary`: the needs of `nary.cache` are strictly normal (`NaryOK`): holds of the empty cache; the scan does not
  write the cache; kept by the compile: `unaryArm_nary` (the driver leaves `NaryOK`, `compileUnaryScan_stable`; the
  write-back into the treap keeps it, `naryOK_write`).

`fullKeeps_inst`: a `%full` poke keeps `InvB`, (CALLS-COVER) and `nary`.  NOT in it: `MemoNoCallees` and `RG`. -/
structure InvC (lib : Lib) (regOf : J → R) (RG : R → Prop) (st : CSt M TM J H CR) : Prop where
  scan : ScanInv lib regOf RG st
  cover : CallsCover st.long.code
  nary : NaryOK (Treap.tap st.cache.nary)

/-- **(SOFT-RET) at every table of the scan** (the other track's debt): the return of `+soft-done` at every
`%done` compile of a member, for every SCC of a bell with code. -/
def SoftRetAll (M : Type → Type → Type) [Treap M] (lib : Lib) (coleOf : J → Bell → Option Noun) : Prop :=
  ∀ (L : LongB M) (j : J), InvB lib L → CallsCover L.code → ∀ b, (∃ m, realOf L.code b = some m) →
    SoftRet (tabOf coleOf L j) (sccF L.code b)

/-- **Every `%full` poke returns**, on the poke model with the scan `anaArm`, `+scc-of` = `sccArm` and
`+compile-unary` = `unaryArm`, from every state where `InvC` holds.  Premises: the two on `Env` (`env.he =
heSock`, `FastOK env RG`) and (SOFT-RET). -/
theorem fullAnswers_inst (A0 : Arms M TM J H CR) {lib : Lib} {env : Env R}
    {jet : H → J → (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool} {regOf : J → R}
    {jetsOf : J → R → J} {newOf : R → Noun} {RG : R → Prop} (coleOf : J → Bell → Option Noun)
    (sureOf : CR → Drv.Tbl NeedOrd) (setSure : CR → Drv.Tbl NeedOrd → CR)
    (hhe : env.he = Compiler.heSock) (hfast : FastOK env RG) (hsoft : SoftRetAll M lib coleOf)
    (hcok : ∀ st, InvC (M := M) (H := H) (CR := CR) lib regOf RG st →
      Drv.CacheOK ⟨Treap.tap st.cache.nary, sureOf st.cache.rest⟩) :
    FullAnswers (pokeS (armsOf A0 env jet fold frozen regOf jetsOf newOf coleOf sureOf setSure))
      (InvC (M := M) (H := H) (CR := CR) lib regOf RG) := by
  refine fullAnswers_of_parts _ rfl hhe hfast (fun st h => h.scan) ?_ ?_
  · intro st s f r _ _ _
    exact sccArm_ret r.1 r.2.1 st.cache.sccs
  · intro st s f r q hI hk _ _ _
    have hk' : anaArm env jet fold frozen (anaFuel env regOf) bakeFuel regOf jetsOf newOf s f st.long st.jets
        st.hot = some r := hk
    simp only [anaArm, Option.map_eq_some_iff] at hk'
    obtain ⟨⟨rb, L', reg'⟩, hsk, rfl⟩ := hk'
    have hroot : (Sock.mk Cape.yes s, f).1 ≠ Sock.void := Sock.noConfusion
    obtain ⟨hB, nb, hnb⟩ := skaPokeB_sound env hI.scan.invB (wf_root s) (normSock_yes s) hroot (tidy_root s) hsk
    have hcov := skaPokeB_cover hI.cover hsk
    exact unaryArm_ret hB hcov coleOf sureOf setSure _ st.hot (fun b hb => hsoft L' _ hB hcov b hb) hnb q.1
      { st.cache with sccs := q.2 } hI.nary (hcok st hI)

/-- **A `%full` poke keeps the invariant**, but for two clauses of `ScanInv` (`MemoNoCallees` of the memo, `RG` of
the registrations): `InvB` of `long-ska`, (CALLS-COVER) and `NaryOK` of `nary.cache` hold of the state it leaves. -/
theorem fullKeeps_inst (A0 : Arms M TM J H CR) {lib : Lib} {env : Env R}
    {jet : H → J → (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool} {regOf : J → R}
    {jetsOf : J → R → J} {newOf : R → Noun} {RG : R → Prop} (coleOf : J → Bell → Option Noun)
    (sureOf : CR → Drv.Tbl NeedOrd) (setSure : CR → Drv.Tbl NeedOrd → CR)
    (hsoft : SoftRetAll M lib coleOf) {st : CSt M TM J H CR} {s f : Noun}
    (hI : InvC (M := M) (H := H) (CR := CR) lib regOf RG st)
    (hco : Drv.CacheOK ⟨Treap.tap st.cache.nary, sureOf st.cache.rest⟩) {out : Prod TM} {st' : CSt M TM J H CR}
    (hp : pokeS (armsOf A0 env jet fold frozen regOf jetsOf newOf coleOf sureOf setSure) st (Ovum.full s f)
      = some (out, st')) :
    InvB lib st'.long ∧ CallsCover st'.long.code ∧ NaryOK (Treap.tap st'.cache.nary) := by
  simp only [pokeS] at hp
  obtain ⟨r, hk, hp⟩ := Option.bind_eq_some_iff.mp hp
  have hk' : anaArm env jet fold frozen (anaFuel env regOf) bakeFuel regOf jetsOf newOf s f st.long st.jets
      st.hot = some r := hk
  simp only [anaArm, Option.map_eq_some_iff] at hk'
  obtain ⟨⟨rb, L', reg'⟩, hsk, rfl⟩ := hk'
  have hroot : (Sock.mk Cape.yes s, f).1 ≠ Sock.void := Sock.noConfusion
  obtain ⟨hB, nb, hnb⟩ := skaPokeB_sound env hI.scan.invB (wf_root s) (normSock_yes s) hroot (tidy_root s) hsk
  have hcov := skaPokeB_cover hI.cover hsk
  split at hp
  · cases hp
    exact ⟨hB, hcov, hI.nary⟩
  · obtain ⟨p, hp1, hp2⟩ := Option.map_eq_some_iff.mp hp
    cases hp2
    simp only [compileStep] at hp1
    obtain ⟨q, hq, hp1⟩ := Option.bind_eq_some_iff.mp hp1
    obtain ⟨p0, hp0, hp1⟩ := Option.map_eq_some_iff.mp hp1
    cases hp1
    refine ⟨hB, hcov, ?_⟩
    simp only [if_true] at hp0
    unfold compiledMono at hp0
    split at hp0
    · cases hp0
      exact hI.nary
    · obtain ⟨u, hu, hp0⟩ := Option.map_eq_some_iff.mp hp0
      cases hp0
      have hu' : unaryArm coleOf sureOf setSure rb q.1 L' (jetsOf st.jets reg') st.hot
          ({ st.cache with sccs := q.2 } : PokeM.Cache M TM CR) = some u := hu
      exact unaryArm_nary hB hcov coleOf sureOf setSure (jetsOf st.jets reg') st.hot
        (fun b hb => hsoft L' _ hB hcov b hb) hnb q.1 ({ st.cache with sccs := q.2 } : PokeM.Cache M TM CR)
        hI.nary hco hu'

end Formalization.SkaModel.Total
