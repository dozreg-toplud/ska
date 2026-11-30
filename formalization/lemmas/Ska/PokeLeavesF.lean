import lemmas.Ska.BakeTotal
import lemmas.Ska.FolHalts
import lemmas.Ska.AnaEnds

/-!
# What the poke leaves ask of the analysis (track F, Gaps 16)

* **`poke_bakeTP`**: the field `tp` of `BakeEnvOK` (`PokeBakeOK`) for every
  poke from an `InvB` state: a datum of `dat` is this poke's (tidy by
  `skaPoke_tpni`, its bell's code requirement its own by `skaPoke_dat`) or a
  memo entry (tidy by `MemoTP` of the new memo, stored under its code
  requirement by `LessKeys`).
* **`poke_rootDat`**, **`poke_calls`**: the field `calls`: the root has a
  datum (`pokeMemo_spec`: the root's entry of the pruned graph is a datum of
  the poke), and so does every `%2` info and `%mean` trap of a datum's nomm
  (`annot_siteBells`: `Annot.direct` and, since 2026-11-30, `Annot.mean` give
  the bell a nomm in the ghost table; `CodeMemo` of `InvB.ghost` puts every
  bell of the ghost table in the memo).
* **`pokeBakeOK_of`**: `PokeBakeOK` from `VarsTidy` (the field `vars`, Q's).
* **`cgHalts_of`**: `+ska-callgraph` returns on the root `[&+s f]` of a poke
  from an `InvB` state at registrations in `RG`, from `KruskalBT` and
  `FastOK env RG`.  The memo invariants are `InvB`'s (`MemoWF`, `MemoNorm` of
  the ghost `PokeInv`, `InvB.tp`, `InvB.ni`); the bound `NGood As B` of the
  regions is chosen for the memo's products and the root (`exists_memoG`).
* **`cgHalts_of_rg`**: `CgHalts` at the jets nouns whose registrations are in
  `RG` (`JG := RG ∘ regOf`).  With no condition on the jets noun it would be
  false of `regOfP` and the pill's `+register-fast` (`tools/hoon/cgfalse.hoon`):
  from the registrations `[5 0 0 0 0]` (`regOfP [5 0 0 0 0]`) `+ska-callgraph`
  crashes on `[11 [%fast 1 %bar [0 3] 0] 1 [[0 6] [1 42] 99]]` (the gate reads
  `root` as a map).  So a poke asks `RG` of the registrations of its state:
  `HaltLeaves16.regs` at the reached states (`Glue/Assemble16.lean`).
-/

namespace Formalization
namespace SkaModel

open Nock

namespace Ana

variable {M : Type → Type → Type} [Treap M] {R : Type}

/-! ## One bound for finitely many nouns -/

/-- The atoms of a noun. -/
def nounAtoms : Noun → List Nat
  | Noun.atom k => [k]
  | Noun.cell h t => nounAtoms h ++ nounAtoms t

theorem atomsIn_sub {As Bs : List Nat} (h : ∀ a ∈ As, a ∈ Bs) : ∀ n, AtomsIn As n → AtomsIn Bs n
  | Noun.atom _, ha => h _ ha
  | Noun.cell x y, ha => ⟨atomsIn_sub h x ha.1, atomsIn_sub h y ha.2⟩

theorem atomsIn_self : ∀ n, AtomsIn (nounAtoms n) n
  | Noun.atom k => List.mem_singleton_self k
  | Noun.cell x y => ⟨atomsIn_sub (fun _ ha => List.mem_append_left _ ha) x (atomsIn_self x),
      atomsIn_sub (fun _ ha => List.mem_append_right _ ha) y (atomsIn_self y)⟩

theorem nsize_le_sum : ∀ (l : List Noun) (n : Noun), n ∈ l → nsize n ≤ (l.map nsize).sum
  | [], _, h => absurd h List.not_mem_nil
  | x :: l, n, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp only [List.map_cons, List.sum_cons]; omega
    · have := nsize_le_sum l n h
      simp only [List.map_cons, List.sum_cons]; omega

/-- **Finitely many nouns are good for one bound.** -/
theorem exists_nGood (l : List Noun) : ∃ As B, ∀ n ∈ l, NGood As B n :=
  ⟨l.flatMap nounAtoms, (l.map nsize).sum, fun n hn =>
    ⟨nsize_le_sum l n hn, atomsIn_sub (fun _ ha => List.mem_flatMap.mpr ⟨n, hn, ha⟩) n (atomsIn_self n)⟩⟩

theorem regG_of {G : Noun → Prop} (hG : SubC G) : ∀ (c : Cape) (d : Noun), G d → RegG G c d
  | Cape.yes, _, h => h
  | Cape.no, _, _ => trivial
  | Cape.cell _ _, Noun.atom _, _ => trivial
  | Cape.cell a b, Noun.cell x y, h => ⟨regG_of hG a x (hG x y h).1, regG_of hG b y (hG x y h).2⟩

/-- The data of a sock (`0` for `%void`). -/
def sockData : Sock → Noun
  | Sock.void => A 0
  | Sock.mk _ d => d

theorem sockG_of {G : Noun → Prop} (hG : SubC G) {s : Sock} (h : G (sockData s)) : SockG G s := by
  cases s with
  | void => trivial
  | mk c d => exact regG_of hG c d h

/-- The data of the products of a memo. -/
def memoProds (m : Memo M) : List Noun :=
  (Treap.tap m).flatMap fun p => (Treap.tap p.2).map fun e => sockData e.2.2.prod

/-- **A memo and a whole-subject root have one bound** `NGood As B`. -/
theorem exists_memoG (m : Memo M) (s f : Noun) :
    ∃ As B, MemoG (NGood As B) m ∧ KeyG (NGood As B) (Sock.mk Cape.yes s, f) := by
  obtain ⟨As, B, h⟩ := exists_nGood (s :: f :: memoProds m)
  refine ⟨As, B, fun f' ms s' e h1 h2 => sockG_of (subC_nGood As B) (h _ ?_),
    h f (by simp), h s (by simp), Sock.noConfusion⟩
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨(f', ms),
    (Treap.mem_tap _ _ _).mpr h1, List.mem_map.mpr ⟨(s', e), (Treap.mem_tap _ _ _).mpr h2, rfl⟩⟩))

end Ana

namespace PokeM

open Ana Bake

variable {M : Type → Type → Type} [Treap M] {J H R : Type}

theorem skaPoke_lessKeys {env : Env R} {n : Nat} {root : Ident} {memo memo' : Memo M} {reg reg' : R}
    {pr : Callgraph M} {dats : M Bell (FDatum M)} {rd : FDatum M} (hl : LessKeys memo)
    (hs : skaPoke env n root memo reg = some (pr, dats, memo', rd, reg')) : LessKeys memo' := by
  unfold skaPoke at hs
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
  obtain ⟨_, _, pr', _, _, _, he⟩ := hs
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, -, rfl, -, -⟩ := he
  exact lessKeys_pokeMemo _ hl

/-- **The field `tp` of `BakeEnvOK`** of every poke from an `InvB` state:
every bell with a datum has a tidy code requirement, and its datum a tidy
product with a normal provenance. -/
theorem poke_bakeTP {lib : Lib} {env : Env R} {jet : H → J → (Bell → Option Datum) → R → Bell → Bool}
    {fold frozen : Bool} {s f : Noun} {L : LongB M} {j : J} {hot : H} {n : Nat} {reg : R}
    {pr : Callgraph M} {dats : M Bell (FDatum M)} {memo' : Memo M} {rd : FDatum M} {reg' : R}
    (hI : InvB lib L) (hs : skaPoke env n (Sock.mk Cape.yes s, f) L.memo reg = some (pr, dats, memo', rd, reg')) :
    ∀ b d, (anaEnv jet fold frozen s f L j hot dats memo' rd reg').dat b = some d →
      Tidy b.less ∧ AnnoTP ⟨d.prod, d.map⟩ := by
  obtain ⟨code, hpi, -⟩ := hI.ghost
  have hroot : (Sock.mk Cape.yes s, f).1 ≠ Sock.void := Sock.noConfusion
  obtain ⟨htp, -, hdt⟩ := skaPoke_tpni env hpi.wf hI.tp hI.ni (wf_root s) (tidy_root s) hroot hs
  have hds := Ana.skaPoke_dat env hpi (wf_root s) (normSock_yes s) hroot hs
  have hlk := skaPoke_lessKeys hI.lessKeys hs
  intro b d h
  change pokeDat dats memo' b = some d at h
  unfold pokeDat at h
  split at h
  · rename_i d' hd'
    cases h
    obtain ⟨a, c, e⟩ := hdt b d' hd'
    rw [(hds b d' hd').1]
    exact ⟨a, c, e⟩
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨ent, he, rfl⟩ := h
    unfold gutMi Treap.gut at he
    cases hm : Treap.get memo' b.fol with
    | none => simp [hm, Treap.get_empty] at he
    | some ms =>
      simp only [hm, Option.getD_some] at he
      obtain ⟨a, c, e, -⟩ := htp _ _ _ _ hm he
      rw [← hlk _ _ _ _ hm he]
      exact ⟨a, c, e⟩

/-- **The root of a poke has a datum**: the first half of the field `calls`
of `BakeEnvOK`. -/
theorem poke_rootDat {env : Env R} {jet : H → J → (Bell → Option Datum) → R → Bell → Bool}
    {fold frozen : Bool} {s f : Noun} {L : LongB M} {j : J} {hot : H} {n : Nat} {reg : R}
    {pr : Callgraph M} {dats : M Bell (FDatum M)} {memo' : Memo M} {rd : FDatum M} {reg' : R}
    (hs : skaPoke env n (Sock.mk Cape.yes s, f) L.memo reg = some (pr, dats, memo', rd, reg')) :
    ∃ d, (anaEnv jet fold frozen s f L j hot dats memo' rd reg').dat
      (anaEnv jet fold frozen s f L j hot dats memo' rd reg').root = some d := by
  unfold skaPoke at hs
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
  obtain ⟨⟨g, regG⟩, -, pr', -, rd', hrd, he⟩ := hs
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl, -⟩ := he
  obtain ⟨d0, hd0⟩ := Option.isSome_iff_exists.mp ((pokeMemo_spec pr' L.memo).2.1 _ rd' hrd)
  refine ⟨d0.core, ?_⟩
  change pokeDat (pokeMemo pr' L.memo).1 (pokeMemo pr' L.memo).2 ⟨rd'.less, (Sock.mk Cape.yes s, f).2⟩
    = some d0.core
  simp only [pokeDat, hd0]

/-! ## The field `calls` of `BakeEnvOK` -/

theorem sites_app {X : Bell → Prop} {l1 l2 : List Bell} (h1 : ∀ c ∈ l1, X c) (h2 : ∀ c ∈ l2, X c) :
    ∀ c ∈ l1 ++ l2, X c := fun c hc => (List.mem_append.mp hc).elim (h1 c) (h2 c)

theorem sites_one {X : Bell → Prop} {b : Bell} (h : X b) : ∀ c ∈ [b], X c :=
  fun _ hc => (List.mem_singleton.mp hc) ▸ h

/-- **Every bell a nomm calls has a nomm in the table**: a `%2` info by
`Annot.direct`, a `%mean` trap by `Annot.mean`. -/
theorem annot_siteBells {lib : Lib} {code : Bell → Option Nomm} {P : Noun → Prop} {f : Noun} {n : Nomm}
    (h : Annot lib code P f n) : ∀ c ∈ siteBells n, ∃ nb, code c = some nb := by
  induction h with
  | cons _ _ ih1 ih2 => exact sites_app ih1 ih2
  | n0 => intro c hc; simp [siteBells] at hc
  | n1 => intro c hc; simp [siteBells] at hc
  | indirect _ _ ih1 ih2 =>
    simp only [siteBells, Option.map, Option.toList, List.append_nil]; exact sites_app ih1 ih2
  | direct _ _ hc _ _ ih1 ih2 =>
    simp only [siteBells, Option.map, Option.toList]; exact sites_app (sites_app ih1 ih2) (sites_one ⟨_, hc⟩)
  | inline _ _ _ ih1 ih2 => exact sites_app ih1 ih2
  | n3 _ ih => exact ih
  | n4 _ ih => exact ih
  | n5 _ _ ih1 ih2 => exact sites_app ih1 ih2
  | n6 _ _ _ ih1 ih2 ih3 => exact sites_app (sites_app ih1 ih2) ih3
  | n7 _ _ ih1 ih2 => exact sites_app ih1 ih2
  | n8 _ _ ih1 ih2 => simp only [siteBells, List.append_nil]; exact sites_app ih1 ih2
  | n9 _ _ ih1 ih2 => exact sites_app ih1 ih2
  | n10 _ _ _ ih1 ih2 => exact sites_app ih1 ih2
  | n11s _ ih => exact ih
  | n11d _ _ ih1 ih2 => exact sites_app ih1 ih2
  | n11c _ _ ih1 ih2 => exact sites_app ih1 ih2
  | mean _ _ hb ih1 ih2 => exact sites_app (sites_app ih1 (sites_one hb)) ih2
  | n12 _ _ ih1 ih2 => exact sites_app ih1 ih2
  | bare _ => intro c hc; simp [siteBells] at hc
  | memo _ _ ih => exact ih
  | crash _ => intro c hc; simp [siteBells] at hc
  | fold _ => intro c hc; simp [siteBells] at hc
  | six0 _ _ ih => exact ih
  | six1 _ _ ih => exact ih
  | n8g _ _ _ ih1 ih2 ih3 => exact sites_app (sites_app ih1 ih2) ih3
  | n8l _ _ ih => simp only [siteBells, List.nil_append]; exact ih
  | bareLit _ _ => intro c hc; simp [siteBells] at hc

/-- **The field `calls` of `BakeEnvOK`** of every poke from an `InvB` state:
the root has a datum (`poke_rootDat`), and every bell a datum's nomm calls has
one: it has a nomm in the ghost table after the poke (`annot_siteBells` on
`pokeDat_ok`), so a memo entry (`CodeMemo`, `codeMemo_poke`), and `dat` reads
the poke's datums, then the memo. -/
theorem poke_calls {lib : Lib} {env : Env R} {jet : H → J → (Bell → Option Datum) → R → Bell → Bool}
    {fold frozen : Bool} {s f : Noun} {L : LongB M} {j : J} {hot : H} {n : Nat} {reg : R}
    {pr : Callgraph M} {dats : M Bell (FDatum M)} {memo' : Memo M} {rd : FDatum M} {reg' : R}
    (hI : InvB lib L) (hs : skaPoke env n (Sock.mk Cape.yes s, f) L.memo reg = some (pr, dats, memo', rd, reg')) :
    (∃ d, (anaEnv jet fold frozen s f L j hot dats memo' rd reg').dat
      (anaEnv jet fold frozen s f L j hot dats memo' rd reg').root = some d) ∧
    ∀ b d, (anaEnv jet fold frozen s f L j hot dats memo' rd reg').dat b = some d → ∀ c ∈ siteBells d.nomm,
      ∃ d', (anaEnv jet fold frozen s f L j hot dats memo' rd reg').dat c = some d' := by
  refine ⟨poke_rootDat hs, ?_⟩
  obtain ⟨code, hpi, hcm⟩ := hI.ghost
  have hroot : (Sock.mk Cape.yes s, f).1 ≠ Sock.void := Sock.noConfusion
  obtain ⟨hpi', -⟩ := skaPoke_sound env hpi (wf_root s) (normSock_yes s) hroot hs
  obtain ⟨-, hA⟩ := pokeDat_ok hpi' (skaPoke_lessKeys hI.lessKeys hs)
    (skaPoke_dats env hpi (wf_root s) (normSock_yes s) hroot hs)
  have hcm' := codeMemo_poke hcm hs
  intro b d hb c hc
  change pokeDat dats memo' b = some d at hb
  change ∃ d', pokeDat dats memo' c = some d'
  obtain ⟨nb, hnb⟩ := annot_siteBells (hA b d hb) c hc
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (hcm' c nb hnb)
  unfold pokeDat
  split
  · exact ⟨_, rfl⟩
  · exact ⟨e.2.core, by rw [he]; rfl⟩

/-- **What is left of `PokeBakeOK`**: the field `vars` of `BakeEnvOK` (every
variant `vars` lists has a tidy bell) at every `InvB` state.  Owner: Q (an
`InvB` field kept by the final pass of `+bake-graph`). -/
def VarsTidy (lib : Lib) : Prop :=
  ∀ L : LongB M, InvB lib L → ∀ c v, Treap.has (Treap.gut L.vars c Treap.empty) v = true → Tidy v.less

/-- **`PokeBakeOK` from `VarsTidy`**: `calls` is `poke_calls`, `tp` is
`poke_bakeTP`. -/
theorem pokeBakeOK_of {lib : Lib} {env : Env R} {jet : H → J → (Bell → Option Datum) → R → Bell → Bool}
    {fold frozen : Bool} {fuel : Noun → Noun → LongB M → J → Nat} {regOf : J → R}
    (hv : VarsTidy (M := M) lib) : PokeBakeOK lib env jet fold frozen fuel regOf :=
  fun _ _ L _ _ _ _ _ _ _ hI hp => ⟨poke_calls hI hp, poke_bakeTP hI hp, hv L hI⟩

/-- **`+ska-callgraph` returns on the root of a poke** from an `InvB` state at
registrations in `RG`, from `KruskalBT` and `FastOK env RG`. -/
theorem cgHalts_of (hK : KruskalBT) {lib : Lib} (env : Env R) (hhe : env.he = Compiler.heSock)
    {RG : R → Prop} (hfast : FastOK env RG) (s f : Noun) (L : LongB M) (reg : R) (hI : InvB lib L)
    (hrg : RG reg) : ∃ n g reg', skaCallgraph env n (Sock.mk Cape.yes s, f) L.memo reg = some (g, reg') := by
  obtain ⟨code, hpi, -⟩ := hI.ghost
  obtain ⟨As, B, hmG, hk⟩ := exists_memoG L.memo s f
  obtain ⟨n, ⟨g, reg'⟩, h⟩ := skaCallgraph_returns hK env hpi.wf hI.tp hpi.memoNorm hI.ni hhe hmG hfast
    (Sock.mk Cape.yes s, f) reg hrg hk (wf_root s) (normSock_yes s) (tidy_root s)
  exact ⟨n, g, reg', h⟩

/-- **`CgHalts` at the jets nouns whose registrations are in `RG`.** -/
theorem cgHalts_of_rg (hK : KruskalBT) {lib : Lib} (env : Env R) (hhe : env.he = Compiler.heSock)
    {RG : R → Prop} (hfast : FastOK env RG) (regOf : J → R) :
    CgHalts (M := M) lib env regOf (fun j => RG (regOf j)) :=
  fun s f L j hI _ hj => cgHalts_of hK env hhe hfast s f L (regOf j) hI hj

end PokeM

end SkaModel
end Formalization
