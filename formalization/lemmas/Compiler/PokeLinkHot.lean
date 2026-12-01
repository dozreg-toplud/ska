import lemmas.Compiler.PokeLinkGood8
import lemmas.Ska.IdentCell

/-!
# `PGood9`: `PGood8` with `jets-hot` empty (track P, README Gaps 23)

The only write of `jets-hot.state` in the pill's `+poke` is in the `%jets`
branch (`=/ hot (malt p.ovo)`, then `jets-hot.state hot`).  Since 2026-12-01
`Reach` and `PokeReach` admit no `%jets` poke at all (`Ska.Issued`); the keep
lemmas here are older and wider: they hold of every noun that is not `Hot`,
so also of a `%jets` whose list is not a cell: the
validated ovum is then `[%jets ~]` (`+validate-ovum` crashes on `[%jets 5]`:
`tools/hoon/hotatom.hoon`), so `hot = ~`.  `%full`, `%dire` and `%fast` only
read it, and the pill starts from the bunt.  Checked on the real compiler:
`tools/hoon/hotempty.hoon`, 42 pokes (18 `%full`, 11 `[%jets ~]`, 7 `%dire`,
6 `%fast`): `jets-hot` is `~` after each, a `[%jets ~]` with `pend` empty
returns `[%drop ~]` and the state unchanged, every `[%jets ~]` drops nothing,
and no poke but `%full` changes `memo`, `code`, `calls`, `vars` or `seek`.

* `PGood9 Cls st := PGood8 Cls st ∧ st.hot = A 0`, and since P12 (2026-12-01) the clauses
  `keys` (`KeysValid`: every key of the code table is a bell `+validate-bell` keeps) and
  `cells` (`MemoCells`: every formula of the persistent memo that has an entry is a cell);
  `good9_empty`; `pokeS_full_hot` (the model's `%full` keeps `hot`), **`skaKeysValid`** (was the
  leaf `Glue.SkaKeysValid`: `+ska-poke` keeps both clauses, `skaPokeB_keys` and
  `skaPoke_cells`), **`good9_full_step`**;
* `OtherKeeps9`: `OtherKeeps8` asked at states with `hot = ~`, and keeping it;
* **`pokeReachGood9`**, **`pokeModel_fullReachP13`** (the top of
  `pokeModel_fullReachP12` with `OtherKeeps9`);
* the exports for tracks K and G: **`reach_hotEmpty`** (`st.hot = A 0` at
  every reached state), `reach_ringVals` (every value of `call.cole` is a
  `Ring.toNoun`: the clause `JetsGood` of `PGood`).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Bake SkaModel.PokeF SkaModel.PokeM SkaModel.AnnotSF FinMap

/-- **The keys of the code table are bells `+validate-bell` keeps** (`%kval` of
`tools/hoon/direoff.hoon`): the sock is no `%void` and the formula is a cell. -/
def KeysValid (code : FinMap Bell (VarEntry FinMap)) : Prop :=
  ∀ b e, FinMap.get code b = some e → Bell.ofNoun? b.toNoun = some b

/-- **The invariant**: `PGood8`, `jets-hot` is `~`, the keys of the code table are bells
`+validate-bell` keeps, and the formulas of the persistent memo are cells. -/
structure PGood9 (Cls : Straight (TreapMap mugF) → Prop) (st : PSt) : Prop where
  good8 : PGood8 Cls st
  hot : st.hot = A 0
  keys : KeysValid st.long.code
  cells : MemoCells st.long.memo

theorem good9_empty (Cls : Straight (TreapMap mugF) → Prop) (lib : Lib) : PGood9 Cls emptySt :=
  ⟨good8_empty Cls lib, rfl, fun b e hb => by
      have h0 : FinMap.get (Treap.empty : FinMap Bell (VarEntry FinMap)) b = none := rfl
      exact absurd (h0.symm.trans hb) (by simp),
    fun f ms s ent h _ => by
      have h0 : Treap.get (Treap.empty : Memo FinMap) f = none := Treap.get_empty f
      exact absurd (h0.symm.trans h) (by simp)⟩

section Keep

variable {Ar : Arms FinMap (TreapMap mugF) Noun Noun (Noun × Noun)} {Cls : Straight (TreapMap mugF) → Prop}

/-- The model's `%full` keeps `jets-hot`. -/
theorem pokeS_full_hot {st : PSt} {s f : Noun} {pr : SkaModel.Prod (TreapMap mugF)} {st' : PSt}
    (h : pokeS Ar st (Ovum.full s f) = some (pr, st')) : st'.hot = st.hot := by
  simp only [pokeS] at h
  obtain ⟨r, -, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · cases h; rfl
  · obtain ⟨p, hp, e⟩ := Option.map_eq_some_iff.1 h
    cases e
    unfold compileStep at hp
    obtain ⟨q, -, hp⟩ := Option.bind_eq_some_iff.1 hp
    obtain ⟨p', -, e⟩ := Option.map_eq_some_iff.1 hp
    cases e
    rfl

variable {R : Type} {env : Env R}
  {jet : Noun → Noun → (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool}
  {fuel : Noun → Noun → LongB FinMap → Noun → Nat} {bf : BEnv FinMap → Nat} {regOf : Noun → R}
  {jetsOf : Noun → Noun → R → LongB FinMap → LongB FinMap → Noun} {newOf : R → Noun}

/-- **The model's `+ska-poke` adds only bells `+validate-bell` keeps to the code table, and
keeps the formulas of the memo cells** (was the leaf `Glue.SkaKeysValid`, what was left of
`DireOnKeys`; checked on the real compiler: `%kval` of `tools/hoon/direoff.hoon`,
`tools/hoon/keysvalid.hoon`).  A new key is `[bake fol]` of a bell with a datum: its sock is not
`%void` and its formula has an entry in the new memo (`skaPokeB_keys`); a new formula of the
memo is the formula of an identity of the graph, a cell (`skaPoke_cells`: the root of a `%full`
and the identities of direct calls). -/
theorem skaKeysValid (hA : Ar.skaPoke = anaArmP env jet fold frozen fuel bf regOf jetsOf newOf) {lib : Lib}
    {L : LongB FinMap} (hI : InvB lib L) (hc : MemoCells L.memo) (hv : KeysValid L.code) {s f j hot : Noun}
    {r : Bell × LongB FinMap × Noun × Noun} (e : Ar.skaPoke s f L j hot = some r) :
    MemoCells r.2.1.memo ∧ KeysValid r.2.1.code := by
  rw [hA] at e
  cases f with
  | atom _ => simp [anaArmP] at e
  | cell f1 f2 =>
    simp only [anaArmP, Option.map_eq_some_iff] at e
    obtain ⟨⟨rb, L', reg'⟩, hk, rfl⟩ := e
    have hroot : (Sock.mk Cape.yes s, C f1 f2).1 ≠ Sock.void := Sock.noConfusion
    have hkeys := skaPokeB_keys env hI (wf_root s) (normSock_yes s) hroot hk
    have hcells : MemoCells L'.memo := by
      unfold skaPokeB at hk
      obtain ⟨a, ha, hk'⟩ := Option.bind_eq_some_iff.1 hk
      obtain ⟨bg, -, e'⟩ := Option.map_eq_some_iff.1 hk'
      have h1 := skaPoke_cells (root := (Sock.mk Cape.yes s, C f1 f2)) ⟨f1, f2, rfl⟩ hc ha
      simp only [Prod.mk.injEq] at e'
      obtain ⟨-, rfl, -⟩ := e'
      exact h1
    refine ⟨hcells, fun b ve hb => ?_⟩
    rcases hkeys b ve hb with ⟨ve0, h0⟩ | ⟨hnv, ms, s', ent, h1, h2⟩
    · exact hv b ve0 h0
    · obtain ⟨fa, fb, hf⟩ := hcells _ ms s' ent h1 h2
      obtain ⟨less, fol⟩ := b
      cases less with
      | void => exact absurd rfl hnv
      | mk c d =>
        have hf' : fol = C fa fb := hf
        subst hf'
        exact Bell.ofNoun?_toNoun c d fa fb

/-- **The model's `%full` keeps `PGood9`**, given `PGood6` of the new state (as `good7_full_step`). -/
theorem good9_full_step (hA : Ar.skaPoke = anaArmP env jet fold frozen fuel bf regOf jetsOf newOf)
    (hJS : JetsOfSets jetsOf)
    (st : PSt) (s f : Noun) (pr : SkaModel.Prod (TreapMap mugF)) (st' : PSt)
    (hg : PGood9 Cls st) (h : pokeS Ar st (Ovum.full s f) = some (pr, st')) (h6 : PGood6 Cls st') :
    PGood9 Cls st' := by
  obtain ⟨r, e1, hl⟩ := pokeS_full_long h
  obtain ⟨lib, hI⟩ := hg.good8.good7.good6.good5.invB
  obtain ⟨hc, hv⟩ := skaKeysValid hA hI hg.cells hg.keys e1
  exact ⟨good8_full_step hA hJS st s f pr st' hg.good8 h h6, (pokeS_full_hot h).trans hg.hot, hl ▸ hv, hl ▸ hc⟩

end Keep

/-! ## The other pokes, and the reached states -/

section Links

variable (fl : Flags) (Cls : Straight (TreapMap mugF) → Prop)

/-- **The pokes other than `%full` keep `PGood7`, `long` and `jets-hot = ~`**,
asked at states with `jets-hot = ~` (P; the pill's `%dire` writes the cache,
`[%jets ~]` and `%fast` write `jets.long-ska` and the cache, `[%jets ~]`
writes `jets-hot` with `(malt ~) = ~`). -/
def OtherKeeps9 : Prop :=
  ∀ (st : PSt) ovo p c', PGood7 Cls st → st.hot = A 0 → pokeN (enc fl st) ovo = some (C p c') →
    ¬ Ska.Hot ovo → (∀ s f, ovo ≠ (Ovum.full s f).toNoun) →
    ∃ st', PGood7 Cls st' ∧ st'.long = st.long ∧ st'.hot = A 0 ∧ enc fl st' = c'

theorem otherGood9 {fl : Flags} {Cls : Straight (TreapMap mugF) → Prop} (h : OtherKeeps9 fl Cls) :
    ∀ (st : PSt) ovo p c', PGood9 Cls st → pokeN (enc fl st) ovo = some (C p c') → ¬ Ska.Hot ovo →
      (∀ s f, ovo ≠ (Ovum.full s f).toNoun) → ∃ st', PGood9 Cls st' ∧ enc fl st' = c' := by
  intro st ovo p c' hg hp hh hf
  obtain ⟨st', h1, h2, h3, h4⟩ := h st ovo p c' hg.good8.good7 hg.hot hp hh hf
  exact ⟨st', ⟨⟨h1, fun lib => h2 ▸ hg.good8.invK lib⟩, h3, h2 ▸ hg.keys, h2 ▸ hg.cells⟩, h4⟩

variable (Ar : Arms FinMap (TreapMap mugF) Noun Noun (Noun × Noun))
variable {R : Type} {envR : Env R}
  {jet : Noun → Noun → (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool}
  {fuel : Noun → Noun → LongB FinMap → Noun → Nat} {bf : BEnv FinMap → Nat} {regOf : Noun → R}
  {jetsOf : Noun → Noun → R → LongB FinMap → LongB FinMap → Noun} {newOf : R → Noun}

/-- **Every core the pill reaches is an encoded `PGood9` state.** -/
theorem pokeReachGood9 (env : Env Noun) (hhe : env.he = heSock) (hth : env.threshold = 32)
    (hsoft : env.softSpot = softSpotF) (hrf : env.registerFast = registerFastP) (lib : Lib)
    (hA : Ar.skaPoke = anaArmP envR jet fold frozen fuel bf regOf jetsOf newOf)
    (hJA : Ar.jetRoot = jetRootP) (hR : SpRestGood7 fl Ar Cls env) (hC : SccLink fl Ar sccP)
    (hM : MonoLinkGood6 fl Ar Cls) (hO : OptLinkOn Cls Ar optP) (hK : SkaKeeps Ar) (hU : UnaryKeeps Ar Cls)
    (hSc : SccOfKeeps Ar) (hCK : UnaryCacheKeeps Ar Cls) (hSI : SccOfIsK Ar) (hUS : UnarySccsIs Ar)
    (hTE : TarjanExists) (hJC : JetsOfCole6 jetsOf) (hJS : JetsOfSets jetsOf)
    (hAt : ∀ s a L j h, Ar.skaPoke s (A a) L j h = none) (hX : OtherKeeps9 fl Cls) :
    ∀ cr, PokeReach cr → ∃ st, PGood9 Cls st ∧ enc fl st = cr := by
  intro cr h
  induction h with
  | start => exact ⟨emptySt, good9_empty Cls lib, (cor_enc fl).symm⟩
  | @poke c ovo p c' _ hp hh ih =>
    have hh := Ska.not_hot_of_issued hh
    obtain ⟨st, hg, rfl⟩ := ih
    by_cases e : ∃ s f, ovo = (Ovum.full s f).toNoun
    · obtain ⟨s, f, rfl⟩ := e
      rw [pokeModel_fullGood7 fl Ar Cls env hhe hth hsoft hrf hA hJA hR hC hM hO hK hU hSc hSI hTE hJC hAt st
        hg.good8.good7 s f, liftPoke_enc_fl] at hp
      cases e' : pokeS Ar st (Ovum.full s f) with
      | none => rw [e'] at hp; cases hp
      | some q =>
        rw [e'] at hp
        simp only [Option.map_some, Option.some.injEq, Noun.cell.injEq] at hp
        exact ⟨q.2, good9_full_step hA hJS st s f q.1 q.2 hg e'
          (good6_full_step hA hK hU hSc hCK hSI hUS hTE hJC st s f q.1 q.2 hg.good8.good7.good6 e'), hp.2⟩
    · exact otherGood9 hX st ovo p c' hg hp hh fun s f h => e ⟨s, f, h⟩

end Links

/-- **`pokeModel` on `%full` at every reachable core, and `PGood9` at every
reached state** (`pokeModel_fullReachP12` with `OtherKeeps9`): for every
`cr` with `CorIn cr`, the pill's `%full` is the model's; and every state
`st` with `PokeReach (enc flagsOf st)` is `PGood9 OptTotal`: `PGood6`,
`InvK lib st.long` at every `lib`, and `st.hot = A 0`.  Left, with owners:
`SpLeavesGood8` (P: `BakeLinkAt`; `SrEndAt`), `AnaRegsGood` (analysis
owner), the gate at `PGood6` states (K), `UnaryKeeps OptTotal` (D),
`UnaryCacheKeeps`, `UnarySccsIs` (K / Q), `OtherKeeps9` (P), the four `env`
equations. -/
theorem pokeModel_fullReachP13 (Ar : Arms FinMap (TreapMap mugF) Noun Noun (Noun × Noun))
    (env : Env Noun) (hhe : env.he = heSock) (hth : env.threshold = 32)
    (hsoft : env.softSpot = softSpotF) (hrf : env.registerFast = registerFastP) (lib : Lib)
    {jet : Noun → Noun → (Bell → Option Datum) → Noun → Bell → Bool} {fold frozen : Bool}
    {bf : BEnv FinMap → Nat}
    (hA : Ar.skaPoke = anaArmP env jet fold frozen (anaFuel env regOfP) bf regOfP jetsOfP newOfP)
    (hJA : Ar.jetRoot = jetRootP) (hOA : Ar.optimize = optimizeP) (hSA : Ar.sccOf = sccOfP)
    (hUA : Ar.compileUnary = compileUnaryP flagsOf)
    (hL : SpLeavesGood8 OptTotal env jet fold frozen bf jetsOfP newOfP) (hRG : AnaRegsGood env)
    (hG : ∀ st b sc, PGood6 OptTotal st → ∃ (NM CA V COLE SC0 : Noun) (env : Comp.CallEnv) (inl : Noun → Option Nomm)
      (n : Nomm) (ht : Noun → Nat) (D : Bell → Prop), UnaryGateAt flagsOf st b sc NM CA V COLE SC0 env inl n ht D)
    (hU : UnaryKeeps Ar OptTotal) (hCK : UnaryCacheKeeps Ar OptTotal) (hUS : UnarySccsIs Ar)
    (hX : OtherKeeps9 flagsOf OptTotal) :
    (∀ cr, CorIn cr → ∀ s f, pokeN cr (Ovum.full s f).toNoun =
      (liftPoke (enc flagsOf) (pokeS Ar) cr (Ovum.full s f)).map fun r => C r.1.toNoun r.2) ∧
    ∀ st : PSt, PokeReach (enc flagsOf st) → PGood9 OptTotal st := by
  have hM := monoLinkGood6_of_gate flagsOf Ar OptTotal hUA hG
  have hK := skaKeeps_of_armP Ar hA jetsOfGood_P
  have hAt : ∀ s a L j h, Ar.skaPoke s (A a) L j h = none := fun s a L j h => by
    rw [hA]; exact anaArmP_atom env jet fold frozen _ bf regOfP jetsOfP newOfP s a L j h
  have hR := spRestGood7_of_leaves8 Ar OptTotal env hA (fuelOK_anaFuel env regOfP) regOfP_shape hRG hL
  have hReach := pokeReachGood9 flagsOf OptTotal Ar env hhe hth hsoft hrf lib hA hJA hR
    (sccLink_of flagsOf hSA sccImage) hM (optLinkOn_optimizeP hOA) hK hU (sccOfKeeps_of hSA) hCK
    (sccOfIsK_of hSA) hUS tarjanExists jetsOfCole6_P jetsOfSets_P hAt hX
  refine ⟨fun cr hc s f => ?_, fun st hst => ?_⟩
  · obtain ⟨st, hg, rfl⟩ := hReach cr hc.2.2
    exact pokeModel_fullGood7 flagsOf Ar OptTotal env hhe hth hsoft hrf hA hJA hR (sccLink_of flagsOf hSA sccImage)
      hM (optLinkOn_optimizeP hOA) hK hU (sccOfKeeps_of hSA) (sccOfIsK_of hSA) tarjanExists jetsOfCole6_P hAt st
      hg.good8.good7 s f
  · obtain ⟨st', hg, he⟩ := hReach _ hst
    rw [enc_inj flagsOf _ _ he] at hg
    exact hg

/-! ## The exports -/

/-- **`jets-hot` is `~` at every reached state** (for tracks K and G): the
state whose encoding is a reached core has `hot = A 0`, so the map
`jets-hot`, its key set `~(key by jets-hot)` and every `~(get by jets-hot)`
answer are those of `~`. -/
theorem reach_hotEmpty (Cls : Straight (TreapMap mugF) → Prop)
    (h : ∀ st : PSt, PokeReach (enc flagsOf st) → PGood9 Cls st) :
    ∀ st : PSt, PokeReach (enc flagsOf st) → st.hot = A 0 :=
  fun st hst => (h st hst).hot

/-- **Every value of `call.cole` is a ring noun** at every reached state
(`JetsGood`, clause `jets` of `PGood`: `slot? 126` of the jets noun is
`call.cole`, a map whose values are `Ring.toNoun`s). -/
theorem reach_ringVals (Cls : Straight (TreapMap mugF) → Prop)
    (h : ∀ st : PSt, PokeReach (enc flagsOf st) → PGood9 Cls st) :
    ∀ st : PSt, PokeReach (enc flagsOf st) → ∃ cm, slot? 126 st.jets = some cm ∧ IsMap mugF cm ∧
      ∀ k v, Get cm k v → ∃ n : Ring, v = n.toNoun :=
  fun st hst => (h st hst).good8.good7.good6.good5.good4.good3.good2.good.jets.1

end Compiler
end Formalization
