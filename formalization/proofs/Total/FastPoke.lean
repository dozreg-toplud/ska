import proofs.Total.RegFastWire
import proofs.Total.ScanArmRet
import proofs.Total.ColeMatch
import proofs.Total.InstanceXRet
import proofs.Sound.Analysis.AnaFuel
import proofs.Total.PokeFuel

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The `%fast` poke and the jetted root in the instance

The arms `fastPoke` and `jetRoot` of the poke model were those of the parameter `A0`.  Here they are the Hoon's:

* `fastRoll`, **`fastPokeN`**: the `%fast` branch of `+poke`.  The ovum is validated first
  (`+validate-ovum`: `;;(ovum n)` with `p=(list [pax=(lest knot) =sock])`): every path is a
  NON-EMPTY list of atoms and every template the noun of a sock, else the poke crashes (`Pax.ofNoun?`, `sockOfNoun?`).
  Then `reg` is `*regs` (reset) or the registrations of the state with `new` emptied; the roll of
  `+register-template pax tem ~` (`Regs.registerTemplate`, `RegFastTyped.lean`); on a reset `+ska-cole-restore` (Hoon 1451):
  `call.cole` from nothing by `+ska-cole-update` on every bell of the code table (`coleUpdate`, no ring hot); the four
  caches `nary`, `mono`, `inl`, `sure` emptied iff `call.cole` changed (compared by `~(tap by)`, which is equality of
  the treaps: `Treap.ext`).  `pend.jets` is not in the model's state (only `+ska-cole-settle` reads it, from a
  `%jets` poke, which the top statement does not have).
* `jetRootN`: the jetted root of `%full` is taken only at a ring in `jets-hot`, which stays
  empty with no `%jets` poke: never.
* **`armsN`**: the instance with these two arms and the Hoon's gate `jetted` (`jetX XN`).

## What is proved

* `Pax.ofNoun?_some`, `Pax.ofNoun?_isSome`: the roll reads a path where the mold `(lest knot)` accepts it (the
  Hoon crashes on a `%fast` ovum with an empty path with "ska: malformed ovum").
* **`fastKeepsXON`**: a `%fast` poke keeps `InvXO lib` WHEN IT RETURNS, on any arms with `fastPoke = fastPokeN`.
* **`fullAnswersN`**: on `armsN`, every
  `%full` poke returns from a state with it.

## What is NOT proved

That a `%fast` poke returns: it need not (the mold of the ovum, and the normalizing trap of `+register-template`,
Hoon 1459 to 1468, on a template with a cell cape over an atom; a template that is `%void`, has no known cell
battery, or is a root that is not known whole is skipped and the poke returns).  The top statement asks nothing of
it.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt

variable {M : Type → Type → Type} [Treap M] {H : Type}

/-! ## The model -/

/-- `(list knot)`: a null-terminated list of atoms. -/
def isKnots : Noun → Bool
  | Noun.atom v => v == 0
  | Noun.cell (Noun.atom _) t => isKnots t
  | Noun.cell (Noun.cell _ _) _ => false

/-- `(lest knot)`: a non-empty null-terminated list of atoms. -/
def isLest : Noun → Bool
  | Noun.cell (Noun.atom _) t => isKnots t
  | _ => false

theorem isLest_cell {p : Noun} (h : isLest p = true) : IsCellN p := by
  cases p with
  | atom v => simp [isLest] at h
  | cell x y => exact ⟨x, y, rfl⟩

/-- `(list knot)` from its noun. -/
def knotsOf : Noun → Option (List Nat)
  | Noun.atom v => if v = 0 then some [] else none
  | Noun.cell (Noun.atom a) t => (knotsOf t).map (a :: ·)
  | Noun.cell (Noun.cell _ _) _ => none

/-- `(lest knot)` from its noun: the path of an entry of a `%fast` ovum. -/
def Pax.ofNoun? : Noun → Option Pax
  | Noun.cell (Noun.atom h) t => (knotsOf t).map (Pax.mk h)
  | _ => none

theorem knotsOf_some : ∀ {n : Noun} {l : List Nat}, knotsOf n = some l → listNoun A l = n ∧ isKnots n = true
  | Noun.atom v, l, h => by
    simp only [knotsOf] at h
    split at h
    · cases h; subst v; exact ⟨rfl, rfl⟩
    · cases h
  | Noun.cell (Noun.atom a) t, l, h => by
    simp only [knotsOf, Option.map_eq_some_iff] at h
    obtain ⟨l', hl, rfl⟩ := h
    obtain ⟨e, hk⟩ := knotsOf_some hl
    exact ⟨by rw [← e]; rfl, hk⟩
  | Noun.cell (Noun.cell _ _) _, _, h => by simp [knotsOf] at h

theorem knotsOf_isSome : ∀ n : Noun, (knotsOf n).isSome = isKnots n
  | Noun.atom v => by by_cases e : v = 0 <;> simp [knotsOf, isKnots, e]
  | Noun.cell (Noun.atom a) t => by simp [knotsOf, isKnots, knotsOf_isSome t]
  | Noun.cell (Noun.cell _ _) _ => by simp [knotsOf, isKnots]

/-- What `Pax.ofNoun?` reads has the noun it was read from. -/
theorem Pax.ofNoun?_some {n : Noun} {p : Pax} (h : Pax.ofNoun? n = some p) : p.toNoun = n ∧ isLest n = true := by
  rcases n with _ | ⟨_ | ⟨_, _⟩, t⟩
  · simp [Pax.ofNoun?] at h
  · simp only [Pax.ofNoun?, Option.map_eq_some_iff] at h
    obtain ⟨l, hl, rfl⟩ := h
    obtain ⟨e, hk⟩ := knotsOf_some hl
    exact ⟨by rw [← e]; rfl, hk⟩
  · simp [Pax.ofNoun?] at h

/-- `Pax.ofNoun?` reads exactly the nouns that pass `isLest`. -/
theorem Pax.ofNoun?_isSome (n : Noun) : (Pax.ofNoun? n).isSome = isLest n := by
  rcases n with _ | ⟨_ | ⟨_, _⟩, t⟩ <;> simp [Pax.ofNoun?, isLest, knotsOf_isSome]

/-- The roll of the `%fast` branch on a validated list: `+register-template pax tem ~` of every
entry, from the head.  `none`: the list is not a `(list [pax=(lest knot) =sock])`, or a registration crashes. -/
noncomputable def fastRoll : Noun → Regs → Option Regs
  | Noun.atom v, reg => if v = 0 then some reg else none
  | Noun.cell (Noun.atom _) _, _ => none
  | Noun.cell (Noun.cell pax tem) rest, reg =>
    (Pax.ofNoun? pax).bind fun p =>
      (sockOfNoun? tem).bind fun k => (Regs.registerTemplate p k (A 0) reg).bind fun reg' => fastRoll rest reg'

/-- The bells of the code table with their `seek`, in the order of `~(rep in ~(key by code.lon))`. -/
def allSeeks (code : M Bell (VarEntry M)) : List (Bell × Cape) := (Treap.rap code).map fun p => (p.1, p.2.seek)

/-- The cache with `nary`, `mono`, `rets`, `inl` and `sure` emptied; `sccs` stays (the `%fast` branch of `+poke` at a
changed `cole`: `=?  rets.cache.state  !=(cole call.cole.jets.long-ska.state)  ~` beside the four others). -/
def dropCache (c : PokeM.Cache M TM (CRX M)) : PokeM.Cache M TM (CRX M) :=
  { mono := Treap.empty, nary := Treap.empty, sccs := c.sccs, rest := ⟨Treap.empty, Treap.empty, Treap.empty⟩ }

/-- **The `%fast` branch of `+poke`**: the new jets state and the new cache. -/
noncomputable def fastPokeN (st : CSt M TM (JX M Regs) H (CRX M)) (reset : Bool) (p : Noun) :
    Option (JX M Regs × PokeM.Cache M TM (CRX M)) :=
  (fastRoll p (if reset then Regs.empty else XN.fresh st.jets.reg)).bind fun reg =>
    if reset then
      (coleUpdate (XN.core reg) (XN.arms reg) (fun _ _ => false) (allSeeks st.long.code) Treap.empty).map fun cole =>
        (({ reg := XN.fresh reg, cole := cole, held := st.jets.held } : JX M Regs),
          if Treap.tap cole = Treap.tap st.jets.cole then st.cache else dropCache st.cache)
    else some (({ reg := XN.fresh reg, cole := st.jets.cole, held := st.jets.held } : JX M Regs), st.cache)

/-- **The jetted root** of a `%full` poke: taken at a ring of `jets-hot`, which is empty. -/
def jetRootN : JX M Regs → H → Bell → Option (Straight TM) := fun _ _ _ => none

/-- **The instance with every arm of the two pokes of the top statement**: the scan with the Hoon's gate `jetted`
(`jetX XN`), the model of `+register-fast` in `env`, `+scc-of`, `+compile-unary`, the jetted root and the `%fast`
branch.  `A0` gives the arms that these pokes do not call (`%jets`, and `+optimize`, which `pokeSF` replaces). -/
noncomputable def armsN (A0 : Arms M TM (JX M Regs) H (CRX M)) (env : Env Regs) (fold frozen : Bool) :
    Arms M TM (JX M Regs) H (CRX M) :=
  armsXC { A0 with fastPoke := fastPokeN, jetRoot := jetRootN } env (jetX XN) fold frozen XN

theorem tap_eq_ext {κ ν : Type} [DecidableEq κ] [TKey κ] {a b : M κ ν} (h : Treap.tap a = Treap.tap b) : a = b := by
  apply Treap.ext
  intro k
  apply Option.ext
  intro v
  rw [← Treap.mem_tap, ← Treap.mem_tap, h]

/-! ## The `%fast` poke keeps the invariant -/

/-- **A `%fast` poke keeps `InvXO lib` when it returns**, on any arms whose `fastPoke` is the model of the
Hoon's branch. -/
theorem fastKeepsXON (Ar : Arms M TM (JX M Regs) H (CRX M)) (hA : Ar.fastPoke = fastPokeN) {lib : Lib}
    (opt : Straight TM → Option (Straight TM)) {st : CSt M TM (JX M Regs) H (CRX M)} {reset : Bool} {p : Noun}
    (hI : InvXO (M := M) (H := H) lib st) {out : Prod TM} {st' : CSt M TM (JX M Regs) H (CRX M)}
    (hp : pokeSF Ar opt st (Ovum.fast reset p) = some (out, st')) : InvXO lib st' := by
  simp only [pokeSF, hA] at hp
  cases hq : fastPokeN st reset p with
  | none => rw [hq] at hp; cases hp
  | some q =>
    rw [hq] at hp
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    unfold fastPokeN at hq
    cases hr : fastRoll p (if reset then Regs.empty else XN.fresh st.jets.reg) with
    | none => rw [hr] at hq; cases hq
    | some reg =>
      rw [hr] at hq
      simp only [Option.bind_some] at hq
      cases reset with
      | false =>
        simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at hq
        subst hq
        exact ⟨⟨⟨hI.inv.scan.invB, hI.inv.scan.memo⟩, hI.inv.cover, hI.inv.callsIn, hI.inv.sccs,
          hI.inv.nary, hI.inv.inl, hI.inv.tidy, hI.inv.cok, hI.inv.rets⟩, hI.mono⟩
      | true =>
        simp only [ite_true] at hq
        cases hc : coleUpdate (XN.core reg) (XN.arms reg) (fun _ _ => false) (allSeeks st.long.code)
            (Treap.empty : M Bell Ring) with
        | none => rw [hc] at hq; cases hq
        | some cole =>
          rw [hc] at hq
          simp only [Option.map_some, Option.some.injEq] at hq
          subst hq
          by_cases he : Treap.tap cole = Treap.tap st.jets.cole
          · have e : cole = st.jets.cole := tap_eq_ext he
            subst e
            simp only [ite_true]
            exact ⟨⟨⟨hI.inv.scan.invB, hI.inv.scan.memo⟩, hI.inv.cover, hI.inv.callsIn,
              hI.inv.sccs, hI.inv.nary, hI.inv.inl, hI.inv.tidy, hI.inv.cok, hI.inv.rets⟩, hI.mono⟩
          · simp only [he, ite_false]
            refine ⟨⟨⟨hI.inv.scan.invB, hI.inv.scan.memo⟩, hI.inv.cover, hI.inv.callsIn,
              hI.inv.sccs, ?_, inlInv_empty _ _, hI.inv.tidy, cacheOK_emptyX,
              retsGoodX_nil _ _ (fun b => Treap.get_empty b)⟩, ?_⟩
            · intro k s hk
              have h1 := (Treap.mem_tap _ k s).mp (tbl_get_mem _ k s hk)
              simp [dropCache, Treap.get_empty] at h1
            · intro b s h
              simp [dropCache, Treap.get_empty] at h

/-! ## The instance -/

/-- **Every `%full` poke of the instance returns** from every state with `InvXO lib`. -/
theorem fullAnswersN (A0 : Arms M TM (JX M Regs) H (CRX M)) {lib : Lib} {env : Env Regs} {fold frozen : Bool}
    (hcg : CgHalts (M := M) lib env (regX (M := M) XN))
    (hsoft : SoftRetX M Regs lib sccFuelX) (ho : OptInvX M Regs lib) :
    FullAnswers (pokeSF (armsN A0 env fold frozen) (optArm passesH)) (InvXO (M := M) (H := H) lib) :=
  fullAnswersXON _ hcg hsoft ho

/-- The empty state of the instance: no code, no registrations, no ring, empty caches. -/
def emptyN (hot : H) : CSt M TM (JX M Regs) H (CRX M) :=
  ⟨⟨Treap.empty, Treap.empty, Treap.empty⟩, ⟨Regs.empty, Treap.empty, Treap.empty⟩, hot,
    ⟨Treap.empty, Treap.empty, Treap.empty, ⟨Treap.empty, Treap.empty, Treap.empty⟩⟩⟩

end Formalization.SkaModel.Total
