import lemmas.Total.RegFastWire
import lemmas.Total.JetAsk

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The `%fast` poke and the jetted root in the instance (track TOT, run nineteen, task 2 d)

The arms `fastPoke` and `jetRoot` of the poke model were those of the parameter `A0`.  Here they are the Hoon's:

* `fastRoll`, **`fastPokeN`**: the `%fast` branch of `+poke` (Hoon 9951 to 9986).  The ovum is validated first
  (`+validate-ovum`, Hoon 9801: `;;(ovum n)` with `p=(list [pax=(lest knot) =sock])`, Hoon 9785): every path is a
  NON-EMPTY list of atoms and every template the noun of a sock, else the poke crashes (`isLest`, `sockOfNoun?`).
  Then `reg` is `*regs` (reset) or the registrations of the state with `new` emptied; the roll of
  `+register-template pax tem ~` (`registerTemplateN`, `RegFast.lean`); on a reset `+ska-cole-restore` (Hoon 1395):
  `call.cole` from nothing by `+ska-cole-update` on every bell of the code table (`coleUpdate`, no ring hot); the four
  caches `nary`, `mono`, `inl`, `sure` emptied iff `call.cole` changed (compared by `~(tap by)`, which is equality of
  the treaps: `Treap.ext`).  `pend.jets` is not in the model's state (only `+ska-cole-settle` reads it, from a
  `%jets` poke, which the top statement does not have).
* `jetRootN`: the jetted root of `%full` (Hoon 10006 to 10012) is taken only at a ring in `jets-hot`, which stays
  empty with no `%jets` poke: never.
* **`armsN`**: the instance with these two arms and the Hoon's gate `jetted` (`jetX XN`).

## What is proved

* `fastRoll_keep`: the roll keeps `RGN` (the paths are cells: `(lest knot)`; this is what clause `battP` of `RGN`
  needs, see the report for the Hoon's crash on a `%fast` ovum with an empty path: it is "ska: malformed ovum").
* **`fastKeepsXON`**: a `%fast` poke keeps `InvXO lib RGN` WHEN IT RETURNS, on any arms with `fastPoke = fastPokeN`.
* **`outerKeepsN`**, **`fullAnswersN`**: on `armsN`, a `%full` or a `%fast` poke keeps `InvXO lib RGN`, and every
  `%full` poke returns from a state with it.
* **`haltsN`**: every `%full` poke returns from every state that `%full` and `%fast` pokes reach from the empty
  state (`ReachN`: the pokes of `Reach` in `core/Statement.lean`; its interpreter steps `top` and `run` are not
  here).

## What is NOT proved

That a `%fast` poke returns: it need not (`?>` of `+register-template`, Hoon 1205, 1224, 1230, on a template that
is `%void`, has no known cell battery, or is a root that is not known whole).  The top statement asks nothing of it.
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

/-- The roll of the `%fast` branch (Hoon 9958 to 9961) on a validated list: `+register-template pax tem ~` of every
entry, from the head.  `none`: the list is not a `(list [pax=(lest knot) =sock])`, or a registration crashes. -/
def fastRoll : Noun → Regs → Option Regs
  | Noun.atom v, reg => if v = 0 then some reg else none
  | Noun.cell (Noun.atom _) _, _ => none
  | Noun.cell (Noun.cell pax tem) rest, reg =>
    if isLest pax then
      (sockOfNoun? tem).bind fun k => (registerTemplateN pax k (A 0) reg).bind fun reg' => fastRoll rest reg'
    else none

/-- The bells of the code table with their `seek`, in the order of `~(rep in ~(key by code.lon))`. -/
def allSeeks (code : M Bell (VarEntry M)) : List (Bell × Cape) := (Treap.rap code).map fun p => (p.1, p.2.seek)

/-- The cache with `nary`, `mono`, `inl` and `sure` emptied (Hoon 9981 to 9984); `sccs` stays. -/
def dropCache (c : PokeM.Cache M TM (CRX M)) : PokeM.Cache M TM (CRX M) :=
  { mono := Treap.empty, nary := Treap.empty, sccs := c.sccs, rest := ⟨Treap.empty, Treap.empty⟩ }

/-- **The `%fast` branch of `+poke`** (Hoon 9951 to 9986): the new jets state and the new cache. -/
def fastPokeN (st : CSt M TM (JX M Regs) H (CRX M)) (reset : Bool) (p : Noun) :
    Option (JX M Regs × PokeM.Cache M TM (CRX M)) :=
  (fastRoll p (if reset then ⟨A 0, A 0, A 0, A 0, A 0⟩ else XN.fresh st.jets.reg)).bind fun reg =>
    if reset then
      (coleUpdate reg.core reg.arms (fun _ _ => false) (allSeeks st.long.code) Treap.empty).map fun cole =>
        (({ reg := XN.fresh reg, cole := cole, flags := st.jets.flags } : JX M Regs),
          if Treap.tap cole = Treap.tap st.jets.cole then st.cache else dropCache st.cache)
    else some (({ reg := XN.fresh reg, cole := st.jets.cole, flags := st.jets.flags } : JX M Regs), st.cache)

/-- **The jetted root** of a `%full` poke (Hoon 10006 to 10012): taken at a ring of `jets-hot`, which is empty. -/
def jetRootN : JX M Regs → H → Bell → Option (Straight TM) := fun _ _ _ => none

/-- **The instance with every arm of the two pokes of the top statement**: the scan with the Hoon's gate `jetted`
(`jetX XN`), the model of `+register-fast` in `env`, `+scc-of`, `+compile-unary`, the jetted root and the `%fast`
branch.  `A0` gives the arms that these pokes do not call (`%jets`, and `+optimize`, which `pokeSF` replaces). -/
noncomputable def armsN (A0 : Arms M TM (JX M Regs) H (CRX M)) (env : Env Regs) (fold frozen : Bool) :
    Arms M TM (JX M Regs) H (CRX M) :=
  armsXC { A0 with fastPoke := fastPokeN, jetRoot := jetRootN } env (jetX XN) fold frozen XN

theorem armsN_fast (A0 : Arms M TM (JX M Regs) H (CRX M)) (env : Env Regs) (fold frozen : Bool) :
    (armsN A0 env fold frozen).fastPoke = fastPokeN := rfl

theorem armsN_jetRoot (A0 : Arms M TM (JX M Regs) H (CRX M)) (env : Env Regs) (fold frozen : Bool) :
    (armsN A0 env fold frozen).jetRoot = jetRootN := rfl

/-! ## The roll keeps the invariant of the registrations -/

theorem fastRoll_keep : ∀ (p : Noun) (reg r : Regs), RGN reg → fastRoll p reg = some r → RGN r
  | Noun.atom v, reg, r, hR, h => by
    simp only [fastRoll] at h
    split at h
    · cases h; exact hR
    · cases h
  | Noun.cell (Noun.atom _) _, _, _, _, h => by simp [fastRoll] at h
  | Noun.cell (Noun.cell pax tem) rest, reg, r, hR, h => by
    simp only [fastRoll] at h
    split at h
    · rename_i hl
      cases hk : sockOfNoun? tem with
      | none => rw [hk] at h; cases h
      | some k =>
        rw [hk] at h
        simp only [Option.bind_some] at h
        cases hr : registerTemplateN pax k (A 0) reg with
        | none => rw [hr] at h; cases h
        | some reg' =>
          rw [hr] at h
          exact fastRoll_keep rest reg' r (registerTemplateN_keep hR (isLest_cell hl) hr) h
    · cases h

theorem tap_eq_ext {κ ν : Type} [DecidableEq κ] [TKey κ] {a b : M κ ν} (h : Treap.tap a = Treap.tap b) : a = b := by
  apply Treap.ext
  intro k
  apply Option.ext
  intro v
  rw [← Treap.mem_tap, ← Treap.mem_tap, h]

/-! ## The `%fast` poke keeps the invariant -/

/-- **A `%fast` poke keeps `InvXO lib RGN` when it returns**, on any arms whose `fastPoke` is the model of the
Hoon's branch. -/
theorem fastKeepsXON (Ar : Arms M TM (JX M Regs) H (CRX M)) (hA : Ar.fastPoke = fastPokeN) {lib : Lib}
    (opt : Straight TM → Option (Straight TM)) {st : CSt M TM (JX M Regs) H (CRX M)} {reset : Bool} {p : Noun}
    (hI : InvXO (M := M) (H := H) lib RGN st) {out : Prod TM} {st' : CSt M TM (JX M Regs) H (CRX M)}
    (hp : pokeSF Ar opt st (Ovum.fast reset p) = some (out, st')) : InvXO lib RGN st' := by
  simp only [pokeSF, hA] at hp
  cases hq : fastPokeN st reset p with
  | none => rw [hq] at hp; cases hp
  | some q =>
    rw [hq] at hp
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    unfold fastPokeN at hq
    cases hr : fastRoll p (if reset then ⟨A 0, A 0, A 0, A 0, A 0⟩ else XN.fresh st.jets.reg) with
    | none => rw [hr] at hq; cases hq
    | some reg =>
      rw [hr] at hq
      simp only [Option.bind_some] at hq
      have hR0 : RGN (if reset then (⟨A 0, A 0, A 0, A 0, A 0⟩ : Regs) else XN.fresh st.jets.reg) := by
        cases reset with
        | true => exact rgN_empty (A 0)
        | false => exact regsOK_N.fresh _ hI.inv.scan.rg
      have hR : RGN (XN.fresh reg) := regsOK_N.fresh _ (fastRoll_keep p _ reg hR0 hr)
      cases reset with
      | false =>
        simp only [Bool.false_eq_true, if_false, Option.some.injEq] at hq
        subst hq
        exact ⟨⟨⟨hI.inv.scan.invB, hI.inv.scan.memo, hR⟩, hI.inv.cover, hI.inv.callsIn, hI.inv.flags, hI.inv.sccs,
          hI.inv.nary, hI.inv.inl, hI.inv.tidy, hI.inv.cok⟩, hI.mono⟩
      | true =>
        simp only [if_true] at hq
        cases hc : coleUpdate reg.core reg.arms (fun _ _ => false) (allSeeks st.long.code)
            (Treap.empty : M Bell Noun) with
        | none => rw [hc] at hq; cases hq
        | some cole =>
          rw [hc] at hq
          simp only [Option.map_some, Option.some.injEq] at hq
          subst hq
          by_cases he : Treap.tap cole = Treap.tap st.jets.cole
          · have e : cole = st.jets.cole := tap_eq_ext he
            subst e
            simp only [if_true]
            exact ⟨⟨⟨hI.inv.scan.invB, hI.inv.scan.memo, hR⟩, hI.inv.cover, hI.inv.callsIn, hI.inv.flags,
              hI.inv.sccs, hI.inv.nary, hI.inv.inl, hI.inv.tidy, hI.inv.cok⟩, hI.mono⟩
          · simp only [he, if_false]
            refine ⟨⟨⟨hI.inv.scan.invB, hI.inv.scan.memo, hR⟩, hI.inv.cover, hI.inv.callsIn, hI.inv.flags,
              hI.inv.sccs, ?_, inlInv_empty _ _, hI.inv.tidy, cacheOK_emptyX⟩, ?_⟩
            · intro k s hk
              have h1 := (Treap.mem_tap _ k s).mp (tbl_get_mem _ k s hk)
              simp [dropCache, Treap.get_empty] at h1
            · intro b s h
              simp [dropCache, Treap.get_empty] at h

/-! ## The instance -/

/-- **Every `%full` poke of the instance returns** from every state with `InvXO lib RGN`. -/
theorem fullAnswersN (A0 : Arms M TM (JX M Regs) H (CRX M)) {lib : Lib} {env : Env Regs} {fold frozen : Bool}
    (hhe : env.he = Compiler.heSock) (hrf : env.registerFast = registerFastN)
    (hsoft : SoftRetX M Regs lib sccFuelX) (ho : OptInvX M Regs lib) :
    FullAnswers (pokeSF (armsN A0 env fold frozen) (optArm passesH)) (InvXO (M := M) (H := H) lib RGN) :=
  fullAnswersXON _ hhe hrf hsoft ho

/-- The two pokes of the top statement (`Outer`, `core/Statement.lean`). -/
def OuterO (ov : Ovum) : Prop := (∃ s f, ov = Ovum.full s f) ∨ (∃ reset p, ov = Ovum.fast reset p)

/-- **A `%full` or a `%fast` poke of the instance keeps `InvXO lib RGN`** when it returns. -/
theorem outerKeepsN (A0 : Arms M TM (JX M Regs) H (CRX M)) {lib : Lib} {env : Env Regs} {fold frozen : Bool}
    (hrf : env.registerFast = registerFastN) (hsoft : SoftRetX M Regs lib sccFuelX) (ho : OptInvX M Regs lib)
    (opt : Straight TM → Option (Straight TM)) {st : CSt M TM (JX M Regs) H (CRX M)} {ov : Ovum} (hov : OuterO ov)
    (hI : InvXO (M := M) (H := H) lib RGN st) {out : Prod TM} {st' : CSt M TM (JX M Regs) H (CRX M)}
    (hp : pokeSF (armsN A0 env fold frozen) opt st ov = some (out, st')) : InvXO lib RGN st' := by
  rcases hov with ⟨s, f, rfl⟩ | ⟨reset, p, rfl⟩
  · exact fullKeepsXON _ hrf hsoft ho opt hI hp
  · exact fastKeepsXON _ (armsN_fast A0 env fold frozen) opt hI hp

/-- The states that `%full` and `%fast` pokes of `poke` reach from `st0`. -/
inductive ReachN (poke : CSt M TM (JX M Regs) H (CRX M) → Ovum → Option (Prod TM × CSt M TM (JX M Regs) H (CRX M)))
    (st0 : CSt M TM (JX M Regs) H (CRX M)) : CSt M TM (JX M Regs) H (CRX M) → Prop where
  | id : ReachN poke st0 st0
  | poke {st st' : CSt M TM (JX M Regs) H (CRX M)} {ov : Ovum} {out : Prod TM} :
      ReachN poke st0 st → OuterO ov → poke st ov = some (out, st') → ReachN poke st0 st'

/-- The empty state of the instance: no code, no registrations, no ring, empty caches. -/
def emptyN (hot : H) : CSt M TM (JX M Regs) H (CRX M) :=
  ⟨⟨Treap.empty, Treap.empty, Treap.empty⟩, ⟨⟨A 0, A 0, A 0, A 0, A 0⟩, Treap.empty, Treap.empty⟩, hot,
    ⟨Treap.empty, Treap.empty, Treap.empty, ⟨Treap.empty, Treap.empty⟩⟩⟩

/-- **Every state that the two pokes reach from the empty state has `InvXO lib RGN`.** -/
theorem reachN_inv (A0 : Arms M TM (JX M Regs) H (CRX M)) {lib : Lib} {env : Env Regs} {fold frozen : Bool}
    (hrf : env.registerFast = registerFastN) (hsoft : SoftRetX M Regs lib sccFuelX) (ho : OptInvX M Regs lib)
    (hot : H) {st : CSt M TM (JX M Regs) H (CRX M)}
    (h : ReachN (pokeSF (armsN A0 env fold frozen) (optArm passesH)) (emptyN hot) st) : InvXO lib RGN st := by
  induction h with
  | id => exact invXON_empty lib hot
  | poke _ hov hp ih => exact outerKeepsN A0 hrf hsoft ho _ hov ih hp

/-- **Every `%full` poke returns from every state that `%full` and `%fast` pokes reach from the empty state**: the
clause `Halts` of the top statement on the model of the poke, without the interpreter's steps of `Reach`. -/
theorem haltsN (A0 : Arms M TM (JX M Regs) H (CRX M)) {lib : Lib} {env : Env Regs} {fold frozen : Bool}
    (hhe : env.he = Compiler.heSock) (hrf : env.registerFast = registerFastN)
    (hsoft : SoftRetX M Regs lib sccFuelX) (ho : OptInvX M Regs lib) (hot : H)
    {st : CSt M TM (JX M Regs) H (CRX M)}
    (h : ReachN (pokeSF (armsN A0 env fold frozen) (optArm passesH)) (emptyN hot) st) (s f₁ f₂ : Noun) :
    ∃ r, pokeSF (armsN A0 env fold frozen) (optArm passesH) st (Ovum.full s (C f₁ f₂)) = some r :=
  fullAnswersN A0 hhe hrf hsoft ho st s f₁ f₂ (reachN_inv A0 hrf hsoft ho hot h)

end Formalization.SkaModel.Total
