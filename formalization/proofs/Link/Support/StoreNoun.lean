import proofs.Link.Checker.Walk
import proofs.Nock.KernelRfl

/-!
# A noun is the store's noun, by the table's own facts (`link_store_noun`)

Words.  A *table* is a set of bells that Lean checks together (one directory under `proofs/generated/Link/`), a
*row* is one bell of it.  The *noun store* of a table (`st : Store`) numbers the nouns the table speaks of, so that
the checker compares numbers: `st.env i` is the noun number `i`, and for a cell that the checker takes apart
`st.kids i = some (h, t)` gives the numbers of its two parts.  The *first fact* of an arm says that `+mink` on the
arm's formula runs as the nomm of the dump; the files that prove it are generated (`FirstFact.lean` of the table).

A goal `y = st.env i` says that the noun `y` is the noun number `i` of the store.  It comes up whenever a proof
shows that a subject fits what a bell knows of it (`fits st (Knowledge.lit i) y`, the tactic `prove_fits` of
`proofs/Link/Support/SecondFactBase.lean`).  Left to the kernel (`kernel_rfl`), it is answered by building the store's noun
from the table, one lookup of the table per cell, and comparing.  Measured: 4.8 s and 1 GB for the
formula of the trap of `+run`, more than 8 GB for the battery of the door `comp`, and every module that asks pays
again.  The tactic `link_store_noun` of this file proves the same equation from facts that are already there:

* the first-fact files of the table prove `bellJ_formula : (bellAt store table J).fol = formulaJ` once per row `J`, which says
  that the noun named `formulaJ` is the store's noun at the row's formula id;
* the store knows the two parts of a cell, so a cell is the store's noun when its two parts are, by one lookup;
* a noun that the store keeps whole is written in the table with the pill's own names
  (`proofs/generated/Pill/`), so there the comparison is between two short terms.

Measured on the same goals: the two formulas of the trap of `+run` in 15 ms together; the battery of the door
`comp` in 8 s and 2.3 GB (7,267 cells that no row covers are still looked up one by one).

The second tactic of this file, `link_fits_walk`, proves a whole goal `fits st k y` ("the noun `y` fits the knowledge `k`")
in one walk over `k` and `y`: the knowledge is evaluated by the kernel, and every literal in it is a goal of the
first kind.  `prove_fits` tries it first.  Measured on `proofs/Link/RunShape/Door.lean` (nineteen such
goals about the door `comp`): 90 s and 4.1 GB with the steps of `prove_fits` alone, 7 s and 0.4 GB with the walk.
-/

namespace Formalization.Link

/-- The formula id of row `j` of a table. -/
def rowF (tab : Tr Row) (j : Nat) : Option Nat :=
  match tab.get j with
  | some row => some row.f
  | none => none

/-- The formula of a row is the store's noun at the row's formula id. -/
theorem val_of_bell {st : Store} {tab : Tr Row} {j : Nat} {y : Nock.Noun} (i : Nat)
    (h : (bellAt st tab j).fol = y) (e : rowF tab j = some i) : y = st.val (.r i) := by
  unfold rowF at e
  unfold bellAt at h
  cases hr : tab.get j with
  | none => rw [hr] at e; cases e
  | some row => rw [hr] at e h; cases e; exact h.symm

/-- A cell of two nouns of the store is the store's noun whose parts they are. -/
theorem val_of_kids {st : Store} (hS : st.OK) (i : Nat) (h t : Ref) (a b : Nock.Noun)
    (e : st.kids i = some (h, t)) (ha : a = st.val h) (hb : b = st.val t) : Nock.C a b = st.val (.r i) := by
  rw [ha, hb]; exact (hS.1 i h t e).symm

theorem env_of_val {st : Store} {i : Nat} {y : Nock.Noun} (h : y = st.val (.r i)) : y = st.env i := h

theorem fits_lit {st : Store} {i : Nat} {y : Nock.Noun} (h : y = st.env i) : fits st (Knowledge.lit i) y := h

theorem fits_cellI {st : Store} {a b : Knowledge} {h t : Nock.Noun} (ha : fits st a h) (hb : fits st b t) :
    fits st (Knowledge.cell a b) (Nock.C h t) := ⟨h, t, rfl, ha, hb⟩

open Lean in
/-- The term with the definitions of the file being checked replaced by their values (as often as they name each
other, at most 64 rounds), so that it names only what the imports have and the kernel can be asked in the
environment of the imports.  None when the term names something of the file that has no value to put in (a
theorem, an inductive type, a definition with universe parameters). -/
def linkUnfoldOwn (env ienv : Environment) (e : Expr) : Option Expr := Id.run do
  let mut e := e
  for _ in [0:64] do
    let own := e.getUsedConstants.filter fun c => !ienv.contains c
    if own.isEmpty then return some e
    let mut ok := true
    for c in own do
      match env.find? c with
      | some (.defnInfo d) => if !d.levelParams.isEmpty then ok := false
      | _ => ok := false
    if !ok then return none
    e := e.replace fun x =>
      match x with
      | .const c _ => if ienv.contains c then none else
          match env.find? c with
          | some (.defnInfo d) => some d.value
          | _ => none
      | _ => none
  return none

open Lean in
/-- The kernel's weak head normal form of a closed term, in an environment that is complete. -/
def linkWhnf (ienv : Environment) (e : Expr) : Option Expr :=
  match Kernel.whnf ienv {} e with
  | .ok r => some r
  | .error _ => none

open Lean in
/-- The number a closed term of type `Nat` evaluates to. -/
def linkNatLit (ienv : Environment) (e : Expr) : Option Nat :=
  match linkWhnf ienv e with
  | some (.lit (.natVal n)) => some n
  | some (.const ``Nat.zero _) => some 0
  | _ => none

open Lean in
/-- A closed term of type `Ref`, evaluated: `(true, i)` for `Ref.r i`, `(false, n)` for `Ref.a n`. -/
def linkRefLit (ienv : Environment) (e : Expr) : Option (Bool × Nat) := do
  let r ← linkWhnf ienv e
  if r.isAppOfArity ``Formalization.Link.Ref.r 1 then
    let n ← linkNatLit ienv r.appArg!
    pure (true, n)
  else if r.isAppOfArity ``Formalization.Link.Ref.a 1 then
    let n ← linkNatLit ienv r.appArg!
    pure (false, n)
  else none

open Lean in
def linkRefExpr (r : Bool × Nat) : Expr :=
  mkApp (mkConst (if r.1 then ``Formalization.Link.Ref.r else ``Formalization.Link.Ref.a)) (mkRawNatLit r.2)

open Lean in
/-- What the walk of `linkStoreNounProof` knows and keeps. -/
structure StoreNounWalk where
  /-- the environment right after the imports (complete, so the kernel can be asked without waiting for the
  earlier proofs of the file) -/
  ienv : Environment
  /-- the table's store and the proof that it is well formed (`st`, `store_ok` of the table) -/
  st : Expr
  hS : Expr
  /-- the proofs found so far, by noun and store reference -/
  memo : Std.HashMap (Expr × Bool × Nat) Expr := {}
  /-- formula id ↦ row, for the rows that have a fact `bellJ_formula`; made at the first use -/
  rows : Option (Std.HashMap Nat Nat) := none
  /-- how many more nodes the walk may visit, of `size` -/
  left : Nat := 20000
  size : Nat := 20000
  /-- how often each rule closed a node: an atom, a row by its name, a row by comparison, a cell, a whole noun -/
  used : Array Nat := #[0, 0, 0, 0, 0]

open Lean in
/-- Is the closed term free of anything the environment of the imports does not know? -/
def linkClosed (ienv : Environment) (e : Expr) : Bool :=
  !e.hasFVar && !e.hasMVar && !e.hasLooseBVars && e.getUsedConstants.all fun c => ienv.contains c

open Lean in
/-- The rows of the table of the store `X.store` that have a fact `X.bellJ_formula`, by formula id (the first row of an
id wins).  The rows are numbered from 0 without a gap. -/
def linkRows (ienv : Environment) (p : Name) : Std.HashMap Nat Nat := Id.run do
  let tab := mkConst (Name.str p "table")
  let row := mkConst ``Formalization.Link.Row
  let mut m : Std.HashMap Nat Nat := {}
  unless ienv.contains (Name.str p "table") do return m
  for j in [0:100000] do
    let some f := linkWhnf ienv (mkApp3 (mkConst ``Formalization.Link.Tr.get) row tab (mkRawNatLit j)) | break
    unless f.isAppOfArity ``Option.some 2 do break
    if ienv.contains (Name.str p s!"bell{j}_formula") then
      if let some n := linkNatLit ienv (mkApp (mkConst ``Formalization.Link.Row.f) f.appArg!) then
        unless m.contains n do m := m.insert n j
  return m

open Lean in
/-- **A proof of `y = st.val r` from the facts of the table, without building the store's noun.**

`r` is a noun of the store: an atom, or the id `i` of a cell.  In this order:
1. `i` is the formula id of a row `J` that has the fact `bellJ_formula : (bellAt store table J).fol = formulaJ` of the table's
   first-fact files, and `y` is `formulaJ` (the same name, or a term the kernel finds equal to it, which is a
   comparison of two nouns written with the pill's names): by that fact and one lookup of the row.
2. The store has the parts `(h, t)` of `i` (one lookup, `st.kids i = some (h, t)`) and `y` is a cell, as written or
   after its name is unfolded: the two parts of `y` are the store's nouns `h` and `t` in the same way.
3. The store keeps `i` whole: the table has it as a noun written with the pill's names, and the kernel compares
   `y` with it.
An atom is compared as a number, and a noun that is itself written as a noun of the store (`st.env j`) is
compared by the kernel at once.  Fails (with the reason) when `y` is none of these, when a comparison says no, or
when the walk is longer than `left` nodes; the caller then compares the nouns as before. -/
partial def linkStoreNounProof (y : Expr) (r : Bool × Nat) (up : Bool := false) : StateT StoreNounWalk (Except String) Expr := do
  let s ← get
  if let some pf := s.memo[(y, r)]? then return pf
  if s.left == 0 then throw "the walk is too long"
  set { s with left := s.left - 1 }
  let ienv := s.ienv
  let st := s.st
  let noun := mkConst ``Formalization.Nock.Noun
  let refE := linkRefExpr r
  -- the statement `y = st.val r`, and a proof of a statement that the kernel finds equal to it, as its proof
  let stmt := mkApp3 (mkConst ``Eq [Level.one]) noun y (mkApp2 (mkConst ``Formalization.Link.Store.val) st refE)
  let asStmt (pf : Expr) : Expr := mkApp2 (mkConst ``id [Level.zero]) stmt pf
  let done (k : Nat) (pf : Expr) : StateT StoreNounWalk (Except String) Expr := do
    modify fun s => { s with memo := s.memo.insert (y, r) pf, used := s.used.modify k (· + 1) }
    return pf
  -- a part of a closed noun is closed (`up`): the test, which reads the whole term, is made once from above
  let closed := up || linkClosed ienv y
  if !r.1 then
    -- an atom
    unless closed do throw "an atom of the store against a noun that is not closed"
    let some w := linkWhnf ienv y | throw "the kernel cannot evaluate the noun"
    unless w.isAppOfArity ``Formalization.Nock.Noun.atom 1 do throw "an atom of the store against a cell"
    let some n := linkNatLit ienv w.appArg! | throw "an atom that is no number"
    unless n == r.2 do throw "another atom"
    return ← done 0 (mkApp2 (mkConst ``Eq.refl [Level.one]) noun y)
  -- a noun of the store against a noun of the store (`st.env a = st.env b`, a premise of `fits_door`): the kernel
  -- builds both once and compares; the walk below would take the left side apart cell by cell
  if y.isAppOfArity ``Formalization.Link.Store.env 2 || y.isAppOfArity ``Formalization.Link.Store.val 2 then
    unless closed do throw "a noun of the store that is not closed"
    let rhs := mkApp2 (mkConst ``Formalization.Link.Store.val) st refE
    unless (Kernel.isDefEq ienv {} y rhs).toOption == some true do throw "the noun differs from the store's"
    return ← done 4 (mkApp2 (mkConst ``Eq.refl [Level.one]) noun y)
  let i := mkRawNatLit r.2
  let .const stName _ := st | throw "the store is no table's store"
  let .str p _ := stName | throw "the store is no table's store"
  -- 1. the formula of a row
  let rowFact (j : Nat) (fol : Expr) : Option Expr := do
    let bell := Name.str p s!"bell{j}_formula"
    guard (ienv.contains bell)
    let ci ← ienv.find? bell
    let (_, lhs, rhs) ← ci.type.eq?
    guard (rhs == fol)
    let b := if lhs.isProj then lhs.projExpr! else lhs.appArg!
    guard (b.isAppOfArity ``Formalization.Link.bellAt 3 && b.getArg! 0 == st)
    let natT := mkConst ``Nat
    let rfl := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkApp (mkConst ``Option [Level.zero]) natT)
      (mkApp2 (mkConst ``Option.some [Level.zero]) natT i)
    pure (mkAppN (mkConst ``Formalization.Link.val_of_bell) #[st, b.getArg! 1, b.getArg! 2, fol, i, mkConst bell, rfl])
  let isCell (e : Expr) : Bool :=
    e.isAppOfArity ``Formalization.Nock.C 2 || e.isAppOfArity ``Formalization.Nock.Noun.cell 2
  -- `y` is the name `formulaJ` itself: one lookup of row `J`
  if let .const (.str q nm) _ := y then
    if q == p && nm.startsWith "formula" then
      if let some j := (nm.drop 7).toString.toNat? then
        let row := mkConst ``Formalization.Link.Row
        let tab := mkConst (Name.str p "table")
        if let some f := linkWhnf ienv (mkApp3 (mkConst ``Formalization.Link.Tr.get) row tab (mkRawNatLit j)) then
          if f.isAppOfArity ``Option.some 2 then
            if linkNatLit ienv (mkApp (mkConst ``Formalization.Link.Row.f) f.appArg!) == some r.2 then
              if let some pf := rowFact j y then return ← done 1 pf
  let some kids := linkWhnf ienv (mkApp2 (mkConst ``Formalization.Link.Store.kids) st i)
    | throw "the kernel cannot look up the store"
  let apart := kids.isAppOfArity ``Option.some 2
  -- `y` is another name (of the pill) and the store has the id in parts: the row of the formula id, if there is
  -- one, and a comparison of two names
  -- (the list of rows costs about 600 lookups: it is made for a name, and for a walk that is long already)
  if apart && closed && (!isCell y || s.rows.isSome || s.left + 32 < s.size) then
    let rows ← match s.rows with
      | some m => pure m
      | none =>
        let m := linkRows ienv p
        modify fun s => { s with rows := some m }
        pure m
    if let some j := rows[r.2]? then
      let fol := mkConst (Name.str p s!"formula{j}")
      if let some pf := rowFact j fol then
        if y == fol then return ← done 1 pf
        if (Kernel.isDefEq ienv {} y fol).toOption == some true then return ← done 2 (asStmt pf)
  -- 2. a cell whose parts the store has
  if apart then
    let some pr := linkWhnf ienv kids.appArg! | throw "the kernel cannot look up the store"
    unless pr.isAppOfArity ``Prod.mk 4 do throw "the store's parts are no pair"
    let some h := linkRefLit ienv pr.appFn!.appArg! | throw "the store's part is no reference"
    let some t := linkRefLit ienv pr.appArg! | throw "the store's part is no reference"
    let yc ← if isCell y then pure y else
      if closed then
        match linkWhnf ienv y with
        | some w => if isCell w then pure w else throw "a cell of the store against a noun that is none"
        | none => throw "the kernel cannot evaluate the noun"
      else throw "a cell of the store against a noun that is not written as a cell"
    let a := yc.appFn!.appArg!
    let b := yc.appArg!
    let pa ← linkStoreNounProof a h closed
    let pb ← linkStoreNounProof b t closed
    let he := linkRefExpr h
    let te := linkRefExpr t
    let refT := mkConst ``Formalization.Link.Ref
    let prodT := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) refT refT
    let pair := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) refT refT he te
    let rfl := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkApp (mkConst ``Option [Level.zero]) prodT)
      (mkApp2 (mkConst ``Option.some [Level.zero]) prodT pair)
    let pf := mkAppN (mkConst ``Formalization.Link.val_of_kids) #[st, s.hS, i, he, te, a, b, rfl, pa, pb]
    -- the statement of `val_of_kids` is about `C a b`: the same term as `y`, or what the kernel unfolds `y` to
    return ← done 3 (if y.isAppOfArity ``Formalization.Nock.C 2 then pf else asStmt pf)
  -- 3. a noun that the store keeps whole
  unless closed do throw "a noun the store keeps whole against a noun that is not closed"
  let rhs := mkApp2 (mkConst ``Formalization.Link.Store.val) st refE
  unless (Kernel.isDefEq ienv {} y rhs).toOption == some true do throw "the noun differs from the store's"
  done 4 (mkApp2 (mkConst ``Eq.refl [Level.one]) noun y)

/-- The lists of rows by formula id that `linkRows` has made in this run of Lean, by the name of the table's store:
a file with many goals about one table makes the list once. -/
initialize linkRowsRef : IO.Ref (Std.HashMap Lean.Name (Std.HashMap Nat Nat)) ← IO.mkRef {}

initialize Lean.registerTraceClass `link_store_noun

open Lean Meta in
/-- The proof of a goal `y = st.env i` by `linkStoreNounProof`, or the reason why there is none. -/
def linkEnvProof (type : Expr) : MetaM (Except String (Expr × StoreNounWalk)) := do
  let some (_, lhs, rhs) := type.eq? | return .error "no equation"
  if type.hasMVar then return .error "a value is not fixed yet"
  unless rhs.isAppOfArity ``Formalization.Link.Store.env 2 do return .error "the right side is no noun of a store"
  let st := rhs.getArg! 0
  let ix := rhs.getArg! 1
  let .const stName _ := st | return .error "the store is no table's store"
  let .str p _ := stName | return .error "the store is no table's store"
  let ok := Name.str p "store_ok"
  let env ← getEnv
  let some ienv := env.importEnv? | return .error "no environment of the imports"
  unless ienv.contains ok && ienv.contains stName do return .error "the store is not imported"
  unless linkClosed ienv ix do return .error "the id is not closed"
  let some n := linkNatLit ienv ix | return .error "the id is no number"
  let known := (← linkRowsRef.get)[stName]?
  match (linkStoreNounProof lhs (true, n)).run { ienv, st, hS := mkConst ok, rows := known } with
  | .ok (pf, s) =>
    if known.isNone then
      if let some m := s.rows then linkRowsRef.modify (·.insert stName m)
    return .ok (mkApp4 (mkConst ``Formalization.Link.env_of_val) st (mkRawNatLit n) lhs pf, s)
  | .error e => return .error e

open Lean Meta in
/-- **A proof of `fits st k y` ("the noun `y` fits the knowledge `k`") in one walk over `k` and `y`.**

The knowledge is evaluated by the kernel, one step per node (`raw`: the file's own definitions are replaced by
their values first).  An unknown part is `True.intro`.  A literal `Knowledge.lit i` is `linkStoreNounProof` on the noun, so a noun
the store has in parts is never built.  A known atom against a closed noun is two numbers.  A cell goes into the
two parts of the noun: as written (`C h t`), or, for a closed noun, as the kernel unfolds its name.  A part with
variables is first looked for among the hypotheses: one about the same noun whose knowledge is the same or within
the goal's (the kernel compares).  The walk goes head first and STOPS with an error at the first part it cannot
close, as the steps of `prove_fits` do: a generated proof tries `prove_fits` on rows that do not fit, and a walk that
went on would ask about parts that the old steps never reached.

Why this is a program and not the tactic steps of `prove_fits` alone: every one of those steps asks the elaborator
whether the knowledge has some form (`Knowledge.atom _`, `Knowledge.lit _`, `Knowledge.cell _ _`), and the elaborator answers by
evaluating `Knowledge.slotP st path row.k` with its own, slow evaluator, at every node again.  Measured on the
door of `+run-shape` (`proofs/Link/RunShape/Door.lean`): 4.2 s per fact, the same for each of the nineteen. -/
partial def linkFitsProof (env : Environment) (k y : Expr) (raw : Bool := false) : StateT StoreNounWalk MetaM Expr := do
  let s ← get
  let ienv := s.ienv
  let st := s.st
  let k0? := if raw then linkUnfoldOwn env ienv k else some k
  -- a hypothesis about the same noun: with the same knowledge, or with one within the goal's (`le_sound`)
  let fromHyp : MetaM (Option Expr) := do
    let some kq := k0? | return none
    if y.hasMVar || kq.hasFVar || kq.hasMVar then return none
    let mut rest : Array (Expr × Expr × Expr) := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let dt ← instantiateMVars d.type
      unless dt.isAppOfArity ``Formalization.Link.fits 3 && dt.getArg! 2 == y && dt.getArg! 0 == st do continue
      let kh := dt.getArg! 1
      let some kh0 := linkUnfoldOwn env ienv kh | continue
      if kh0.hasFVar || kh0.hasMVar then continue
      if (Kernel.isDefEq ienv {} kh0 kq).toOption == some true then return some d.toExpr
      rest := rest.push (d.toExpr, kh, kh0)
    for (h, kh, kh0) in rest do
      let le := mkApp3 (mkConst ``Formalization.Link.Knowledge.le) st kh0 kq
      if ((linkWhnf ienv le).map fun r => r.isConstOf ``Bool.true) == some true then
        let rfl := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
        return some (mkAppN (mkConst ``Formalization.Link.le_sound) #[st, s.hS, k, kh, y, rfl, h])
    return none
  let later : StateT StoreNounWalk MetaM Expr := do
    if let some pf ← fromHyp then return pf
    throwError "link_fits_walk: a part is left open"
  let some k0 := k0? | return ← later
  if k0.hasFVar || k0.hasMVar then return ← later
  let some kw := linkWhnf ienv k0 | return ← later
  if kw.isConstOf ``Formalization.Link.Knowledge.any then return mkConst ``True.intro
  if kw.isAppOfArity ``Formalization.Link.Knowledge.lit 1 then
    let some n := linkNatLit ienv kw.appArg! | return ← later
    if y.hasMVar then return ← later
    match (linkStoreNounProof y (true, n)).run s with
    | .ok (pf, s') =>
      set s'
      let i := mkRawNatLit n
      return mkApp4 (mkConst ``Formalization.Link.fits_lit) st i y
        (mkApp4 (mkConst ``Formalization.Link.env_of_val) st i y pf)
    | .error _ => return ← later
  if kw.isAppOfArity ``Formalization.Link.Knowledge.atom 1 then
    let some n := linkNatLit ienv kw.appArg! | return ← later
    let refl := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Formalization.Nock.Noun) y
    -- a known atom against a closed noun: two numbers
    if linkClosed ienv y then
      if let some w := linkWhnf ienv y then
        if w.isAppOfArity ``Formalization.Nock.Noun.atom 1 && linkNatLit ienv w.appArg! == some n then return refl
      return ← later
    if let some pf ← fromHyp then return pf
    -- against an atom with variables in it (`A g.re`, the mode of a `gen` that is a record update): the
    -- elaborator's comparison, which is what `exact rfl` did here.  Only for these two forms: on any other noun
    -- (the result of a run, say) the elaborator would start to evaluate it.
    let benign := y.isAppOfArity ``Formalization.Nock.A 1 || y.isAppOfArity ``Formalization.Nock.Noun.atom 1 ||
      (match y.getAppFn with | .const (.str _ "modeNoun") _ => true | _ => false)
    if benign && !y.hasMVar then
      if ← isDefEq y (mkApp (mkConst ``Formalization.Nock.A) (mkNatLit n)) then return refl
    throwError "link_fits_walk: a part is left open"
  if kw.isAppOfArity ``Formalization.Link.Knowledge.cell 2 then
    let isCell (e : Expr) : Bool :=
      e.isAppOfArity ``Formalization.Nock.C 2 || e.isAppOfArity ``Formalization.Nock.Noun.cell 2
    let closed := linkClosed ienv y
    -- a noun with variables: a hypothesis about the whole of it comes before its parts
    unless closed do
      if let some pf ← fromHyp then return pf
    let yc := if isCell y then some y else
      if closed then (linkWhnf ienv y).filter isCell else none
    let some yc := yc | throwError "link_fits_walk: a part is left open"
    let a := kw.appFn!.appArg!
    let b := kw.appArg!
    let h := yc.appFn!.appArg!
    let t := yc.appArg!
    let pa ← linkFitsProof env a h
    let pb ← linkFitsProof env b t
    return mkAppN (mkConst ``Formalization.Link.fits_cellI) #[st, a, b, h, t, pa, pb]
  later

end Formalization.Link

/-- `y = st.env i` for a table's store `st`, from the facts of the table's first-fact files (`linkStoreNounProof`).  Fails
when they do not give it; it never builds the store's noun of a cell that the store has in parts.
`set_option trace.link_store_noun true` shows how often each rule was used. -/
syntax "link_store_noun" : tactic

open Lean Elab Tactic Meta in
elab_rules : tactic
  | `(tactic| link_store_noun) => withMainContext do
  let goal ← getMainGoal
  let type ← instantiateMVars (← goal.getType)
  match ← Formalization.Link.linkEnvProof type with
  | .ok (pf, s) =>
    trace[link_store_noun] "atoms {s.used[0]!}, rows by name {s.used[1]!}, rows by comparison {s.used[2]!}, cells {s.used[3]!}, whole nouns {s.used[4]!}; {s.size - s.left} of {s.size} nodes"
    goal.assign pf
  | .error e => throwError "link_store_noun: {e}"

/-- `fits st k y` for a table's store `st` by one walk over the knowledge and the noun (`linkFitsProof`).  It fails
at the first part the walk cannot close (a variable noun with no hypothesis about it); `prove_fits` then goes on
with its other steps.  `set_option trace.link_store_noun true` shows how often each rule of `linkStoreNounProof` was used. -/
syntax "link_fits_walk" : tactic

open Lean Elab Tactic Meta in
elab_rules : tactic
  | `(tactic| link_fits_walk) => withMainContext do
  let goal ← getMainGoal
  let t ← instantiateMVars (← goal.getType)
  unless t.isAppOfArity ``Formalization.Link.fits 3 do throwError "link_fits_walk: the goal is no `fits`"
  let st := t.getArg! 0
  let .const stName _ := st | throwError "link_fits_walk: the store is no table's store"
  let .str p _ := stName | throwError "link_fits_walk: the store is no table's store"
  let ok := Name.str p "store_ok"
  let env ← getEnv
  let some ienv := env.importEnv? | throwError "link_fits_walk: no environment of the imports"
  unless ienv.contains ok && ienv.contains stName do throwError "link_fits_walk: the store is not imported"
  let known := (← Formalization.Link.linkRowsRef.get)[stName]?
  let (pf, s) ← (Formalization.Link.linkFitsProof env (t.getArg! 1) (t.getArg! 2) true).run
    { ienv, st, hS := mkConst ok, rows := known }
  if known.isNone then
    if let some m := s.rows then Formalization.Link.linkRowsRef.modify (·.insert stName m)
  trace[link_store_noun] "link_fits_walk: atoms {s.used[0]!}, rows by name {s.used[1]!}, rows by comparison {s.used[2]!}, cells {s.used[3]!}, whole nouns {s.used[4]!}; {s.size - s.left} of {s.size} nodes"
  goal.assign pf
  replaceMainGoal []

/-- `link_goal_fits_atom` fails unless the goal can be "this noun fits a known atom": the goal is `fits st k y` as
written, and the knowledge `k`, evaluated by the kernel, is `Knowledge.atom _`.  Where `k` cannot be evaluated here (it
holds a variable) the test passes.  It stands in front of the atom rule of `prove_fits`
(`proofs/Link/Support/MoldsGen.lean`): that rule's `refine (show fits _ (Knowledge.atom _) _ from ?_)` asks the elaborator
whether the goal has this form, and on a goal that does not have it the elaborator first evaluates the knowledge
with its own slow evaluator, or opens `fits` against a goal that is no `fits` at all (about one second each time on
a subject of the trap of `+run`, six times in one case of that trap). -/
syntax "link_goal_fits_atom" : tactic

open Lean Elab Tactic Meta in
elab_rules : tactic
  | `(tactic| link_goal_fits_atom) => withMainContext do
  let t := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
  unless t.isAppOfArity ``Formalization.Link.fits 3 do throwError "link_goal_fits_atom: the goal is no `fits`"
  let env ← getEnv
  let some ienv := env.importEnv? | return
  let some k0 := Formalization.Link.linkUnfoldOwn env ienv (t.getArg! 1) | return
  if k0.hasFVar || k0.hasMVar then return
  let some kw := Formalization.Link.linkWhnf ienv k0 | return
  unless kw.isAppOfArity ``Formalization.Link.Knowledge.atom 1 do
    throwError "link_goal_fits_atom: the knowledge is no atom"
