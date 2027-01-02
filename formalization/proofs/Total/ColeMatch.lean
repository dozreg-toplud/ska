import proofs.Sound.Analysis.PokeLeavesAnalysis
import proofs.Sound.Analysis.TidyRet
import proofs.Model.Hoon.Mug
import proofs.Link.Hoon.Maps
import proofs.Link.Hoon.Axis

/-!
# `+cole-match` and `+ska-cole-update`

The tail of `+ska-poke` (Hoon 2196) hands the long state to `+ska-cole-update` (Hoon 1412), which matches the NEW
bells of the poke against the registered cores (`+cole-match`, Hoon 1350) and writes `call.cole.jets`.  The scan of
the instance did not write `cole`.

The registrations are the parameter `R` of the scan model (`+register-fast` is the field `registerFast` of `Env`).
What the tail of `+ska-poke` reads of them is the record `RegsX`: the nouns of `core.regs` (a `(jug path sock)`) and
`arms.regs` (a `(jug ^ path)`), the noun of `(flop new.regs)`, and the registrations with `new` emptied (Hoon 2071:
the analysis starts from `[root core batt arms ~]:jets.lon`).

Every definition is computable, and written arm by arm; a crash is `none`.

* `setHasN`: `+has:in` on the noun of a set; `getF mugF` (`proofs/Link/Hoon/Maps.lean`) is `+get:by`.
* `cmFolD`: `fol-loop` (Hoon 1399 to 1406) on the data of a sock known whole.
* `cmTemplate`: the body of `template-loop` for one template (Hoon 1381 to 1398).  ITS ONE CRASH is `+huge:so`.
* `cmTemplates`: `template-loop`, the set of templates in the order node, left, right.
* `pathOfNoun`: the path that a key of `core` is.  `cmPaths`: `path-loop`, the map of the cores in the order node,
  left, right.
* `coleMatch`: `+cole-match`.  `some none` is `~`, `some (some ⟨path, axis⟩)` a ring.
* `coleUpdate`: `+ska-cole-update` on the new bells with their `seek`, in the order of `~(rep in new-bells)`;
  `+cole-put` writes `call.cole` (`back.cole` is not in the state of the instance: a `%full` poke does not read it).

`hot` (the set of rings with a driver) is a predicate on a path and an axis; the instance reads `jets-hot` as empty.
The scan with this tail (`scanX`), the new bells (`newSeeks`) and the gate `jetted` (`jetX`) are in `ScanLoop.lean`.

IT RETURNS (`coleUpdate_ret`): `+huge:so` returns on tidy socks (`huge_tidy`), so `+ska-cole-update` returns when
the bells it is given have tidy socks and every template of `core` is the noun of a tidy sock (`CoreOK`).

* `CodeTidy`: every bell of the code table has a tidy sock.  `skaPokeB_codeTidy`: the scan keeps it (a new bell is
  `[bake fol]`, and a bake is the code requirement of a bell with a datum, or a `+norm-sock`).
* `RegsOK X`: what is asked of the readers `X` of the registrations: every template of `core` is the noun of a tidy
  sock.  It is a statement about
  `+register-fast` (`+register-template` normalizes the template it stores), proved by `regsOK_N`
  (`RegFastRet.lean`).
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.Hoon
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-- **What the tail of `+ska-poke` reads of the registrations.** -/
structure RegsX (R : Type) where
  /-- `core.regs`, the noun of a `(jug path sock)` -/
  core : R → Noun
  /-- `arms.regs`, the noun of a `(jug ^ path)` -/
  arms : R → Noun
  /-- `(flop new.regs)`, the registrations of the product -/
  new : R → Noun
  /-- the registrations with `new` emptied: what the next analysis starts from -/
  fresh : R → R

/-- A sock from its noun. -/
def sockOfNoun? : Noun → Option Sock
  | Noun.atom v => if v = Tag.void then some Sock.void else none
  | Noun.cell c d => (Cape.ofNoun? c).map fun c' => Sock.mk c' d

theorem sockOfNoun?_toNoun (s : Sock) : sockOfNoun? s.toNoun = some s := by
  cases s with
  | void => simp [Sock.toNoun, sockOfNoun?]
  | mk c d => simp [Sock.toNoun, sockOfNoun?, Cape.ofNoun?_toNoun]

/-- `+has:in` on the noun of a set. -/
def setHasN (b : Noun) : Noun → Bool
  | Noun.cell n (Noun.cell l r) => if b = n then true else if gorF mugF b n then setHasN b l else setHasN b r
  | _ => false

/-- `fol-loop` of `+cole-match` (Hoon 1399 to 1406) on the data of a sock that is known whole: the axis of the
formula in the battery, looked for in the head first, under cells whose head is a cell. -/
def cmFolD (fol : Noun) : Noun → Nat → Option Nat
  | Noun.cell (Noun.cell a b) t, axis =>
    if Noun.cell (Noun.cell a b) t = fol then some axis else
      match cmFolD fol (Noun.cell a b) (pegF axis 2) with
      | some x => some x
      | none => cmFolD fol t (pegF axis 3)
  | d, axis => if d = fol then some axis else none

/-- `fol-loop` at a sock: nothing unless the sock has a noun and is known whole. -/
def cmFol (fol : Noun) (tf : Sock) (axis : Nat) : Option Nat :=
  match tf with
  | Sock.void => none
  | Sock.mk c d => if Ca.all c then cmFolD fol d axis else none

/-- **One template** (Hoon 1381 to 1398).  Outer `none`: the crash of `+huge:so`. -/
def cmTemplate (b : Bell) (seek : Cape) (hot : Noun → Nat → Bool) (path : Noun) (tem : Sock) :
    Option (Option Nat) :=
  let sought : Bool := match tem with
    | Sock.mk c _ => !(Ca.yea (Ca.int seek c)).isEmpty
    | Sock.void => false
  if sought then some none else
    (So.huge b.less tem).bind fun nest =>
      if !(nest || So.jibe b.less tem) then some none else
        match cmFol b.fol (So.hed tem) 2 with
        | none => some none
        | some axe => some (if nest || hot path axe then some axe else none)

/-- **`template-loop`** (Hoon 1373 to 1380) on the noun of the set of templates. -/
def cmTemplates (b : Bell) (seek : Cape) (hot : Noun → Nat → Bool) (path : Noun) : Noun → Option (Option Nat)
  | Noun.cell n (Noun.cell l r) =>
    (sockOfNoun? n).bind fun tem =>
      (cmTemplate b seek hot path tem).bind fun m =>
        match m with
        | some a => some (some a)
        | none =>
          (cmTemplates b seek hot path l).bind fun x =>
            match x with
            | some a => some (some a)
            | none => cmTemplates b seek hot path r
  | _ => some none

/-- The path that a key of `core` is: the atoms of a list noun.  `core` is a `(jug path sock)`, so a key is the noun
of a list of atoms, and this reads it back (on any other noun: a head that is a cell reads `0`). -/
def pathOfNoun : Noun → List Nat
  | Noun.cell (Noun.atom a) t => a :: pathOfNoun t
  | Noun.cell (Noun.cell _ _) t => 0 :: pathOfNoun t
  | Noun.atom _ => []

/-- **Every key of the map noun is the noun of a path.**  The link of `+cole-match` needs it of `core`: the Nock gives
the key as it is in the jug, the model the path that it reads off it. -/
def PathKeys (a : Noun) : Prop := ∀ p q, Get a p q → listNoun A (pathOfNoun p) = p

theorem pathOfNoun_listNoun : ∀ l : List Nat, pathOfNoun (listNoun A l) = l
  | [] => rfl
  | a :: l => congrArg (a :: ·) (pathOfNoun_listNoun l)

/-- Keys that are nouns of lists of atoms are nouns of paths. -/
theorem pathKeys_of_lists {a : Noun} (h : ∀ p q, Get a p q → ∃ l : List Nat, p = listNoun A l) : PathKeys a := by
  intro p q hg
  obtain ⟨l, rfl⟩ := h p q hg
  rw [pathOfNoun_listNoun]

/-- **`path-loop`** (Hoon 1362 to 1371) on the noun of `core`. -/
def cmPaths (b : Bell) (seek : Cape) (hot : Noun → Nat → Bool) (cands : Noun) : Noun → Option (Option Ring)
  | Noun.cell (Noun.cell p q) (Noun.cell l r) =>
    (if setHasN p cands then cmTemplates b seek hot p q else some none).bind fun m =>
      match m with
      | some a => some (some ⟨pathOfNoun p, a⟩)
      | none =>
        (cmPaths b seek hot cands l).bind fun x =>
          match x with
          | some rg => some (some rg)
          | none => cmPaths b seek hot cands r
  | _ => some none

/-- **`+cole-match`** (Hoon 1350): the ring of the arm a bell is, by the registered cores.  Outer `none` is a
crash, `some none` is `~`. -/
def coleMatch (b : Bell) (seek : Cape) (core arms : Noun) (hot : Noun → Nat → Bool) : Option (Option Ring) :=
  match getF mugF b.fol arms with
  | some (Noun.cell _ cands) => if cands = A 0 then some none else cmPaths b seek hot cands core
  | _ => some none

/-- One step of `+ska-cole-update` (Hoon 1417 to 1424): `+cole-match` of a new bell, and `+cole-put`. -/
def coleStep (core arms : Noun) (hot : Noun → Nat → Bool) (c : M Bell Ring) (p : Bell × Cape) :
    Option (M Bell Ring) :=
  (coleMatch p.1 p.2 core arms hot).map fun r =>
    match r with
    | none => c
    | some rg => Treap.put c p.1 rg

/-- **`+ska-cole-update`** (Hoon 1412) on the new bells with their `seek`. -/
def coleUpdate (core arms : Noun) (hot : Noun → Nat → Bool) :
    List (Bell × Cape) → M Bell Ring → Option (M Bell Ring)
  | [], c => some c
  | p :: l, c => (coleStep core arms hot c p).bind fun c' => coleUpdate core arms hot l c'

/-! ## It returns -/

/-- Every template of a set is the noun of a tidy sock. -/
def TemsOK : Noun → Prop
  | Noun.cell n (Noun.cell l r) => (∃ s, sockOfNoun? n = some s ∧ Tidy s) ∧ TemsOK l ∧ TemsOK r
  | _ => True

/-- Every template of `core` is the noun of a tidy sock. -/
def CoreOK : Noun → Prop
  | Noun.cell (Noun.cell _ q) (Noun.cell l r) => TemsOK q ∧ CoreOK l ∧ CoreOK r
  | _ => True

/-- **What is asked of the readers of the registrations.** -/
structure RegsOK (X : RegsX R) : Prop where
  core : ∀ r, CoreOK (X.core r)

theorem cmTemplate_ret {b : Bell} (hb : Tidy b.less) (seek : Cape) (hot : Noun → Nat → Bool) (path : Noun)
    {tem : Sock} (ht : Tidy tem) : ∃ r, cmTemplate b seek hot path tem = some r := by
  obtain ⟨x, hx⟩ := huge_tidy hb ht
  unfold cmTemplate
  simp only [hx, Option.bind_some]
  repeat' split
  all_goals exact ⟨_, rfl⟩

theorem cmTemplates_ret {b : Bell} (hb : Tidy b.less) (seek : Cape) (hot : Noun → Nat → Bool) (path : Noun) :
    ∀ t, TemsOK t → ∃ r, cmTemplates b seek hot path t = some r
  | Noun.cell n (Noun.cell l r), h => by
    simp only [TemsOK] at h
    obtain ⟨⟨s, hs, ht⟩, hl, hr⟩ := h
    obtain ⟨m, hm⟩ := cmTemplate_ret hb seek hot path ht
    obtain ⟨xl, hxl⟩ := cmTemplates_ret hb seek hot path l hl
    obtain ⟨xr, hxr⟩ := cmTemplates_ret hb seek hot path r hr
    simp only [cmTemplates, hs, hm, hxl, hxr, Option.bind_some]
    cases m with
    | some a => exact ⟨_, rfl⟩
    | none => cases xl <;> exact ⟨_, rfl⟩
  | Noun.atom _, _ => ⟨none, by simp [cmTemplates]⟩
  | Noun.cell _ (Noun.atom _), _ => ⟨none, by simp [cmTemplates]⟩

theorem cmPaths_ret {b : Bell} (hb : Tidy b.less) (seek : Cape) (hot : Noun → Nat → Bool) (cands : Noun) :
    ∀ t, CoreOK t → ∃ r, cmPaths b seek hot cands t = some r
  | Noun.cell (Noun.cell p q) (Noun.cell l r), h => by
    simp only [CoreOK] at h
    obtain ⟨hq, hl, hr⟩ := h
    obtain ⟨m, hm⟩ : ∃ m, (if setHasN p cands then cmTemplates b seek hot p q else some none) = some m := by
      split
      · exact cmTemplates_ret hb seek hot p q hq
      · exact ⟨_, rfl⟩
    obtain ⟨xl, hxl⟩ := cmPaths_ret hb seek hot cands l hl
    obtain ⟨xr, hxr⟩ := cmPaths_ret hb seek hot cands r hr
    simp only [cmPaths, hm, hxl, hxr, Option.bind_some]
    cases m with
    | some a => exact ⟨_, rfl⟩
    | none => cases xl <;> exact ⟨_, rfl⟩
  | Noun.atom _, _ => ⟨none, by simp [cmPaths]⟩
  | Noun.cell (Noun.atom _) _, _ => ⟨none, by simp [cmPaths]⟩
  | Noun.cell (Noun.cell _ _) (Noun.atom _), _ => ⟨none, by simp [cmPaths]⟩

/-- **`+cole-match` returns** at a bell with a tidy sock, on cores whose templates are nouns of tidy socks. -/
theorem coleMatch_ret {b : Bell} (hb : Tidy b.less) (seek : Cape) {core : Noun} (hc : CoreOK core) (arms : Noun)
    (hot : Noun → Nat → Bool) : ∃ r, coleMatch b seek core arms hot = some r := by
  unfold coleMatch
  split
  · split
    · exact ⟨_, rfl⟩
    · exact cmPaths_ret hb seek hot _ core hc
  · exact ⟨_, rfl⟩

/-- **`+ska-cole-update` returns** on bells with tidy socks. -/
theorem coleUpdate_ret {core : Noun} (hc : CoreOK core) (arms : Noun) (hot : Noun → Nat → Bool) :
    ∀ (l : List (Bell × Cape)) (c : M Bell Ring), (∀ p ∈ l, Tidy p.1.less) →
      ∃ c', coleUpdate core arms hot l c = some c'
  | [], c, _ => ⟨c, rfl⟩
  | p :: l, c, h => by
    obtain ⟨r, hr⟩ := coleMatch_ret (h p List.mem_cons_self) p.2 hc arms hot
    simp only [coleUpdate, coleStep, hr, Option.map_some, Option.bind_some]
    exact coleUpdate_ret hc arms hot l _ (fun q hq => h q (List.mem_cons_of_mem _ hq))

/-! ## The bells of the code table have tidy socks -/

/-- Every bell of the code table has a tidy sock. -/
def CodeTidy (code : M Bell (VarEntry M)) : Prop := ∀ bl ve, Treap.get code bl = some ve → Tidy bl.less

theorem codeTidy_empty : CodeTidy (Treap.empty : M Bell (VarEntry M)) :=
  fun bl ve h => by simp [Treap.get_empty] at h

/-- **The scan keeps `CodeTidy`**: a new bell is `[bake fol]`, and a bake is the code requirement of a bell with a
datum (tidy, `poke_bakeTP`) or a `+norm-sock` (tidy, `tidy_normSockH`). -/
theorem skaPokeB_codeTidy {lib : Lib} (env : Env R) {jet : (Bell → Option Datum) → R → Bell → Bool}
    {fold frozen : Bool} {n : Nat} {bf : BEnv M → Nat} {s f : Noun} {L L' : LongB M} {reg reg' : R} {rb : Bell}
    (hinv : InvB lib L) (hT : CodeTidy L.code)
    (h : skaPokeB env jet fold frozen n bf (Sock.mk Cape.yes s, f) L reg = some (rb, L', reg')) :
    CodeTidy L'.code := by
  unfold skaPokeB at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨pr, dats, memo', rd, reg''⟩, hsk, ⟨baked, vars'⟩, hbg, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  dsimp only at hbg ⊢
  have htp := PokeM.poke_bakeTP (jet := fun (_ : Unit) (_ : Unit) => jet) (fold := fold) (frozen := frozen)
    (j := ()) (hot := ()) hinv hsk
  generalize hE : pokeEnv (jet (pokeDat dats memo') reg'') fold frozen L.vars (Sock.mk Cape.yes s, f) dats memo' rd
    = E at hbg
  unfold bakeGraph at hbg
  simp only [Option.bind_eq_some_iff] at hbg
  obtain ⟨st, hloop, hfin⟩ := hbg
  obtain ⟨f1, -, -, -⟩ := finalFold_spec E st _ _ _ _ _ hfin
  have hnorm := bakes_norm hloop
  intro bl ve hb
  have hb' : realOf (addCode L.code (newCode L.code baked)) bl = some ve.nomm := by
    simp only [realOf]
    rw [hb]
    rfl
  rw [realOf_add] at hb'
  split at hb'
  · rename_i nb0 hr
    obtain ⟨ve0, hve0, -⟩ := Option.map_eq_some_iff.mp hr
    exact hT bl ve0 hve0
  · simp only [Option.map_eq_some_iff] at hb'
    obtain ⟨ve', hve', -⟩ := hb'
    rcases f1 _ ve' hve' with h0 | ⟨e, hel, rfl, d, sites, hd, -⟩
    · simp [Treap.get_empty] at h0
    · rcases hnorm e.1 e.2 ((Treap.mem_rap _ _ _).mp hel) with he | he
      · show Tidy e.2
        rw [he]
        exact (htp e.1 d (by rw [← hE] at hd; exact hd)).1
      · obtain ⟨_, hs0⟩ := he
        exact tidy_normSockH hs0

end Formalization.SkaModel.Total
