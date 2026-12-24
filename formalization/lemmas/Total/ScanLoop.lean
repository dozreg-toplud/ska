import lemmas.Total.SccLoopRet
import lemmas.Total.ScanTab
import lemmas.Ska.Tarjan
import lemmas.Ska.PokeAna
import lemmas.Total.ColeMatch

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The scan with the poke's own `+tarjan` and SCC loop (track TOT, run sixteen, task 2): the model

`skaPokeB` (`lemmas/Ska/PokeBake.lean`) is `+ska-poke` up to the code table.  The Hoon goes on (1865 to 1910):
`+tarjan` on the graph of `new-code`, flopped (callees first), then the SCC loop, which writes `pure` and `total` of
every new entry of `code.long-ska` with `+eval-finalized`.  This file is the model of that tail, on the treaps of the
state, and the scan arm that is `skaPokeB` followed by it:

* `newCodeOf old new`: `new-code` (Hoon 1856), read back from the two code tables: the entries of the new table whose
  bell has no entry in the old one.  (`skaPokeB` hands back the table with `new-code` already added; the entries it
  added are exactly these, `addCode_get`.)
* `newJug`, `newGraph`: the jug that `+tarjan` is given (Hoon 1870 to 1875: each new bell with those of its `calls`
  that are new), as the graph of the model `tarjanM` (`lemmas/Ska/Tarjan.lean`): keys in the order of `~(rep by g)`,
  kids in the order of `~(rep in kids)`.  `onceK` erases a second entry of a key: nothing on a treap.
* `newSccs`: `sccs` (Hoon 1865 to 1869): `~` on an empty `new-code` (the Hoon tests `=(~ new-code)`), else the list
  of `tarjanM`, reversed, each component as a set.
* `sccStepT`, `sccLoopT`: the SCC loop (Hoon 1877 to 1910) on the map of flags: the members of an SCC are put with
  `[| |]` in the order of `~(rep in scc)`, then each gets `+eval-finalized` of the table so far, in the same order.
  The map of flags is the pair `pure`, `total` of the entries of `code.long-ska`; the nomms are those of the table
  the scan leaves (the loop reads the nomm of the member it evaluates, which is there, and the FLAGS of its callees).
* `scanX`: `skaPokeB` at a root identity from the registrations with `new` emptied, then `newSccs`, then `sccLoopT`
  from the flags of the state, then `+ska-cole-update` on the new bells (`coleUpdate`, `ColeMatch.lean`, since run
  seventeen); the flags and the rings it leaves are WRITTEN INTO THE STATE (`JX.flags`, `JX.cole`).  `scanArmX` is
  `scanX` at the root `[&+sub fol]` of `%full`.  `jetX` is the gate `jetted` of `+ska-poke`.

`JX` is the rest of `long-ska` as the instance has it: the registrations of the scan model (`reg`), the rings
`call.cole.jets` (`cole`), and the flags of the code table (`flags`).

`get_sccStepT`, `get_sccLoopT`: on the lookups, the loop on the treap is `PokeF.sccStep` / `PokeF.sccLoop`
(`lemmas/Ska/PokeFlags.lean`), the model that `sccLoop_ret` (`SccLoopRet.lean`) is about.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Formalization.SkaModel.PokeM Formalization.SkaModel.PokeF Formalization.Tarjan

variable {M : Type → Type → Type} [Treap M] {R H : Type}

/-- The bells of a map in the order of `~(tap by m)` / `~(tap in s)`. -/
def tapKeys {ν : Type} (m : M Bell ν) : List Bell := (Treap.tap m).map Prod.fst

/-- The bells of a map in the order in which `~(rep by m)` / `~(rep in s)` visits them. -/
def rapKeys {ν : Type} (m : M Bell ν) : List Bell := (Treap.rap m).map Prod.fst

/-- **The rest of `long-ska` in the instance**: the registrations of the scan model, `call.cole.jets`, and the
flags `pure`, `total` of the entries of `code.long-ska`. -/
structure JX (M : Type → Type → Type) (R : Type) where
  reg : R
  cole : M Bell Noun
  flags : M Bell (Bool × Bool)

/-- **`new-code`** (Hoon 1856), read back from the code table before the poke and the one after it. -/
def newCodeOf (old new : M Bell (VarEntry M)) : M Bell (VarEntry M) :=
  (Treap.rap new).foldl (fun acc p => if Treap.has old p.1 then acc else Treap.put acc p.1 p.2) Treap.empty

/-- The jug that `+tarjan` is given (Hoon 1870 to 1875). -/
def newJug (nc : M Bell (VarEntry M)) : M Bell (M Bell Unit) :=
  (Treap.rap nc).foldl (fun acc p =>
    Treap.put acc p.1 (Treap.silt ((tapKeys p.2.calls).filter fun c => Treap.has nc c))) Treap.empty

/-- A graph with the later entries of a key erased.  On a treap it changes nothing (`~(rep by g)` visits a key
once); the class `Treap` has no law that says so, and `tarjanM_spec` asks for distinct keys. -/
def onceK : Gr Bell → Gr Bell
  | [] => []
  | p :: G => p :: (onceK G).filter fun q => !decide (q.1 = p.1)

/-- The graph of the model `tarjanM`: the keys of the jug in `rep` order, each with its kids in `rep` order. -/
def newGraph (nc : M Bell (VarEntry M)) : Gr Bell :=
  onceK ((Treap.rap (newJug nc)).map fun p => (p.1, rapKeys p.2))

/-- **`sccs`** (Hoon 1865 to 1875): `~` when there is no new code, else `+tarjan`'s list flopped, each component
the set of its members. -/
def newSccs (nc : M Bell (VarEntry M)) : Option (List (M Bell Unit)) :=
  if (Treap.tap nc).isEmpty then some []
  else (tarjanM (newGraph nc)).map fun L => L.reverse.map fun S => Treap.silt S

/-- One SCC of the loop (Hoon 1882 to 1910) on the map of flags. -/
def sccStepT (nm : Bell → Option Nomm) (fl : M Bell (Bool × Bool)) (scc : M Bell Unit) :
    Option (M Bell (Bool × Bool)) :=
  (rapKeys scc).foldl (fun acc b => acc.bind fun f =>
      (evalFin nm (fun c => Treap.get f c) b).map fun pt => Treap.put f b pt)
    (some ((rapKeys scc).foldl (fun acc b => Treap.put acc b (false, false)) fl))

/-- **The SCC loop** (Hoon 1877 to 1910) on the map of flags. -/
def sccLoopT (nm : Bell → Option Nomm) (fl : M Bell (Bool × Bool)) : List (M Bell Unit) → Option (M Bell (Bool × Bool))
  | [] => some fl
  | s :: l => (sccStepT nm fl s).bind fun fl' => sccLoopT nm fl' l

/-- The new bells of a poke with their `seek`, in the order of `~(rep in ~(key by new-code))`. -/
def newSeeks (old new : M Bell (VarEntry M)) : List (Bell × Cape) :=
  (Treap.rap (newCodeOf old new)).map fun p => (p.1, p.2.seek)

/-- **The gate `jetted`** of `+ska-poke` (Hoon 1845 to 1850): a bell with a ring, or one that `+cole-match` gives a
ring by the registrations so far, this poke's included; no ring is hot.  The gate has no crash channel in the scan
model (`Bool`): where `+cole-match` would crash it answers "no". -/
def jetX (X : RegsX R) : H → JX M R → (Bell → Option Datum) → R → Bell → Bool :=
  fun _ j dat reg c =>
    (Treap.get j.cole c).isSome ||
      match coleMatch c (match dat c with | none => Cape.yes | some d => d.seek) (X.core reg) (X.arms reg)
          (fun _ _ => false) with
      | some (some _) => true
      | _ => false

/-- The registrations the analysis of a poke starts from: those of the state with `new` emptied (Hoon 1819). -/
def regX (X : RegsX R) : JX M R → R := fun j => X.fresh j.reg

/-- **The scan of a poke with its tail** (`+ska-poke`, Hoon 1812 to 1935): `skaPokeB` at a root identity from the
registrations with `new` emptied, then `+tarjan` on `new-code` (`newSccs`), the SCC loop from the flags of the state
(`sccLoopT`), and `+ska-cole-update` on the new bells (`coleUpdate`, with no ring hot).  The flags and `call.cole`
are written into the state; the product carries `(flop new.regs)`. -/
def scanX (env : Env R) (jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool) (fold frozen : Bool)
    (n : Nat) (bf : BEnv M → Nat) (X : RegsX R) (root : Ident) (L : LongB M) (j : JX M R) (hot : H) :
    Option (Bell × LongB M × JX M R × Noun) :=
  (skaPokeB env (jet hot j) fold frozen n bf root L (X.fresh j.reg)).bind fun r =>
    (newSccs (newCodeOf L.code r.2.1.code)).bind fun sccs =>
      (sccLoopT (realOf r.2.1.code) j.flags sccs).bind fun fl =>
        (coleUpdate (X.core r.2.2) (X.arms r.2.2) (fun _ _ => false) (newSeeks L.code r.2.1.code) j.cole).map
          fun cole => (r.1, r.2.1, ({ reg := X.fresh r.2.2, cole := cole, flags := fl } : JX M R), X.new r.2.2)

/-- **The scan arm of `%full`**: `scanX` at the root `[&+sub fol]`, at the fuel `fuel s f L j` of the analysis.
AT AN ATOM FORMULA IT IS `none` (track ST, run two, ruling F1 of 2026-12-23: the model follows the Hoon): `+poke`
starts with `+validate-ovum`, `;;(ovum n)` at the mold `[%full sub=* fol=^]` (Hoon 9858, 9881), so a `%full` poke
with an atom formula crashes before anything runs (executed: `S/st/fullatom.hoon`).  Without the test the analysis
answered an atom formula (`Shape.other`: the crash `Nomm.n0 0`) and the pill link of `+poke` was false there. -/
def scanArmX (env : Env R) (jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool) (fold frozen : Bool)
    (fuel : Noun → Noun → LongB M → JX M R → Nat) (bf : BEnv M → Nat) (X : RegsX R) :
    Noun → Noun → LongB M → JX M R → H → Option (Bell × LongB M × JX M R × Noun) :=
  fun s f L j hot =>
    match f with
    | Noun.atom _ => none
    | Noun.cell _ _ => scanX env jet fold frozen (fuel s f L j) bf X (Sock.mk Cape.yes s, f) L j hot

/-- The scan arm at an atom formula does not return. -/
theorem scanArmX_atom (env : Env R) (jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool) (fold frozen : Bool)
    (fuel : Noun → Noun → LongB M → JX M R → Nat) (bf : BEnv M → Nat) (X : RegsX R) (s : Noun) (a : Nat)
    (L : LongB M) (j : JX M R) (hot : H) :
    scanArmX env jet fold frozen fuel bf X s (Noun.atom a) L j hot = none := rfl

/-- The scan arm at a cell formula is the scan. -/
theorem scanArmX_cell (env : Env R) (jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool) (fold frozen : Bool)
    (fuel : Noun → Noun → LongB M → JX M R → Nat) (bf : BEnv M → Nat) (X : RegsX R) (s a b : Noun)
    (L : LongB M) (j : JX M R) (hot : H) :
    scanArmX env jet fold frozen fuel bf X s (Noun.cell a b) L j hot =
      scanX env jet fold frozen (fuel s (Noun.cell a b) L j) bf X (Sock.mk Cape.yes s, Noun.cell a b) L j hot := rfl

/-- Where the scan arm returns, the scan returned (and the formula is a cell: `scanArmX_atom`). -/
theorem scanArmX_some {env : Env R} {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool}
    {fuel : Noun → Noun → LongB M → JX M R → Nat} {bf : BEnv M → Nat} {X : RegsX R} {s f : Noun}
    {L : LongB M} {j : JX M R} {hot : H} {r : Bell × LongB M × JX M R × Noun}
    (h : scanArmX env jet fold frozen fuel bf X s f L j hot = some r) :
    scanX env jet fold frozen (fuel s f L j) bf X (Sock.mk Cape.yes s, f) L j hot = some r := by
  cases f with
  | atom a => rw [scanArmX_atom] at h; cases h
  | cell a b => exact h

/-! ## The loop on the treap is the loop on the lookups -/

theorem get_foldl_ff : ∀ (l : List Bell) (fl : M Bell (Bool × Bool)) (c : Bell),
    Treap.get (l.foldl (fun acc b => Treap.put acc b (false, false)) fl) c =
      if c ∈ l then some (false, false) else Treap.get fl c
  | [], fl, c => by simp
  | b :: l, fl, c => by
    simp only [List.foldl_cons]
    rw [get_foldl_ff l _ c, Treap.get_put]
    by_cases h1 : c ∈ l
    · simp [h1]
    · by_cases h2 : c = b
      · simp [h2]
      · simp [h1, h2]

theorem sccFold_get (nm : Bell → Option Nomm) : ∀ (l : List Bell) (a : Option (M Bell (Bool × Bool))),
    (l.foldl (fun acc b => acc.bind fun f =>
        (evalFin nm (fun c => Treap.get f c) b).map fun pt => Treap.put f b pt) a).map (fun f c => Treap.get f c) =
      l.foldl (fun (acc : Option FlagTab) b => acc.bind fun f => (evalFin nm f b).map fun pt =>
        fun c => if c = b then some pt else f c) (a.map fun f c => Treap.get f c)
  | [], a => rfl
  | b :: l, a => by
    simp only [List.foldl_cons]
    rw [sccFold_get nm l]
    congr 1
    cases a with
    | none => rfl
    | some f =>
      simp only [Option.bind_some, Option.map_some]
      cases evalFin nm (fun c => Treap.get f c) b with
      | none => rfl
      | some pt =>
        simp only [Option.map_some]
        congr 1
        funext c
        rw [Treap.get_put]

/-- **One SCC on the treap is `PokeF.sccStep` on the lookups.** -/
theorem get_sccStepT (nm : Bell → Option Nomm) (fl : M Bell (Bool × Bool)) (scc : M Bell Unit) :
    (sccStepT nm fl scc).map (fun f c => Treap.get f c) = sccStep nm (fun c => Treap.get fl c) (rapKeys scc) := by
  unfold sccStepT sccStep
  rw [sccFold_get]
  congr 1
  simp only [Option.map_some]
  congr 1
  funext c
  rw [get_foldl_ff]

/-- **The loop on the treap is `PokeF.sccLoop` on the lookups.** -/
theorem get_sccLoopT (nm : Bell → Option Nomm) : ∀ (l : List (M Bell Unit)) (fl : M Bell (Bool × Bool)),
    (sccLoopT nm fl l).map (fun f c => Treap.get f c) =
      sccLoop nm (fun c => Treap.get fl c) (l.map rapKeys)
  | [], fl => rfl
  | s :: l, fl => by
    simp only [sccLoopT, List.map_cons, sccLoop]
    rw [← get_sccStepT]
    cases h : sccStepT nm fl s with
    | none => rfl
    | some fl' =>
      simp only [Option.bind_some, Option.map_some]
      exact get_sccLoopT nm l fl'

end Formalization.SkaModel.Total
