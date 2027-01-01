import proofs.Total.SccLoopRet
import proofs.Total.ScanTab
import proofs.Sound.Analysis.Tarjan
import proofs.Sound.Analysis.PokeAna
import proofs.Total.ColeMatch
import proofs.Total.InstanceTypes
import proofs.Total.TapKeys
import proofs.Sound.Analysis.HeldPoke

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The scan with the poke's own `+tarjan` and SCC loop: the model

`skaPokeB` (`proofs/Sound/Analysis/PokeBake.lean`) is `+ska-poke` up to the code table.  The Hoon goes on (2119 to 2164):
`+tarjan` on the graph of `new-code`, flopped (callees first), then the SCC loop, which writes `pure` and `total` of
every new entry of `code.long-ska` with `+eval-finalized`.  This file is the model of that tail, on the treaps of the
state, and the scan arm that is `skaPokeB` followed by it:

* `newCodeOf old new`: `new-code` (Hoon 2110), read back from the two code tables: the entries of the new table whose
  bell has no entry in the old one.  (`skaPokeB` hands back the table with `new-code` already added; the entries it
  added are exactly these, `addCode_get`.)
* `newJug`, `newGraph`: the jug that `+tarjan` is given (Hoon 2124 to 2129: each new bell with those of its `calls`
  that are new), as the graph of the model `tarjanM` (`proofs/Sound/Analysis/Tarjan.lean`): keys in the order of `~(rep by g)`,
  kids in the order of `~(rep in kids)`.  `onceK` erases a second entry of a key: nothing on a treap.
* `newSccs`: `sccs` (Hoon 2119 to 2123): `~` on an empty `new-code` (the Hoon tests `=(~ new-code)`), else the list
  of `tarjanM`, reversed, each component as a set.
* `flagsOf`, `setFlags`: the flags of a code table by bell, and the write of flags into the entries of a list of
  bells (`(~(jab by acc) b ..)`, Hoon 2163).
* `scanX`: `skaPokeB` at a root identity from the registrations with `new` emptied, then `newSccs`, then the SCC
  loop (Hoon 2131 to 2164), then `+ska-cole-update` on the new bells (`coleUpdate`, `ColeMatch.lean`).  The loop
  is `PokeF.sccLoop` (`proofs/Sound/Analysis/PokeFlags.lean`, the model that `sccLoop_ret` of `SccLoopRet.lean` is
  about) on the flags by bell: it starts from the flags of the entries of the table before the poke, puts the
  members of an SCC with `[| |]`, then gives each `+eval-finalized` of the flags so far (it reads the nomm of the
  member it evaluates and the FLAGS of its callees, and a callee with no flag yet is the crash of `+got:by`).
  The flags it leaves are WRITTEN INTO THE ENTRIES of the members (`setFlags`), the rings into `JX.cole`.
  `scanArmX` is `scanX` at the root `[&+sub fol]` of `%full`.  `jetX` is the gate `jetted` of `+ska-poke`.

`JX` is the rest of `long-ska` as the instance has it: the registrations of the scan model (`reg`) and the rings
`call.cole.jets` (`cole`).
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Formalization.SkaModel.PokeM Formalization.SkaModel.PokeF Formalization.Tarjan

variable {M : Type → Type → Type} [Treap M] {R H : Type}

/-- **`new-code`** (Hoon 2110), read back from the code table before the poke and the one after it. -/
def newCodeOf (old new : M Bell (VarEntry M)) : M Bell (VarEntry M) :=
  (Treap.rap new).foldl (fun acc p => if Treap.has old p.1 then acc else Treap.put acc p.1 p.2) Treap.empty

/-- The jug that `+tarjan` is given (Hoon 2124 to 2129). -/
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

/-- **`sccs`** (Hoon 2119 to 2129): `~` when there is no new code, else `+tarjan`'s list flopped, each component
the set of its members. -/
def newSccs (nc : M Bell (VarEntry M)) : Option (List (M Bell Unit)) :=
  if (Treap.tap nc).isEmpty then some []
  else (tarjanM (newGraph nc)).map fun L => L.reverse.map fun S => Treap.silt S

/-- The flags `pure`, `total` of a code table, by bell. -/
def flagsOf (code : M Bell (VarEntry M)) : FlagTab := fun b => (Treap.get code b).map (·.flags)

/-- **The write of the flags into the entries** of the bells `bs` (`(~(jab by acc) b ..)`, Hoon 2163): the entry
of each gets the flags that `G` has for it. -/
def setFlags (G : FlagTab) (code : M Bell (VarEntry M)) (bs : List Bell) : M Bell (VarEntry M) :=
  bs.foldl (fun acc b =>
    match Treap.get acc b, G b with
    | some e, some p => Treap.put acc b { e with flags := p }
    | _, _ => acc) code

/-- The new bells of a poke with their `seek`, in the order of `~(rep in ~(key by new-code))`. -/
def newSeeks (old new : M Bell (VarEntry M)) : List (Bell × Cape) :=
  (Treap.rap (newCodeOf old new)).map fun p => (p.1, p.2.seek)

/-- **The gate `jetted`** of `+ska-poke` (Hoon 2097 to 2102): a bell with a ring, or one that `+cole-match` gives a
ring by the registrations so far, this poke's included; no ring is hot.  The gate has no crash channel in the scan
model (`Bool`): where `+cole-match` would crash it answers "no". -/
def jetX (X : RegsX R) : H → JX M R → (Bell → Option Datum) → R → Bell → Bool :=
  fun _ j dat reg c =>
    (Treap.get j.cole c).isSome ||
      match coleMatch c (match dat c with | none => Cape.yes | some d => d.seek) (X.core reg) (X.arms reg)
          (fun _ _ => false) with
      | some (some _) => true
      | _ => false

/-- The registrations the analysis of a poke starts from: those of the state with `new` emptied (Hoon 2071). -/
def regX (X : RegsX R) : JX M R → R := fun j => X.fresh j.reg

/-- **The scan of a poke with its tail** (`+ska-poke`, Hoon 2064 to 2196): `skaPokeB` at a root identity from the
registrations with `new` emptied, then `+tarjan` on `new-code` (`newSccs`), the SCC loop from the flags of the
table before the poke (`PokeF.sccLoop`), and `+ska-cole-update` on the new bells (`coleUpdate`, with no ring hot).
The flags are written into the entries of the code table (`setFlags`), `call.cole` into the state; the product
carries `(flop new.regs)`. -/
noncomputable def scanX (env : Env R) (jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool) (fold frozen : Bool)
    (n : Nat) (bf : BEnv M → Nat) (X : RegsX R) (root : Ident) (L : LongB M) (j : JX M R) (hot : H) :
    Option (Bell × LongB M × JX M R × Noun) :=
  (skaPokeB env (jet hot j) fold frozen n bf root L (X.fresh j.reg)).bind fun r =>
    (newSccs (newCodeOf L.code r.2.1.code)).bind fun sccs =>
      (sccLoop (realOf r.2.1.code) (flagsOf L.code) (sccs.map rapKeys)).bind fun G =>
        (coleUpdate (X.core r.2.2) (X.arms r.2.2) (fun _ _ => false) (newSeeks L.code r.2.1.code) j.cole).bind
          fun cole =>
            (Held.pokeHeld env (jet hot j) fold frozen n bf root L (X.fresh j.reg) j.held).map fun held =>
              (r.1, { r.2.1 with code := setFlags G r.2.1.code (sccs.map rapKeys).flatten },
                ({ reg := X.fresh r.2.2, cole := cole, held := held } : JX M R), X.new r.2.2)

/-- **The scan arm of `%full`**: `scanX` at the root `[&+sub fol]`, at the fuel `fuel s f L j` of the analysis.  AT AN
ATOM FORMULA IT IS `none` (the model follows the Hoon): `+poke` starts with `+validate-ovum`, `;;(ovum n)` at the mold
`[%full sub=* fol=^]`, so a `%full` poke with an atom formula crashes before anything runs.  Without
the test the analysis answered an atom formula (`Shape.other`: the crash `Nomm.n0 0`) and the pill link of `+poke` was
false there. -/
noncomputable def scanArmX (env : Env R) (jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool) (fold frozen : Bool)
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

/-! ## The table with the flags written -/

/-- **An entry behind `setFlags`**: the entry before, with the flags of `G` when the bell is in the list and `G`
has flags for it. -/
theorem get_setFlags (G : FlagTab) : ∀ (bs : List Bell) (code : M Bell (VarEntry M)) (b : Bell),
    Treap.get (setFlags G code bs) b =
      (Treap.get code b).map fun e => if b ∈ bs then { e with flags := (G b).getD e.flags } else e
  | [], code, b => by simp [setFlags]
  | b0 :: bs, code, b => by
    show Treap.get (setFlags G (match Treap.get code b0, G b0 with
      | some e, some p => Treap.put code b0 { e with flags := p }
      | _, _ => code) bs) b = _
    rw [get_setFlags G bs]
    cases hc : Treap.get code b0 with
    | none =>
      by_cases hb : b = b0
      · subst hb; simp [hc]
      · simp [hb]
    | some e =>
      cases hg : G b0 with
      | none =>
        by_cases hb : b = b0
        · subst hb; simp [hc, hg]
        · simp [hb]
      | some p =>
        by_cases hb : b = b0
        · subst hb
          by_cases hm : b ∈ bs <;> simp [hc, hg, hm, Treap.get_put]
        · simp [hb, Treap.get_put]

/-- `setFlags` keeps the nomms. -/
theorem realOf_setFlags (G : FlagTab) (code : M Bell (VarEntry M)) (bs : List Bell) :
    realOf (setFlags G code bs) = realOf code := by
  funext b
  simp only [realOf, get_setFlags, Option.map_map]
  cases Treap.get code b with
  | none => rfl
  | some e => by_cases hm : b ∈ bs <;> simp [hm]

/-- `setFlags` keeps the keys. -/
theorem has_setFlags (G : FlagTab) (code : M Bell (VarEntry M)) (bs : List Bell) (b : Bell) :
    Treap.has (setFlags G code bs) b = Treap.has code b := by
  simp only [Treap.has, get_setFlags, Option.isSome_map]

/-- An entry behind `setFlags` is an entry before it with the same nomm, `calls` and `seek`, and with the flags
of `G` when the bell is in the list. -/
theorem setFlags_some {G : FlagTab} {code : M Bell (VarEntry M)} {bs : List Bell} {b : Bell} {e : VarEntry M}
    (h : Treap.get (setFlags G code bs) b = some e) :
    ∃ e0, Treap.get code b = some e0 ∧ e.nomm = e0.nomm ∧ e.calls = e0.calls ∧ e.seek = e0.seek ∧
      e.flags = if b ∈ bs then (G b).getD e0.flags else e0.flags := by
  rw [get_setFlags] at h
  cases hc : Treap.get code b with
  | none => rw [hc] at h; cases h
  | some e0 =>
    rw [hc] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    refine ⟨e0, rfl, ?_⟩
    by_cases hm : b ∈ bs <;> simp [hm]

/-- An entry before `setFlags` is an entry behind it, with the same nomm, `calls` and `seek`. -/
theorem setFlags_of {G : FlagTab} {code : M Bell (VarEntry M)} {bs : List Bell} {b : Bell} {e0 : VarEntry M}
    (h : Treap.get code b = some e0) :
    ∃ e, Treap.get (setFlags G code bs) b = some e ∧ e.nomm = e0.nomm ∧ e.calls = e0.calls ∧ e.seek = e0.seek := by
  rw [get_setFlags, h]
  by_cases hm : b ∈ bs <;> simp [hm]

/-- A bell outside the list keeps its entry. -/
theorem get_setFlags_out (G : FlagTab) (code : M Bell (VarEntry M)) {bs : List Bell} {b : Bell} (h : b ∉ bs) :
    Treap.get (setFlags G code bs) b = Treap.get code b := by
  rw [get_setFlags]
  cases Treap.get code b <;> simp [h]

/-! ## Where the SCC loop writes -/

private theorem foldl_bind_none {α β : Type} (g : α → β → Option α) :
    ∀ l : List β, l.foldl (fun (acc : Option α) b => acc.bind fun f => g f b) none = none
  | [] => rfl
  | _ :: l => by
    simp only [List.foldl_cons, Option.bind_none]
    exact foldl_bind_none g l

/-- The fold of one SCC of the loop writes at the bells it is folded over only. -/
theorem sccFold_frame (nm : Bell → Option Nomm) (c : Bell) : ∀ (l : List Bell) (f f' : FlagTab), c ∉ l →
    l.foldl (fun (acc : Option FlagTab) b => acc.bind fun f => (evalFin nm f b).map fun pt =>
      fun c => if c = b then some pt else f c) (some f) = some f' → f' c = f c
  | [], f, f', _, h => by
    cases h
    rfl
  | b :: l, f, f', hc, h => by
    simp only [List.foldl_cons, Option.bind_some] at h
    cases he : evalFin nm f b with
    | none =>
      rw [he] at h
      simp only [Option.map_none] at h
      have hn := h.symm.trans (foldl_bind_none _ l)
      cases hn
    | some pt =>
      rw [he] at h
      simp only [Option.map_some] at h
      rw [sccFold_frame nm c l _ f' (fun hm => hc (List.mem_cons_of_mem _ hm)) h]
      exact ite_eq_right (fun (e : c = b) => hc (by rw [e]; exact List.mem_cons_self))

/-- One SCC of the loop writes at its members only. -/
theorem sccStep_frame (nm : Bell → Option Nomm) (c : Bell) (ft ft' : FlagTab) (scc : List Bell) (hc : c ∉ scc)
    (h : sccStep nm ft scc = some ft') : ft' c = ft c := by
  unfold sccStep at h
  rw [sccFold_frame nm c scc _ ft' hc h]
  exact ite_eq_right hc

/-- **The SCC loop writes at the members of its SCCs only.** -/
theorem sccLoop_frame (nm : Bell → Option Nomm) (c : Bell) : ∀ (l : List (List Bell)) (ft ft' : FlagTab),
    (∀ s ∈ l, c ∉ s) → sccLoop nm ft l = some ft' → ft' c = ft c
  | [], ft, ft', _, h => by
    cases h
    rfl
  | s :: l, ft, ft', hc, h => by
    simp only [sccLoop, Option.bind_eq_some_iff] at h
    obtain ⟨ft1, h1, h2⟩ := h
    rw [sccLoop_frame nm c l ft1 ft' (fun s' hs' => hc s' (List.mem_cons_of_mem _ hs')) h2]
    exact sccStep_frame nm c ft ft1 s (hc s List.mem_cons_self) h1

/-- The fold of one SCC of the loop keeps the bells that have flags. -/
theorem sccFold_isSome (nm : Bell → Option Nomm) (c : Bell) : ∀ (l : List Bell) (f f' : FlagTab), (f c).isSome →
    l.foldl (fun (acc : Option FlagTab) b => acc.bind fun f => (evalFin nm f b).map fun pt =>
      fun c => if c = b then some pt else f c) (some f) = some f' → (f' c).isSome
  | [], f, f', hc, h => by
    cases h
    exact hc
  | b :: l, f, f', hc, h => by
    simp only [List.foldl_cons, Option.bind_some] at h
    cases he : evalFin nm f b with
    | none =>
      rw [he] at h
      simp only [Option.map_none] at h
      have hn := h.symm.trans (foldl_bind_none _ l)
      cases hn
    | some pt =>
      rw [he] at h
      simp only [Option.map_some] at h
      refine sccFold_isSome nm c l _ f' ?_ h
      show (if c = b then some pt else f c).isSome
      split
      · rfl
      · exact hc

/-- One SCC of the loop gives flags to its members and keeps the bells that have flags. -/
theorem sccStep_isSome (nm : Bell → Option Nomm) (c : Bell) (ft ft' : FlagTab) (scc : List Bell)
    (hc : c ∈ scc ∨ (ft c).isSome) (h : sccStep nm ft scc = some ft') : (ft' c).isSome := by
  unfold sccStep at h
  refine sccFold_isSome nm c scc _ ft' ?_ h
  show (if c ∈ scc then some (false, false) else ft c).isSome
  split
  · rfl
  · rename_i hn
    exact hc.resolve_left hn

/-- **The SCC loop gives flags to every member of its SCCs.** -/
theorem sccLoop_isSome (nm : Bell → Option Nomm) (c : Bell) : ∀ (l : List (List Bell)) (ft ft' : FlagTab),
    ((∃ s ∈ l, c ∈ s) ∨ (ft c).isSome) → sccLoop nm ft l = some ft' → (ft' c).isSome
  | [], ft, ft', hc, h => by
    cases h
    rcases hc with ⟨s, hs, -⟩ | hc
    · cases hs
    · exact hc
  | s :: l, ft, ft', hc, h => by
    simp only [sccLoop, Option.bind_eq_some_iff] at h
    obtain ⟨ft1, h1, h2⟩ := h
    refine sccLoop_isSome nm c l ft1 ft' ?_ h2
    rcases hc with ⟨s', hs', hcs⟩ | hc
    · rcases List.mem_cons.mp hs' with rfl | hs'
      · exact Or.inr (sccStep_isSome nm c ft ft1 _ (Or.inl hcs) h1)
      · exact Or.inl ⟨s', hs', hcs⟩
    · exact Or.inr (sccStep_isSome nm c ft ft1 s (Or.inr hc) h1)

/-- **The flags of the table with the loop's flags written are the loop's flags**, when the loop started from the
flags of a table `code0` and `code` is `code0` with entries for the members of the SCCs.  (This is the Hoon's loop:
it puts `[nomm | |]` for the members of an SCC into `code.long-ska` and then sets their flags there.) -/
theorem flagsOf_setFlags {nm : Bell → Option Nomm} {code0 code : M Bell (VarEntry M)} {l : List (List Bell)}
    {G : FlagTab} (h : sccLoop nm (flagsOf code0) l = some G)
    (hold : ∀ b e, Treap.get code0 b = some e → Treap.get code b = some e)
    (hmem : ∀ b, b ∈ l.flatten ↔ (∃ e, Treap.get code b = some e) ∧ Treap.get code0 b = none) :
    flagsOf (setFlags G code l.flatten) = G := by
  funext b
  show (Treap.get (setFlags G code l.flatten) b).map (·.flags) = G b
  rw [get_setFlags]
  by_cases hb : b ∈ l.flatten
  · obtain ⟨⟨e, he⟩, -⟩ := (hmem b).mp hb
    obtain ⟨s, hs, hbs⟩ := List.mem_flatten.mp hb
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (sccLoop_isSome nm b l _ G (Or.inl ⟨s, hs, hbs⟩) h)
    simp [he, hb, hp]
  · have hf : G b = flagsOf code0 b :=
      sccLoop_frame nm b l _ G (fun s hs hbs => hb (List.mem_flatten.mpr ⟨s, hs, hbs⟩)) h
    rw [hf]
    cases h0 : Treap.get code0 b with
    | some e0 => simp [hold b e0 h0, hb, flagsOf, h0]
    | none =>
      cases hc : Treap.get code b with
      | none => simp [flagsOf, h0]
      | some e => exact absurd ((hmem b).mpr ⟨⟨e, hc⟩, h0⟩) hb

/-! ## The parts of a scan that returned -/

/-- **Where the scan returns**: `skaPokeB` returned a long state `L'`, `+tarjan` the SCCs, the SCC loop the flags
`G` and `+ska-cole-update` the rings; the long state of the result is `L'` with the flags `G` written into the
entries of the members of the SCCs.  What `held` of the result is, is `scanX_held`. -/
theorem scanX_some {env : Env R} {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool}
    {n : Nat} {bf : BEnv M → Nat} {X : RegsX R} {root : Ident} {L : LongB M} {j : JX M R} {hot : H}
    {r : Bell × LongB M × JX M R × Noun} (h : scanX env jet fold frozen n bf X root L j hot = some r) :
    ∃ (L' : LongB M) (reg' : R) (sccs : List (M Bell Unit)) (G : FlagTab) (cole : M Bell Ring),
      skaPokeB env (jet hot j) fold frozen n bf root L (X.fresh j.reg) = some (r.1, L', reg') ∧
      newSccs (newCodeOf L.code L'.code) = some sccs ∧
      sccLoop (realOf L'.code) (flagsOf L.code) (sccs.map rapKeys) = some G ∧
      coleUpdate (X.core reg') (X.arms reg') (fun _ _ => false) (newSeeks L.code L'.code) j.cole = some cole ∧
      r.2.1 = { L' with code := setFlags G L'.code (sccs.map rapKeys).flatten } ∧
      r.2.2.1 = ({ reg := X.fresh reg', cole := cole, held := r.2.2.1.held } : JX M R) ∧ r.2.2.2 = X.new reg' := by
  unfold scanX at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨rb, L', reg'⟩, hk, sccs, h1, G, h2, cole, h4, held, h5, rfl⟩ := h
  exact ⟨L', reg', sccs, G, cole, hk, h1, h2, h4, rfl, rfl, rfl⟩

/-- **`held` behind the scan** is what the write of `held.lon` in the poke gives from `held` before it
(`Held.pokeHeld`, `Sound/Analysis/HeldPoke.lean`). -/
theorem scanX_held {env : Env R} {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool}
    {n : Nat} {bf : BEnv M → Nat} {X : RegsX R} {root : Ident} {L : LongB M} {j : JX M R} {hot : H}
    {r : Bell × LongB M × JX M R × Noun} (h : scanX env jet fold frozen n bf X root L j hot = some r) :
    Held.pokeHeld env (jet hot j) fold frozen n bf root L (X.fresh j.reg) j.held = some r.2.2.1.held := by
  unfold scanX at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨rb, L', reg'⟩, hk, sccs, h1, G, h2, cole, h4, held, h5, rfl⟩ := h
  exact h5

/-- The long state of `skaPokeB` with flags written into entries: the memo, `vars` and, of every entry, the nomm,
`calls` and `seek` are those of `L'`. -/
def FlagsWritten (L' Lr : LongB M) : Prop :=
  Lr.memo = L'.memo ∧ Lr.vars = L'.vars ∧ ∃ (G : FlagTab) (bs : List Bell), Lr.code = setFlags G L'.code bs

theorem flagsWritten_realOf {L' Lr : LongB M} (h : FlagsWritten L' Lr) : realOf Lr.code = realOf L'.code := by
  obtain ⟨-, -, G, bs, e⟩ := h
  rw [e, realOf_setFlags]

/-- An entry behind the write is an entry before it, with the same nomm, `calls` and `seek`. -/
theorem flagsWritten_back {L' Lr : LongB M} (h : FlagsWritten L' Lr) {b : Bell} {e : VarEntry M}
    (hb : Treap.get Lr.code b = some e) :
    ∃ e0, Treap.get L'.code b = some e0 ∧ e.nomm = e0.nomm ∧ e.calls = e0.calls ∧ e.seek = e0.seek := by
  obtain ⟨-, -, G, bs, he⟩ := h
  rw [he] at hb
  obtain ⟨e0, h0, h1, h2, h3, -⟩ := setFlags_some hb
  exact ⟨e0, h0, h1, h2, h3⟩

/-- An entry before the write is an entry behind it, with the same nomm, `calls` and `seek`. -/
theorem flagsWritten_fwd {L' Lr : LongB M} (h : FlagsWritten L' Lr) {b : Bell} {e0 : VarEntry M}
    (hb : Treap.get L'.code b = some e0) :
    ∃ e, Treap.get Lr.code b = some e ∧ e.nomm = e0.nomm ∧ e.calls = e0.calls ∧ e.seek = e0.seek := by
  obtain ⟨-, -, G, bs, he⟩ := h
  rw [he]
  exact setFlags_of hb

/-- **`InvB` does not read the flags.** -/
theorem flagsWritten_invB {lib : Lib} {L' Lr : LongB M} (h : FlagsWritten L' Lr) (hB : InvB lib L') : InvB lib Lr := by
  have hr := flagsWritten_realOf h
  obtain ⟨hm, hv, -⟩ := h
  obtain ⟨m, c, v⟩ := Lr
  obtain ⟨m', c', v'⟩ := L'
  dsimp only at hm hv hr
  subst hm
  subst hv
  exact
    { ghost := hB.ghost
      lessKeys := hB.lessKeys
      codeOK := by rw [hr]; exact hB.codeOK
      vars := by rw [hr]; exact hB.vars
      bellNorm := by rw [hr]; exact hB.bellNorm
      bellWF := by rw [hr]; exact hB.bellWF
      bellNV := by rw [hr]; exact hB.bellNV
      varsSub := hB.varsSub
      varsTidy := hB.varsTidy
      tp := hB.tp
      ni := hB.ni }

end Formalization.SkaModel.Total
