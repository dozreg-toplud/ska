import proofs.Sound.Analysis.BakeImp
import proofs.Sound.Analysis.PokeConv
import proofs.Sound.Analysis.BakeMeasure
import proofs.Sound.Analysis.PassEntryKnow
import proofs.Sound.Analysis.PokeMemoTidy

/-!
# `+ska-poke` with its baking, across pokes

`Ana.skaPoke` (`Analysis.lean`) stops at the datums of a poke.  This file
models the rest of `+ska-poke` that the code table depends on: the `dat`
gate (`pokeDat`: this poke's datums by code bell, then the memo), the
`BEnv` of `+bake-graph` (`pokeEnv`), `+bake-graph` itself (`bakeGraph`,
`BakeGraph.lean`), `new-code` (`newCode`: the variants not already in
`code.lon`) and the write of `new-code` into `code.lon` (`addCode`).  The
SCC loop writes one entry per bell of `new-code`, with the variant's nomm and
the flags of `+eval-finalized`.  This file writes the entries with the flags
`(false, false)` that the loop starts from; the loop itself is
`proofs/Total/ScanLoop.lean` (the flags do not change what a bell's nomm
stands for).  `seek.lon` and `calls.lon` are the `seek` and `calls` of the
same entries, so the table keeps whole `VarEntry`s.

The state across pokes (`LongB`) is the memo, the code table and `vars.lon`.
The invariant `InvB` holds of it before the first poke and after every poke
(`skaPokeB_sound`): the memo is sound for some table of the analysis' nomms
(a ghost table, the `PokeInv` of `PokeConv.lean`), its entries are stored
under their code requirements (`LessKeys`, which makes `dat` give a datum of
the bell asked for), every bell of the real table has a nomm that satisfies
`Annot` on its bell (`CodeOK`), and every variant `vars.lon` lists has its
code bell's formula and an entry in the table (`VarsOK`), and is tidy when
its code bell's code requirement is (`VarsTidy`, which `+pick:so` needs to
return; a bake is the code requirement or a `+norm-sock`).  So every bell of
the real table agrees with `+mink` on every subject that fits it
(`InvB.agree`).

What this needs of `+bake-graph` is `BakesImply`: every bake the worklist ends with implies its code bell's code
requirement.  The guard of the Hoon (`+bake-graph` falls back to
`less.c` when `huge:so less.c both` fails) makes it hold always
(`bakesImply`, from `bakes_ok` of `BakeImp.lean`), so `skaPokeB_sound` has no
hypothesis about the bakes.  That also settles the variant key `[bake fol]`:
`CodeOK` asks of a variant bell `v` only that its nomm agree with `+mink` for
`v.fol` on the subjects of `v.less`, which does not name a code bell, and a
variant made for any code bell `c` meets it because its bake is under
`less.c` (`variant_annot` with `bakesImply`).  So two code bells of one
formula that bake to one sock share a correct entry, whichever was written
first (`newCode` keeps the older).
-/

namespace Formalization
namespace SkaModel

open Nock Ana

namespace Bake

variable {M : Type → Type → Type} [Treap M] {R : Type}

/-! ## The model -/

/-- `dat` of `+ska-poke`: the datum of a code bell from this poke's datums,
else from the memo (already updated by this poke), under the bell's formula
and code requirement. -/
def pokeDat (dats : M Bell (FDatum M)) (memo : Memo M) (b : Bell) : Option Datum :=
  match Treap.get dats b with
  | some d => some d.core
  | none => (Treap.get (gutMi memo b.fol) b.less).map fun e => e.2.core

/-- The parameters of `+bake-graph` in `+ska-poke`: the root bell is the
root datum's code requirement with the poke's formula. -/
def pokeEnv (jetted : Bell → Bool) (fold frozen : Bool) (vars : M Bell (M Bell Unit)) (root : Ident)
    (dats : M Bell (FDatum M)) (memo : Memo M) (rd : FDatum M) : BEnv M :=
  ⟨⟨rd.less, root.2⟩, pokeDat dats memo, jetted, vars, fold, frozen⟩

/-- `new-code`: the variants of `+bake-graph` that `code.lon` does not have. -/
def newCode (code : M Bell (VarEntry M)) (baked : M Bell (VarEntry M)) : M Bell (VarEntry M) :=
  (Treap.rap baked).foldl (fun acc e => if Treap.has code e.1 then acc else Treap.put acc e.1 e.2) Treap.empty

/-- The SCC loop's writes of `new-code` into `code.lon` (and `seek.lon`,
`calls.lon`). -/
def addCode (code nc : M Bell (VarEntry M)) : M Bell (VarEntry M) :=
  (Treap.rap nc).foldl (fun acc e => Treap.put acc e.1 e.2) code

/-- The parts of `long-ska` that the code table depends on. -/
structure LongB (M : Type → Type → Type) where
  memo : Memo M
  code : M Bell (VarEntry M)
  vars : M Bell (M Bell Unit)

/-- `+ska-poke` up to the code table: the analysis (`Ana.skaPoke`), the
bake, and the new code.  `jet` is the `jetted` gate, from `dat` and the
registrations of the poke (it also reads `call.cole.jets.lon` and the hot
jets, which it closes over); `fold` and `frozen` are the flags of
`bake-mode`; `n` is the fuel of the analysis and `bf E` that of the
worklist of `+bake-graph` on its environment `E`.  The result is the root bell, the new state and the
registrations. -/
def skaPokeB (env : Env R) (jet : (Bell → Option Datum) → R → Bell → Bool) (fold frozen : Bool) (n : Nat)
    (bf : BEnv M → Nat) (root : Ident) (L : LongB M) (reg : R) : Option (Bell × LongB M × R) :=
  (skaPoke env n root L.memo reg).bind fun r =>
  let E := pokeEnv (jet (pokeDat r.2.1 r.2.2.1) r.2.2.2.2) fold frozen L.vars root r.2.1 r.2.2.1 r.2.2.2.1
  (bakeGraph E (bf E)).map fun bg =>
  (E.root, ⟨r.2.2.1, addCode L.code (newCode L.code bg.1), bg.2⟩, r.2.2.2.2)

/-! ## The invariant -/

/-- The nomms of a code table. -/
def realOf (code : M Bell (VarEntry M)) : Bell → Option Nomm := fun b => (Treap.get code b).map (·.nomm)

/-- The memo's entries are stored under their code requirements, as
`+put:mi` stores them. -/
def LessKeys (memo : Memo M) : Prop :=
  ∀ f ms s ent, Treap.get memo f = some ms → Treap.get ms s = some ent → ent.2.less = s

/-- Every variant that `vars` lists for a code bell has its formula and an
entry in the table. -/
def VarsOK (vars : M Bell (M Bell Unit)) (code : Bell → Option Nomm) : Prop :=
  ∀ c v, Treap.has (Treap.gut vars c Treap.empty) v = true → v.fol = c.fol ∧ ∃ nb, code v = some nb

/-- **Every bell of a code table has a memo entry**, under its formula and
code requirement (so `dat` of the bake answers on it). -/
def CodeMemo (memo : Memo M) (code : Bell → Option Nomm) : Prop :=
  ∀ bl nb, code bl = some nb → (Treap.get (gutMi memo bl.fol) bl.less).isSome = true

/-- Every variant that `vars` lists for a code bell with a tidy code
requirement has a tidy bell: a bake is the code requirement (fixed, or the
root) or a `+norm-sock` (`bakes_norm`), and `+norm-sock` makes tidy socks.
`+pick:so` needs it to return (`pick_some`, `BakeTotal.lean`). -/
def VarsTidy (vars : M Bell (M Bell Unit)) : Prop :=
  ∀ c v, Treap.has (Treap.gut vars c Treap.empty) v = true → Tidy c.less → Tidy v.less

/-- **The invariant across pokes** of the memo, the code table and `vars`.
The ghost table of the earlier pokes (`PokeInv`) has its bells in the memo
(`CodeMemo`, kept by `codeMemo_poke`). -/
structure InvB (lib : Lib) (L : LongB M) : Prop where
  ghost : ∃ code, PokeInv lib L.memo code ∧ CodeMemo L.memo code
  lessKeys : LessKeys L.memo
  codeOK : CodeOK lib (realOf L.code)
  vars : VarsOK L.vars (realOf L.code)
  /-- Every bell of the table has a normal cape, as the compilation of a bell
  assumes. -/
  bellNorm : ∀ bl nb, realOf L.code bl = some nb → NormSock bl.less
  /-- Every bell of the table has a well-formed sock: no part of it is a cell
  cape over atom data, on which `+fold-dark` (run by `+eval-finalized` at `%6`
  and `%10` on socks cut from the bell's sock) would crash.  A normal cape does
  not give it: `[[& |] 5]` is normal and not well formed.  A bell's sock is a
  bake, and a bake is the code requirement of a memo entry, which is tidy
  (`MemoTP`, `pokeDat_tidy`), or made by `+norm-sock`, which makes tidy socks
  (`tidy_normSockH`); a tidy sock is well formed (`tidy_wellFormed`). -/
  bellWF : ∀ bl nb, realOf L.code bl = some nb → WellFormed bl.less
  /-- No bell of the table has the sock `%void` (`member` asserts `?> ?=(^ less.b)` of every bell it compiles).  A key is `[bake fol]` of a bell with a datum: a bake is the code requirement or
  has a noun (`bakes_ok`), and the code requirement of a bell with a datum has a noun (`MemoDat`); kept by
  `skaPokeB_keys`.  In the Hoon: the `%2` case of `+fol-loop` makes no call on a `%void` subject or formula, and
  `+pop` turns a `%void` product into `|+~`. -/
  bellNV : ∀ bl nb, realOf L.code bl = some nb → bl.less ≠ Sock.void
  /-- Every variant `vars` lists for a code bell has a bake under that code
  bell's code requirement (the guard of `+bake-graph`). -/
  varsSub : ∀ c v, Treap.has (Treap.gut L.vars c Treap.empty) v = true → Sub v.less c.less
  /-- Every variant of a code bell with a tidy code requirement has a tidy
  bell (`bakes_norm`). -/
  varsTidy : VarsTidy L.vars
  /-- The memo's code requirements and subject socks are tidy, its products
  loosely tidy (tidy but for cells `[| |]`) and its maps normal
  (`skaPoke_tpni`): the analysis and the bake read them. -/
  tp : MemoTP L.memo
  /-- The memo's `indi` capes are normal (`skaPoke_tpni`). -/
  ni : MemoNI L.memo

theorem InvB.init (lib : Lib) : InvB lib (⟨Treap.empty, Treap.empty, Treap.empty⟩ : LongB M) where
  ghost := ⟨_, PokeInv.init lib, fun _ _ h => by cases h⟩
  lessKeys := fun _ _ _ _ h _ => by simp [Treap.get_empty] at h
  codeOK := fun _ _ h => by simp [realOf, Treap.get_empty] at h
  vars := fun c v h => by simp [Treap.has, Treap.gut, Treap.get_empty] at h
  bellNorm := fun _ _ h => by simp [realOf, Treap.get_empty] at h
  bellWF := fun _ _ h => by simp [realOf, Treap.get_empty] at h
  bellNV := fun _ _ h => by simp [realOf, Treap.get_empty] at h
  varsSub := fun c v h => by simp [Treap.has, Treap.gut, Treap.get_empty] at h
  varsTidy := fun c v h => by simp [Treap.has, Treap.gut, Treap.get_empty] at h
  tp := MemoTP.empty
  ni := fun _ _ _ _ h _ => by simp [Treap.get_empty] at h

/-- One bake of each poke implies its code requirement. -/
def BakesImply (E : BEnv M) : Prop :=
  ∀ n st, bakeLoop E n [E.root] (Treap.put Treap.empty E.root ()) (bakeInit E) = some st →
    ∀ c s, Treap.get st.bak c = some s → Sub s c.less

/-! ## Maps -/

theorem lessKeys_putMi {m : Memo M} (h : LessKeys m) (i : Ident) (d : FDatum M) : LessKeys (putMi m i d) := by
  intro f ms s ent h1 h2
  simp only [putMi, Treap.get_put] at h1
  split at h1
  · cases h1
    rw [Treap.get_put] at h2
    split at h2
    · cases h2; rename_i hs; exact hs.symm
    · unfold gutMi Treap.gut at h2
      cases hg : Treap.get m i.2 with
      | none => simp [hg, Treap.get_empty] at h2
      | some ms' => simp only [hg, Option.getD_some] at h2; exact h _ _ _ _ hg h2
  · exact h f ms s ent h1 h2

theorem lessKeys_pokeMemo (pruned : Callgraph M) {memo : Memo M} (h : LessKeys memo) :
    LessKeys (pokeMemo pruned memo).2 := by
  rw [pokeMemo_eq]
  suffices ∀ (l : List (Ident × FDatum M)) (acc : M Bell (FDatum M) × Memo M), LessKeys acc.2 →
      LessKeys (l.foldl pokeStep acc).2 from this _ _ h
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons e l ih => intro acc h; exact ih _ (lessKeys_putMi h _ _)

theorem putMi_has {m : Memo M} {i : Ident} {d : FDatum M} {f : Noun} {s : Sock}
    (h : (Treap.get (gutMi m f) s).isSome = true ∨ (f = i.2 ∧ s = d.less)) :
    (Treap.get (gutMi (putMi m i d) f) s).isSome = true := by
  unfold putMi gutMi Treap.gut at *
  rw [Treap.get_put]
  split
  · rename_i hf
    subst hf
    simp only [Option.getD_some, Treap.get_put]
    split
    · rfl
    · rcases h with h | ⟨-, hs⟩
      · exact h
      · exact absurd hs ‹_›
  · rcases h with h | ⟨hf', -⟩
    · exact h
    · exact absurd hf' ‹_›

/-- **The memo of a poke keeps the old keys and has one for every pruned identity.** -/
theorem pokeFold_has : ∀ (l : List (Ident × FDatum M)) (acc : M Bell (FDatum M) × Memo M) (f : Noun) (s : Sock),
    ((Treap.get (gutMi acc.2 f) s).isSome = true ∨ ∃ e ∈ l, f = e.1.2 ∧ s = e.2.less) →
    (Treap.get (gutMi (l.foldl pokeStep acc).2 f) s).isSome = true
  | [], acc, f, s, h => by
    rcases h with h | ⟨e, he, -⟩
    · exact h
    · cases he
  | e :: l, acc, f, s, h => by
    simp only [List.foldl_cons]
    refine pokeFold_has l (pokeStep acc e) f s ?_
    rcases h with h | ⟨e', he', hf, hs⟩
    · exact Or.inl (putMi_has (Or.inl h))
    · rcases List.mem_cons.mp he' with rfl | he'
      · exact Or.inl (putMi_has (Or.inr ⟨hf, hs⟩))
      · exact Or.inr ⟨e', he', hf, hs⟩

/-- **A poke keeps `CodeMemo`** of the ghost table extended by its datums. -/
theorem codeMemo_poke {env : Env R} {n : Nat} {root : Ident} {memo memo' : Memo M} {reg reg' : R}
    {code : Bell → Option Nomm} {pr : Callgraph M} {dats : M Bell (FDatum M)} {rd : FDatum M}
    (hc : CodeMemo memo code) (h : skaPoke env n root memo reg = some (pr, dats, memo', rd, reg')) :
    CodeMemo memo' (extendCode code dats) := by
  unfold skaPoke at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨_, _, pr', _, _, _, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, rfl, rfl, -, -⟩ := he
  intro bl nb hb
  have hspec := (pokeMemo_spec pr' memo).1
  rw [pokeMemo_eq]
  refine pokeFold_has _ _ _ _ ?_
  unfold extendCode at hb
  split at hb
  · rename_i nb0 hc0
    exact Or.inl (hc bl nb0 hc0)
  · obtain ⟨d, hd, -⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨i, hi, rfl⟩ := hspec bl d hd
    exact Or.inr ⟨(i, d), (Treap.mem_rap _ _ _).mpr hi, rfl, rfl⟩

/-- A fold of `put` (skipping the keys `P` rejects) over pairs of a map `m`:
a key it puts has `m`'s value. -/
theorem foldl_putIf {ν : Type} (m : M Bell ν) (P : Bell → Bool) :
    ∀ (l : List (Bell × ν)) (acc : M Bell ν), (∀ e ∈ l, Treap.get m e.1 = some e.2) → ∀ b,
      Treap.get (l.foldl (fun acc e => if P e.1 then acc else Treap.put acc e.1 e.2) acc) b =
        if (!P b && l.any fun e => decide (e.1 = b)) = true then Treap.get m b else Treap.get acc b
  | [], acc, _, b => by simp
  | e :: l, acc, hl, b => by
    simp only [List.foldl_cons]
    rw [foldl_putIf m P l _ (fun e' he' => hl e' (List.mem_cons_of_mem _ he')) b]
    have he := hl e List.mem_cons_self
    by_cases hb : e.1 = b
    · subst hb
      cases hp : P e.1
      · simp [Treap.get_put, he]
      · simp [hp]
    · have hd : decide (e.1 = b) = false := decide_eq_false hb
      simp only [List.any_cons, hd, Bool.false_or]
      cases P e.1 <;> simp [Treap.get_put, Ne.symm hb]

theorem any_rap {ν : Type} (m : M Bell ν) (b : Bell) :
    ((Treap.rap m).any fun e => decide (e.1 = b)) = (Treap.get m b).isSome := by
  cases h : Treap.get m b with
  | none =>
    simp only [Option.isSome_none, List.any_eq_false, decide_eq_true_eq]
    intro e he hb
    have := (Treap.mem_rap _ _ _).mp he
    rw [hb, h] at this
    cases this
  | some v =>
    simp only [Option.isSome_some, List.any_eq_true, decide_eq_true_eq]
    exact ⟨(b, v), (Treap.mem_rap _ _ _).mpr h, rfl⟩

theorem rap_ok {ν : Type} (m : M Bell ν) : ∀ e ∈ Treap.rap m, Treap.get m e.1 = some e.2 :=
  fun e he => (Treap.mem_rap _ _ _).mp he

/-- **The table after a poke**: an old entry is kept, a new one is the
variant's. -/
theorem addCode_get (code baked : M Bell (VarEntry M)) (b : Bell) :
    Treap.get (addCode code (newCode code baked)) b =
      match Treap.get code b with
      | some e => some e
      | none => Treap.get baked b := by
  have hnc : ∀ b', Treap.get (newCode code baked) b' =
      if Treap.has code b' = true then none else Treap.get baked b' := by
    intro b'
    have e2 := foldl_putIf baked (Treap.has code) (Treap.rap baked) Treap.empty (rap_ok baked) b'
    unfold newCode
    rw [e2, any_rap]
    cases Treap.has code b' <;> cases hg : Treap.get baked b' <;> simp [Treap.get_empty]
  have hadd : addCode code (newCode code baked) =
      (Treap.rap (newCode code baked)).foldl
        (fun acc e => if (fun _ => false) e.1 then acc else Treap.put acc e.1 e.2) code := by
    unfold addCode; rfl
  have e1 := foldl_putIf (M := M) (newCode code baked) (fun _ => false) (Treap.rap (newCode code baked)) code
    (rap_ok _) b
  rw [hadd, e1, any_rap, hnc]
  unfold Treap.has
  cases hc : Treap.get code b <;> cases hg : Treap.get baked b <;> simp [hc, hg]

theorem realOf_add (code baked : M Bell (VarEntry M)) (b : Bell) :
    realOf (addCode code (newCode code baked)) b =
      match realOf code b with
      | some nb => some nb
      | none => (Treap.get baked b).map (·.nomm) := by
  unfold realOf
  rw [addCode_get]
  cases Treap.get code b <;> rfl

theorem realOf_add_old {code baked : M Bell (VarEntry M)} :
    ∀ bl nb, realOf code bl = some nb → ∃ nb', realOf (addCode code (newCode code baked)) bl = some nb' := by
  intro bl nb h
  rw [realOf_add, h]
  exact ⟨nb, rfl⟩

/-! ## The final pass of `+bake-graph` -/

theorem finalFold_none (E : BEnv M) (st : BSt M) :
    ∀ l : List (Bell × Sock), l.foldl (finalStep E st) none = none
  | [] => rfl
  | _ :: l => finalFold_none E st l

/-- **What the final pass makes**: a variant of the result is an old one or
the folded nomm of a bake; every bake has its variant; `vars` gains only the
variants of the bakes. -/
theorem finalFold_spec (E : BEnv M) (st : BSt M) :
    ∀ (l : List (Bell × Sock)) (out0 out : M Bell (VarEntry M)) (vars0 vars : M Bell (M Bell Unit)),
      l.foldl (finalStep E st) (some (out0, vars0)) = some (out, vars) →
      (∀ v ve, Treap.get out v = some ve → Treap.get out0 v = some ve ∨
        ∃ e ∈ l, v = ⟨e.2, e.1.fol⟩ ∧ ∃ d sites, E.dat e.1 = some d ∧
          know E.fold d.nomm e.2 E.dat (bakeRes E st) = some (ve.nomm, sites)) ∧
      (∀ v, (Treap.get out0 v).isSome → (Treap.get out v).isSome) ∧
      (∀ e ∈ l, (Treap.get out ⟨e.2, e.1.fol⟩).isSome) ∧
      (∀ c v, Treap.has (Treap.gut vars c Treap.empty) v = true →
        Treap.has (Treap.gut vars0 c Treap.empty) v = true ∨ ∃ e ∈ l, e.1 = c ∧ v = ⟨e.2, c.fol⟩)
  | [], out0, out, vars0, vars, h => by
    simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun _ _ h => Or.inl h, fun _ h => h, fun _ h => absurd h List.not_mem_nil, fun _ _ h => Or.inl h⟩
  | e :: l, out0, out, vars0, vars, h => by
    simp only [List.foldl_cons] at h
    cases h1 : finalStep E st (some (out0, vars0)) e with
    | none => rw [h1, finalFold_none] at h; cases h
    | some p =>
    obtain ⟨out1, vars1⟩ := p
    rw [h1] at h
    obtain ⟨a1, a2, a3, a4⟩ := finalFold_spec E st l out1 out vars1 vars h
    simp only [finalStep, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h1
    obtain ⟨d, hd, ⟨nomm, sites⟩, hk, vs, _, he⟩ := h1
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨fun v ve hv => ?_, fun v hv => a2 v ?_, fun e' he' => ?_, fun c v hv => ?_⟩
    · rcases a1 v ve hv with h | ⟨e', he', h⟩
      · rw [Treap.get_put] at h
        split at h
        · rename_i hv'
          cases h
          exact Or.inr ⟨e, List.mem_cons_self, hv', d, sites, hd, hk⟩
        · exact Or.inl h
      · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', h⟩
    · rw [Treap.get_put]; split
      · rfl
      · exact hv
    · rcases List.mem_cons.mp he' with rfl | he'
      · exact a2 _ (by simp [Treap.get_put])
      · exact a3 e' he'
    · rcases a4 c v hv with h | ⟨e', he', h⟩
      · simp only [Treap.has, Treap.gut, Treap.get_put] at h
        by_cases hc : c = e.1
        · subst hc
          simp only [ite_true, Option.getD_some, Treap.get_put] at h
          split at h
          · rename_i hv'
            exact Or.inr ⟨e, List.mem_cons_self, rfl, hv'⟩
          · exact Or.inl (by simp only [Treap.has, Treap.gut]; exact h)
        · rw [ite_eq_right hc] at h
          exact Or.inl (by simp only [Treap.has, Treap.gut]; exact h)
      · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', h⟩

/-! ## The analysis part, what the bake needs of it -/

/-- **The datums of a poke**: each satisfies `Annot` on its code requirement
with the table of the earlier pokes extended by the datums, and its product
keeps the provenance invariant. -/
theorem skaPoke_dats {lib : Lib} (env : Env R) {n : Nat} {root : Ident} {memo memo' : Memo M} {reg reg' : R}
    {code : Bell → Option Nomm} {pruned : Callgraph M} {dats : M Bell (FDatum M)} {rd : FDatum M}
    (hinv : PokeInv lib memo code) (hw : WellFormed root.1) (hnr : NormSock root.1) (hnvr : root.1 ≠ Sock.void)
    (h : skaPoke env n root memo reg = some (pruned, dats, memo', rd, reg')) :
    ∀ bl d, Treap.get dats bl = some d →
      Annot lib (extendCode code dats) (Fits bl.less) bl.fol d.nomm ∧
      ∀ y gul p, Fits bl.less y → Mink lib gul [] y bl.fol (Tone.zero p) → ProvR y d.prod d.map p := by
  unfold skaPoke at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨g, regG⟩, hg, pr, hpr, rd', _, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, hdats, hmemo, _, _⟩ := he
  subst hdats hmemo
  generalize hcd : extendCode code (pokeMemo pr memo).1 = code'
  have hcc : ∀ bl nb, code bl = some nb → ∃ nb', code' bl = some nb' := by
    rw [← hcd]; exact extendCode_has
  have hok' : ∀ m, MemEnt memo m → MemoEntryOK lib code' m := fun m hm => (hinv.ok m hm).mono_code hcc
  obtain ⟨G, hG, hcovP, hGp, hwfG, _⟩ := skaCallgraph_prunedM (lib := lib) (code := code') env memo hinv.wf
    hinv.memoNorm hinv.keys hok' hw hnr hnvr hg hpr
  obtain ⟨d1, d2, _⟩ := pokeMemo_spec pr memo
  have hdat : ∀ i d, Treap.get pr i = some d → ∃ nb, code' ⟨d.less, i.2⟩ = some nb := by
    intro i d hd
    rw [← hcd]
    unfold extendCode
    have := d2 i d hd
    split
    · exact ⟨_, rfl⟩
    · cases hn : Treap.get (pokeMemo pr memo).1 ⟨d.less, i.2⟩ with
      | none => rw [hn] at this; cases this
      | some d' => exact ⟨d'.nomm, rfl⟩
  have hhas : CodeHas code' G := by
    intro e he
    obtain ⟨d, hd, hl⟩ := hGp e he
    rw [hl]
    exact hdat _ d hd
  have hwf1 : ∀ e, G e → WellFormed e.more := fun e he => (hwfG e he).1
  intro bl d hd
  obtain ⟨i, hi, rfl⟩ := d1 bl d hd
  exact ⟨annot_of_graphM hG hhas hwf1 (hcovP i d hi),
    fun y gul p hy hm => (prodRel_of_graphM hG hwf1 _ (hcovP i d hi) y gul p hy hm).1⟩

/-- **What `+know` needs of `dat` in a poke**: `DatOK`, and `Annot` of the
datum of every code bell it gives, on the code requirement, with the ghost
table after the poke. -/
theorem pokeDat_ok {lib : Lib} {code : Bell → Option Nomm} {dats : M Bell (FDatum M)} {memo : Memo M}
    (hinv : PokeInv lib memo code) (hlk : LessKeys memo)
    (hd : ∀ bl d, Treap.get dats bl = some d →
      Annot lib code (Fits bl.less) bl.fol d.nomm ∧
      ∀ y gul p, Fits bl.less y → Mink lib gul [] y bl.fol (Tone.zero p) → ProvR y d.prod d.map p) :
    DatOK lib (pokeDat dats memo) ∧
      ∀ t d, pokeDat dats memo t = some d → Annot lib code (Fits t.less) t.fol d.nomm := by
  -- a datum of `dat` is this poke's or a memo entry's, of the bell asked for
  have key : ∀ t d, pokeDat dats memo t = some d →
      Annot lib code (Fits t.less) t.fol d.nomm ∧
      ∀ y gul p, Fits t.less y → Mink lib gul [] y t.fol (Tone.zero p) → ProvR y d.prod d.map p := by
    intro t d h
    unfold pokeDat at h
    split at h
    · rename_i d' hd'
      cases h
      exact hd t d' hd'
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨ent, he, rfl⟩ := h
      unfold gutMi Treap.gut at he
      cases hm : Treap.get memo t.fol with
      | none => simp [hm, Treap.get_empty] at he
      | some ms =>
        simp only [hm, Option.getD_some] at he
        have hmem : MemEnt memo (entOf ent.1 ent.2) := ⟨t.fol, ms, t.less, ent, hm, he, rfl⟩
        have hok := hinv.ok _ hmem
        have hf : ent.1.2 = t.fol := hinv.keys _ _ _ _ hm he
        have hl : ent.2.less = t.less := hlk _ _ _ _ hm he
        have ha := hok.annot
        have hp := hok.prov
        simp only [entOf] at ha hp
        rw [hf] at ha hp
        rw [show (FDatum.core ent.2).less = t.less from hl] at ha hp
        exact ⟨ha, hp⟩
  exact ⟨datOK_of_prov fun b d h => (key b d h).2, fun t d h => (key t d h).1⟩


/-! ## Normal bakes -/

theorem normCape_no_of_isNo : ∀ {c : Cape}, NormCape c → c.isNo = true → c = Cape.no
  | Cape.yes, _, h => by simp [Cape.isNo] at h
  | Cape.no, _, _ => rfl
  | Cape.cell _ _, hn, h => by simp only [NormCape] at hn; simp [Cape.isNo, hn.1] at h

/-- `+norm-sock` makes a normal cape. -/
theorem normCD_norm : ∀ {c : Cape} {d : Noun} {p : Cape × Noun}, normCD c d = some p → NormCape p.1
  | Cape.no, _, _, h => by simp only [normCD, Option.some.injEq] at h; rw [← h]; trivial
  | Cape.yes, _, _, h => by simp only [normCD, Option.some.injEq] at h; rw [← h]; trivial
  | Cape.cell _ _, Noun.atom _, _, h => by simp [normCD] at h
  | Cape.cell h t, Noun.cell dh dt, p, e => by
    simp only [normCD, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨l, hl, r, hr, rfl⟩ := e
    have nl := normCD_norm hl
    have nr := normCD_norm hr
    split
    · trivial
    · rename_i hnn
      dsimp only
      split
      · rename_i hy
        obtain ⟨hy1 | hy1, _⟩ := hy <;> rw [hy1] <;> trivial
      · refine ⟨?_, nl, nr⟩
        cases e1 : l.1.isNo <;> cases e2 : r.1.isNo <;> simp only [Bool.and_false, Bool.and_true, Bool.false_and]
        exact absurd ⟨normCape_no_of_isNo nl e1, normCape_no_of_isNo nr e2⟩ hnn

/-- A normal cape has no `[| |]`. -/
theorem noDark_of_normCape : ∀ {c : Cape}, NormCape c → c.noDark = true
  | Cape.no, _ => rfl
  | Cape.yes, _ => rfl
  | Cape.cell h t, hn => by
    obtain ⟨e, nh, nt⟩ := hn
    have h1 := noDark_of_normCape nh
    have h2 := noDark_of_normCape nt
    cases h <;> cases t <;> simp_all [Cape.noDark, Cape.isNo]

theorem noDark_of_normSock {s : Sock} (h : NormSock s) : s.capeD.noDark = true := by
  cases s with
  | void => rfl
  | mk c d => exact noDark_of_normCape h

theorem normSockH_norm {s s' : Sock} (h : normSockH s = some s') : NormSock s' := by
  cases s with
  | void => simp only [normSockH, Option.some.injEq] at h; subst h; trivial
  | mk c d =>
    simp only [normSockH, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, rfl⟩ := h
    exact normCD_norm hp

theorem tidyC_of_canonCD : ∀ {c : Cape} {d : Noun}, CanonCD c d → TidyC c d := by
  intro c
  induction c with
  | no => intro d h; exact h
  | yes => intro d _; trivial
  | cell h t ih1 ih2 =>
    intro d hc
    obtain ⟨dh, dt, rfl, h1, h2, hn, _⟩ := hc
    exact ⟨hn, ih1 h1, ih2 h2⟩

theorem tidy_of_canon {s : Sock} (h : Canon s) : Tidy s := by
  cases s with
  | void => trivial
  | mk c d => exact tidyC_of_canonCD h

/-- `+norm-sock` makes a tidy sock. -/
theorem tidy_normSockH {s s' : Sock} (h : normSockH s = some s') : Tidy s' :=
  tidy_of_canon (normSockH_canon h)

/-- **Every bake at the end of the worklist is its code requirement or made
by `+norm-sock`** (so normal, `normSockH_norm`, and tidy, `tidy_normSockH`). -/
theorem bakes_norm {E : BEnv M} {n : Nat} {st : BSt M}
    (h : bakeLoop E n [E.root] (Treap.put Treap.empty E.root ()) (bakeInit E) = some st) :
    ∀ c s, Treap.get st.bak c = some s → s = c.less ∨ ∃ s0, normSockH s0 = some s :=
  bakeLoop_pred E (I := fun _ _ => True) (Or.inl rfl) (fun _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun c fixed ks bake old g bake' g' _ _ hb ho hre => by
      have hq : bake = c.less ∨ ∃ s0, normSockH s0 = some bake := by
        unfold bakeOf at hb
        split at hb
        · cases hb; exact Or.inl rfl
        · split at hb
          · exact Or.inr ⟨_, hb⟩
          · simp only [Option.bind_eq_some_iff] at hb
            obtain ⟨both, hb', _, _, hb⟩ := hb
            split at hb
            · cases hb; exact Or.inr ⟨_, hb'⟩
            · exact Or.inr ⟨_, hb⟩
      unfold rebakeG at hre
      split at hre
      · cases hre; exact hq
      · simp only [Option.bind_eq_some_iff] at hre
        obtain ⟨hv, _, hre⟩ := hre
        split at hre
        · cases hre; exact hq
        · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hre
          obtain ⟨s', hs', rfl, -⟩ := hre
          exact Or.inr ⟨_, hs'⟩) h

/-- **Every bake of every `+bake-graph` implies its code requirement**, by the guard
(`bakes_ok`). -/
theorem bakesImply (E : BEnv M) : BakesImply E :=
  fun _ _ h c s hs => (bakes_ok E h c s hs).sub

/-- The code bells `dat` has a datum for have normal capes. -/
theorem pokeDat_norm {lib : Lib} {code : Bell → Option Nomm} {dats : M Bell (FDatum M)} {memo : Memo M}
    (hinv : PokeInv lib memo (extendCode code dats)) (hlk : LessKeys memo) {t : Bell} {d : Datum}
    (h : pokeDat dats memo t = some d) : NormSock t.less := by
  unfold pokeDat at h
  split at h
  · rename_i d' hd'
    cases hc : code t with
    | some nb => exact hinv.bellNorm t nb (by simp [extendCode, hc])
    | none => exact hinv.bellNorm t d'.nomm (by simp [extendCode, hc, hd'])
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨ent, he, rfl⟩ := h
    unfold gutMi Treap.gut at he
    cases hm : Treap.get memo t.fol with
    | none => simp [hm, Treap.get_empty] at he
    | some ms =>
      simp only [hm, Option.getD_some] at he
      have hn := hinv.norm _ ⟨t.fol, ms, t.less, ent, hm, he, rfl⟩
      have hl : ent.2.less = t.less := hlk _ _ _ _ hm he
      simp only [entOf] at hn
      rw [show (FDatum.core ent.2).less = t.less from hl] at hn
      exact hn

/-- The code bells `dat` has a datum for have tidy socks: each has an entry of
the memo under its formula and its sock (`CodeMemo` for a datum of this poke),
the entry's code requirement is that sock (`LessKeys`), and the memo's code
requirements are tidy (`MemoTP`). -/
theorem pokeDat_tidy {code : Bell → Option Nomm} {dats : M Bell (FDatum M)} {memo : Memo M}
    (hcm : CodeMemo memo (extendCode code dats)) (hlk : LessKeys memo) (htp : MemoTP memo) {t : Bell} {d : Datum}
    (h : pokeDat dats memo t = some d) : Tidy t.less := by
  have hsome : (Treap.get (gutMi memo t.fol) t.less).isSome = true := by
    unfold pokeDat at h
    split at h
    · rename_i d' hd'
      cases hc : code t with
      | some nb => exact hcm t nb (by simp [extendCode, hc])
      | none => exact hcm t d'.nomm (by simp [extendCode, hc, hd'])
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨ent, he, -⟩ := h
      rw [he]; rfl
  obtain ⟨ent, he⟩ := Option.isSome_iff_exists.mp hsome
  unfold gutMi Treap.gut at he
  cases hm : Treap.get memo t.fol with
  | none => simp [hm, Treap.get_empty] at he
  | some ms =>
    simp only [hm, Option.getD_some] at he
    have hl : ent.2.less = t.less := hlk _ _ _ _ hm he
    rw [← hl]; exact (htp _ _ _ _ hm he).1

/-! ## A poke -/

/-- **The new keys of the code table**: a key that
`+ska-poke` adds is `[bake fol]` of a bell with a datum, so its sock is not `%void` (a bake is
its code requirement or has a noun, `bakes_ok`; the code requirement of a bell with a datum has
a noun, `MemoDat` of the new memo), and its formula has an entry in the new memo (`CodeMemo` of
the ghost table for a datum of this poke).  So the keys are bells `+validate-bell` keeps as
soon as the formulas of the memo are cells. -/
theorem skaPokeB_keys {lib : Lib} (env : Env R) {jet : (Bell → Option Datum) → R → Bell → Bool}
    {fold frozen : Bool} {n : Nat} {bf : BEnv M → Nat} {root : Ident} {L L' : LongB M} {reg reg' : R} {rb : Bell}
    (hinv : InvB lib L) (hw : WellFormed root.1) (hnr : NormSock root.1) (hnvr : root.1 ≠ Sock.void)
    (h : skaPokeB env jet fold frozen n bf root L reg = some (rb, L', reg')) :
    ∀ bl ve, Treap.get L'.code bl = some ve → (∃ ve0, Treap.get L.code bl = some ve0) ∨
      (bl.less ≠ Sock.void ∧ ∃ ms s ent, Treap.get L'.memo bl.fol = some ms ∧ Treap.get ms s = some ent) := by
  obtain ⟨code, hpi, hcm⟩ := hinv.ghost
  unfold skaPokeB at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨pr, dats, memo', rd, reg''⟩, hsk, ⟨baked, vars'⟩, hbg, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  dsimp only at hbg ⊢
  generalize hE : pokeEnv (jet (pokeDat dats memo') reg'') fold frozen L.vars root dats memo' rd = E at hbg
  obtain ⟨hpi', -⟩ := skaPoke_sound env hpi hw hnr hnvr hsk
  have hlk' : LessKeys memo' := by
    unfold skaPoke at hsk
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hsk
    obtain ⟨_, _, pr', _, _, _, he⟩ := hsk
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, -, rfl, -, -⟩ := he
    exact lessKeys_pokeMemo _ hinv.lessKeys
  have hcm' := codeMemo_poke hcm hsk
  have hEdat : E.dat = pokeDat dats memo' := by rw [← hE]; rfl
  unfold bakeGraph at hbg
  simp only [Option.bind_eq_some_iff] at hbg
  obtain ⟨st, hloop, hfin⟩ := hbg
  obtain ⟨f1, -, -, -⟩ := finalFold_spec E st _ _ _ _ _ hfin
  intro bl ve hb
  have hr : realOf (addCode L.code (newCode L.code baked)) bl = some ve.nomm := by
    show (Treap.get (addCode L.code (newCode L.code baked)) bl).map (·.nomm) = some ve.nomm
    rw [hb]; rfl
  rw [realOf_add] at hr
  split at hr
  · rename_i nb0 hr0
    left
    unfold realOf at hr0
    obtain ⟨ve0, h0, -⟩ := Option.map_eq_some_iff.1 hr0
    exact ⟨ve0, h0⟩
  · right
    obtain ⟨ve', hve', -⟩ := Option.map_eq_some_iff.1 hr
    rcases f1 bl ve' hve' with h0 | ⟨e, hel, rfl, d, sites, hd, -⟩
    · simp [Treap.get_empty] at h0
    · have hs : Treap.get st.bak e.1 = some e.2 := (Treap.mem_rap _ _ _).mp hel
      -- the bell `e.1` has an entry in the new memo, under its formula and code requirement
      have hmem : (Treap.get (gutMi memo' e.1.fol) e.1.less).isSome = true := by
        rw [hEdat] at hd
        unfold pokeDat at hd
        split at hd
        · rename_i d' hd'
          cases hc : code e.1 with
          | some nb => exact hcm' e.1 nb (by simp [extendCode, hc])
          | none => exact hcm' e.1 d'.nomm (by simp [extendCode, hc, hd'])
        · obtain ⟨ent, he, -⟩ := Option.map_eq_some_iff.1 hd
          rw [he]; rfl
      obtain ⟨ent, he⟩ := Option.isSome_iff_exists.mp hmem
      unfold gutMi Treap.gut at he
      cases hm : Treap.get memo' e.1.fol with
      | none => simp [hm, Treap.get_empty] at he
      | some ms =>
        simp only [hm, Option.getD_some] at he
        refine ⟨?_, ms, e.1.less, ent, rfl, he⟩
        have hl : ent.2.less = e.1.less := hlk' _ _ _ _ hm he
        obtain ⟨-, ⟨y, hy⟩, -⟩ := hpi'.dat _ _ _ _ hm he
        rw [hl] at hy
        show e.2 ≠ Sock.void
        rcases bakes_ok E hloop e.1 e.2 hs with hbk | ⟨-, y', hy'⟩
        · rw [hbk]; intro hv; rw [hv] at hy; exact hy
        · intro hv; rw [hv] at hy'; exact hy'

/-- **`+ska-poke` keeps the invariant**, and the root bell it returns has an
entry in the table.  It assumes, of the poke, what `skaPoke_sound` assumes
(a root sock that is well formed, normal and not `%void`).  `BakesImply` of the
poke's `+bake-graph` holds by the guard (`bakesImply`). -/
theorem skaPokeB_sound {lib : Lib} (env : Env R) {jet : (Bell → Option Datum) → R → Bell → Bool}
    {fold frozen : Bool} {n : Nat} {bf : BEnv M → Nat} {root : Ident} {L L' : LongB M} {reg reg' : R} {rb : Bell}
    (hinv : InvB lib L) (hw : WellFormed root.1) (hnr : NormSock root.1) (hnvr : root.1 ≠ Sock.void)
    (htd : Tidy root.1) (h : skaPokeB env jet fold frozen n bf root L reg = some (rb, L', reg')) :
    InvB lib L' ∧ ∃ nb, realOf L'.code rb = some nb := by
  have hkeys := skaPokeB_keys env hinv hw hnr hnvr h
  obtain ⟨code, hpi, hcm⟩ := hinv.ghost
  unfold skaPokeB at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨pr, dats, memo', rd, reg''⟩, hsk, ⟨baked, vars'⟩, hbg, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  dsimp only at hbg ⊢
  generalize hE : pokeEnv (jet (pokeDat dats memo') reg'') fold frozen L.vars root dats memo' rd = E at hbg
  have himpE := bakesImply E
  -- the analysis
  obtain ⟨hpi', -⟩ := skaPoke_sound env hpi hw hnr hnvr hsk
  have hds := skaPoke_dats env hpi hw hnr hnvr hsk
  have hlk' : LessKeys memo' := by
    unfold skaPoke at hsk
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hsk
    obtain ⟨_, _, pr', _, _, _, he⟩ := hsk
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, -, rfl, -, -⟩ := he
    exact lessKeys_pokeMemo _ hinv.lessKeys
  obtain ⟨hdatOK, hA⟩ := pokeDat_ok hpi' hlk' hds
  have hEdat : E.dat = pokeDat dats memo' := by rw [← hE]; rfl
  have hEvars : E.vars = L.vars := by rw [← hE]; rfl
  rw [← hEdat] at hdatOK hA
  -- the bake
  unfold bakeGraph at hbg
  simp only [Option.bind_eq_some_iff] at hbg
  obtain ⟨st, hloop, hfin⟩ := hbg
  obtain ⟨f1, -, f3, f4⟩ := finalFold_spec E st _ _ _ _ _ hfin
  obtain ⟨qs, hI⟩ := bakeLoop_inv E _ _ _ _ st (loopInv_init E) hloop
  generalize hc' : realOf (addCode L.code (newCode L.code baked)) = code'
  have hold : ∀ bl nb, realOf L.code bl = some nb → ∃ nb', code' bl = some nb' := by
    rw [← hc']; exact realOf_add_old
  have hbake : ∀ c s, Treap.get st.bak c = some s → ∃ nb, code' ⟨s, c.fol⟩ = some nb := by
    intro c s hs
    have := f3 (c, s) ((Treap.mem_rap _ _ _).mpr hs)
    obtain ⟨ve, hve⟩ := Option.isSome_iff_exists.mp this
    rw [← hc', realOf_add]
    cases hr : realOf L.code ⟨s, c.fol⟩ with
    | some nb => exact ⟨nb, rfl⟩
    | none =>
      have : Treap.get baked ⟨s, c.fol⟩ = some ve := by
        simpa [Treap.get_empty] using hve
      exact ⟨ve.nomm, by simp [this]⟩
  have hvars : ∀ c v, Treap.has (Treap.gut E.vars c Treap.empty) v = true → v.fol = c.fol ∧ ∃ nb, code' v = some nb := by
    intro c v hv
    rw [hEvars] at hv
    obtain ⟨hf, nb, hnb⟩ := hinv.vars c v hv
    exact ⟨hf, hold v nb hnb⟩
  have hcodeOK : CodeOK lib code' := by
    intro bl nb hb
    have hb' := hb
    rw [← hc', realOf_add] at hb'
    split at hb'
    · rename_i nb0 hr
      cases hb'
      exact (hinv.codeOK bl _ hr).mono_code hold
    · simp only [Option.map_eq_some_iff] at hb'
      obtain ⟨ve, hve, rfl⟩ := hb'
      rcases f1 bl ve hve with h0 | ⟨e, hel, rfl, d, sites, hd, hk⟩
      · simp [Treap.get_empty] at h0
      · have hs : Treap.get st.bak e.1 = some e.2 := (Treap.mem_rap _ _ _).mp hel
        -- a bake has no `[| |]`: it is the code requirement of its bell or made by `+norm-sock`
        have hsn : e.2.capeD.noDark = true := by
          rcases bakes_norm hloop e.1 e.2 hs with hq | ⟨s0, hs0⟩
          · rw [hq]; exact noDark_of_normSock (pokeDat_norm hpi' hlk' (by rw [← hEdat]; exact hd))
          · exact noDark_of_normSock (normSockH_norm hs0)
        have hva := variant_annot (code := extendCode code dats) (code' := code') hpi'.codeOK hdatOK hloop
          hvars hbake hd hs hsn (hA e.1 d hd) hk
        exact hva.mono fun x hx => ⟨himpE _ st hloop e.1 e.2 hs x hx, hx⟩
  have hnorm := bakes_norm hloop
  obtain ⟨htp', hni', -⟩ := skaPoke_tpni env hpi.wf hinv.tp hinv.ni hw htd hnvr hsk
  refine ⟨⟨⟨_, hpi', codeMemo_poke hcm hsk⟩, hlk', ?_, ?_, ?_, ?_, ?_, ?_, ?_, htp', hni'⟩, ?_⟩
  · show CodeOK lib (realOf (addCode L.code (newCode L.code baked)))
    rw [hc']; exact hcodeOK
  · show VarsOK vars' (realOf (addCode L.code (newCode L.code baked)))
    rw [hc']
    intro c v hv
    rcases f4 c v hv with h0 | ⟨e, hel, rfl, rfl⟩
    · exact hvars c v h0
    · have hs : Treap.get st.bak e.1 = some e.2 := (Treap.mem_rap _ _ _).mp hel
      exact ⟨rfl, hbake e.1 e.2 hs⟩
  · show ∀ bl nb, realOf (addCode L.code (newCode L.code baked)) bl = some nb → NormSock bl.less
    intro bl nb hb
    rw [realOf_add] at hb
    split at hb
    · rename_i nb0 hr
      exact hinv.bellNorm bl nb0 hr
    · simp only [Option.map_eq_some_iff] at hb
      obtain ⟨ve, hve, rfl⟩ := hb
      rcases f1 _ ve hve with h0 | ⟨e, hel, rfl, d, sites, hd, -⟩
      · simp [Treap.get_empty] at h0
      · rcases hnorm e.1 e.2 ((Treap.mem_rap _ _ _).mp hel) with he | he
        · show NormSock e.2
          rw [he]
          rw [hEdat] at hd
          exact pokeDat_norm hpi' hlk' hd
        · obtain ⟨_, hs0⟩ := he
          exact normSockH_norm hs0
  · show ∀ bl nb, realOf (addCode L.code (newCode L.code baked)) bl = some nb → WellFormed bl.less
    intro bl nb hb
    rw [realOf_add] at hb
    split at hb
    · rename_i nb0 hr
      exact hinv.bellWF bl nb0 hr
    · simp only [Option.map_eq_some_iff] at hb
      obtain ⟨ve, hve, rfl⟩ := hb
      rcases f1 _ ve hve with h0 | ⟨e, hel, rfl, d, sites, hd, -⟩
      · simp [Treap.get_empty] at h0
      · rcases hnorm e.1 e.2 ((Treap.mem_rap _ _ _).mp hel) with he | he
        · show WellFormed e.2
          rw [he]
          rw [hEdat] at hd
          exact tidy_wellFormed (pokeDat_tidy (codeMemo_poke hcm hsk) hlk' htp' hd)
        · obtain ⟨_, hs0⟩ := he
          exact tidy_wellFormed (tidy_normSockH hs0)
  · show ∀ bl nb, realOf (addCode L.code (newCode L.code baked)) bl = some nb → bl.less ≠ Sock.void
    intro bl nb hb
    obtain ⟨ve, hve, -⟩ := Option.map_eq_some_iff.1 hb
    rcases hkeys bl ve hve with ⟨ve0, h0⟩ | ⟨hnv, -⟩
    · exact hinv.bellNV bl ve0.nomm (by simp [realOf, h0])
    · exact hnv
  · intro c v hv
    rcases f4 c v hv with h0 | ⟨e, hel, rfl, rfl⟩
    · rw [hEvars] at h0
      exact hinv.varsSub c v h0
    · exact (bakes_ok E hloop e.1 e.2 ((Treap.mem_rap _ _ _).mp hel)).sub
  · intro c v hv hc
    rcases f4 c v hv with h0 | ⟨e, hel, rfl, rfl⟩
    · rw [hEvars] at h0
      exact hinv.varsTidy c v h0 hc
    · rcases hnorm e.1 e.2 ((Treap.mem_rap _ _ _).mp hel) with he | he
      · show Tidy e.2
        rw [he]; exact hc
      · obtain ⟨_, hs0⟩ := he
        exact tidy_normSockH hs0
  · exact hbake E.root E.root.less hI.root

end Bake

end SkaModel
end Formalization
