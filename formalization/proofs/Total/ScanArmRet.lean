import proofs.Total.ScanLoopRet
import proofs.Total.Glue
import proofs.Sound.Analysis.RegsKeep
import proofs.Sound.Analysis.HeldPokeRet

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The scan arm with the poke's `+tarjan` and SCC loop returns, and what it keeps

`scanArmX` (`ScanLoop.lean`) is `skaPokeB` at the root `[&+sub fol]` followed by `+tarjan` on `new-code` and the
SCC loop that writes the flags.

* **`skaPokeB_ret`**: `skaPokeB` returns at the fuels `anaFuel`, `bakeFuel`, from `InvB` and a memo with no callees;
* **`CallsIn`** ((CALLS-IN), a statement of this proof): every member of the `calls` of an entry of the code table has an entry.  NOT a
  consequence of (CALLS-COVER) (that one goes from the nomm to `calls`; `calls` may hold the callee of a site that
  folding removed from the nomm).  `bakeGraph_callsIn`: a member of the `calls` that the final pass of
  `+bake-graph` writes is `res` of a site, which is a variant that `+pick` found in `vars` (it has code: `VarsOK`
  of `InvB`) or the bake of a bell of `bak.st` (the final pass makes its entry: `finalFold_spec`);
* **`scanArmX_ret`**: the scan arm returns; **`scanArmX_keeps`**: it keeps `InvB`, (CALLS-COVER), (CALLS-IN);
  the root bell has code; an entry of the old table is kept whole, flags included; the long state is that of
  `skaPokeB` with the flags written into the new entries (`FlagsWritten`, `ScanLoop.lean`).
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Formalization.SkaModel.PokeM Formalization.SkaModel.PokeF Formalization.Tarjan

variable {M : Type → Type → Type} [Treap M] {R H J : Type}

/-! ## `skaPokeB` returns -/

/-- **`+ska-poke` up to the code table returns** at the root `[&+sub fol]`, at the fuels `anaFuel` and
`bakeFuel`. -/
theorem skaPokeB_ret {lib : Lib} {env : Env R} (jet : H → J → (Bell → Option Datum) → R → Bell → Bool)
    (fold frozen : Bool) (regOf : J → R) (hhe : env.he = Compiler.heSock) (hfast : FastOK env)
    {L : LongB M} {j : J} (hB : InvB lib L) (hM : MemoNoCallees L.memo) (s f : Noun) (hot : H) :
    ∃ r, skaPokeB env (jet hot j) fold frozen (anaFuel env regOf s f L j) bakeFuel (Sock.mk Cape.yes s, f) L
      (regOf j) = some r := by
  have hN : AnaEndsN (M := M) lib env (anaFuel env regOf) regOf :=
    anaEndsN_of_halts (M := M) (anaHalts_of_cgHalts (M := M)
      (cgHalts_holds (M := M) (lib := lib) Ana.kruskalBT env hhe hfast regOf))
  obtain ⟨⟨pr, dats, memo', rd, reg'⟩, h1⟩ := hN s f L j hB hM
  have hb : BakeEnds (M := M) lib env jet fold frozen (anaFuel env regOf) bakeFuel regOf :=
    bakeEnds_of_drops (bakeDrops_of_ok pokeBakeOK)
  obtain ⟨stb, h2⟩ := hb s f L j hot pr dats memo' rd reg' hB h1
  obtain ⟨out, h3⟩ := finalEnds_always lib env jet fold frozen (anaFuel env regOf) regOf s f L j hot pr dats memo'
    rd reg' hB h1 _ stb h2
  simp only [anaEnv] at h2 h3
  simp only [skaPokeB, h1, Option.bind_some, bakeGraph, h2, h3, Option.map_some]
  exact ⟨_, rfl⟩

/-! ## (CALLS-IN) -/

/-- **(CALLS-IN)**: every member of the `calls` of an entry of the code table has an entry. -/
def CallsIn (code : M Bell (VarEntry M)) : Prop :=
  ∀ a e c, Treap.get code a = some e → Treap.has e.calls c = true → ∃ e', Treap.get code c = some e'

theorem callsIn_empty : CallsIn (Treap.empty : M Bell (VarEntry M)) :=
  fun a e c h => by simp [Treap.get_empty] at h

theorem mapM_back {α β : Type} (g : α → Option β) : ∀ (l : List α) (ys : List β), l.mapM g = some ys →
    ∀ y ∈ ys, ∃ x ∈ l, g x = some y
  | [], ys, h, y, hy => by
    rw [List.mapM_nil] at h
    cases h
    exact absurd hy List.not_mem_nil
  | a :: r, ys, h, y, hy => by
    rw [List.mapM_cons] at h
    cases ha : g a with
    | none => rw [ha] at h; cases h
    | some b =>
      cases hr : r.mapM g with
      | none => rw [ha, hr] at h; cases h
      | some bs =>
        rw [ha, hr] at h
        cases h
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨a, List.mem_cons_self, ha⟩
        · obtain ⟨x, hx, e⟩ := mapM_back g r bs hr y hy
          exact ⟨x, List.mem_cons_of_mem _ hx, e⟩

/-- **The `calls` that the final pass writes**: a member of the `calls` of an entry that the pass made is `res`
of a pair. -/
theorem finalFold_calls (E : BEnv M) (st : BSt M) :
    ∀ (l : List (Bell × Sock)) (out0 out : M Bell (VarEntry M)) (vars0 vars : M Bell (M Bell Unit)),
      l.foldl (finalStep E st) (some (out0, vars0)) = some (out, vars) →
      ∀ v ve, Treap.get out v = some ve → Treap.get out0 v = some ve ∨
        ∀ x, Treap.has ve.calls x = true → ∃ c k, bakeRes E st c k = some x
  | [], out0, out, vars0, vars, h => by
    simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact fun _ _ h => Or.inl h
  | e :: l, out0, out, vars0, vars, h => by
    simp only [List.foldl_cons] at h
    cases h1 : finalStep E st (some (out0, vars0)) e with
    | none => rw [h1, finalFold_none] at h; cases h
    | some p =>
    obtain ⟨out1, vars1⟩ := p
    rw [h1] at h
    have a1 := finalFold_calls E st l out1 out vars1 vars h
    simp only [finalStep, Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h1
    obtain ⟨d, hd, ⟨nomm, sites⟩, hk, vs, hvs, he⟩ := h1
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    intro v ve hv
    rcases a1 v ve hv with h' | h'
    · rw [Treap.get_put] at h'
      split at h'
      · cases h'
        refine Or.inr fun x hx => ?_
        obtain ⟨s, -, hs⟩ := mapM_back _ sites vs hvs x ((Treap.has_silt vs x).mp hx)
        exact ⟨s.1, s.2, hs⟩
      · exact Or.inl h'
    · exact Or.inr h'

/-- **A member of the `calls` of an entry of `+bake-graph`** is a variant of `vars` or a bell of the result. -/
theorem bakeGraph_callsIn {E : BEnv M} {n : Nat} {bg : M Bell (VarEntry M) × M Bell (M Bell Unit)}
    (h : bakeGraph E n = some bg) : ∀ v ve, Treap.get bg.1 v = some ve → ∀ x, Treap.has ve.calls x = true →
      (∃ c, Treap.has (Treap.gut E.vars c Treap.empty) x = true) ∨ ∃ e, Treap.get bg.1 x = some e := by
  unfold bakeGraph at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨st, -, h⟩ := h
  obtain ⟨out, vars⟩ := bg
  intro v ve hv x hx
  rcases finalFold_calls E st _ _ _ _ _ h v ve hv with h0 | h0
  · simp [Treap.get_empty] at h0
  · obtain ⟨c, k, hr⟩ := h0 x hx
    simp only [bakeRes, Option.bind_eq_some_iff] at hr
    obtain ⟨p, hp, hr⟩ := hr
    cases p with
    | some v' =>
      cases hr
      exact Or.inl ⟨c, (pick_spec hp).1⟩
    | none =>
      obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hr
      have hm : (c, s) ∈ Treap.rap st.bak := (Treap.mem_rap st.bak c s).mpr hs
      have h3 := (finalFold_spec E st _ _ _ _ _ h).2.2.1 (c, s) hm
      cases hg : Treap.get out ⟨s, c.fol⟩ with
      | none => rw [hg] at h3; cases h3
      | some e => exact Or.inr ⟨e, rfl⟩

/-- **(CALLS-IN) is kept by `+ska-poke`** (the model `skaPokeB`). -/
theorem skaPokeB_callsIn {lib : Lib} {env : Env R} {jet : (Bell → Option Datum) → R → Bell → Bool}
    {fold frozen : Bool} {n : Nat} {bf : BEnv M → Nat} {root : Ident} {L L' : LongB M} {reg reg' : R} {rb : Bell}
    (hI : InvB lib L) (hc : CallsIn L.code) (h : skaPokeB env jet fold frozen n bf root L reg = some (rb, L', reg')) :
    CallsIn L'.code := by
  unfold skaPokeB at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨pr, dats, memo', rd, reg''⟩, -, ⟨baked, vars'⟩, hbg, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, rfl, -⟩ := he
  dsimp only at hbg ⊢
  have hold : ∀ c e, Treap.get L.code c = some e → ∃ e', Treap.get (addCode L.code (newCode L.code baked)) c = some e' :=
    fun c e hg => ⟨e, by rw [addCode_get, hg]⟩
  intro a e c ha hcc
  rw [addCode_get] at ha
  cases hg : Treap.get L.code a with
  | some e0 =>
    simp only [hg, Option.some.injEq] at ha
    subst ha
    obtain ⟨e', he'⟩ := hc a _ c hg hcc
    exact hold c e' he'
  | none =>
    simp only [hg] at ha
    rcases bakeGraph_callsIn hbg a e ha c hcc with ⟨c0, h0⟩ | ⟨e', he'⟩
    · obtain ⟨-, nb, hnb⟩ := hI.vars c0 c h0
      obtain ⟨e', he', -⟩ := Option.map_eq_some_iff.mp hnb
      exact hold c e' he'
    · rw [addCode_get]
      cases hgc : Treap.get L.code c with
      | some e0 => exact ⟨e0, rfl⟩
      | none => exact ⟨e', he'⟩

/-- An entry of the old table is kept whole by `skaPokeB`. -/
theorem skaPokeB_old {env : Env R} {jet : (Bell → Option Datum) → R → Bell → Bool}
    {fold frozen : Bool} {n : Nat} {bf : BEnv M → Nat} {root : Ident} {L L' : LongB M} {reg reg' : R} {rb : Bell}
    (h : skaPokeB env jet fold frozen n bf root L reg = some (rb, L', reg')) :
    ∀ b e, Treap.get L.code b = some e → Treap.get L'.code b = some e := by
  unfold skaPokeB at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨pr, dats, memo', rd, reg''⟩, -, ⟨baked, vars'⟩, hbg, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, rfl, -⟩ := he
  intro b e hb
  dsimp only
  rw [addCode_get, hb]

/-! ## The write of the flags keeps the invariants of the table -/

theorem flagsWritten_callsCover {L' Lr : LongB M} (h : FlagsWritten L' Lr) (hc : CallsCover L'.code) :
    CallsCover Lr.code := by
  intro b e hb k hk
  obtain ⟨e0, h0, h1, h2, -⟩ := flagsWritten_back h hb
  rw [h2]
  exact hc b e0 h0 k (h1 ▸ hk)

theorem flagsWritten_callsIn {L' Lr : LongB M} (h : FlagsWritten L' Lr) (hc : CallsIn L'.code) :
    CallsIn Lr.code := by
  intro a e c ha hk
  obtain ⟨e0, h0, -, h2, -⟩ := flagsWritten_back h ha
  obtain ⟨e', he'⟩ := hc a e0 c h0 (h2 ▸ hk)
  obtain ⟨e'', he'', -⟩ := flagsWritten_fwd h he'
  exact ⟨e'', he''⟩

theorem flagsWritten_codeTidy {L' Lr : LongB M} (h : FlagsWritten L' Lr) (hc : CodeTidy L'.code) :
    CodeTidy Lr.code := by
  intro bl ve hb
  obtain ⟨e0, h0, -⟩ := flagsWritten_back h hb
  exact hc bl e0 h0

/-! ## The scan keeps the memo with no callees -/

/-- **`+ska-poke` keeps a memo with no callees.** -/
theorem skaPokeB_memo {env : Env R}
    {jet : (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool} {n : Nat} {bf : BEnv M → Nat}
    {root : Ident} {L L' : LongB M} {reg reg' : R} {rb : Bell} (hM : MemoNoCallees L.memo)
    (h : skaPokeB env jet fold frozen n bf root L reg = some (rb, L', reg')) :
    MemoNoCallees L'.memo := by
  unfold skaPokeB at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨pr, dats, memo', rd, reg''⟩, hsk, ⟨baked, vars'⟩, hbg, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, rfl, rfl⟩ := he
  exact memoNoCallees_skaPoke hM hsk

/-! ## The scan arm -/

/-- The new bells of a poke are bells of the new code table. -/
theorem newSeeks_tidy {old new : M Bell (VarEntry M)} (hT : CodeTidy new) :
    ∀ p ∈ newSeeks old new, Tidy p.1.less := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  have h1 := (Treap.mem_rap _ _ _).mp hq
  rw [get_newCodeOf] at h1
  split at h1
  · cases h1
  · exact hT q.1 q.2 h1

/-- **The scan arm of `%full` returns** (with its `+tarjan`, its SCC loop and `+ska-cole-update`), at the fuels
`anaFuel`, `bakeFuel`. -/
theorem scanArmX_ret {lib : Lib} {env : Env R} (jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool)
    (fold frozen : Bool) (X : RegsX R) (hhe : env.he = Compiler.heSock) (hfast : FastOK env)
    (hX : RegsOK X)
    {L : LongB M} {j : JX M R} (hB : InvB lib L) (hM : MemoNoCallees L.memo)
    (hcov : CallsCover L.code) (hT : CodeTidy L.code) (s f : Noun) (hot : H)
    (hf : ∃ a b, f = C a b) :
    ∃ r, scanArmX env jet fold frozen (anaFuel env (regX X)) bakeFuel X s f L j hot = some r := by
  obtain ⟨⟨rb, L', reg'⟩, hk⟩ := skaPokeB_ret jet fold frozen (regX X) hhe hfast hB hM s f hot
  have hk' : skaPokeB env (jet hot j) fold frozen (anaFuel env (regX X) s f L j) bakeFuel (Sock.mk Cape.yes s, f) L
      (X.fresh j.reg) = some (rb, L', reg') := hk
  have hroot : (Sock.mk Cape.yes s, f).1 ≠ Sock.void := Sock.noConfusion
  obtain ⟨hB', -⟩ := skaPokeB_sound env hB (wf_root s) (normSock_yes s) hroot (tidy_root s) hk
  have hcov' := skaPokeB_cover hcov hk
  obtain ⟨sccs, fl', h1, h2, -⟩ := scanTail_ret hB' hcov' (flagsOf L.code) (fun b hb => by
    obtain ⟨e, he⟩ := (has_iff L.code b).mp hb
    exact ⟨e.flags, by simp [flagsOf, he]⟩)
  obtain ⟨cole, h4⟩ := coleUpdate_ret (hX.core reg') (X.arms reg') (fun _ _ => false)
    (newSeeks L.code L'.code) j.cole (newSeeks_tidy (skaPokeB_codeTidy env hB hT hk'))
  obtain ⟨held, h5⟩ := Held.pokeHeld_some (jet := jet hot j) (fold := fold) (frozen := frozen)
    (fun r hr => by
      obtain ⟨pr, dats, memo', rd, reg''⟩ := r
      exact (poke_datFacts (jet := jet) (fold := fold) (frozen := frozen) (j := j) (hot := hot) hB hr).2.2)
    hk' j.held
  obtain ⟨f₁, f₂, rfl⟩ := hf
  rw [show C f₁ f₂ = Noun.cell f₁ f₂ from rfl, scanArmX_cell]
  unfold scanX
  simp only [hk', Option.bind_some, h1, h2, h4, h5, Option.map_some]
  exact ⟨_, rfl⟩

/-- **What the scan arm keeps**, at any fuels: `InvB`, (CALLS-COVER), (CALLS-IN); the root bell has
code; an old entry is kept whole; the bells keep tidy socks; the long state is that of `skaPokeB` with the flags
written; the registrations are those of `skaPokeB` from the registrations of the state with `new` emptied, stored
with `new` emptied again (the Hoon stores `root`, `core`, `batt`, `arms` only, 2169 to 2175). -/
theorem scanArmX_keeps {lib : Lib} {env : Env R} {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool}
    {fold frozen : Bool} {fuel : Noun → Noun → LongB M → JX M R → Nat} {bf : BEnv M → Nat} {X : RegsX R}
    {L : LongB M} {j : JX M R} (hB : InvB lib L) (hcov : CallsCover L.code) (hcin : CallsIn L.code)
    {s f : Noun} {hot : H} {r : Bell × LongB M × JX M R × Noun}
    (h : scanArmX env jet fold frozen fuel bf X s f L j hot = some r) :
    InvB lib r.2.1 ∧ CallsCover r.2.1.code ∧ CallsIn r.2.1.code ∧
      (∃ nb, realOf r.2.1.code r.1 = some nb) ∧
      (∀ b e, Treap.get L.code b = some e → Treap.get r.2.1.code b = some e) ∧
      (CodeTidy L.code → CodeTidy r.2.1.code) ∧
      ∃ L' reg', skaPokeB env (jet hot j) fold frozen (fuel s f L j) bf (Sock.mk Cape.yes s, f) L (X.fresh j.reg)
        = some (r.1, L', reg') ∧ FlagsWritten L' r.2.1 ∧ r.2.2.1.reg = X.fresh reg' := by
  obtain ⟨L', reg', sccs, G, cole, hk, h1, h2, h4, e1, e2, e3⟩ := scanX_some (scanArmX_some h)
  have hroot : (Sock.mk Cape.yes s, f).1 ≠ Sock.void := Sock.noConfusion
  obtain ⟨hB', hnb⟩ := skaPokeB_sound env hB (wf_root s) (normSock_yes s) hroot (tidy_root s) hk
  have hcov' := skaPokeB_cover hcov hk
  have hw : FlagsWritten L' r.2.1 := by rw [e1]; exact ⟨rfl, rfl, G, _, rfl⟩
  refine ⟨flagsWritten_invB hw hB', flagsWritten_callsCover hw hcov', flagsWritten_callsIn hw (skaPokeB_callsIn hB hcin hk), by rw [flagsWritten_realOf hw]; exact hnb,
    fun b e he => ?_, fun hT => flagsWritten_codeTidy hw (skaPokeB_codeTidy env hB hT hk), L', reg', hk, hw, by rw [e2]⟩
  rw [e1]
  show Treap.get (setFlags G L'.code (sccs.map rapKeys).flatten) b = some e
  rw [get_setFlags_out, skaPokeB_old hk b e he]
  intro hm
  obtain ⟨e', he'⟩ := (newSccs_mem h1 b).mp hm
  rw [get_newCodeOf] at he'
  have ho : Treap.has L.code b = true := (has_iff L.code b).mpr ⟨e, he⟩
  rw [ho] at he'
  cases he'

/-- **The table of `skaPokeB` with the loop's flags written has the loop's flags**: the loop starts from the flags
of the table before the poke, and its SCCs hold the bells of the new code. -/
theorem skaPokeB_flagsOf {env : Env R} {jet : (Bell → Option Datum) → R → Bell → Bool}
    {fold frozen : Bool} {n : Nat} {bf : BEnv M → Nat} {root : Ident} {L L' : LongB M} {reg reg' : R} {rb : Bell}
    (hk : skaPokeB env jet fold frozen n bf root L reg = some (rb, L', reg'))
    {sccs : List (M Bell Unit)} (h1 : newSccs (newCodeOf L.code L'.code) = some sccs) {G : FlagTab}
    (h2 : sccLoop (realOf L'.code) (flagsOf L.code) (sccs.map rapKeys) = some G) :
    flagsOf (setFlags G L'.code (sccs.map rapKeys).flatten) = G := by
  refine flagsOf_setFlags h2 (skaPokeB_old hk) fun b => ?_
  rw [newSccs_mem h1, get_newCodeOf]
  cases h0 : Treap.get L.code b with
  | none => simp [Treap.has, h0]
  | some e0 => simp [Treap.has, h0]

/-- **The flags of the code table behind the scan are the flags that the SCC loop returned**, from the flags of the
table before the scan, over the SCCs of the new code, on the nomms of the table of `skaPokeB`. -/
theorem scanX_flags {env : Env R} {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool}
    {n : Nat} {bf : BEnv M → Nat} {X : RegsX R} {root : Ident} {L : LongB M} {j : JX M R} {hot : H}
    {r : Bell × LongB M × JX M R × Noun} (h : scanX env jet fold frozen n bf X root L j hot = some r) :
    ∃ (L' : LongB M) (reg' : R) (sccs : List (M Bell Unit)),
      skaPokeB env (jet hot j) fold frozen n bf root L (X.fresh j.reg) = some (r.1, L', reg') ∧
      FlagsWritten L' r.2.1 ∧ newSccs (newCodeOf L.code L'.code) = some sccs ∧
      sccLoop (realOf L'.code) (flagsOf L.code) (sccs.map rapKeys) = some (flagsOf r.2.1.code) := by
  obtain ⟨L', reg', sccs, G, cole, hk, h1, h2, h4, e1, e2, e3⟩ := scanX_some h
  refine ⟨L', reg', sccs, hk, by rw [e1]; exact ⟨rfl, rfl, G, _, rfl⟩, h1, ?_⟩
  rw [e1]
  show sccLoop _ _ _ = some (flagsOf (setFlags G L'.code (sccs.map rapKeys).flatten))
  rw [skaPokeB_flagsOf hk h1 h2]
  exact h2

end Formalization.SkaModel.Total
