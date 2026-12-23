import lemmas.Total.ScanLoopRet
import lemmas.Total.Glue
import lemmas.Ska.RegsKeep

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The scan arm with the poke's `+tarjan` and SCC loop returns, and what it keeps (track TOT, run sixteen)

`scanArmX` (`ScanLoop.lean`) is `skaPokeB` at the root `[&+sub fol]` followed by `+tarjan` on `new-code` and the
SCC loop that writes the flags.

* **`skaPokeB_ret`**: `skaPokeB` returns at the fuels `anaFuel`, `bakeFuel`, from `InvB`, a memo with no callees
  and registrations in `RG` (the proof of `fullAnswers_of_parts`, `Glue.lean`, stated of the scan alone);
* **`CallsIn`** ((CALLS-IN), OURS): every member of the `calls` of an entry of the code table has an entry.  NOT a
  consequence of (CALLS-COVER) (that one goes from the nomm to `calls`; `calls` may hold the callee of a site that
  folding removed from the nomm).  `bakeGraph_callsIn`: a member of the `calls` that the final pass of
  `+bake-graph` writes is `res` of a site, which is a variant that `+pick` found in `vars` (it has code: `VarsOK`
  of `InvB`) or the bake of a bell of `bak.st` (the final pass makes its entry: `finalFold_spec`);
* **`FlagsOK`** ((T-FLAG) of the state): every bell of the code table has its flags in the map of the state;
* **`scanArmX_ret`**: the scan arm returns; **`scanArmX_keeps`**: it keeps `InvB`, (CALLS-COVER), (CALLS-IN),
  `FlagsOK`; the root bell has code; an entry of the old table is kept whole; `cole` is not written.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Formalization.SkaModel.PokeM Formalization.SkaModel.PokeF Formalization.Tarjan

variable {M : Type → Type → Type} [Treap M] {R H J : Type}

/-! ## `skaPokeB` returns -/

/-- **`+ska-poke` up to the code table returns** at the root `[&+sub fol]`, at the fuels `anaFuel` and
`bakeFuel`. -/
theorem skaPokeB_ret {lib : Lib} {env : Env R} (jet : H → J → (Bell → Option Datum) → R → Bell → Bool)
    (fold frozen : Bool) (regOf : J → R) {RG : R → Prop} (hhe : env.he = Compiler.heSock) (hfast : FastOK env RG)
    {L : LongB M} {j : J} (hB : InvB lib L) (hM : MemoNoCallees L.memo) (hR : RG (regOf j)) (s f : Noun) (hot : H) :
    ∃ r, skaPokeB env (jet hot j) fold frozen (anaFuel env regOf s f L j) bakeFuel (Sock.mk Cape.yes s, f) L
      (regOf j) = some r := by
  have hN : AnaEndsN (M := M) lib env (anaFuel env regOf) regOf (fun j => RG (regOf j)) :=
    anaEndsN_of_halts (M := M) (anaHalts_of_cgHalts (M := M)
      (cgHalts_of_rg (M := M) (lib := lib) Ana.kruskalBT env hhe hfast regOf))
  obtain ⟨⟨pr, dats, memo', rd, reg'⟩, h1⟩ := hN s f L j hB hM hR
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

/-! ## The flags of the state -/

/-- **(T-FLAG) of the state**: every bell of the code table has its flags in the map of the state. -/
def FlagsOK (code : M Bell (VarEntry M)) (fl : M Bell (Bool × Bool)) : Prop :=
  ∀ b e, Treap.get code b = some e → ∃ p, Treap.get fl b = some p

theorem flagsOK_empty (fl : M Bell (Bool × Bool)) : FlagsOK (Treap.empty : M Bell (VarEntry M)) fl :=
  fun b e h => by simp [Treap.get_empty] at h

/-! ## The scan keeps the memo with no callees and `RG` -/

theorem skaPoke_rg {env : Env R} {RG : R → Prop} (hF : FastKeep env RG) {n : Nat} {root : Ident} {memo : Memo M}
    {reg : R} {r : Callgraph M × M Bell (FDatum M) × Memo M × FDatum M × R} (hr : RG reg)
    (h : skaPoke env n root memo reg = some r) : RG r.2.2.2.2 := by
  unfold skaPoke at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨gr, hg, pr, -, rd', -, rfl⟩ := h
  unfold skaCallgraph at hg
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hg
  exact (allRG (M := M) env memo hF n).2.2.1 root (SkaState.init reg) hr p hp

/-- **`+ska-poke` keeps a memo with no callees and registrations in `RG`** (task 4). -/
theorem skaPokeB_memo_rg {env : Env R} {RG : R → Prop} (hF : FastKeep env RG)
    {jet : (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool} {n : Nat} {bf : BEnv M → Nat}
    {root : Ident} {L L' : LongB M} {reg reg' : R} {rb : Bell} (hM : MemoNoCallees L.memo) (hR : RG reg)
    (h : skaPokeB env jet fold frozen n bf root L reg = some (rb, L', reg')) :
    MemoNoCallees L'.memo ∧ RG reg' := by
  unfold skaPokeB at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨pr, dats, memo', rd, reg''⟩, hsk, ⟨baked, vars'⟩, hbg, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, rfl, rfl⟩ := he
  exact ⟨memoNoCallees_skaPoke hM hsk, skaPoke_rg hF hR hsk⟩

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
    (fold frozen : Bool) (X : RegsX R) {RG : R → Prop} (hhe : env.he = Compiler.heSock) (hfast : FastOK env RG)
    (hX : RegsOK RG X)
    {L : LongB M} {j : JX M R} (hB : InvB lib L) (hM : MemoNoCallees L.memo) (hR : RG j.reg)
    (hcov : CallsCover L.code) (hfl : FlagsOK L.code j.flags) (hT : CodeTidy L.code) (s f : Noun) (hot : H)
    (hf : ∃ a b, f = C a b) :
    ∃ r, scanArmX env jet fold frozen (anaFuel env (regX X)) bakeFuel X s f L j hot = some r := by
  obtain ⟨⟨rb, L', reg'⟩, hk⟩ := skaPokeB_ret jet fold frozen (regX X) hhe hfast hB hM (hX.fresh _ hR) s f hot
  have hk' : skaPokeB env (jet hot j) fold frozen (anaFuel env (regX X) s f L j) bakeFuel (Sock.mk Cape.yes s, f) L
      (X.fresh j.reg) = some (rb, L', reg') := hk
  have hroot : (Sock.mk Cape.yes s, f).1 ≠ Sock.void := Sock.noConfusion
  obtain ⟨hB', -⟩ := skaPokeB_sound env hB (wf_root s) (normSock_yes s) hroot (tidy_root s) hk
  have hcov' := skaPokeB_cover hcov hk
  obtain ⟨sccs, fl', h1, h2, -⟩ := scanTail_ret hB' hcov' j.flags (fun b hb => by
    obtain ⟨e, he⟩ := (has_iff L.code b).mp hb
    exact hfl b e he)
  obtain ⟨-, hR'⟩ := skaPokeB_memo_rg hfast.1 hM (hX.fresh _ hR) hk'
  obtain ⟨cole, h4⟩ := coleUpdate_ret (hX.core _ hR') (X.arms reg') (fun _ _ => false)
    (newSeeks L.code L'.code) j.cole (newSeeks_tidy (skaPokeB_codeTidy env hB hT hk'))
  obtain ⟨f₁, f₂, rfl⟩ := hf
  rw [show C f₁ f₂ = Noun.cell f₁ f₂ from rfl, scanArmX_cell]
  unfold scanX
  simp only [hk', Option.bind_some, h1, h2, h4, Option.map_some]
  exact ⟨_, rfl⟩

/-- **What the scan arm keeps**, at any fuels: `InvB`, (CALLS-COVER), (CALLS-IN), the flags; the root bell has
code; an old entry is kept whole; the bells keep tidy socks; the registrations are those of `skaPokeB` from the
registrations of the state with `new` emptied, stored with `new` emptied again (the Hoon stores `root`, `core`,
`batt`, `arms` only, 1915 to 1921). -/
theorem scanArmX_keeps {lib : Lib} {env : Env R} {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool}
    {fold frozen : Bool} {fuel : Noun → Noun → LongB M → JX M R → Nat} {bf : BEnv M → Nat} {X : RegsX R}
    {L : LongB M} {j : JX M R} (hB : InvB lib L) (hcov : CallsCover L.code) (hcin : CallsIn L.code)
    (hfl : FlagsOK L.code j.flags) {s f : Noun} {hot : H} {r : Bell × LongB M × JX M R × Noun}
    (h : scanArmX env jet fold frozen fuel bf X s f L j hot = some r) :
    InvB lib r.2.1 ∧ CallsCover r.2.1.code ∧ CallsIn r.2.1.code ∧ FlagsOK r.2.1.code r.2.2.1.flags ∧
      (∃ nb, realOf r.2.1.code r.1 = some nb) ∧
      (∀ b e, Treap.get L.code b = some e → Treap.get r.2.1.code b = some e) ∧
      (CodeTidy L.code → CodeTidy r.2.1.code) ∧
      ∃ reg', skaPokeB env (jet hot j) fold frozen (fuel s f L j) bf (Sock.mk Cape.yes s, f) L (X.fresh j.reg)
        = some (r.1, r.2.1, reg') ∧ r.2.2.1.reg = X.fresh reg' := by
  replace h := scanArmX_some h
  unfold scanX at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨rb, L', reg'⟩, hk, sccs, h1, fl, h2, cole, h4, rfl⟩ := h
  have hroot : (Sock.mk Cape.yes s, f).1 ≠ Sock.void := Sock.noConfusion
  obtain ⟨hB', hnb⟩ := skaPokeB_sound env hB (wf_root s) (normSock_yes s) hroot (tidy_root s) hk
  have hcov' := skaPokeB_cover hcov hk
  obtain ⟨sccs', fl', h1', h2', h3, -⟩ := scanTail_ret hB' hcov' j.flags (fun b hb => by
    obtain ⟨e, he⟩ := (has_iff L.code b).mp hb
    exact hfl b e he)
  dsimp only at h1 h2 ⊢
  rw [h1] at h1'
  cases h1'
  rw [h2] at h2'
  cases h2'
  exact ⟨hB', hcov', skaPokeB_callsIn hB hcin hk, fun b e he => h3 b ⟨e, he⟩, hnb, skaPokeB_old hk,
    fun hT => skaPokeB_codeTidy env hB hT hk, reg', hk, rfl⟩

end Formalization.SkaModel.Total
