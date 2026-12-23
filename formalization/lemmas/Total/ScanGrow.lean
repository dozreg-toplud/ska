import lemmas.Total.NeedKeeps
import lemmas.Total.ScanArmRet

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The scan of a `%full` poke keeps the entries of the old bells (track TOT, run twenty-five)

**`scanArmX_grow`**: `GrowS` (`NeedKeeps.lean`) from the state before the scan arm of a `%full` poke to the state
behind it: a bell with code keeps its entry of the code table (`scanArmX_keeps`), its flags and its ring.

* the flags: the SCC loop (`sccLoopT`) writes at the members of the SCCs it is handed only (`sccLoop_frame`), and
  those are bells of `new-code` (`TjSpec` of `+tarjan` on the graph of the new code, `newGraph_vert`), which holds
  no bell of the old table (`get_newCodeOf`);
* the rings: `+ska-cole-update` writes at the bells of `newSeeks` only (`coleUpdate_frame`), again bells of
  `new-code`.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.PokeF
open Formalization.Tarjan Formalization.Hoon

theorem foldl_bind_none {α β : Type} (g : α → β → Option α) :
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
      exact if_neg (fun (e : c = b) => hc (by rw [e]; exact List.mem_cons_self))

/-- One SCC of the loop writes at its members only. -/
theorem sccStep_frame (nm : Bell → Option Nomm) (c : Bell) (ft ft' : FlagTab) (scc : List Bell) (hc : c ∉ scc)
    (h : sccStep nm ft scc = some ft') : ft' c = ft c := by
  unfold sccStep at h
  rw [sccFold_frame nm c scc _ ft' hc h]
  exact if_neg hc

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

variable {M : Type → Type → Type} [Treap M] {H : Type}

/-- **`+ska-cole-update` writes at the bells of its list only.** -/
theorem coleUpdate_frame (core arms : Noun) (hot : Noun → Nat → Bool) (b : Bell) :
    ∀ (l : List (Bell × Cape)) (c c' : M Bell Noun), (∀ p ∈ l, p.1 ≠ b) →
      coleUpdate core arms hot l c = some c' → Treap.get c' b = Treap.get c b
  | [], c, c', _, h => by
    simp only [coleUpdate, Option.some.injEq] at h
    rw [h]
  | p :: l, c, c', hl, h => by
    simp only [coleUpdate, Option.bind_eq_some_iff] at h
    obtain ⟨c1, h1, h2⟩ := h
    rw [coleUpdate_frame core arms hot b l c1 c' (fun q hq => hl q (List.mem_cons_of_mem _ hq)) h2]
    unfold coleStep at h1
    obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.mp h1
    cases r with
    | none => rfl
    | some rg =>
      show Treap.get (Treap.put c p.1 rg) b = Treap.get c b
      rw [Treap.get_put, if_neg (fun e => hl p List.mem_cons_self e.symm)]

/-- **The scan arm of a `%full` poke gives `GrowS`**: a bell with code keeps its entry, its flags and its ring. -/
theorem scanArmX_grow {lib : Lib} {env : Env Regs}
    {jet : H → JX M Regs → (Bell → Option Datum) → Regs → Bell → Bool}
    {fold frozen : Bool} {fuel : Noun → Noun → LongB M → JX M Regs → Nat} {bf : BEnv M → Nat} {X : RegsX Regs}
    {L : LongB M} {j : JX M Regs} (hB : InvB lib L) (hcov : CallsCover L.code) (hcin : CallsIn L.code)
    (hfl : FlagsOK L.code j.flags) {s f : Noun} {hot : H} {r : Bell × LongB M × JX M Regs × Noun}
    (h : scanArmX env jet fold frozen fuel bf X s f L j hot = some r) : GrowS L j r.2.1 r.2.2.1 := by
  obtain ⟨-, -, -, -, -, hold, -, -⟩ := scanArmX_keeps hB hcov hcin hfl h
  replace h := scanArmX_some h
  unfold scanX at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨rb, L', reg'⟩, hk, sccs, h1, fl, h2, cole, h4, rfl⟩ := h
  dsimp only at hold h1 h2 h4 ⊢
  have hnew : ∀ b e, Treap.get L.code b = some e → Treap.get (newCodeOf L.code L'.code) b = none := by
    intro b e he
    rw [get_newCodeOf]
    simp [Treap.has, he]
  refine ⟨hold, fun b e he => ?_, fun b e he => ?_⟩
  · show Treap.get fl b = Treap.get j.flags b
    have hloop : sccLoop (realOf L'.code) (fun c => Treap.get j.flags c) (sccs.map rapKeys) =
        some (fun c => Treap.get fl c) := by
      rw [← get_sccLoopT, h2]
      rfl
    refine sccLoop_frame _ b _ _ _ ?_ hloop
    intro sl hsl hb
    obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hsl
    rcases newSccs_ret (newCodeOf L.code L'.code) with ⟨-, hs⟩ | ⟨Lt, hspec, hs⟩
    · rw [hs] at h1
      cases h1
      cases hS
    · rw [hs] at h1
      cases h1
      obtain ⟨S0, hS0, rfl⟩ := List.mem_map.mp hS
      have hb0 : b ∈ S0 := (mem_rap_silt S0 b).mp hb
      have hflat : b ∈ Lt.flatten := List.mem_flatten.mpr ⟨S0, List.mem_reverse.mp hS0, hb0⟩
      have hcnt := hspec.2.1 b
      have hv : b ∈ tjVerts (newGraph (newCodeOf L.code L'.code)) := by
        refine Classical.byContradiction fun hn => ?_
        rw [if_neg hn] at hcnt
        exact (Nat.ne_of_gt (List.count_pos_iff.mpr hflat)) hcnt
      obtain ⟨e', he'⟩ := newGraph_vert hv
      rw [hnew b e he] at he'
      cases he'
  · show Treap.get cole b = Treap.get j.cole b
    refine coleUpdate_frame _ _ _ b _ _ _ ?_ h4
    intro p hp e'
    unfold newSeeks at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have hg := (Treap.mem_rap (newCodeOf L.code L'.code) q.1 q.2).mp hq
    have e'' : q.1 = b := e'
    rw [e'', hnew b e he] at hg
    cases hg

#print axioms scanArmX_grow

end Formalization.SkaModel.Total
