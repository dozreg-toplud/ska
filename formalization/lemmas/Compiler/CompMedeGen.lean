import lemmas.Compiler.CompSplitGen

/-!
# `+mede` on every lazy need

`+mede` (door arm `27307`, `mdBat` of `CompMedeLink.lean`) emits `[~ ~ %hop
then]` as block `o`, and out of `%drop` mode walks the lazy need from `o`
with the gate `mdGate`: `gen` set to `gen-init`, `+sure-require-look`, then
the loop that puts the constant into the registers of the need (or crashes
the block where it wants parts of an atom), all at the block the walk visits
(the gate's own sample `o`).  The model `medeL` of `Ska/CompLazyRun.lean`
walks with the same gate (`walkLazy`).  No departure.

`comp_mede_walk` (track K19): the arm on every lazy need (forks and bonds to any depth) on any
state `M` (`RunSt`), from `comp_walk_lazy_all` and `md_gate`; `comp_mede_all`: its instance on the
`Gen`, where every visited block is not a key of `soft` or the constant fits the need there
(`WalkP (mdPQ x.SoftOut som)`), and the sure needs look at no axis `0`.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false

variable {ctx : Noun}

/-- What the gates of the walks need at a visited block: it is not a key of
`soft`, and the sure need looks at no axis `0`. -/
def mdP (x : GenRest) (o : Nat) (s : Sure CSet) : Prop := x.SoftOut o ∧ lok0 o s

/-- What the walk of `+mede` asks at a visited block `o` (track K19, from track K's `mdPF`): `Q o`
(the link of `+crash-need` holds there) or no `+crash-need` on the need `+sure-require-look`
gives (`MedeFits`); and no lock at axis `0`. -/
@[reducible] def mdPQ (Q : Nat → Prop) (som : Noun) (o : Nat) (s : Sure CSet) : Prop :=
  (∀ (g : Gen (TreapMap mugF)) ned g1, sureRequireLook s g = some (ned, g1) → Q o ∨ MedeFits som ned) ∧ lok0 o s

theorem mdPQ_of_mdP {x : GenRest} {som : Noun} {o : Nat} {s : Sure CSet} (h : mdP x o s) :
    mdPQ x.SoftOut som o s := ⟨fun _ _ _ _ => Or.inl h.1, h.2⟩

/-- **`+mede` on the state `M`** with the walk `W`: `medeL` at `MT` (`medeM_T`), `medeLS` at `MS`
(`CompKernSoft.lean`). -/
def medeM (M : RunSt) (W : Nat → Lazy CSet → M.M Unit) (th : Jmp) (laz : Lazy CSet) : M.M Nat := do
  let o ← M.lift (emit ⟨[], [], Termin.hop th⟩)
  let s ← get
  if (M.g s).drop then pure o else do
    W o laz
    pure o

/-- **`+mede` on every lazy need, on any state `M`** (track K19; forks and bonds to any depth):
the emit, then out of `%drop` mode the walk `W` (`WalkEqs`) of the gate of `+mede` on `M`
(`md_gate`), where at every visited block the link `hcn` of `+crash-need` holds (`Q`) or the
constant fits the need, and no sure need looks at axis `0`.  The instances: `comp_mede_all` (the
`Gen`) and `comp_medeS` (the `Gen` with any `soft.gen`, `CompKernSoft.lean`). -/
theorem comp_mede_walk (M : RunSt) (hc : CompIn ctx) (hl : CompLib ctx) (hm : CompMolds ctx) (x : GenRest)
    (s : M.σ) (th : Jmp) (som : Noun) (laz : Lazy CSet) (cr : Nat → Nat → Need → M.M Unit) (Q : Nat → Prop)
    (hcn : ∀ o', Q o' → ∀ (s : M.σ) (n : Nat) (ned : Need),
      nock (C crnBat (C (C (A o') (C (crnAtomNoun (Sum.inl n)) ned.toNoun)) (compCore (M.g s) (M.out s x) ctx))) crnBat
        = (cr o' n ned s).map fun p => genNoun (M.g p.2) (M.out p.2 x))
    {W : Nat → Lazy CSet → M.M Unit} {WF : List (Lazy.ForkE CSet) → M.M Unit} {WB : List (Nat × Lazy CSet) → M.M Unit}
    (hw : WalkEqs (fun o sur => do let ned ← M.lift (sureRequireLook sur); medeLoopM M (cr o) o som ned) W WF WB)
    (hP : WalkP (mdPQ Q som) (M.g s).bo laz) :
    nock (C mdBat (C (C th.toNoun (C som laz.toNoun)) (compCore (M.g s) (M.out s x) ctx))) mdBat
      = (medeM M W th laz s).map fun p => C (A p.1) (genNoun (M.g p.2) (M.out p.2 x)) := by
  have hm' := hm
  obtain ⟨hm191, ⟨Q', a2, M2, m2, v2, hQ, ha2, hM2, hm2, hv2⟩⟩ := hm'
  have he := cf_emit (x := M.out s x) hc (M.g s) ⟨[], [], Termin.hop th⟩
  simp only [Blob.toNoun, listNoun, Termin.toNoun, Tag.hop] at he
  have hd : (cfEmitG ⟨[], [], Termin.hop th⟩ (M.g s)).drop = (M.g s).drop := by unfold cfEmitG; split <;> rfl
  obtain ⟨bunt, hwa⟩ := comp_wl_arm hm comp.door (genNoun (cfEmitG ⟨[], [], Termin.hop th⟩ (M.g s)) (M.out s x))
  have hwl := comp_walk_lazy_all (ctx := ctx) hc hm191 (fun st : M.σ => genNoun (M.g st) (M.out st x)) mdGate
    (C (A 0) (C v2 (genNoun (cfEmitG ⟨[], [], Termin.hop th⟩ (M.g s)) (M.out s x))))
    (C (A (M.g s).bo) (C mdBat (C (C th.toNoun (C som laz.toNoun))
      (C comp.door (C (genNoun (cfEmitG ⟨[], [], Termin.hop th⟩ (M.g s)) (M.out s x)) ctx)))))
    comp.door (fun o sur => do let ned ← M.lift (sureRequireLook sur); medeLoopM M (cr o) o som ned) (mdPQ Q som)
    (fun o sur st hp => md_gate M hc hl x _ mdBat th.toNoun laz.toNoun (M.g s).bo o som sur st (cr o) (Q o) (hcn o)
      (hp.1 (M.g st)) hp.2)
    hw laz (M.g s).bo (M.up s (cfEmitG ⟨[], [], Termin.hop th⟩ (M.g s))) hP
  simp only [M.g_up, M.out_up] at hwl
  have hD1 := comp_drop_at
  have hD2 := comp_emit_at
  have hD3 := comp_wl_at
  simp only [compCore] at hwa ⊢
  generalize comp.door = Dr at hD1 hD2 hD3 he hwa hwl ⊢
  cases hdr : (M.g s).drop
  · cases ew : W (M.g s).bo laz (M.up s (cfEmitG ⟨[], [], Termin.hop th⟩ (M.g s))) with
    | none =>
      rw [ew] at hwl
      nock_open mdBat
      simp [nock_exec, hD1, hD2, hD3, comp_emit_arm, he, hd, hdr, dropArm, cgModeNoun, hwa, hwl, hQ,
        ha2, hM2, hm2, hv2, medeM, RunSt.lift_apply, M.g_up, M.out_up, cf_emit_g, bind, StateT.bind, get, getThe,
        MonadStateOf.get, StateT.get, pure, ew]
    | some p =>
      obtain ⟨u, s3⟩ := p
      rw [ew] at hwl
      nock_open mdBat
      simp [nock_exec, hD1, hD2, hD3, comp_emit_arm, he, hd, hdr, dropArm, cgModeNoun, hwa, hwl, hQ,
        ha2, hM2, hm2, hv2, medeM, RunSt.lift_apply, M.g_up, M.out_up, cf_emit_g, bind, StateT.bind, get, getThe,
        MonadStateOf.get, StateT.get, pure, StateT.pure, ew]
  · nock_open mdBat
    simp [nock_exec, hD1, hD2, comp_emit_arm, he, hd, hdr, dropArm, cgModeNoun, medeM, RunSt.lift_apply, M.g_up,
      M.out_up, cf_emit_g, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure]

/-- `medeM` at `MT` with the walk of the `Gen` is the model's `medeL`. -/
theorem medeM_T (th : Jmp) (som : Noun) (laz : Lazy CSet) :
    medeM MT (Lazy.walkLazy (fun o sur => do let ned ← sureRequireLook sur; medeLoop o som ned)) th laz
      = medeL th som laz := by
  unfold medeM medeL; rw [lift_T]; rfl

/-- **`+mede` on every lazy need** on the `Gen` (forks and bonds to any depth), where at every
block the walk visits from the new block either the block is not a key of `soft` or the constant
fits the need there (no `+crash-need`: track K's `MedeFits`), and no sure need looks at axis `0`:
the instance of `comp_mede_walk` at `MT`. -/
theorem comp_mede_all (hc : CompIn ctx) (hl : CompLib ctx) (hm : CompMolds ctx) (x : GenRest)
    (g : Gen (TreapMap mugF)) (th : Jmp) (som : Noun) (laz : Lazy CSet) (hP : WalkP (mdPQ x.SoftOut som) g.bo laz) :
    nock (C mdBat (C (C th.toNoun (C som laz.toNoun)) (compCore g x ctx))) mdBat
      = (medeL th som laz g).map fun p => C (A p.1) (genNoun p.2 x) := by
  rw [← medeM_T]
  have hf : (fun (o : Nat) (sur : Sure CSet) => (do
        let ned ← MT.lift (sureRequireLook sur)
        medeLoopM MT (fun n ned => crashNeed o (Sum.inl n) ned) o som ned : MT.M Unit))
      = (fun o sur => do let ned ← sureRequireLook sur; medeLoop o som ned) := by
    funext o sur
    rw [lift_T]
    simp only [medeLoopM_T]
  have hw := walkEqs_T (fun o sur => do let ned ← sureRequireLook sur; medeLoop (Map := TreapMap mugF) o som ned)
  exact comp_mede_walk MT hc hl hm x g th som laz (fun o n ned => crashNeed o (Sum.inl n) ned) x.SoftOut
    (fun o hs s n ned => crn_T hc x o hs s n ned) (by rw [hf]; exact hw) hP

end Compiler
end Formalization
