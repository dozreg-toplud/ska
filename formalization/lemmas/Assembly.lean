import lemmas.Compiler.Connect
import lemmas.Compiler.PokeFrame
import lemmas.Compiler.ListMold
import lemmas.Compiler.Validate
import lemmas.Ska.Statements
import lemmas.Pill.Cue.Root
import lemmas.Compiler.OvumMold
import lemmas.Compiler.MookOther

/-!
# The assembly

`Loads`, `NockEquivalence`, `MockEquivalence` and `Halts` of
`core/Statement.lean`, so
`Full`, from the hypotheses below and nothing else (`full_of`).  Each
hypothesis is a `def … : Prop` that names its owner; `Gap` lists them all.
This file is the remaining gap of the whole project.

The way through:

1. The pill's core is `core` of `lemmas/Pill` (`fromPill_eq`, from `CueRoot`).
2. The outer `+poke` slams the inner one and puts its core back at axis `7`
   (`poke_iff`, proved here from the pill's Nock).
3. Every core that `Reach` allows is `[ob [interp.battery cr]]` with `CorIn cr`
   and `cr` reached by the model (`ReachI`) from the pill's `cor`
   (`reach_model`), by induction on `Reach` with `poke_iff`, `top_iff` and
   `mook_iff`.  `Reach` pokes the nouns `Outer` (`[%full s f]`, `[%fast reset p]`):
   `pokeValid` (from `OvumMold`: a `%fast` whose `reset` is no flag crashes) says that the
   pill does nothing there that the model cannot follow; and its `run` step runs
   `+eval-mook` on the tone that its own `+eval-top` returned.  The pill link of `+poke`
   (`PokeModel`) is an equality on `Outer` ova and one-way on a `%dire`, at the cores of
   an invariant `K` that the induction carries (`outer_keeps`, `evalTop_tr`).
4. On such cores the statements are the model's (`meek_reach` and
   `meek_conv_reach` for the two directions of `NockEquivalence`, the second
   with the scry gate `~`; `weak_reach` and `converse_reach` for those of
   `MockEquivalence`), through `top_iff`, `run_iff` and `mock_iff`.
-/

namespace Formalization
namespace Assembly

open Nock Pill SkaModel Hoon Compiler

/-! ## The outer `+poke` -/

/-- The outer battery: the head of the pill's core. -/
def ob : Noun :=
  match core with
  | Noun.cell b _ => b
  | Noun.atom _ => A 0

theorem core_eq : core = C ob (icore cor) := by kernel_rfl

/-- The battery of the gate that the outer `+poke` builds:
`=^  p=prod  ..^poke  (^poke ovo)`, then `[p ..poke]`. -/
def opokeBat : Noun :=
  (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 23) (C (A 0) (A 31)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 63) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (C (A 0) (A 2)) (C (A 0) (A 15)))))))))))

/-- The arm of the outer `+poke`, which builds its gate. -/
def opokeArm : Noun :=
  C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) opokeBat) (C (A 0) (A 1))))

theorem core_opoke : slot? Ska.axPoke core = some opokeArm := by
  unfold Ska.axPoke; kernel_rfl

theorem ob_opoke (cr : Noun) : slot? Ska.axPoke (C ob (icore cr)) = some opokeArm := by
  have h := core_opoke
  rw [core_eq] at h
  simpa [Ska.axPoke, nock_exec] using h

/-- The gate of the outer `+poke` slams the inner `+poke` of the compiler's
core `cr` (`pokeN`), and puts the core it returns back at `axInner`. -/
theorem opoke_run (cr ovo : Noun) :
    nock (C opokeBat (C ovo (C ob (icore cr)))) opokeBat =
      (pokeN cr ovo).bind fun r => match r with
        | Noun.cell p c' => some (C p (C ob (icore c')))
        | Noun.atom _ => none := by
  unfold pokeN
  nock_open opokeBat
  simp only [nock_exec, Ska.axPoke]
  cases h1 : slot? 23 cr with
  | none => simp
  | some a =>
  cases h2 : nock cr a with
  | none => simp [h2]
  | some g =>
  cases h3 : edit? 6 ovo g with
  | none => simp [h2, h3]
  | some g' =>
  cases h4 : slot? 2 g' with
  | none => simp [h2, h3, h4]
  | some f =>
  cases h5 : nock g' f with
  | none => simp [h2, h3, h4, h5]
  | some r =>
  cases r with
  | atom n => simp [nock_exec, h2, h3, h4, h5]
  | cell p c' => simp [nock_exec, h2, h3, h4, h5]

theorem opoke_pull (cr : Noun) :
    nock (C ob (icore cr)) (n3 (A 9) (A Ska.axPoke) (slot 1)) =
      some (C opokeBat (C (A 0) (C ob (icore cr)))) := by
  have h := ob_opoke cr
  simp only [Ska.axPoke] at h
  simp [Ska.axPoke, nock_exec, h, opokeArm]

/-- `Poke` of `core/Statement.lean` on a core of the pill's shape: the inner
`+poke` returns `[prod cr']`, and `cr'` goes back in. -/
theorem poke_iff (cr ovo prod core' : Noun) :
    Ska.Poke (C ob (icore cr)) ovo prod core' ↔
      ∃ cr', pokeN cr ovo = some (C prod cr') ∧ core' = C ob (icore cr') := by
  rw [Ska.poke_def, pull_slam (opoke_pull cr), opoke_run]
  constructor
  · intro h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, h⟩ := h
    cases r with
    | atom n => simp at h
    | cell p c' =>
      simp only [Option.some.injEq, Noun.cell.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨c', hr, rfl⟩
  · rintro ⟨cr', h, rfl⟩
    simp [h]

/-! ## The hypotheses

Each is a `Prop` about the pill's Nock or about the models, named by what it
says, with the track that owns it.  `lib`, `pk` and `InvC` are parameters:
the Lean model of the arms of `hoon.hoon` that the models take as given, the
model of the compiler's `+poke` on states that are nouns, and the compiler's
invariant. -/

section
variable (lib : Lib) (pk : Noun → Ovum → Option (SkaModel.Prod (TreapMap mugF) × Noun))
  (InvC : Noun → Prop)

/-- The pill decodes to the noun `root` of `lemmas/Pill`.  Proved
(`cueRoot`), by `lemmas/CueRel.lean` and the generated `lemmas/Pill/Cue/`. -/
def CueRoot : Prop := cue pill = some root

theorem cueRoot : CueRoot := Pill.Cue.cue_pill

/-- The inner `+poke` of every compiler's core that the pill's `cor` reaches by
pokes, that keeps what the interpreter reads (`CorIn`) and that has an invariant `K`,
computes the model `pk` as `PokeAt` says: an EQUALITY on the ova from outside
(`Ska.Outer`: `%full`, `%fast`), and ONE-WAY on a `%dire` ovum, which only the
interpreter issues: where the model returns, the Nock returns that.  (Nothing is asked of
a `%jets` poke, and nothing of a `%dire` poke where the model does not return: the
compiler's author ruled that `%dire` pokes come only from the interpreter, at the bells of
call ops of compiled code, which have code.)  With it come the invariant and the laws that
make the one-way half enough (`SkaModel.DireG`, `lemmas/Compiler/DireG.lean`): `K` holds
of the pill's `cor`, the model's issued pokes keep it, and with a predicate `P cr a` ("the
bell `a` is good at `cr`"): (G1) a `%dire` poke of the model returns at a good bell, (G2)
the bells of the call ops, call ends and `%hmp` ops of a straight that a poke returns are
good, (G3) good bells stay good.

`K` and `P` are bound by an existential in a HYPOTHESIS, so a weak choice does not make
the assembly vacuous, it makes the hypothesis unprovable or useless: `K := fun _ => False`
is excluded by `K cor`.  `K := (· = cor)` is excluded by `DireG.keep` and `DireG.fast`:
`K` must hold of every core that the model's `%full`, `%dire` and `%fast` pokes return
from a core with `K`, and those change the state.  The lemma that carries `K` along
`Reach` of `core/Statement.lean` is `Compiler.outer_keeps`
(`lemmas/Compiler/PokeFrame.lean`): where the NOCK's poke returns on an `Outer` ovum, the
model returns the same (the equality of `PokeAt`) and `DireG.keep` / `DireG.fast` give
`K` of the new core; it replaces the induction "every `CorIn` core has the invariant" of
the two-way statement, restricted to `Outer`.  Inside `+eval-top` and `+eval-mook`, `K`
at the next core comes from the MODEL's run (`SkaModel.evalTop_tr`, `evalMook_keeps`).
Nothing in the route needs `K` at a core left by a Nock `%dire` poke that the model does
not match: the interpreter's own `%dire` pokes are at good bells, where the model returns
by (G1) and the Nock returns the same.  Owner: pill to model (`lemmas/Compiler/`,
`lemmas/Link/State/`): `+poke` and the arms it calls, `+ska-poke`, `+compiled-mono`,
`+compiled-nary`, `+optimize` and the arms of the jets. -/
def PokeModel : Prop :=
  ∃ (K : Noun → Prop) (P : Noun → Bell → Prop),
    K cor ∧ DireG pk K P ∧ ∀ cr, CorIn cr → K cr → PokeAt pk cr

/-- The mold `ovum` of the pill (arm `685` of `vcore`, which `+validate-ovum`
slams on `%full`, `%jets` and `%fast`) returns on a `%full` only when its tail
is a cell, and on a `%fast` only when its tail is a flag and a noun.  With it,
the poke crashes on every noun that is no ovum (`pokeValid`).  Proved
(`ovumMold`), in `lemmas/Compiler/OvumMold.lean`. -/
def OvumMold : Prop :=
  ∀ tl w, (slamAt vcore 685 (C (A Tag.full) tl) = some w → ∃ s f, tl = C s f) ∧
    (slamAt vcore 685 (C (A Tag.fast) tl) = some w → ∃ r p, tl = C (flag r) p)

theorem ovumMold : OvumMold := fun tl w => ⟨mold_full tl w, mold_fast tl w⟩

/-- The inner `+poke` crashes on every noun that is no ovum. -/
def PokeValid : Prop :=
  ∀ cr, CorIn cr → ∀ ovo x, pokeN cr ovo = some x → ∃ ov : Ovum, ovo = ov.toNoun

theorem pokeValid (hm : OvumMold) : PokeValid := by
  intro cr hc ovo x h
  obtain ⟨v, hv⟩ := pokeN_validates hc h
  obtain ⟨hd, tl, rfl, hj | ⟨hff, w, hw⟩ | ⟨rfl, b, m, bb, rfl, hbb⟩⟩ :=
    vovum_shape vcore vcore_cape vcore_bell ovo v hv
  · subst hj; exact ⟨Ovum.jets tl, rfl⟩
  · rcases hff with rfl | rfl
    · obtain ⟨s, f, rfl⟩ := (hm tl w).1 hw
      exact ⟨Ovum.full s f, rfl⟩
    · obtain ⟨r, p, rfl⟩ := (hm tl w).2 hw
      exact ⟨Ovum.fast r p, rfl⟩
  · refine ⟨Ovum.dire bb m, ?_⟩
    simp [Ovum.toNoun, bell_ofNoun_toNoun hbb]

/-- `+eval-mook` on a noun that is no tone leaves a core that it also leaves on
some tone.  `Reach` of `core/Statement.lean` runs `+eval-mook` on any noun,
the model only on tones.  On a noun that is not `[%2 *]` it returns the core
unchanged (`eval_mook_not2`), so `MookOther` follows from its case `[%2 x]`,
`MookOtherTwo` of `lemmas/Compiler/MookOther.lean` (`mookOther_of`).  NOT ON
THE PATH since the one-way `%dire`: `Run` of `core/Statement.lean` runs
`+eval-mook` on the tone of its own `+eval-top`, and `reach_model` reads that. -/
def MookOther : Prop :=
  ∀ cr, CorIn cr → ∀ ton x, nock (C eval_mook.battery (C ton (icore cr))) eval_mook.battery = some x →
    ∃ (t : Tone) (y z cr' : Noun), x = C y cr' ∧ nock (mookS cr t) eval_mook.battery = some (C z cr')

theorem mookOther_of (h : MookOtherTwo) : MookOther := mookOther_of_two h

/-- The model of the compiler meets the contract from every state where
`InvC` holds.  Owner: the analysis and compilation tracks (`lemmas/Ska/`). -/
def Contract : Prop := Sound lib pk InvC

/-- The model of the compiler answers `%full` on every subject and every
formula that is a cell, from every state where `InvC` holds.  Owner: the
analysis track (termination). -/
def Halting : Prop := FullAnswers pk InvC

/-- The invariant holds of the compiler's core that the pill builds.  Owner:
the analysis track. -/
def InvStart : Prop := InvC cor

/-- `%fast` keeps the invariant.  (`%full` and `%dire` keep it by `Contract`; no other poke
is issued.)  Owner: the analysis track. -/
def InvKept : Prop :=
  ∀ st r q p st', InvC st → pk st (Ovum.fast r q) = some (p, st') → InvC st'

/-- `Lib.slam` slams as Nock does.  Owner: whoever fixes `lib`; it holds of a
`lib` whose `slam` is `slamGate nock`. -/
def LibSlam : Prop := SlamIsNock lib

/-- The formatting fields of `lib` are what the pill's `+mook` computes:
`RendLeafIs` (on `lib` alone), `+scow %p` (`HandIs`), `+smyt` with
`(soft path)` and `(soft spot)` (`RendRestIs`), `(soft tank)` (`SoftTankIs`)
and the cord of `+skip` (`SkipMsgIs`).  Owner: pill to model. -/
def LibFormat : Prop :=
  RendLeafIs lib ∧ HandIs lib mugF layer4 ∧ RendRestIs lib layer4 ∧ SoftTankIs lib layer4 ∧
    SkipMsgIs lib layer4

/-- The cord of `+eval-mook` (`EvalMookMsgIs`): `+scow %ud` and `+crip`.
Owner: pill to model.  (The list mold of layer 1, `ListMoldIs`, is proved:
`listMoldIs`.) -/
def MookFormat : Prop := EvalMookMsgIs lib

end

/-! ## The pill's core -/

/-- The lifecycle formula `[2 [0 3] [0 2]]` on the pill's event log runs `nok`
on `[trap ~]`. -/
theorem life_eval : Eval (C nok (C trap (A 0))) Ska.folLife core :=
  Eval.op2 (.op0 (.right .one)) (.op0 (.left .one)) (evalFuel_sound 252 core_evalFuel)

theorem fromPill_core (hcue : CueRoot) : Ska.FromPill core :=
  ⟨C nok (C trap (A 0)), by rw [hcue, root_eq]; rfl, nock_iff_eval.2 life_eval⟩

theorem fromPill_eq (hcue : CueRoot) {core₀ : Noun} (h : Ska.FromPill core₀) : core₀ = core := by
  obtain ⟨log, hc, he⟩ := h
  rw [hcue, root_eq, Option.some.injEq] at hc
  simp only [T2, Noun.cell.injEq] at hc
  obtain ⟨-, rfl⟩ := hc
  exact Eval.deterministic (nock_iff_eval.1 he) life_eval

theorem loads (hcue : CueRoot) : Ska.Loads :=
  ⟨core, fromPill_core hcue, fun _ h => fromPill_eq hcue h⟩

/-- **The leaf of `CueCorrect`**: the `+cue` of the pill's hoon.hoon (layer 2 of `core`), run
as Nock on an atom, returns exactly what `cue` of `core/Cue.lean` returns.  Open: `+cue` and
`+rub` have no pill link yet. -/
def CueLink : Prop :=
  ∀ jammed cued, cue jammed = some cued ↔ Ska.CueHoon core (A jammed) cued

theorem cueCorrect_of (hcue : CueRoot) (h : CueLink) : Ska.CueCorrect := fun _ jammed cued hc => by
  rw [fromPill_eq hcue hc]; exact h jammed cued

theorem corIn_cor : CorIn cor := by
  obtain ⟨_, _, h⟩ := core_shape
  exact h

/-- An ovum that the statement admits (`Outer`) is a `%full` or a `%fast`. -/
theorem outer_ovum {ov : Ovum} (h : Ska.Outer ov.toNoun) :
    (∃ s f, ov = Ovum.full s f) ∨ ∃ r p, ov = Ovum.fast r p := by
  cases ov with
  | full s f => exact Or.inl ⟨s, f, rfl⟩
  | fast r p => exact Or.inr ⟨r, p, rfl⟩
  | jets p =>
    rcases h with ⟨s, f, e⟩ | ⟨r, q, e⟩ <;> simp [Ovum.toNoun, T3, Tag.jets, Ska.full, Ska.fast] at e
  | dire b m =>
    rcases h with ⟨s, f, e⟩ | ⟨r, q, e⟩ <;> simp [Ovum.toNoun, T3, Tag.dire, Ska.full, Ska.fast] at e

/-- `Mook` of `core/Statement.lean` on any noun leaves a core that it also
leaves on some tone. -/
theorem mook_other (hmo : MookOther) {cr : Noun} (hc : CorIn cr) {ton toon core' : Noun}
    (h : Ska.Mook (C ob (icore cr)) ton toon core') :
    ∃ (t : Tone) (z : Noun), Ska.Mook (C ob (icore cr)) t.toNoun z core' := by
  obtain ⟨e, gate, inner, he, hpg, hsl, hed⟩ := Ska.mook_def.1 h
  rw [Ska.Slot, fas_core] at he
  subst he
  have h1 := (pull_slam (mook_pull cr)).1 ⟨gate, hpg, hsl⟩
  obtain ⟨t, y, z, cr', e1, h2⟩ := hmo cr hc ton _ h1
  simp only [Noun.cell.injEq] at e1
  obtain ⟨rfl, rfl⟩ := e1
  obtain ⟨gate', hpg', hsl'⟩ := (pull_slam (mook_pull cr)).2 h2
  exact ⟨t, z, Ska.mook_def.2 ⟨icore cr, gate', inner, (fas_core ob cr).2 rfl, hpg', hsl', hed⟩⟩

/-! ## What the pill's core can become -/

section
variable {lib : Lib} {pk : Noun → Ovum → Option (SkaModel.Prod (TreapMap mugF) × Noun)}

theorem pokeIs_all {K : Noun → Prop} (hat : ∀ cr, CorIn cr → K cr → PokeAt pk cr) :
    ∀ cr, CorIn cr → K cr → PokeIs pk cr :=
  fun cr hc hK => pokeIs_of_frame hc (pokeFrame_corIn hc) (hat cr hc hK)

/-- Every core that the pill's core can become is the outer battery over the
interpreter core of a compiler's core `cr` that keeps what the interpreter
reads, that the model reaches from the pill's `cor`, and that has the invariant
`K` of the one-way `%dire`.  At a `Reach.poke` step the Nock's return gives the
model's (`outer_keeps`); at a `Reach.run` step `+eval-mook` runs on the tone
that its own `+eval-top` returned, whose `%meaf` frames name good bells
(`evalTop_tr`). -/
theorem reach_model (hcue : CueRoot) (hslam : LibSlam lib) {K : Noun → Prop}
    {P : Noun → Bell → Prop} (hK0 : K cor) (hG : DireG pk K P)
    (hat : ∀ cr, CorIn cr → K cr → PokeAt pk cr)
    (hpv : OvumMold) (hfmt : LibFormat lib)
    (hmf : MookFormat lib) {core₀ c : Noun} (h0 : Ska.FromPill core₀) (h : Ska.Reach core₀ c) :
    ∃ cr, c = C ob (icore cr) ∧ CorIn cr ∧ ReachI lib pk cor cr ∧ K cr := by
  have hpk := pokeIs_all hat
  have hbad : ∀ cr, CorIn cr → PokeDireBad cr := fun _ hc => pokeDireBad hc
  obtain ⟨hleaf, hhand, hrest, hst, hm⟩ := hfmt
  have hlist := listMoldIs
  have hmsg : EvalMookMsgIs lib := hmf
  have hrb := rendBaseIs_layer4 lib hleaf hhand hrest
  rw [fromPill_eq hcue h0] at h
  induction h with
  | id => exact ⟨cor, core_eq, corIn_cor, ReachI.start, hK0⟩
  | @poke c ovo prod core' _ hp hout ih =>
    have hiss := Ska.issued_of_outer hout
    obtain ⟨cr, rfl, hc, hr, hK⟩ := ih
    obtain ⟨cr', hn, rfl⟩ := (poke_iff cr ovo prod core').1 hp
    obtain ⟨ov, rfl⟩ := pokeValid hpv cr hc ovo _ hn
    obtain ⟨r, e1, e, hK'⟩ := outer_keeps hG (hat cr hc hK) hK hout hn
    rw [Noun.cell.injEq] at e
    obtain ⟨-, rfl⟩ := e
    refine ⟨r.2, rfl, (hpk cr hc hK).2 ov r e1 hiss, ?_, hK'⟩
    rcases outer_ovum hout with ⟨s, f, rfl⟩ | ⟨rs, q, rfl⟩
    · exact ReachI.full hr (p := r.1) e1
    · exact ReachI.fast hr (p := r.1) e1
  | @top c s f gul ton core' _ ht ih =>
    obtain ⟨cr, rfl, hc, hr, hK⟩ := ih
    obtain ⟨t, cr', -, rfl, he⟩ := (top_iff lib hslam pk hpk hG ob cr hc hK s f gul ton core').1 ht
    exact ⟨cr', rfl, (eval_top_of_model lib hslam pk hpk hG.keep cr hc hK s f gul t cr' he).2,
      ReachI.top hr he, (evalTop_tr lib hG hK he).1⟩
  | @run c s f gul toon core' _ hrun ih =>
    obtain ⟨ton, c1, ht, hm'⟩ := hrun
    obtain ⟨cr, rfl, hc, hr, hK⟩ := ih
    obtain ⟨t1, cr1, rfl, rfl, he1⟩ := (top_iff lib hslam pk hpk hG ob cr hc hK s f gul ton c1).1 ht
    have hc1 := (eval_top_of_model lib hslam pk hpk hG.keep cr hc hK s f gul t1 cr1 he1).2
    have hr1 := ReachI.top hr he1
    obtain ⟨hK1, -, htr⟩ := evalTop_tr lib hG hK he1
    obtain ⟨tn, cr', k, -, rfl, he⟩ :=
      (mook_iff lib hslam pk hpk hG hrb hst hm hlist hmsg hbad ob cr1 hc1 hK1 t1 htr toon core').1 hm'
    exact ⟨cr', rfl, (eval_mook_le lib hslam pk hpk hG hrb hst hm hlist hmsg cr1 hc1 hK1 k t1 _ he).2,
      ReachI.mook hr1 he, evalMook_keeps lib hG.keep hK1 he⟩

end

/-! ## The statements -/

section
variable {lib : Lib} {pk : Noun → Ovum → Option (SkaModel.Prod (TreapMap mugF) × Noun)}
  {InvC : Noun → Prop}

/-- Every hypothesis of the assembly, in one place. -/
structure Gap (lib : Lib) (pk : Noun → Ovum → Option (SkaModel.Prod (TreapMap mugF) × Noun))
    (InvC : Noun → Prop) : Prop where
  pokeModel : PokeModel pk
  contract : Contract lib pk InvC
  halting : Halting pk InvC
  invStart : InvStart InvC
  invKept : InvKept pk InvC
  libSlam : LibSlam lib
  libFormat : LibFormat lib
  mookFormat : MookFormat lib

theorem Gap.reach (g : Gap lib pk InvC) {core₀ c : Noun} (h0 : Ska.FromPill core₀)
    (h : Ska.Reach core₀ c) : ∃ cr, c = C ob (icore cr) ∧ CorIn cr ∧ InvC cr := by
  obtain ⟨K, P, hK0, hG, hat⟩ := g.pokeModel
  obtain ⟨cr, rfl, hc, hr, -⟩ := reach_model cueRoot g.libSlam hK0 hG hat ovumMold
    g.libFormat g.mookFormat h0 h
  exact ⟨cr, rfl, hc, reach_inv lib g.contract.toPokeSteps g.invKept g.invStart hr⟩

/-- `NockEquivalence`: from Nock to the interpreter, `meek` for every scry
gate; back, `meek_conv` with the scry gate `~`, from the invariant at the
reached state. -/
theorem meek_of (g : Gap lib pk InvC) : Ska.NockEquivalence := by
  refine Ska.nockEquivalence_iff_eval.2 ?_
  intro core₀ c s f p gul h0 hr
  obtain ⟨K, P, hK0, hG, hat⟩ := g.pokeModel
  have hpk := pokeIs_all hat
  obtain ⟨cr, rfl, hc, hr', hK⟩ := reach_model cueRoot g.libSlam hK0 hG hat ovumMold
    g.libFormat g.mookFormat h0 hr
  constructor
  · intro hA
    obtain ⟨st', he⟩ :=
      meek_reach lib g.contract g.halting g.invKept (gul := gul) g.invStart hr' hA
    exact ⟨_, (top_iff lib g.libSlam pk hpk hG ob cr hc hK s f gul _ _).2 ⟨_, st', rfl, rfl, he⟩⟩
  · rintro ⟨c', ht⟩
    obtain ⟨t, cr', ht0, -, he⟩ := (top_iff lib g.libSlam pk hpk hG ob cr hc hK s f (A 0) _ _).1 ht
    have e : t = Tone.zero p := tone_toNoun_inj (b := Tone.zero p) ht0.symm
    subst e
    exact meek_conv_reach lib g.contract g.invKept g.invStart hr' he

/-- `MockEquivalence` from `+mock` to the interpreter. -/
theorem weak_of (g : Gap lib pk InvC) {core₀ c s f gul toon : Noun} (h0 : Ska.FromPill core₀)
    (hr : Ska.Reach core₀ c) (hm : Ska.Mock core₀ s f gul toon) :
    ∃ c', Ska.Run c s f gul toon c' := by
  obtain ⟨K, P, hK0, hG, hat⟩ := g.pokeModel
  have hpk := pokeIs_all hat
  obtain ⟨hleaf, hhand, hrest, hst, hmsg⟩ := g.libFormat
  have hlist := listMoldIs
  have hmm : EvalMookMsgIs lib := g.mookFormat
  have hrb := rendBaseIs_layer4 lib hleaf hhand hrest
  have e0 := fromPill_eq cueRoot h0
  obtain ⟨cr, rfl, hc, hr', hK⟩ := reach_model cueRoot g.libSlam hK0 hG hat ovumMold
    g.libFormat g.mookFormat h0 hr
  subst e0
  obtain ⟨t, rfl, ht⟩ := (mock_iff lib g.libSlam hleaf hhand hrest hst hmsg core core_layer4
    s f gul toon).1 hm
  obtain ⟨st'', hrun⟩ := weak_reach lib g.contract g.halting g.invKept g.invStart hr' ht
  exact ⟨_, (run_iff lib g.libSlam pk hpk hG hrb hst hmsg hlist hmm (fun _ hc => pokeDireBad hc) ob cr hc hK s f gul _ _).2
    ⟨t, st'', rfl, rfl, hrun⟩⟩

/-- `MockEquivalence` from the interpreter to `+mock`. -/
theorem converse_of (g : Gap lib pk InvC) {core₀ c s f gul toon c' : Noun} (h0 : Ska.FromPill core₀)
    (hr : Ska.Reach core₀ c) (hrun : Ska.Run c s f gul toon c') :
    Ska.Mock core₀ s f gul toon := by
  obtain ⟨K, P, hK0, hG, hat⟩ := g.pokeModel
  have hpk := pokeIs_all hat
  obtain ⟨hleaf, hhand, hrest, hst, hmsg⟩ := g.libFormat
  have hlist := listMoldIs
  have hmm : EvalMookMsgIs lib := g.mookFormat
  have hrb := rendBaseIs_layer4 lib hleaf hhand hrest
  have e0 := fromPill_eq cueRoot h0
  obtain ⟨cr, rfl, hc, hr', hK⟩ := reach_model cueRoot g.libSlam hK0 hG hat ovumMold
    g.libFormat g.mookFormat h0 hr
  subst e0
  obtain ⟨tn, cr'', rfl, rfl, hR⟩ :=
    (run_iff lib g.libSlam pk hpk hG hrb hst hmsg hlist hmm (fun _ hc => pokeDireBad hc) ob cr hc hK s f gul _ _).1 hrun
  have hM := converse_reach lib g.contract g.invKept g.invStart hr' hR
  exact (mock_iff lib g.libSlam hleaf hhand hrest hst hmsg core core_layer4 s f gul _).2 ⟨tn, rfl, hM⟩

theorem mockEquivalence_of (g : Gap lib pk InvC) : Ska.MockEquivalence :=
  fun _ _ _ _ _ _ h0 hr => ⟨weak_of g h0 hr, fun ⟨_, h⟩ => converse_of g h0 hr h⟩

theorem halts_of (g : Gap lib pk InvC) : Ska.Halts := by
  intro core₀ c s f₁ f₂ h0 hr
  obtain ⟨K, P, hK0, hG, hat⟩ := g.pokeModel
  obtain ⟨cr, rfl, hc, hr', hK⟩ := reach_model cueRoot g.libSlam hK0 hG hat ovumMold
    g.libFormat g.mookFormat h0 hr
  have hI := reach_inv lib g.contract.toPokeSteps g.invKept g.invStart hr'
  obtain ⟨r, hr1⟩ := g.halting cr s f₁ f₂ hI
  have e := (hat cr hc hK).1 (Ovum.full s (C f₁ f₂)) (out_full _ _)
  rw [hr1, Option.map_some] at e
  exact ⟨r.1.toNoun, C ob (icore r.2), (poke_iff cr _ _ _).2 ⟨r.2, e, rfl⟩⟩

/-- **The assembly.**  The five statements of `core/Statement.lean`, from the
hypotheses of `Gap` and the leaf `CueLink` of `CueCorrect`. -/
theorem full_of (g : Gap lib pk InvC) (hq : CueLink) : Ska.Full :=
  ⟨loads cueRoot, cueCorrect_of cueRoot hq, meek_of g, mockEquivalence_of g, halts_of g⟩

end

end Assembly
end Formalization
