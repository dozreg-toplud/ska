import proofs.generated.Link.RunShape.SecondFact
import proofs.Link.Support.GrowForm
import proofs.Link.Support.CacheForm
import proofs.Link.Compile.RunForm
import proofs.Link.RunShape.Ev

/-!
# `+run-shape` (Hoon 4397) in the growing form

The pill's Nock of the gate `s6/comp/$/run-shape/$` computes the model `runShape`, in the growing form (`ArmGrow`):
the need of a callee is read through a cache that the read may extend.  One lemma per constructor of the nomm
(`walk_n5`, ..), then the induction.  The callees are the second facts of one generated table; the leaf
(`+callee-need`) and the tie of `sure` are hypotheses, as in `HRS` (`proofs/Link/Compile/ShapeGate.lean`).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Formalization
namespace Link
namespace Shape

open Nock SkaModel SkaModel.Comp Compiler Pill
open Formalization.SkaModel.Total (SLe)
open Formalization.SkaModel.Ana
open Gen.RunShape

/-- The noun of a goal. -/
def goalSNoun : GoalS LS → Noun
  | .pick => C (A 1801677168) (A 0)
  | .done => C (A 1701736292) (A 0)
  | .next l => C (A 1954047342) (lazeNoun l)

/-- The environment with the needs `nd` and the sure needs `su`: no hot jet, the code table `cod`. -/
noncomputable def envS (cod : CodeTab) (kon : Bell → Option Bool) (nd : Bell → Option NeedOrd) (su : Bell → NeedOrd) : ShapeEnv :=
  ⟨nd, su, fun _ => false, cod.pure, cod.nomm, kon⟩

/-- The environment of the callees that read the code table only. -/
noncomputable def envC (cod : CodeTab) : ShapeEnv :=
  ⟨fun _ => Option.none, fun _ => NeedOrd.none, fun _ => false, cod.pure, cod.nomm, fun _ => Option.none⟩

theorem lazePastIf_envS (cod : CodeTab) (kon) (nd) (su) (l : Laze LS) (n : Nomm) :
    lazePastIf (envS cod kon nd su) l n = lazePastIf (envC cod) l n := rfl

theorem sm_bind {α β : Type} {m : SM LS α} {f : α → SM LS β} {s : RSt LS} {r : β × RSt LS} :
    (m >>= f) s = some r ↔ ∃ x s1, m s = some (x, s1) ∧ f x s1 = some r := by
  show (m s).bind (fun p => f p.1 p.2) = some r ↔ _
  rw [Option.bind_eq_some_iff]
  exact ⟨fun ⟨⟨x, s1⟩, h1, h2⟩ => ⟨x, s1, h1, h2⟩, fun ⟨x, s1, h1, h2⟩ => ⟨(x, s1), h1, h2⟩⟩

theorem lazeCopyM_some {a b : Laze LS} {s : RSt LS} {r : Laze LS × RSt LS} (h : lazeCopyM a b s = some r) :
    lazeCopy s.sofs a b = some r.1 ∧ r.2 = s := by
  have h' : (lazeCopy s.sofs a b).map (·, s) = some r := h
  obtain ⟨x, h1, rfl⟩ := Option.map_eq_some_iff.mp h'
  exact ⟨h1, rfl⟩

theorem shLift_some {α : Type} {o : Option α} {s : RSt LS} {r : α × RSt LS} (h : shLiftS o s = some r) :
    o = some r.1 ∧ r.2 = s := by
  have h' : o.map (·, s) = some r := h
  obtain ⟨x, h1, rfl⟩ := Option.map_eq_some_iff.mp h'
  exact ⟨h1, rfl⟩

theorem armGrow_run {κ ε ι σ α : Type} {R : κ → List ι → κ → Prop} {P : κ → Prop} {E : κ → ε}
    {B : List ι → κ → ε → Prop} {M : ε → StateT σ Option α} {g : σ} {c : κ} {r : α × σ} {run run' : κ → Prop}
    (h : ArmGrow R P E B M g c r run) (hr : ∀ c', run c' → run' c') : ArmGrow R P E B M g c r run' :=
  let ⟨c', a, h1, h2, h3, h4⟩ := h
  ⟨c', a, h1, h2, h3, hr c' h4⟩

section
variable (lib : Lib) (bat pay lp l8 : Noun) (g : Gen (TreapMap Hoon.mugF)) (soft : TMk SoftCall) (sofp : TMk SoftPart)
  (cod : CodeTab)

/-- The core of the door at the state `s` and the cache `c`. -/
noncomputable def doorS (s : RSt LS) (c : CacheX) : Noun := C bat (C (genShNoun g soft sofp (Frame.cacheNoun c) s) pay)

/-- What the walk takes of the door: what its bells know of it, and where the parts of its payload stand. -/
structure DoorOK (rin : FinMap Bell Noun) : Prop where
  hrun : g.drop = false
  slp : slot? 7 pay = some lp
  sl8 : slot? 63 pay = some l8
  s52 : slot? 52 pay = some (codeTabNoun cod)
  s54 : slot? 54 pay = some (A 0)
  s6846 : slot? 6846 pay = some (FinMap.toNoun (fun x => x) rin)
  slib : slot? 255 pay = some Pill.lib
  s2 : slot? 262143 pay = some Pill.layer2
  s1 : slot? 524287 pay = some Pill.layer1
  self : ∀ smp s c, fits store «s6/comp/$/run-shape/$».row.k (C formula68 (C smp (doorS bat pay g soft sofp s c)))
  past : ∀ s c, fits store laze_past_context (doorS bat pay g soft sofp s c)
  pastIf : ∀ s c, fits store laze_past_if_context (doorS bat pay g soft sofp s c)
  copy : ∀ s c, fits store laze_copy_context (doorS bat pay g soft sofp s c)
  split : ∀ s c, fits store laze_split_context (doorS bat pay g soft sofp s c)
  noneq : ∀ s c, fits store laze_none_equivalent_context (doorS bat pay g soft sofp s c)
  entne : ∀ s c, fits store laze_ent_ne_context (doorS bat pay g soft sofp s c)
  lfrom : ∀ s c, fits store laze_from_context (doorS bat pay g soft sofp s c)
  into : ∀ s c, fits store laze_into_for_sure_context (doorS bat pay g soft sofp s c)
  lerf : ∀ s c, fits store laze_lerf_context (doorS bat pay g soft sofp s c)
  bound : ∀ s c, fits store laze_bound_context (doorS bat pay g soft sofp s c)
  sect : ∀ s c, fits store laze_sect_context (doorS bat pay g soft sofp s c)
  sound : ∀ s c, fits store sound_with_code_context (doorS bat pay g soft sofp s c)
  konst : ∀ s c, fits store mean_konst_with_code_context (doorS bat pay g soft sofp s c)
  csure : ∀ s c, fits store callee_sure_context (doorS bat pay g soft sofp s c)
  nsoft : fits store need_soft_context lp
  hint : fits store hinted_context lp
  safeN : fits store safe_nomm_context l8
  safeF : fits store safe_fol_fol_context l8

variable {lib bat pay lp l8 g soft sofp cod} {rin : FinMap Bell Noun} (D : DoorOK bat pay lp l8 g soft sofp cod rin)
include D

local notation "𝔻" => doorS bat pay g soft sofp
local notation "𝔾" => fun (s : RSt LS) (c : CacheX) => genShNoun g soft sofp (Frame.cacheNoun c) s

theorem DoorOK.enter (smp : Noun) (s : RSt LS) (c : CacheX) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C formula68 (C smp (𝔻 s c))) formula68 =
      nommG lib gul tr (C formula68 (C smp (𝔻 s c))) «s6/comp/$/run-shape/$».nomm :=
  (show store.env «s6/comp/$/run-shape/$».row.f = formula68 by kernel_rfl) ▸ «s6/comp/$/run-shape/$».runs_nomm lib gul tr (D.self smp s c)

theorem DoorOK.fpast {l : Laze LS} {n : Nomm} {s : RSt LS} {r : Laze LS × RSt LS}
    (h : lazePast (envC cod) l n s = some r) (c : CacheX) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C formula50 (C (C (lazeNoun l) n.toNoun) (𝔻 s c))) formula50 =
      some (Tone.zero (C (lazeNoun r.1) (𝔾 r.2 c))) :=
  «s6/comp/$/laze-past».link lib (D.past s c) bat pay (Frame.cacheNoun c) (envC cod) cod g soft sofp s l n rfl D.s2 D.s1
    D.s52 r h gul tr

theorem DoorOK.fpastIf {l : Laze LS} {n : Nomm} {s : RSt LS} {r : Laze LS × RSt LS}
    (h : lazePastIf (envC cod) l n s = some r) (c : CacheX) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C formula56 (C (C (lazeNoun l) n.toNoun) (𝔻 s c))) formula56 =
      some (Tone.zero (C (lazeNoun r.1) (𝔾 r.2 c))) :=
  «s6/comp/$/laze-past-if».link lib (D.pastIf s c) bat pay (Frame.cacheNoun c) (envC cod) cod g soft sofp s l n D.hrun rfl
    D.s2 D.s1 D.s52 r h gul tr

theorem DoorOK.c2 (s : RSt LS) (c : CacheX) : slot? 1048575 (𝔻 s c) = some Pill.layer2 := by
  have h := D.s2; unfold doorS; simp only [nock_exec]; exact h
theorem DoorOK.c1 (s : RSt LS) (c : CacheX) : slot? 2097151 (𝔻 s c) = some Pill.layer1 := by
  have h := D.s1; unfold doorS; simp only [nock_exec]; exact h
theorem DoorOK.cc (s : RSt LS) (c : CacheX) : slot? 244 (𝔻 s c) = some (codeTabNoun cod) := by
  have h := D.s52; unfold doorS; simp only [nock_exec]; exact h
theorem DoorOK.cl (s : RSt LS) (c : CacheX) : slot? 1023 (𝔻 s c) = some Pill.lib := by
  have h := D.slib; unfold doorS; simp only [nock_exec]; exact h
omit D in
theorem DoorOK.cs (s : RSt LS) (c : CacheX) : slot? 7167 (𝔻 s c) = some (HoonSet.toNoun s.sofs) := by
  unfold doorS genShNoun genNoun softFrame; simp only [nock_exec]
omit D in
theorem DoorOK.ce (s : RSt LS) (c : CacheX) : slot? 1790 (𝔻 s c) = some (Frame.cacheNoun c) := by
  unfold doorS genShNoun genNoun softFrame; simp only [nock_exec]
theorem DoorOK.l2 : slot? 65535 lp = some Pill.layer2 :=
  (slot_part D.slp (by rfl) (by rfl) (by rfl)).trans D.s2
theorem DoorOK.l1 : slot? 131071 lp = some Pill.layer1 :=
  (slot_part D.slp (by rfl) (by rfl) (by rfl)).trans D.s1

theorem DoorOK.fcopy {a b r : Laze LS} {s : RSt LS} (h : lazeCopy s.sofs a b = some r) (c : CacheX) (gul : Noun)
    (tr : Trace) : minkR lib gul tr (C formula37 (C (C (lazeNoun a) (lazeNoun b)) (𝔻 s c))) formula37 =
      some (Tone.zero (lazeNoun r)) :=
  «s6/comp/$/laze-copy».link lib (D.copy s c) a b s.sofs (DoorOK.cs s c) (D.c2 s c) r h gul tr

theorem DoorOK.fsplit {l : Laze LS} {r : Laze LS × Laze LS} (h : lazeSplit l = some r) (s : RSt LS) (c : CacheX)
    (gul : Noun) (tr : Trace) : minkR lib gul tr (C formula33 (C (lazeNoun l) (𝔻 s c))) formula33 =
      some (Tone.zero (C (lazeNoun r.1) (lazeNoun r.2))) :=
  «s6/comp/$/laze-split».link lib (D.split s c) l (D.c2 s c) (D.c1 s c) r h gul tr

theorem DoorOK.fnoneq (l : Laze LS) (s : RSt LS) (c : CacheX) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C formula28 (C (lazeNoun l) (𝔻 s c))) formula28 = some (Tone.zero (flag (noneEq l))) :=
  «s6/comp/$/laze-none-equivalent».link lib (D.noneq s c) l (D.c2 s c) gul tr

theorem DoorOK.fentne {e r : LazeEnt LS} (h : lazeEntNe e = some r) (s : RSt LS) (c : CacheX) (gul : Noun)
    (tr : Trace) : minkR lib gul tr (C formula34 (C (lazeEntNoun e) (𝔻 s c))) formula34 = some (Tone.zero (lazeEntNoun r)) :=
  «s6/comp/$/laze-ent-ne».link lib (D.entne s c) e r h gul tr

theorem DoorOK.ffrom {a : Nat} {l r : Laze LS} (h : lazeFrom a l = some r) (s : RSt LS) (c : CacheX) (gul : Noun)
    (tr : Trace) : minkR lib gul tr (C formula41 (C (C (A a) (lazeNoun l)) (𝔻 s c))) formula41 =
      some (Tone.zero (lazeNoun r)) :=
  «s6/comp/$/laze-from».link lib (D.lfrom s c) a l (D.c2 s c) r h gul tr

theorem DoorOK.finto {a : Nat} {l : Laze LS} {r : Laze LS × Laze LS} (h : lazeInto a l = some r) (s : RSt LS)
    (c : CacheX) (gul : Noun) (tr : Trace) : minkR lib gul tr (C formula48 (C (C (A a) (lazeNoun l)) (𝔻 s c))) formula48 =
      some (Tone.zero (C (lazeNoun r.1) (lazeNoun r.2))) :=
  «s6/comp/$/laze-into@for-sure».link lib (D.into s c) a l (D.c2 s c) (D.c1 s c) r h gul tr

theorem DoorOK.flerf {l : Laze LS} {q r : Nomm} {o : Option (Laze LS)} {s : RSt LS}
    (h : lazeLerf s.sofs l q r = some o) (c : CacheX) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C formula24 (C (C (lazeNoun l) (C q.toNoun r.toNoun)) (𝔻 s c))) formula24 =
      some (Tone.zero (unitNoun lazeNoun o)) :=
  «s6/comp/$/laze-lerf».link lib (D.lerf s c) l q r s.sofs (DoorOK.cs s c) (D.c2 s c) (D.c1 s c) o h gul tr

theorem DoorOK.fbound (i : Nat) (l : Laze LS) (s : RSt LS) (c : CacheX) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C formula58 (C (C (A i) (lazeNoun l)) (𝔻 s c))) formula58 =
      some (Tone.zero (lazeNoun (lazeBound i l))) :=
  «s6/comp/$/laze-bound».link lib (D.bound s c) i l gul tr

theorem DoorOK.fsect {l0 l1 : Laze LS} {s : RSt LS} {r : Laze LS × RSt LS} (h : lazeSect l0 l1 s = some r)
    (c : CacheX) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C formula60 (C (C (lazeNoun l0) (lazeNoun l1)) (𝔻 s c))) formula60 =
      some (Tone.zero (C (lazeNoun r.1) (𝔾 r.2 c))) :=
  «s6/comp/$/laze-sect».link lib (D.sect s c) bat pay (Frame.cacheNoun c) g soft sofp s l0 l1 rfl D.s2 r h gul tr

theorem DoorOK.fsound {n : Nomm} {ned : NeedOrd} {b : Bool} (h : soundFar cod.nomm 3 n ned = some b) (s : RSt LS)
    (c : CacheX) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C formula55 (C (C n.toNoun ned.toNoun) (𝔻 s c))) formula55 = some (Tone.zero (flag b)) :=
  «s6/comp/$/sound@with-code».link lib (D.sound s c) cod n ned (D.c2 s c) (D.c1 s c) (D.cc s c) b h gul tr

theorem DoorOK.fkonst {b : Bell} {v : Option Noun} (h : meanKonstC cod b = some v) (s : RSt LS) (c : CacheX)
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C formula65 (C b.toNoun (𝔻 s c))) formula65 = some (Tone.zero (unitNoun id v)) :=
  «s6/comp/$/mean-konst@with-code».link lib (D.konst s c) cod b (D.cl s c) (D.c1 s c) (D.c2 s c) (D.cc s c) v h gul tr

theorem DoorOK.fcsure (b : Bell) (s : RSt LS) (c : CacheX) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C formula67 (C b.toNoun (𝔻 s c))) formula67 = some (Tone.zero (calleeSureX c b).toNoun) :=
  «s6/comp/$/callee-sure».link lib (D.csure s c) c b (D.c2 s c) (DoorOK.ce s c) gul tr

theorem DoorOK.fnsoft {n u : NeedOrd} {k : Sock} {b : Bool} (h : needSoft n u k = some b) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C formula52 (C (C n.toNoun (C u.toNoun k.toNoun)) lp)) formula52 = some (Tone.zero (flag b)) :=
  «s6/need-soft».link lib D.nsoft n u k D.l1 b h gul tr

theorem DoorOK.fhint {n : Nomm} {b : Bool} (h : hinted cod.pure n = some b) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C formula49 (C (C n.toNoun (codeTabNoun cod)) lp)) formula49 = some (Tone.zero (flag b)) :=
  «s6/hinted».link lib D.hint n cod D.l2 D.l1 b h gul tr

theorem DoorOK.fsafeN (n : Nomm) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C formula25 (C n.toNoun l8)) formula25 = some (Tone.zero (flag (safeNomm n))) :=
  «s8/safe-nomm».link lib D.safeN n gul tr

theorem DoorOK.fsafeF (n : Nomm) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C formula26 (C n.toNoun l8)) formula26 = some (Tone.zero (flag (safeFolFol n))) :=
  «s8/safe-fol-fol».link lib D.safeF n gul tr

omit D in
theorem fgot {b : Bell} {pu : Bool} (h : cod.pure b = some pu) : ∃ n t, ∀ (gul : Noun) (tr : Trace),
    minkR lib gul tr (C formula70 (C b.toNoun (C by.battery (C (codeTabNoun cod) layer2)))) formula70 =
      some (Tone.zero (C (Nomm.toNoun n) (C (flag pu) (flag t)))) := by
  obtain ⟨⟨n, p, t⟩, h1, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨n, t, fun gul tr => gotCode_link lib cod b _ h1 gul tr⟩

omit D in
theorem fput (s : LS) (x : Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C formula74 (C (A x) (C in.battery (C (HoonSet.toNoun s) layer2)))) formula74 =
      some (Tone.zero (HoonSet.toNoun (HoonSet.put s x))) := putIn_link lib s x gul tr

omit D in
theorem fgetb (m : FinMap Bell Noun) (b : Bell) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C formula87 (C b.toNoun (C by.battery (C (FinMap.toNoun (fun x => x) m) layer2)))) formula87 =
      some (Tone.zero (unitNoun (fun x => x) (Treap.get m b))) := getByB_link lib _ m b gul tr

omit D in
/-- `(biff rin ~(get by jets-hot))` with no hot jet. -/
theorem fbiff (a : Option Noun) (bs ctx : Noun) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C formula86 (C (C (unitNoun (fun x => x) a) (C by.get.battery (C bs (C by.battery (C (A 0) layer2))))) ctx))
      formula86 = some (Tone.zero (A 0)) := by
  have h := biff_link lib (fun x : Noun => x) (fun x : Noun => x) (fun _ => (Option.none : Option Noun)) a
    (xa := unitNoun (fun x => x) a) (bp := by.get.battery) (bs := bs) (bc := C by.battery (C (A 0) layer2)) (c := ctx)
    rfl (fun x _ gul tr => get_n2 lib rfl gul tr) gul tr
  cases a <;> exact h

end

/-! ## `%2` with a callee and `%mean` -/

/-- The need that `%2` reads: `this` at a cell key, else `+callee-need`. -/
def needK (env : ShapeEnv) (b : Bell) (k : Option Noun) : SM LS NeedOrd :=
  match k with
  | some (Noun.cell _ _) => pure NeedOrd.this
  | _ => shLiftS (env.need b)

/-- What `%2` does behind the test of a soft call. -/
def subSoft (rp : GoalS LS → SM LS (Laze LS)) (ned : NeedOrd) (soft : Bool) : SM LS (Laze LS) :=
  if !soft then rp (GoalS.next (nedL ned)) else
    idS >>= fun i => putSofs i >>= fun _ => shLiftS (lazeEntNe ⟨i, [], ⟨ned, HoonSet.empty⟩⟩) >>= fun e =>
      rp (GoalS.next ⟨SureO.bunt, [e]⟩)

/-- `drop` of `%2` beside `pure`. -/
def dropG : GoalS LS → Bool
  | GoalS.next l => noneEq l
  | _ => false

theorem runShape_n2 (env : ShapeEnv) (sup : Option Nomm) (p q : Nomm) (b : Bell) (k : Option Noun) (goal : GoalS LS) :
    runShape env sup (.n2 p q (some (b, k))) goal =
      shLiftS (env.pure b) >>= fun pu =>
      (if safeFolFol q then pure noneL else runShape env sup q (GoalS.next noneL) : SM LS (Laze LS)) >>= fun lf =>
      lazePast env lf p >>= fun lf =>
      (if (pu && dropG goal) then runShape env sup p (GoalS.next noneL) else
        needK env b k >>= fun ned =>
        shLiftS (softTest env p q b k ned (if env.jet b then NeedOrd.none else env.sure b) sup) >>= fun soft =>
        subSoft (runShape env sup p) ned soft : SM LS (Laze LS)) >>= fun ls => lazeCopyM ls lf := by
  rcases k with _ | _ | _ <;> cases goal <;> simp only [runShape, needK, dropG, subSoft] <;> rfl

/-- The node of the arm's nomm that makes the subject whole (`+made`, inlined). -/
abbrev madeN : Nomm :=
  .n6 (.n6 (.n6 (.n3 (.n0 12)) (.n6 (.n5 (.n1 (A 0)) (.n0 24)) (.n5 (.n1 (A 1)) (.n0 25)) (.n1 (A 1))) (.n1 (A 1)))
    (.n6 (.n3 (.n0 13)) (.n1 (A 0)) (.n1 (A 1))) (.n1 (A 1))) (.n0 27) (.n0 12)

theorem made_of_ne {p : Nomm} (h : p ≠ .n0 1) (sup : Option Nomm) : made p sup = p := by
  unfold made; split
  · exact absurd rfl h
  · rfl

theorem made_node (lib : Lib) (gul : Noun) (t : Trace) (a b : Noun) (p : Nomm) (sup : Option Nomm) :
    nommG lib gul t (C a (C (C p.toNoun (unitNoun Nomm.toNoun sup)) b)) madeN =
      some (Tone.zero (made p sup).toNoun) := by
  by_cases hp : p = .n0 1
  · subst hp; cases sup <;> (simp only [made]; link_eval_nomm)
  · rw [made_of_ne hp]
    cases p with
    | n0 ax =>
      have hx : ax ≠ 1 := fun e => hp (by rw [e])
      cases sup <;> link_eval_nomm
    | n2 p q info => cases sup <;> link_eval_nomm
    | _ => cases sup <;> link_eval_nomm

/-- The ways of the test of a soft call. -/
theorem softTest_cases {cod : CodeTab} {p q : Nomm} {b : Bell} {k : Option Noun} {ned sur : NeedOrd}
    {sup : Option Nomm} {r : Bool} (h : softTest (envC cod) p q b k ned sur sup = some r) :
    (soundFar cod.nomm 3 (made p sup) ned = some true ∧ r = false) ∨
    (soundFar cod.nomm 3 (made p sup) ned = some false ∧ needSoft ned sur b.less = some true ∧ r = true) ∨
    (soundFar cod.nomm 3 (made p sup) ned = some false ∧ needSoft ned sur b.less = some false ∧
      hinted cod.pure p = some true ∧ r = true) ∨
    (soundFar cod.nomm 3 (made p sup) ned = some false ∧ needSoft ned sur b.less = some false ∧
      hinted cod.pure p = some false ∧ hinted cod.pure q = some r) := by
  unfold softTest soundS at h
  obtain ⟨s, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  have h1' : soundFar cod.nomm 3 (made p sup) ned = some s := h1
  cases s with
  | true => simp at h2; exact .inl ⟨h1', by simp_all⟩
  | false =>
    simp only [Bool.false_eq_true, if_false] at h2
    have h2' : orB (needSoft ned sur b.less) (orB (hinted cod.pure p) (hinted cod.pure q)) = some r := h2
    rcases e1 : needSoft ned sur b.less with _ | _ | _ <;> rw [e1] at h2'
    · cases h2'
    · rcases e2 : hinted cod.pure p with _ | _ | _ <;> rw [e2] at h2'
      · cases h2'
      · exact .inr (.inr (.inr ⟨h1', rfl, rfl, h2'⟩))
      · cases h2'; exact .inr (.inr (.inl ⟨h1', rfl, rfl, rfl⟩))
    · cases h2'; exact .inr (.inl ⟨h1', rfl, rfl⟩)


/-! ## The walk -/

section
variable {lib : Lib} {bat pay lp l8 : Noun} {g : Gen (TreapMap Hoon.mugF)} {soft : TMk SoftCall} {sofp : TMk SoftPart}
  {cod : CodeTab} {rin : FinMap Bell Noun} {kon : Bell → Option Bool}
  {ε ι : Type} {Le : ε → ε → Prop} {R : CacheX → List ι → CacheX → Prop} {P : CacheX → Prop} {E : CacheX → ε}
  {B : List ι → CacheX → ε → Prop} {nd : ε → Bell → Option NeedOrd} {su : ε → Bell → NeedOrd} {e0 : ε}

/-- The statement for a nomm, at every `sup`, goal, state and cache. -/
def Walk (lib : Lib) (bat pay : Noun) (g : Gen (TreapMap Hoon.mugF)) (soft : TMk SoftCall) (sofp : TMk SoftPart)
    (cod : CodeTab) (kon : Bell → Option Bool) (R : CacheX → List ι → CacheX → Prop) (P : CacheX → Prop)
    (E : CacheX → ε) (B : List ι → CacheX → ε → Prop) (nd : ε → Bell → Option NeedOrd) (su : ε → Bell → NeedOrd)
    (e0 : ε) (nm : Nomm) : Prop :=
  ∀ (sup : Option Nomm) (goal : GoalS LS) (s : RSt LS) (c : CacheX) (rs : Laze LS × RSt LS), P c →
    runShape (envS cod kon (nd e0) (su e0)) sup nm goal s = some rs →
    ArmGrow R P E B (fun e => runShape (envS cod kon (nd e) (su e)) sup nm goal) s c rs (fun c' =>
      ∀ (gul : Noun) (tr : Trace),
        minkR lib gul tr (C formula68 (C (C nm.toNoun (C (goalSNoun goal) (unitNoun Nomm.toNoun sup)))
          (doorS bat pay g soft sofp s c))) formula68 =
          some (Tone.zero (C (lazeNoun rs.1) (genShNoun g soft sofp (Frame.cacheNoun c') rs.2))))

variable (D : DoorOK bat pay lp l8 g soft sofp cod rin) (L : GrowLaws Le R E B)
  (W : ShapeLaws Le P E (fun e => envS cod kon (nd e) (su e)) e0)
include D L W

local macro "link_door " D:term : tactic => `(tactic| (
  have p7 := ($D).slp; have p63 := ($D).sl8; have p52 := ($D).s52; have p54 := ($D).s54; have p6846 := ($D).s6846
  have p2 := ($D).s2; have p1 := ($D).s1))

/-- `link_eval_nomm` behind the encoders written out in the goal and in the facts. -/
local macro "link_eval_encoded" : tactic => `(tactic| (
  (try simp only [goalSNoun, simpleS, thisL, noneL, nedL, SureO.bunt, lazeNoun_mk, sureONoun_mk, lazeEntNoun_mk,
    HoonSet.toNoun_empty, listNoun] at *)
  link_eval_nomm))

local notation "𝕎" => Walk lib bat pay g soft sofp cod kon R P E B nd su e0

theorem walk_n1 (k : Noun) : 𝕎 (.n1 k) := by
  intro sup goal s c rs hP h
  simp only [runShape] at h ⊢
  refine armGrow_const L hP h ?_
  cases h
  intro gul tr
  link_door D; rw [D.enter]
  cases goal <;> link_eval_encoded

theorem walk_n4 (p : Nomm) (ihp : 𝕎 p) : 𝕎 (.n4 p) := by
  intro sup goal s c rs hP h
  simp only [runShape] at h ⊢
  refine armGrow_run (ihp sup _ s c rs hP h) fun c' r1 gul tr => ?_
  link_door D; rw [D.enter]
  cases goal <;> link_eval_encoded

theorem walk_n5 (p q : Nomm) (ihp : 𝕎 p) (ihq : 𝕎 q) : 𝕎 (.n5 p q) := by
  intro sup goal s c rs hP h
  simp only [runShape] at h ⊢
  replace h := sm_bind.mp h; obtain ⟨lq, s1, h1, h⟩ := h
  replace h := sm_bind.mp h; obtain ⟨lq', s2, h2, h⟩ := h
  replace h := sm_bind.mp h; obtain ⟨lp', s3, h3, h⟩ := h
  refine armGrow_bind L (W.mono q sup _) (ihq sup _ s c _ hP h1) fun c1 hP1 r1 => ?_
  refine armGrow_bind_const L h2 hP1 ?_
  refine armGrow_bind L (W.mono p sup _) (ihp sup _ s2 c1 _ hP1 h3) fun c2 hP2 r3 => ?_
  refine armGrow_const L hP2 h fun gul tr => ?_
  have f2 := D.fpast (lib := lib) h2 c1
  obtain ⟨h4, h5⟩ := lazeCopyM_some h
  have f4 := D.fcopy (lib := lib) h4 c2
  obtain ⟨r, s4⟩ := rs; subst h5
  link_door D; rw [D.enter]
  cases goal <;> link_eval_encoded

theorem walk_n12 (p q : Nomm) (ihp : 𝕎 p) (ihq : 𝕎 q) : 𝕎 (.n12 p q) := by
  intro sup goal s c rs hP h
  simp only [runShape] at h ⊢
  replace h := sm_bind.mp h; obtain ⟨lq, s1, h1, h⟩ := h
  replace h := sm_bind.mp h; obtain ⟨lq', s2, h2, h⟩ := h
  replace h := sm_bind.mp h; obtain ⟨lp', s3, h3, h⟩ := h
  refine armGrow_bind L (W.mono q sup _) (ihq sup _ s c _ hP h1) fun c1 hP1 r1 => ?_
  refine armGrow_bind_const L h2 hP1 ?_
  refine armGrow_bind L (W.mono p sup _) (ihp sup _ s2 c1 _ hP1 h3) fun c2 hP2 r3 => ?_
  refine armGrow_const L hP2 h fun gul tr => ?_
  have f2 := D.fpast (lib := lib) h2 c1
  obtain ⟨h4, h5⟩ := lazeCopyM_some h
  have f4 := D.fcopy (lib := lib) h4 c2
  obtain ⟨r, s4⟩ := rs; subst h5
  link_door D; rw [D.enter]
  cases goal <;> link_eval_encoded

theorem walk_n0 (ax : Nat) : 𝕎 (.n0 ax) := by
  intro sup goal s c rs hP h
  simp only [runShape] at h ⊢
  refine armGrow_const L hP h fun gul tr => ?_
  link_door D; rw [D.enter]
  by_cases h0 : ax = 0
  · subst h0; cases h; cases goal <;> link_eval_encoded
  by_cases h1 : ax = 1
  · subst h1; cases h; cases goal <;> link_eval_encoded
  rw [if_neg h0, if_neg h1] at h
  obtain ⟨h2, h3⟩ := shLift_some h
  obtain ⟨r, s'⟩ := rs; subst h3
  cases goal <;> (have f := D.ffrom (lib := lib) h2 s' c; link_eval_encoded)

theorem walk_n3 (p : Nomm) (ihp : 𝕎 p) : 𝕎 (.n3 p) := by
  intro sup goal s c rs hP h
  simp only [runShape] at h ⊢
  cases goal with
  | next l =>
    dsimp only at h ⊢
    have fn := D.fnoneq (lib := lib) l s c
    cases hn : noneEq l with
    | true =>
      rw [hn] at fn h; simp only [if_true] at h ⊢
      refine armGrow_run (ihp sup _ s c rs hP h) fun c' r1 gul tr => ?_
      link_door D; rw [D.enter]; link_eval_encoded
    | false =>
      rw [hn] at fn h; simp only [Bool.false_eq_true, if_false] at h ⊢
      refine armGrow_run (ihp sup _ s c rs hP h) fun c' r1 gul tr => ?_
      link_door D; rw [D.enter]; link_eval_encoded
  | pick =>
    refine armGrow_run (ihp sup _ s c rs hP h) fun c' r1 gul tr => ?_
    link_door D; rw [D.enter]; link_eval_encoded
  | done =>
    refine armGrow_run (ihp sup _ s c rs hP h) fun c' r1 gul tr => ?_
    link_door D; rw [D.enter]; link_eval_encoded

theorem walk_n7 (p q : Nomm) (ihp : 𝕎 p) (ihq : 𝕎 q) : 𝕎 (.n7 p q) := by
  intro sup goal s c rs hP h
  simp only [runShape] at h ⊢
  replace h := sm_bind.mp h; obtain ⟨l, s1, h1, h⟩ := h
  refine armGrow_bind L (W.mono q _ _) (ihq _ _ s c _ hP h1) fun c1 hP1 r1 => ?_
  refine armGrow_run (ihp sup _ s1 c1 _ hP1 h) fun c2 r2 gul tr => ?_
  link_door D; rw [D.enter]
  cases goal <;> link_eval_encoded

/-- The cell under `[%next laz]`. -/
theorem walk_cons_next (p q : Nomm) (ihp : 𝕎 p) (ihq : 𝕎 q) (sup : Option Nomm) (laz : Laze LS) (s : RSt LS)
    (c : CacheX) (rs : Laze LS × RSt LS) (hP : P c)
    (h : consNext (envS cod kon (nd e0) (su e0)) (runShape (envS cod kon (nd e0) (su e0)) sup p)
      (runShape (envS cod kon (nd e0) (su e0)) sup q) p q laz s = some rs) :
    ArmGrow R P E B (fun e => consNext (envS cod kon (nd e) (su e)) (runShape (envS cod kon (nd e) (su e)) sup p)
      (runShape (envS cod kon (nd e) (su e)) sup q) p q laz) s c rs (fun c' =>
      ∀ (gul : Noun) (tr : Trace),
        minkR lib gul tr (C formula68 (C (C (Nomm.cons p q).toNoun (C (goalSNoun (.next laz)) (unitNoun Nomm.toNoun sup)))
          (doorS bat pay g soft sofp s c))) formula68 =
          some (Tone.zero (C (lazeNoun rs.1) (genShNoun g soft sofp (Frame.cacheNoun c') rs.2)))) := by
  simp only [consNext] at h ⊢
  replace h := sm_bind.mp h; obtain ⟨⟨hed, tel⟩, s1, h1, h⟩ := h
  dsimp only at h
  replace h := sm_bind.mp h; obtain ⟨hed', s2, h2, h⟩ := h
  replace h := sm_bind.mp h; obtain ⟨l2, s3, h3, h⟩ := h
  replace h := sm_bind.mp h; obtain ⟨l2', s4, h4, h⟩ := h
  replace h := sm_bind.mp h; obtain ⟨l1, s5, h5, h⟩ := h
  refine armGrow_bind_const L h1 hP ?_
  refine armGrow_bind_const L h2 hP ?_
  refine armGrow_bind L (W.mono q sup _) (ihq sup _ s2 c _ hP h3) fun c1 hP1 r1 => ?_
  refine armGrow_bind_const L h4 hP1 ?_
  refine armGrow_bind L (W.mono p sup _) (ihp sup _ s4 c1 _ hP1 h5) fun c2 hP2 r2 => ?_
  refine armGrow_const L hP2 h fun gul tr => ?_
  obtain ⟨h1a, h1b⟩ := shLift_some h1
  dsimp only at h1a h1b; subst h1b
  have f1 := D.fsplit (lib := lib) h1a s1 c
  have f2 := D.fpast (lib := lib) h2 c
  have f4 := D.fpast (lib := lib) h4 c1
  obtain ⟨h6, h7⟩ := lazeCopyM_some h
  have f6 := D.fcopy (lib := lib) h6 c2
  obtain ⟨r, s6⟩ := rs; subst h7
  link_door D; rw [D.enter]
  link_eval_encoded

theorem walk_cons (p q : Nomm) (ihp : 𝕎 p) (ihq : 𝕎 q) : 𝕎 (.cons p q) := by
  intro sup goal s c rs hP h
  cases goal with
  | next laz => exact walk_cons_next D L W p q ihp ihq sup laz s c rs hP h
  | done =>
    refine armGrow_run (walk_cons_next D L W p q ihp ihq sup thisL s c rs hP h) fun c' r1 gul tr => ?_
    link_door D; rw [D.enter]; link_eval_encoded
  | pick =>
    simp only [runShape] at h ⊢
    replace h := sm_bind.mp h; obtain ⟨lq, s1, h1, h⟩ := h
    replace h := sm_bind.mp h; obtain ⟨lq', s2, h2, h⟩ := h
    replace h := sm_bind.mp h; obtain ⟨lp', s3, h3, h⟩ := h
    refine armGrow_bind L (W.mono q sup _) (ihq sup _ s c _ hP h1) fun c1 hP1 r1 => ?_
    refine armGrow_bind_const L h2 hP1 ?_
    refine armGrow_bind L (W.mono p sup _) (ihp sup _ s2 c1 _ hP1 h3) fun c2 hP2 r3 => ?_
    refine armGrow_const L hP2 h fun gul tr => ?_
    have f2 := D.fpast (lib := lib) h2 c1
    obtain ⟨h4, h5⟩ := lazeCopyM_some h
    have f4 := D.fcopy (lib := lib) h4 c2
    obtain ⟨r, s4⟩ := rs; subst h5
    link_door D; rw [D.enter]; link_eval_encoded

/-- The second path of the case `%6`, at a goal that takes it. -/
theorem walk_six (p q r : Nomm) (ihp : 𝕎 p) (ihq : 𝕎 q) (ihr : 𝕎 r) (sup : Option Nomm) (goal gb : GoalS LS)
    (hg : (goal = .pick ∧ gb = .pick) ∨ (goal = .done ∧ gb = .done) ∨
      ∃ laz : Laze LS, goal = .next laz ∧ noneEq (⟨SureO.bunt, laz.ents⟩ : Laze LS) = true ∧ gb = .next ⟨laz.sure, []⟩)
    (s : RSt LS) (c : CacheX) (rs : Laze LS × RSt LS) (hP : P c)
    (h : sixBranch (runShape (envS cod kon (nd e0) (su e0)) sup p) (runShape (envS cod kon (nd e0) (su e0)) sup q)
      (runShape (envS cod kon (nd e0) (su e0)) sup r) gb s = some rs) :
    ArmGrow R P E B (fun e => sixBranch (runShape (envS cod kon (nd e) (su e)) sup p)
      (runShape (envS cod kon (nd e) (su e)) sup q) (runShape (envS cod kon (nd e) (su e)) sup r) gb) s c rs (fun c' =>
      ∀ (gul : Noun) (tr : Trace),
        minkR lib gul tr (C formula68 (C (C (Nomm.n6 p q r).toNoun (C (goalSNoun goal) (unitNoun Nomm.toNoun sup)))
          (doorS bat pay g soft sofp s c))) formula68 =
          some (Tone.zero (C (lazeNoun rs.1) (genShNoun g soft sofp (Frame.cacheNoun c') rs.2)))) := by
  simp only [sixBranch] at h ⊢
  replace h := sm_bind.mp h; obtain ⟨l1, s1, h1, h⟩ := h
  replace h := sm_bind.mp h; obtain ⟨l0, s2, h2, h⟩ := h
  replace h := sm_bind.mp h; obtain ⟨lz, s3, h3, h⟩ := h
  replace h := sm_bind.mp h; obtain ⟨lc, s4, h4, h⟩ := h
  refine armGrow_bind L (W.mono r sup _) (ihr sup _ s c _ hP h1) fun c1 hP1 r1 => ?_
  refine armGrow_bind L (W.mono q sup _) (ihq sup _ s1 c1 _ hP1 h2) fun c2 hP2 r2 => ?_
  refine armGrow_bind_const L h3 hP2 ?_
  refine armGrow_bind L (W.mono p sup _) (ihp sup _ s3 c2 _ hP2 h4) fun c3 hP3 r4 => ?_
  refine armGrow_const L hP3 h fun gul tr => ?_
  have f3 := D.fsect (lib := lib) h3 c2
  obtain ⟨h5, h6⟩ := lazeCopyM_some h
  have f5 := D.fcopy (lib := lib) h5 c3
  obtain ⟨r', s5⟩ := rs; subst h6
  link_door D; rw [D.enter]
  rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨laz, rfl, hn, rfl⟩
  · link_eval_encoded
  · link_eval_encoded
  · have fn := D.fnoneq (lib := lib) ⟨SureO.bunt, laz.ents⟩ s c
    rw [hn] at fn
    link_eval_encoded

omit D L W in
theorem lazeLerf_ents {sofs : LS} {laz l : Laze LS} {q r : Nomm} (h : lazeLerf sofs laz q r = some (some l)) :
    l.ents = [] := by
  unfold lazeLerf at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨w, -, a, -, b, -, ok, -, h⟩ := h
  cases ok <;> simp at h
  subst h; rfl

theorem walk_n6 (p q r : Nomm) (ihp : 𝕎 p) (ihq : 𝕎 q) (ihr : 𝕎 r) : 𝕎 (.n6 p q r) := by
  intro sup goal s c rs hP h
  have six := walk_six D L W p q r ihp ihq ihr sup
  simp only [runShape] at h ⊢
  cases goal with
  | pick => exact six .pick .pick (.inl ⟨rfl, rfl⟩) s c rs hP h
  | done => exact six .done .done (.inr (.inl ⟨rfl, rfl⟩)) s c rs hP h
  | next laz =>
    dsimp only [sixShape] at h ⊢
    cases hn : noneEq (⟨SureO.bunt, laz.ents⟩ : Laze LS) with
    | true =>
      simp only [hn, Bool.not_true, Bool.false_eq_true, if_false] at h ⊢
      exact six _ _ (.inr (.inr ⟨laz, rfl, hn, rfl⟩)) s c rs hP h
    | false =>
      simp only [hn, Bool.not_false, if_true] at h ⊢
      replace h := sm_bind.mp h; obtain ⟨st, s1, h1, h⟩ := h
      cases h1
      replace h := sm_bind.mp h; obtain ⟨ler, s2, h2, h⟩ := h
      obtain ⟨h2a, h2b⟩ := shLift_some h2
      dsimp only at h2a h2b; subst h2b
      refine armGrow_bind_const L (g1 := s2) rfl hP ?_
      refine armGrow_bind_const L h2 hP ?_
      have fn := D.fnoneq (lib := lib) ⟨SureO.bunt, laz.ents⟩ s2 c
      rw [hn] at fn
      have fl := D.flerf (lib := lib) h2a c
      cases ler with
      | none =>
        refine armGrow_run (six (.next thisL) (.next thisL) (.inr (.inr ⟨thisL, rfl, rfl, rfl⟩)) s2 c rs hP h)
          fun c' r1 gul tr => ?_
        link_door D; rw [D.enter]; link_eval_encoded
      | some l =>
        have he := lazeLerf_ents h2a
        obtain ⟨ls, le⟩ := l
        dsimp only at he; subst he
        refine armGrow_run (six (.next ⟨ls, []⟩) (.next ⟨ls, []⟩) (.inr (.inr ⟨_, rfl, rfl, rfl⟩)) s2 c rs hP h)
          fun c' r1 gul tr => ?_
        link_door D; rw [D.enter]; link_eval_encoded

theorem walk_n10 (a : Nat) (v q : Nomm) (ihv : 𝕎 v) (ihq : 𝕎 q) : 𝕎 (.n10 a v q) := by
  intro sup goal s c rs hP h
  simp only [runShape] at h ⊢
  replace h := sm_bind.mp h; obtain ⟨⟨don, rec⟩, s1, h1, h⟩ := h
  dsimp only at h
  replace h := sm_bind.mp h; obtain ⟨rec', s2, h2, h⟩ := h
  replace h := sm_bind.mp h; obtain ⟨ld, s3, h3, h⟩ := h
  replace h := sm_bind.mp h; obtain ⟨ld', s4, h4, h⟩ := h
  replace h := sm_bind.mp h; obtain ⟨lr, s5, h5, h⟩ := h
  refine armGrow_bind_const L h1 hP ?_
  refine armGrow_bind_const L h2 hP ?_
  refine armGrow_bind L (W.mono v sup _) (ihv sup _ s2 c _ hP h3) fun c1 hP1 r1 => ?_
  refine armGrow_bind_const L h4 hP1 ?_
  refine armGrow_bind L (W.mono q sup _) (ihq sup _ s4 c1 _ hP1 h5) fun c2 hP2 r2 => ?_
  refine armGrow_const L hP2 h fun gul tr => ?_
  obtain ⟨h1a, h1b⟩ := shLift_some h1
  dsimp only at h1a h1b; subst h1b
  have f1 := D.finto (lib := lib) h1a s1 c
  have f2 := D.fpast (lib := lib) h2 c
  have f4 := D.fpast (lib := lib) h4 c1
  obtain ⟨h6, h7⟩ := lazeCopyM_some h
  have f6 := D.fcopy (lib := lib) h6 c2
  obtain ⟨r, s6⟩ := rs; subst h7
  link_door D; rw [D.enter]
  cases goal <;> link_eval_encoded

theorem walk_n11s (tag : Nat) (q : Nomm) (body : Noun) (ihq : 𝕎 q) : 𝕎 (.n11s tag q body) := by
  intro sup goal s c rs hP h
  simp only [runShape, lazePastIf_envS] at h ⊢
  cases ht : hintStatic tag with
  | false =>
    simp only [ht, Bool.not_false, if_true] at h ⊢
    refine armGrow_run (ihq sup _ s c rs hP h) fun c' r1 gul tr => ?_
    have h' := (hintStatic_false_iff tag).mp ht
    obtain ⟨t1, t2⟩ := h'
    link_door D; rw [D.enter]
    cases goal <;> link_eval_encoded
  | true =>
    simp only [ht, Bool.not_true, Bool.false_eq_true, if_false] at h ⊢
    replace h := sm_bind.mp h; obtain ⟨gol, s1, h1, h⟩ := h
    replace h := sm_bind.mp h; obtain ⟨lf, s2, h2, h⟩ := h
    replace h := sm_bind.mp h; obtain ⟨i, s3, h3, h⟩ := h
    refine armGrow_bind_const L h1 hP ?_
    refine armGrow_bind L (W.mono q sup _) (ihq sup _ s1 c _ hP h2) fun c1 hP1 r1 => ?_
    refine armGrow_bind_const L h3 hP1 ?_
    refine armGrow_const L hP1 h fun gul tr => ?_
    cases h3; cases h
    have f1 := D.fpastIf (lib := lib) h1 c
    have f3 := D.fbound (lib := lib) s2.idg lf { s2 with idg := s2.idg + 1 } c1
    link_door D; rw [D.enter]
    rcases (hintStatic_true_iff tag).mp ht with rfl | rfl <;> cases goal <;> link_eval_encoded

theorem walk_n11d (tag : Nat) (hn q : Nomm) (body : Noun) (ihh : 𝕎 hn) (ihq : 𝕎 q) : 𝕎 (.n11d tag hn q body) := by
  intro sup goal s c rs hP h
  simp only [runShape, lazePastIf_envS] at h ⊢
  cases ht : hintDynamic tag with
  | false =>
    simp only [ht, Bool.not_false, if_true] at h ⊢
    have h' := (hintDynamic_false_iff tag).mp ht
    replace h := sm_bind.mp h; obtain ⟨lf, s1, h1, h⟩ := h
    refine armGrow_bind L (W.mono q sup _) (ihq sup _ s c _ hP h1) fun c1 hP1 r1 => ?_
    have fs := D.fsafeN (lib := lib) hn
    cases hs : safeNomm hn with
    | true =>
      simp only [hs, if_true] at h fs ⊢
      refine armGrow_const L hP1 h fun gul tr => ?_
      cases h
      link_door D; rw [D.enter]
      cases goal <;> link_eval_encoded
    | false =>
      simp only [hs, Bool.false_eq_true, if_false] at h fs ⊢
      replace h := sm_bind.mp h; obtain ⟨lf', s2, h2, h⟩ := h
      replace h := sm_bind.mp h; obtain ⟨lt, s3, h3, h⟩ := h
      refine armGrow_bind_const L h2 hP1 ?_
      refine armGrow_bind L (W.mono hn sup _) (ihh sup _ s2 c1 _ hP1 h3) fun c2 hP2 r2 => ?_
      refine armGrow_const L hP2 h fun gul tr => ?_
      have f2 := D.fpast (lib := lib) h2 c1
      obtain ⟨h6, h7⟩ := lazeCopyM_some h
      have f6 := D.fcopy (lib := lib) h6 c2
      obtain ⟨r, s6⟩ := rs; subst h7
      link_door D; rw [D.enter]
      cases goal <;> link_eval_encoded
  | true =>
    simp only [ht, Bool.not_true, Bool.false_eq_true, if_false] at h ⊢
    replace h := sm_bind.mp h; obtain ⟨gol, s1, h1, h⟩ := h
    replace h := sm_bind.mp h; obtain ⟨lf, s2, h2, h⟩ := h
    replace h := sm_bind.mp h; obtain ⟨i, s3, h3, h⟩ := h
    replace h := sm_bind.mp h; obtain ⟨lt, s4, h4, h⟩ := h
    refine armGrow_bind_const L h1 hP ?_
    refine armGrow_bind L (W.mono q sup _) (ihq sup _ s1 c _ hP h2) fun c1 hP1 r1 => ?_
    refine armGrow_bind_const L h3 hP1 ?_
    refine armGrow_bind L (W.mono hn sup _) (ihh sup _ s3 c1 _ hP1 h4) fun c2 hP2 r2 => ?_
    refine armGrow_const L hP2 h fun gul tr => ?_
    cases h3
    have f1 := D.fpastIf (lib := lib) h1 c
    have f3 := D.fbound (lib := lib) s2.idg lf { s2 with idg := s2.idg + 1 } c1
    obtain ⟨h6, h7⟩ := lazeCopyM_some h
    have f6 := D.fcopy (lib := lib) h6 c2
    obtain ⟨r, s6⟩ := rs; subst h7
    link_door D; rw [D.enter]
    have ht' := (hintDynamic_true_iff tag).mp ht
    clear h1 h2 h4 h6 h
    rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases goal <;> link_eval_encoded

/-- **The leaf**: `+callee-need` at every bell, state and cache. -/
def LeafS (lib : Lib) (bat pay : Noun) (g : Gen (TreapMap Hoon.mugF)) (soft : TMk SoftCall) (sofp : TMk SoftPart)
    (R : CacheX → List ι → CacheX → Prop) (P : CacheX → Prop) (E : CacheX → ε) (B : List ι → CacheX → ε → Prop)
    (nd : ε → Bell → Option NeedOrd) (e0 : ε) : Prop :=
  ∀ (b : Bell) (s : RSt LS) (c : CacheX) (ned : NeedOrd), P c → nd e0 b = some ned →
    ArmGrow R P E B (fun e => (shLiftS (nd e b) : SM LS NeedOrd)) s c (ned, s) (fun c' => ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C formula66 (C b.toNoun (doorS bat pay g soft sofp s c))) formula66 =
        some (Tone.zero (C ned.toNoun (genShNoun g soft sofp (Frame.cacheNoun c') s))))

theorem needMono (b : Bell) : ∀ e e', Le e e' →
    SLe (shLiftS (nd e b) : SM LS NeedOrd) (shLiftS (nd e' b)) := fun e e' h => W.monoNeed (σ := RSt LS) b e e' h

/-- `%2` with a callee behind `+drop`: the run of the part `p` for the need of the callee, then the copy. -/
theorem walk_n2_none (p q : Nomm) (ihp : 𝕎 p) (ihq : 𝕎 q) : 𝕎 (.n2 p q Option.none) := by
  intro sup goal s c rs hP h
  simp only [runShape] at h ⊢
  replace h := sm_bind.mp h; obtain ⟨lq, s1, h1, h⟩ := h
  replace h := sm_bind.mp h; obtain ⟨lq', s2, h2, h⟩ := h
  replace h := sm_bind.mp h; obtain ⟨lp', s3, h3, h⟩ := h
  refine armGrow_bind L (W.mono q sup _) (ihq sup _ s c _ hP h1) fun c1 hP1 r1 => ?_
  refine armGrow_bind_const L h2 hP1 ?_
  refine armGrow_bind L (W.mono p sup _) (ihp sup _ s2 c1 _ hP1 h3) fun c2 hP2 r3 => ?_
  refine armGrow_const L hP2 h fun gul tr => ?_
  have f2 := D.fpast (lib := lib) h2 c1
  obtain ⟨h4, h5⟩ := lazeCopyM_some h
  have f4 := D.fcopy (lib := lib) h4 c2
  obtain ⟨r, s4⟩ := rs; subst h5
  link_door D; rw [D.enter]
  cases goal <;> link_eval_encoded

/-- The subject of the arm's nomm behind `drop` of `%2`. -/
noncomputable def qS (bat pay : Noun) (g : Gen (TreapMap Hoon.mugF)) (soft : TMk SoftCall) (sofp : TMk SoftPart) (dr pu : Bool)
    (goal : GoalS LS) (nm : Nomm) (sup : Option Nomm) (s : RSt LS) (c : CacheX) : Noun :=
  C (flag dr) (C (flag pu) (C (goalSNoun (.next (simpleS goal))) (C (lazeNoun (thisL : Laze LS)) (C (lazeNoun (noneL : Laze LS))
    (C formula68 (C (C nm.toNoun (C (goalSNoun goal) (unitNoun Nomm.toNoun sup))) (doorS bat pay g soft sofp s c)))))))

/-- The node that runs the part `q` of `%2`, and the one that runs the part `p`. -/
noncomputable abbrev nodeQ : Nomm := n432
noncomputable abbrev nodeP : Nomm := n452

/-- **The part `q` of `%2`**: `none` where `+safe-fol-fol` says so. -/
theorem walk_n2_q (p q : Nomm) (b : Bell) (k : Option Noun) (ihq : 𝕎 q) (sup : Option Nomm) (goal : GoalS LS)
    (dr pu : Bool) (s1 s2 : RSt LS) (c : CacheX) (lf : Laze LS) (hP : P c)
    (h : (if safeFolFol q = true then pure noneL else
      runShape (envS cod kon (nd e0) (su e0)) sup q (GoalS.next noneL) : SM LS (Laze LS)) s1 = some (lf, s2)) :
    ArmGrow R P E B (fun e => (if safeFolFol q = true then pure noneL else
      runShape (envS cod kon (nd e) (su e)) sup q (GoalS.next noneL) : SM LS (Laze LS))) s1 c (lf, s2) (fun c' =>
      ∀ (gul : Noun) (t : Trace),
        nommG lib gul t (qS bat pay g soft sofp dr pu goal (.n2 p q (some (b, k))) sup s1 c) nodeQ =
          some (Tone.zero (C (C (lazeNoun lf) (genShNoun g soft sofp (Frame.cacheNoun c') s2))
            (qS bat pay g soft sofp dr pu goal (.n2 p q (some (b, k))) sup s1 c)))) := by
  have fsf := D.fsafeF (lib := lib) q
  link_door D
  cases hs : safeFolFol q with
  | true =>
    simp only [hs, if_true] at h fsf ⊢
    refine armGrow_const L hP h ?_
    cases h
    intro gul t
    unfold qS nodeQ; link_eval_encoded
  | false =>
    simp only [hs, Bool.false_eq_true, if_false] at h fsf ⊢
    refine armGrow_run (ihq sup _ s1 c _ hP h) fun c' r1 gul t => ?_
    unfold qS nodeQ; link_eval_encoded

/-- **The part `p` of `%2`** behind the part `q`: `drop`, the need of the callee, the test of a soft call. -/
theorem walk_n2_p (p q : Nomm) (b : Bell) (k : Option Noun) (ihp : 𝕎 p)
    (hleaf : LeafS lib bat pay g soft sofp R P E B nd e0)
    (htie : ∀ c b ned, P c → nd (E c) b = some ned → nd e0 b = some ned → calleeSureX c b = su e0 b)
    (sup : Option Nomm) (goal : GoalS LS) (dr pu : Bool) (s3 s4 : RSt LS) (c1 : CacheX) (lf lf' ls : Laze LS)
    (hP1 : P c1)
    (h4 : (if dr = true then runShape (envS cod kon (nd e0) (su e0)) sup p (GoalS.next noneL) else
        needK (envS cod kon (nd e0) (su e0)) b k >>= fun ned =>
        shLiftS (softTest (envC cod) p q b k ned (su e0 b) sup) >>= fun soft =>
        subSoft (runShape (envS cod kon (nd e0) (su e0)) sup p) ned soft : SM LS (Laze LS)) s3 = some (ls, s4)) :
    ArmGrow R P E B (fun e => (if dr = true then runShape (envS cod kon (nd e) (su e)) sup p (GoalS.next noneL) else
        needK (envS cod kon (nd e) (su e)) b k >>= fun ned =>
        shLiftS (softTest (envC cod) p q b k ned (su e b) sup) >>= fun soft =>
        subSoft (runShape (envS cod kon (nd e) (su e)) sup p) ned soft : SM LS (Laze LS))) s3 c1 (ls, s4) (fun c' =>
      ∀ (gul : Noun) (t : Trace),
        nommG lib gul t (C (lazeNoun lf') (C (lazeNoun lf)
          (qS bat pay g soft sofp dr pu goal (.n2 p q (some (b, k))) sup s3 c1))) nodeP =
          some (Tone.zero (C (lazeNoun ls) (genShNoun g soft sofp (Frame.cacheNoun c') s4)))) := by
  have hm := fun gul t a b => made_node lib gul t a b p sup
  have fgb := fgetb (lib := lib) rin b
  have fbf := fbiff (lib := lib) (Treap.get rin b)
  link_door D
  cases dr with
  | true =>
    simp only [if_true] at h4 ⊢
    refine armGrow_run (ihp sup _ s3 c1 _ hP1 h4) fun c' r1 gul t => ?_
    unfold qS nodeP; link_eval_encoded
  | false =>
    simp only [Bool.false_eq_true, if_false] at h4 ⊢
    replace h4 := sm_bind.mp h4; obtain ⟨ned, s5, h7, h4⟩ := h4
    replace h4 := sm_bind.mp h4; obtain ⟨sof, s6, h8, h4⟩ := h4
    obtain ⟨h8a, h8b⟩ := shLift_some h8
    dsimp only at h8a h8b; subst h8b
    -- behind the read of the need
    have tail : ∀ c2, P c2 → calleeSureX c2 b = su e0 b ∨ ned = NeedOrd.this → s6 = s3 →
        ((∃ x y, k = some (C x y) ∧ ned = NeedOrd.this ∧ c2 = c1) ∨ ((k = Option.none ∨ ∃ a, k = some (A a)) ∧
            ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula66 (C b.toNoun (doorS bat pay g soft sofp s3 c1))) formula66 =
              some (Tone.zero (C ned.toNoun (genShNoun g soft sofp (Frame.cacheNoun c2) s3))))) →
        ArmGrow R P E B (fun e => subSoft (runShape (envS cod kon (nd e) (su e)) sup p) ned sof) s6 c2 (ls, s4)
          (fun c' => ∀ (gul : Noun) (t : Trace),
            nommG lib gul t (C (lazeNoun lf') (C (lazeNoun lf)
              (qS bat pay g soft sofp false pu goal (.n2 p q (some (b, k))) sup s3 c1))) nodeP =
              some (Tone.zero (C (lazeNoun ls) (genShNoun g soft sofp (Frame.cacheNoun c') s4)))) := by
      intro c2 hP2 hsu hs6 hn; subst hs6
      have h8c : softTest (envC cod) p q b k ned (calleeSureX c2 b) sup = some sof := by
        rcases hsu with e | e
        · rw [e]; exact h8a
        · subst e; exact h8a
      cases sof with
      | false =>
        simp only [subSoft, Bool.not_false, if_true] at h4 ⊢
        refine armGrow_run (ihp sup _ s6 c2 _ hP2 h4) fun c' r1 gul t => ?_
        have fcs := D.fcsure (lib := lib) b s6 c2
        rcases softTest_cases h8c with ⟨t1, e1⟩ | ⟨t1, t2, e1⟩ | ⟨t1, t2, t3, e1⟩ | ⟨t1, t2, t3, t4⟩
        · have g1 := D.fsound (lib := lib) t1 s6 c2
          rcases hn with ⟨x, y, rfl, rfl, rfl⟩ | ⟨rfl | ⟨a, rfl⟩, fn⟩ <;> (unfold qS nodeP; link_eval_encoded)
        · cases e1
        · cases e1
        · have g1 := D.fsound (lib := lib) t1 s6 c2
          have g2 := D.fnsoft (lib := lib) t2
          have g3 := D.fhint (lib := lib) t3
          have g4 := D.fhint (lib := lib) t4
          rcases hn with ⟨x, y, rfl, rfl, rfl⟩ | ⟨rfl | ⟨a, rfl⟩, fn⟩ <;> (unfold qS nodeP; link_eval_encoded)
      | true =>
        simp only [subSoft, Bool.not_true, Bool.false_eq_true, if_false] at h4 ⊢
        replace h4 := sm_bind.mp h4; obtain ⟨i, s7, h9, h4⟩ := h4
        replace h4 := sm_bind.mp h4; obtain ⟨u, s8, h10, h4⟩ := h4
        replace h4 := sm_bind.mp h4; obtain ⟨en, s9, h11, h4⟩ := h4
        refine armGrow_bind_const L h9 hP2 ?_
        refine armGrow_bind_const L h10 hP2 ?_
        refine armGrow_bind_const L h11 hP2 ?_
        obtain ⟨h11a, h11b⟩ := shLift_some h11
        dsimp only at h11a h11b; subst h11b
        cases h9; cases h10
        refine armGrow_run (ihp sup _ _ c2 _ hP2 h4) fun c' r1 gul t => ?_
        have fcs := D.fcsure (lib := lib) b s6 c2
        have fe := D.fentne (lib := lib) h11a { s6 with idg := s6.idg + 1, sofs := HoonSet.put s6.sofs s6.idg } c2
        have fp := fput (lib := lib) s6.sofs s6.idg
        rcases softTest_cases h8c with ⟨t1, e1⟩ | ⟨t1, t2, e1⟩ | ⟨t1, t2, t3, e1⟩ | ⟨t1, t2, t3, t4⟩
        · cases e1
        · have g1 := D.fsound (lib := lib) t1 s6 c2
          have g2 := D.fnsoft (lib := lib) t2
          rcases hn with ⟨x, y, rfl, rfl, rfl⟩ | ⟨rfl | ⟨a, rfl⟩, fn⟩ <;> (unfold qS nodeP; link_eval_encoded)
        · have g1 := D.fsound (lib := lib) t1 s6 c2
          have g2 := D.fnsoft (lib := lib) t2
          have g3 := D.fhint (lib := lib) t3
          rcases hn with ⟨x, y, rfl, rfl, rfl⟩ | ⟨rfl | ⟨a, rfl⟩, fn⟩ <;> (unfold qS nodeP; link_eval_encoded)
        · have g1 := D.fsound (lib := lib) t1 s6 c2
          have g2 := D.fnsoft (lib := lib) t2
          have g3 := D.fhint (lib := lib) t3
          have g4 := D.fhint (lib := lib) t4
          rcases hn with ⟨x, y, rfl, rfl, rfl⟩ | ⟨rfl | ⟨a, rfl⟩, fn⟩ <;> (unfold qS nodeP; link_eval_encoded)
    by_cases hk : ∃ x y, k = some (C x y)
    · obtain ⟨x, y, rfl⟩ := hk
      simp only [needK] at h7 ⊢
      refine armGrow_bind_const L h7 hP1 ?_
      cases h7
      refine armGrow_bind_const L h8 hP1 ?_
      exact tail c1 hP1 (.inr rfl) rfl (.inl ⟨x, y, rfl, rfl, rfl⟩)
    · have hk' : ∀ e, needK (envS cod kon (nd e) (su e)) b k = shLiftS (nd e b) := by
        intro e
        rcases k with _ | _ | ⟨x, y⟩
        · rfl
        · rfl
        · exact absurd ⟨x, y, rfl⟩ hk
      simp only [hk'] at h7 ⊢
      obtain ⟨h7a, h7b⟩ := shLift_some h7
      dsimp only at h7a h7b; subst h7b
      refine armGrow_bind L (needMono D L W b) (hleaf b _ c1 ned hP1 h7a).tight fun c2 hP2 ⟨r2, hE⟩ => ?_
      have hE' : nd (E c2) b = some ned := (shLift_some hE).1
      have hc : ∀ e, Le (E c2) e → su e b = su e0 b := fun e he => W.sure hP2 hE' h7a rfl he
      refine armGrow_congr L (M := fun e => shLiftS (softTest (envC cod) p q b k ned (su e0 b) sup) >>= fun soft =>
        subSoft (runShape (envS cod kon (nd e) (su e)) sup p) ned soft) ?_ (fun e he => by simp only [hc e he])
      refine armGrow_bind_const L h8 hP2 ?_
      refine tail c2 hP2 (.inl (htie c2 b ned hP2 hE' h7a)) rfl (.inr ⟨?_, r2⟩)
      rcases k with _ | _ | ⟨x, y⟩
      · exact .inl rfl
      · exact .inr ⟨_, rfl⟩
      · exact absurd ⟨x, y, rfl⟩ hk

theorem subMono (p q : Nomm) (b : Bell) (k : Option Noun) (sup : Option Nomm) (dr : Bool) : ∀ e e', Le e e' →
    SLe ((if dr = true then runShape (envS cod kon (nd e) (su e)) sup p (GoalS.next noneL) else
        needK (envS cod kon (nd e) (su e)) b k >>= fun ned =>
        shLiftS (softTest (envC cod) p q b k ned (su e b) sup) >>= fun soft =>
        subSoft (runShape (envS cod kon (nd e) (su e)) sup p) ned soft : SM LS (Laze LS)))
      ((if dr = true then runShape (envS cod kon (nd e') (su e')) sup p (GoalS.next noneL) else
        needK (envS cod kon (nd e') (su e')) b k >>= fun ned =>
        shLiftS (softTest (envC cod) p q b k ned (su e' b) sup) >>= fun soft =>
        subSoft (runShape (envS cod kon (nd e') (su e')) sup p) ned soft : SM LS (Laze LS))) := by
  intro e e' hl
  have hW := W.le e e' hl
  have hs : ∀ ned soft, SLe (subSoft (runShape (envS cod kon (nd e) (su e)) sup p) ned soft)
      (subSoft (runShape (envS cod kon (nd e') (su e')) sup p) ned soft) := by
    intro ned sof
    unfold subSoft
    split
    · exact W.mono p sup _ e e' hl
    · exact SLe.bind (SLe.refl _) fun i => SLe.bind (SLe.refl _) fun _ => SLe.bind (SLe.refl _) fun _ => W.mono p sup _ e e' hl
  split
  · exact W.mono p sup _ e e' hl
  · by_cases hk : ∃ x y, k = some (C x y)
    · obtain ⟨x, y, rfl⟩ := hk
      simp only [needK]
      intro s r h
      replace h := sm_bind.mp h; obtain ⟨ned, s1, h1, h⟩ := h
      cases h1
      exact sm_bind.mpr ⟨_, _, rfl, SLe.bind (SLe.refl _) (fun _ => hs _ _) _ _ h⟩
    · have hk' : ∀ e, needK (envS cod kon (nd e) (su e)) b k = shLiftS (nd e b) := by
        intro e
        rcases k with _ | _ | ⟨x, y⟩
        · rfl
        · rfl
        · exact absurd ⟨x, y, rfl⟩ hk
      rw [hk', hk']
      refine SkaModel.Total.needBind_le hW.need b fun ned hn => ?_
      have hsu : su e' b = su e b := hW.sure b ned hn rfl
      rw [hsu]
      exact SLe.bind (SLe.refl _) (fun _ => hs _ _)

theorem walk_n2 (p q : Nomm) (b : Bell) (k : Option Noun) (ihp : 𝕎 p) (ihq : 𝕎 q)
    (hleaf : LeafS lib bat pay g soft sofp R P E B nd e0)
    (htie : ∀ c b ned, P c → nd (E c) b = some ned → nd e0 b = some ned → calleeSureX c b = su e0 b) :
    𝕎 (.n2 p q (some (b, k))) := by
  intro sup goal s c rs hP h
  have hjet : ∀ e, (envS cod kon (nd e) (su e)).jet b = false := fun _ => rfl
  have hsu : ∀ e, (envS cod kon (nd e) (su e)).sure b = su e b := fun _ => rfl
  simp only [runShape_n2, hjet, hsu, Bool.false_eq_true, if_false] at h ⊢
  replace h := sm_bind.mp h; obtain ⟨pu, s1, h1, h⟩ := h
  obtain ⟨h1a, h1b⟩ := shLift_some h1
  dsimp only at h1a h1b; subst h1b
  refine armGrow_bind_const L h1 hP ?_
  obtain ⟨gn, gt, fg⟩ := fgot (lib := lib) (cod := cod) h1a
  replace h := sm_bind.mp h; obtain ⟨lf, s2, h2, h⟩ := h
  replace h := sm_bind.mp h; obtain ⟨lf', s3, h3, h⟩ := h
  replace h := sm_bind.mp h; obtain ⟨ls, s4, h4, h⟩ := h
  obtain ⟨h5, h6⟩ := lazeCopyM_some h
  obtain ⟨r, s5⟩ := rs; dsimp only at h6; subst h6
  generalize hdr : (pu && dropG goal) = dr at h4 ⊢
  refine armGrow_bind L (fun e e' hl => ?_)
    (walk_n2_q D L W p q b k ihq sup goal dr pu s1 s2 c lf hP h2) fun c1 hP1 r1 => ?_
  · split
    · exact SLe.refl _
    · exact W.mono q sup _ e e' hl
  refine armGrow_bind_const L h3 hP1 ?_
  have f3 := D.fpast (lib := lib) h3 c1
  refine armGrow_bind L (subMono D L W p q b k sup dr)
    (walk_n2_p D L W p q b k ihp hleaf htie sup goal dr pu s3 s5 c1 lf lf' ls hP1 h4) fun c2 hP2 r2 => ?_
  refine armGrow_const L hP2 h fun gul tr => ?_
  have f5 := D.fcopy (lib := lib) h5 c2
  link_door D; rw [D.enter]
  unfold qS nodeQ at r1
  unfold qS nodeP at r2
  cases pu with
  | false => subst hdr; cases goal <;> link_eval_encoded
  | true =>
    cases goal with
    | pick => subst hdr; link_eval_encoded
    | done => subst hdr; link_eval_encoded
    | next laz =>
      have fn := D.fnoneq (lib := lib) laz s1 c
      have hdr' : noneEq laz = dr := hdr
      rw [hdr'] at fn
      cases dr <;> link_eval_encoded

omit D L W in
theorem runShape_meanS (env : ShapeEnv) (sup : Option Nomm) (p : Nomm) (b : Bell) (q : Nomm) (body : Noun)
    (k : Option Noun) (goal : GoalS LS) :
    runShape env sup (.mean p b q body k) goal =
      lazePastIf env (simpleS goal) q >>= fun gol =>
      runShape env sup q (GoalS.next gol) >>= fun lf =>
      idS >>= fun i =>
      shLiftS (env.konst b) >>= fun kn =>
      (if kn then pure NeedOrd.none else shLiftS (env.need b) : SM LS NeedOrd) >>= fun ned =>
      shLiftS (soundS env p ned) >>= fun snd =>
      (if snd then pure (nedL ned) else
        idS >>= fun j => putSofs j >>= fun _ => shLiftS (lazeEntNe ⟨j, [], ⟨ned, HoonSet.empty⟩⟩) >>= fun e =>
          pure ⟨SureO.bunt, [e]⟩ : SM LS (Laze LS)) >>= fun la =>
      runShape env sup p (GoalS.next la) >>= fun lt => lazeCopyM lt (lazeBound i lf) := by
  rw [runShape]; rfl

theorem walk_mean (p : Nomm) (b : Bell) (q : Nomm) (body : Noun) (k : Option Noun) (ihp : 𝕎 p) (ihq : 𝕎 q)
    (hleaf : LeafS lib bat pay g soft sofp R P E B nd e0)
    (hkon : ∀ b k, kon b = some k → ∃ v, meanKonstC cod b = some v ∧ v.isSome = k) :
    𝕎 (.mean p b q body k) := by
  intro sup goal s c rs hP h
  have hkn : ∀ e, (envS cod kon (nd e) (su e)).konst b = kon b := fun _ => rfl
  have hnd : ∀ e, (envS cod kon (nd e) (su e)).need b = nd e b := fun _ => rfl
  have hsn : ∀ e p ned, soundS (envS cod kon (nd e) (su e)) p ned = soundFar cod.nomm 3 p ned := fun _ _ _ => rfl
  simp only [runShape_meanS] at h ⊢
  simp only [lazePastIf_envS] at h ⊢
  simp only [hkn] at h ⊢
  simp only [hnd] at h ⊢
  simp only [hsn] at h ⊢
  replace h := sm_bind.mp h; obtain ⟨gol, s1, h1, h⟩ := h
  replace h := sm_bind.mp h; obtain ⟨lf, s2, h2, h⟩ := h
  replace h := sm_bind.mp h; obtain ⟨i, s3, h3, h⟩ := h
  replace h := sm_bind.mp h; obtain ⟨kn, s4, h4, h⟩ := h
  replace h := sm_bind.mp h; obtain ⟨ned, s5, h5, h⟩ := h
  replace h := sm_bind.mp h; obtain ⟨snd, s6, h6, h⟩ := h
  replace h := sm_bind.mp h; obtain ⟨la, s7, h7, h⟩ := h
  replace h := sm_bind.mp h; obtain ⟨lt, s8, h8, h⟩ := h
  have f1 := D.fpastIf (lib := lib) h1 c
  refine armGrow_bind_const L h1 hP ?_
  refine armGrow_bind L (W.mono q sup _) (ihq sup _ s1 c _ hP h2) fun c1 hP1 r1 => ?_
  refine armGrow_bind_const L h3 hP1 ?_
  refine armGrow_bind_const L h4 hP1 ?_
  cases h3
  obtain ⟨h4a, h4b⟩ := shLift_some h4
  dsimp only at h4a h4b; subst h4b
  have f3 := D.fbound (lib := lib) s2.idg lf { s2 with idg := s2.idg + 1 } c1
  obtain ⟨v, hv, hvk⟩ := hkon b kn h4a
  have f4 := D.fkonst (lib := lib) hv { s2 with idg := s2.idg + 1 } c1
  -- the read of the need
  have hn : ArmGrow R P E B (fun e => (if kn = true then pure NeedOrd.none else shLiftS (nd e b) : SM LS NeedOrd))
      { s2 with idg := s2.idg + 1 } c1 (ned, s5) (fun c' => s5 = { s2 with idg := s2.idg + 1 } ∧
        ((kn = true ∧ ned = NeedOrd.none ∧ c' = c1) ∨ (kn = false ∧ ∀ (gul : Noun) (tr : Trace),
        minkR lib gul tr (C formula66 (C b.toNoun (doorS bat pay g soft sofp { s2 with idg := s2.idg + 1 } c1))) formula66 =
          some (Tone.zero (C ned.toNoun (genShNoun g soft sofp (Frame.cacheNoun c')
            { s2 with idg := s2.idg + 1 })))))) := by
    cases kn with
    | true =>
      simp only [if_true] at h5 ⊢
      refine armGrow_const L hP1 h5 ?_
      cases h5; exact ⟨rfl, .inl ⟨trivial, rfl, rfl⟩⟩
    | false =>
      simp only [Bool.false_eq_true, if_false] at h5 ⊢
      obtain ⟨h5a, h5b⟩ := shLift_some h5
      dsimp only at h5a h5b; subst h5b
      exact armGrow_run (hleaf b _ c1 ned hP1 h5a) fun c' r => ⟨rfl, .inr ⟨trivial, r⟩⟩
  refine armGrow_bind L (fun e e' hl => ?_) hn fun c2 hP2 ⟨e5, r2⟩ => ?_
  · split
    · exact SLe.refl _
    · exact needMono D L W b e e' hl
  subst e5
  refine armGrow_bind_const L h6 hP2 ?_
  refine armGrow_bind_const L h7 hP2 ?_
  obtain ⟨h6a, h6b⟩ := shLift_some h6
  dsimp only at h6a h6b; subst h6b
  refine armGrow_bind L (W.mono p sup _) (ihp sup _ s7 c2 _ hP2 h8) fun c3 hP3 r3 => ?_
  refine armGrow_const L hP3 h fun gul tr => ?_
  obtain ⟨h9, h10⟩ := lazeCopyM_some h
  have f9 := D.fcopy (lib := lib) h9 c3
  obtain ⟨r, s9⟩ := rs; dsimp only at h10; subst h10
  have f6 := D.fsound (lib := lib) h6a { s2 with idg := s2.idg + 1 } c2
  link_door D; rw [D.enter]
  cases snd with
  | true =>
    simp only [if_true] at h7
    cases h7
    rcases r2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, r2⟩
    · obtain ⟨w, rfl⟩ := Option.isSome_iff_exists.mp hvk
      cases goal <;> link_eval_encoded
    · have hv0 : v = Option.none := by cases v <;> simp_all
      subst hv0
      cases goal <;> link_eval_encoded
  | false =>
    simp only [Bool.false_eq_true, if_false] at h7
    replace h7 := sm_bind.mp h7; obtain ⟨j, s10, h11, h7⟩ := h7
    replace h7 := sm_bind.mp h7; obtain ⟨u, s11, h12, h7⟩ := h7
    replace h7 := sm_bind.mp h7; obtain ⟨en, s12, h13, h7⟩ := h7
    cases h11; cases h12; cases h7
    obtain ⟨h13a, h13b⟩ := shLift_some h13
    dsimp only at h13a h13b; subst h13b
    have fe := D.fentne (lib := lib) h13a
      { s2 with idg := s2.idg + 1 + 1, sofs := HoonSet.put s2.sofs (s2.idg + 1) } c2
    have fp := fput (lib := lib) s2.sofs (s2.idg + 1)
    rcases r2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, r2⟩
    · obtain ⟨w, rfl⟩ := Option.isSome_iff_exists.mp hvk
      cases goal <;> link_eval_encoded
    · have hv0 : v = Option.none := by cases v <;> simp_all
      subst hv0
      cases goal <;> link_eval_encoded

/-! ## The walk at every nomm -/

theorem walk_all (hleaf : LeafS lib bat pay g soft sofp R P E B nd e0)
    (htie : ∀ c b ned, P c → nd (E c) b = some ned → nd e0 b = some ned → calleeSureX c b = su e0 b)
    (hkon : ∀ b k, kon b = some k → ∃ v, meanKonstC cod b = some v ∧ v.isSome = k) : ∀ nm : Nomm, 𝕎 nm := by
  intro nm
  induction nm with
  | cons p q ihp ihq => exact walk_cons D L W p q ihp ihq
  | n0 a => exact walk_n0 D L W a
  | n1 k => exact walk_n1 D L W k
  | n2 p q info ihp ihq =>
    rcases info with _ | ⟨b, k⟩
    · exact walk_n2_none D L W p q ihp ihq
    · exact walk_n2 D L W p q b k ihp ihq hleaf htie
  | n3 p ihp => exact walk_n3 D L W p ihp
  | n4 p ihp => exact walk_n4 D L W p ihp
  | n5 p q ihp ihq => exact walk_n5 D L W p q ihp ihq
  | n6 p q r ihp ihq ihr => exact walk_n6 D L W p q r ihp ihq ihr
  | n7 p q ihp ihq => exact walk_n7 D L W p q ihp ihq
  | n10 a v q ihv ihq => exact walk_n10 D L W a v q ihv ihq
  | n11s tag q body ihq => exact walk_n11s D L W tag q body ihq
  | n11d tag hn q body ihh ihq => exact walk_n11d D L W tag hn q body ihh ihq
  | n12 p q ihp ihq => exact walk_n12 D L W p q ihp ihq
  | mean p b q body k ihp ihq => exact walk_mean D L W p b q body k ihp ihq hleaf hkon

end
end Shape
end Link
end Formalization
