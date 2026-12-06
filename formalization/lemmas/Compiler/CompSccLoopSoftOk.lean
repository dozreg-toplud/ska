import lemmas.Compiler.CompSccLoopSoftFinS2
import lemmas.Compiler.TreapList

/-! # The run invariant `SoftOkS2` (README Gaps 21.22)

Every entry of `soft.gen` is a `%call` / `%tail` whose ring is the noun of its `Ring` (`SoftKR`),
from the start of a member's run (`runLCS2`, an empty `soft.gen`) to the end of `+coerce-lazy`:
`+soft-new` makes such entries (`callLS`: kind `0` / `1`, the ring `env.ring b`), `+soft-bond` and
`+soft-ask` keep `kin` and `rin`, and every other step keeps `soft.gen`.

* `SoftAll P`: every entry of `soft.gen` meets `P`.  `KeptRun env I`: an invariant that every step
  of the run keeps (`liftS` of any step, `+soft-ask`, `+soft-bond`, `+soft-new` of a `%call` /
  `%tail` through `env.ring`); it is a `KeptI` (`KeptRun.keptI`), so `+coerce-lazy` keeps it too.
  **`keptRun_soft`**: `SoftAll SoftKR` is one when every ring of `env` is a ring noun.
* `kcs_walkLazyS` .. `kcs_callLS`, **`kcs_runLCS2`**: the run keeps every `KeptRun` invariant
  (the tactic `kcs_run` closes a step made of `KCS`'s combinators).
* **`softOkS2_of`**: `SoftOkS2 env snd` when every ring of `env` is a ring noun (`RinOk`, P: every
  value of `call.cole` is one); **`finGateS2_of`**: then `FinGateS2`. -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp SkaModel.SccLoop Lazy

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- Every entry of `soft.gen` meets `P`. -/
def SoftAll (P : SoftCall → Prop) (s : GenSf Map) : Prop := ∀ o c, HoonMap.get s.soft o = some c → P c

/-- **An invariant that a `liftS` of any step and `+soft-ask` keep** (the steps of `+kern`, `+kerf`,
`+lazy-shut`, `+mede`, `+collapse-lazy-atom`; track O18). -/
structure KeptAsk (I : GenSf Map → Prop) : Prop where
  lift : ∀ {α : Type} (m : CM Map α), KCS I (liftS m)
  ask : ∀ o src ned, KCS I (softAsk o src ned : CMS Map Unit)

/-- **An invariant that every step of the run with soft calls keeps**: a `liftS` of any step, `+soft-ask`,
`+soft-bond`, and `+soft-new` of a `%call` / `%tail` through the ring of `env`. -/
structure KeptRun (env : CallEnv) (I : GenSf Map → Prop) : Prop extends KeptAsk I where
  bond : ∀ {S : Type} [HoonSet S] (nex : NextL S) (region : List Nat), KCS I (softBond nex region)
  new : ∀ o kin b ned sur pro out, (kin = 0 ∨ kin = 1) →
    KCS I (softNew o kin b (env.ring b) ned sur pro out : CMS Map Unit)
  mean : ∀ o b ned pro out aux,
    KCS I (softNew o 2 b Option.none ned NeedOrd.none pro out (some aux) : CMS Map Unit)

theorem KeptRun.keptI {env : CallEnv} {I : GenSf Map → Prop} (h : KeptRun env I) : KeptI I :=
  ⟨fun {_ m} _ => h.lift m, h.ask⟩

theorem softAll_put {P : SoftCall → Prop} {m : Map SoftCall} (h : ∀ o c, HoonMap.get m o = some c → P c)
    (o : Nat) (c : SoftCall) (hc : P c) : ∀ o' c', HoonMap.get (HoonMap.put m o c) o' = some c' → P c' := by
  intro o' c' e
  rw [HoonMap.get_put] at e
  split at e
  · cases e; exact hc
  · exact h o' c' e

/-- `liftS` keeps `soft.gen`. -/
theorem kcs_liftS_soft (P : SoftCall → Prop) {α : Type} (m : CM Map α) : KCS (SoftAll P) (liftS m) := by
  constructor
  intro s x s' h hI
  unfold liftS at h
  obtain ⟨⟨a, g1⟩, -, e⟩ := Option.map_eq_some_iff.mp h
  cases e
  exact hI

/-- **Every soft entry is a `%call` / `%tail` with a ring noun** is kept by the run, when every ring of
`env` is a ring noun. -/
theorem keptRun_soft (env : CallEnv) (hring : ∀ b, RinOk (env.ring b)) :
    KeptRun env (SoftAll (Map := Map) fun c => SoftKR c ∨ c.kin = 2) where
  lift := fun m => kcs_liftS_soft _ m
  ask := fun o src ned => by
    constructor
    intro s x s' h hI
    unfold softAsk at h
    split at h
    · cases h; exact hI
    · obtain ⟨c, hc, e⟩ := Option.map_eq_some_iff.mp h
      cases e
      exact softAll_put hI o _ (hI o c hc)
  bond := fun nex region => by
    unfold softBond
    refine KCS.bind' (kcs_liftS_soft _ _) fun l => KCS.bind' (kcs_liftS_soft _ _) fun o =>
      KCS.bind' (kcs_liftS_soft _ _) fun h => KCS.bind' (kcs_liftS_soft _ _) fun _ => ?_
    constructor
    intro s x s' e hI
    obtain ⟨c, hc, e⟩ := Option.map_eq_some_iff.mp e
    cases e
    refine softAll_put (fun o' c' e' => ?_) o _ (hI _ c hc)
    rw [HoonMap.get_del] at e'
    split at e'
    · cases e'
    · exact hI o' c' e'
  new := fun o kin b ned sur pro out hk => by
    constructor
    intro s x s' h hI
    unfold softNew at h
    cases h
    exact softAll_put hI o _ (Or.inl ⟨hk, hring b⟩)
  mean := fun o b ned pro out aux => by
    constructor
    intro s x s' h hI
    unfold softNew at h
    cases h
    exact softAll_put hI o _ (Or.inr rfl)

/-- Closes `KCS I m` for a step `m` made of the combinators of `KCS`, the `KeptRun` in scope named
`hI`, the runs of the parts `hrp`, `hrq`, `hrr`. -/
syntax "kcs_run" : tactic

set_option hygiene false in
macro_rules | `(tactic| kcs_run) => `(tactic| repeat' (first
  | exact kcs_keyBlockS hI _ _ _ _
  | exact KCS.pure' _
  | exact KCS.none'
  | exact KCS.get'
  | exact KCS.softHead' _
  | exact hI.lift _
  | exact hI.ask _ _ _
  | exact hI.bond _ _
  | exact hI.new _ _ _ _ _ _ _ (Or.inl rfl)
  | exact hI.new _ _ _ _ _ _ _ (Or.inr rfl)
  | exact hrp _ _
  | exact hrq _ _
  | exact hrr _ _
  | exact kcs_kernS hI _ _
  | exact kcs_kernS hI.toKeptAsk _ _
  | exact kcs_lazyShutS hI _ _
  | exact kcs_lazyShutS hI.toKeptAsk _ _
  | exact kcs_kerfS hI _
  | exact kcs_kerfS hI.toKeptAsk _
  | exact kcs_crashNeedS hI _ _ _
  | exact kcs_crashNeedS hI.toKeptAsk _ _ _
  | exact kcs_medeLoopS hI _ _ _
  | exact kcs_medeLoopS hI.toKeptAsk _ _ _
  | exact kcs_medeLS hI _ _ _
  | exact kcs_medeLS hI.toKeptAsk _ _ _
  | exact kcs_collapseLazyAtomLS hI _
  | exact kcs_collapseLazyAtomLS hI.toKeptAsk _
  | exact kcs_walkLazyS hI (fun _ _ => by kcs_run) _ _
  | exact kcs_walkLazyS hI.toKeptAsk (fun _ _ => by kcs_run) _ _
  | refine KCS.bind' ?_ (fun _ => ?_)
  | refine KCS.withSoft' (fun _ => ?_)
  | refine KCS.ite' _ ?_ ?_
  | split
  | dsimp only))

section ask

variable {I : GenSf Map → Prop} (hI : KeptAsk I)
include hI

mutual
theorem kcs_walkLazyS {f : Nat → Sure S → CMS Map Unit} (hf : ∀ o s, KCS I (f o s)) :
    ∀ (o : Nat) (l : Lazy S), KCS I (walkLazyS f o l)
  | o, mk s fk bd => by
    unfold walkLazyS
    exact KCS.bind' (hf o s) fun _ => KCS.ite' _ (KCS.pure' _)
      (KCS.bind' (kcs_walkForksS hf fk) fun _ => kcs_walkBondsS hf bd)

theorem kcs_walkForksS {f : Nat → Sure S → CMS Map Unit} (hf : ∀ o s, KCS I (f o s)) :
    ∀ (l : List ((Nat × Lazy S) × (Nat × Lazy S))), KCS I (walkForksS f l)
  | [] => by unfold walkForksS; exact KCS.pure' _
  | ((oy, y), (on, n)) :: rest => by
    unfold walkForksS
    exact KCS.bind' (kcs_walkLazyS hf oy y) fun _ => KCS.bind' (kcs_walkLazyS hf on n) fun _ =>
      kcs_walkForksS hf rest

theorem kcs_walkBondsS {f : Nat → Sure S → CMS Map Unit} (hf : ∀ o s, KCS I (f o s)) :
    ∀ (l : List (Nat × Lazy S)), KCS I (walkBondsS f l)
  | [] => by unfold walkBondsS; exact KCS.pure' _
  | (o, l) :: rest => by
    unfold walkBondsS
    exact KCS.bind' (kcs_walkLazyS hf o l) fun _ => kcs_walkBondsS hf rest
end

theorem kcs_kernS (o : Nat) (laz : Lazy S) : KCS I (kernS o laz : CMS Map Nat) := by
  unfold kernS; kcs_run

theorem kcs_lazyShutS (o : Nat) (laz : Lazy S) : KCS I (lazyShutS o laz : CMS Map (Lazy S)) := by
  unfold lazyShutS; kcs_run

theorem kcs_kerfS (nex : NextL S) : KCS I (kerfS nex : CMS Map (Nat × Nat)) := by
  unfold kerfS; kcs_run

theorem kcs_crashNeedS (o : Nat) (atom : Sum Nat Nat) (ned : Need) : KCS I (crashNeedS o atom ned : CMS Map Unit) := by
  unfold crashNeedS; kcs_run

theorem kcs_medeLoopS (o : Nat) : ∀ (som : Noun) (ned : Need), KCS I (medeLoopS o som ned : CMS Map Unit)
  | _, Need.none => by unfold medeLoopS; kcs_run
  | som, Need.this r => by unfold medeLoopS; kcs_run
  | Noun.atom n, Need.pair p q => by unfold medeLoopS; kcs_run
  | Noun.cell a b, Need.pair p q => by
    unfold medeLoopS
    exact KCS.bind' (kcs_medeLoopS o a p) fun _ => kcs_medeLoopS o b q
  | Noun.atom n, Need.both r h t => by unfold medeLoopS; kcs_run
  | Noun.cell a b, Need.both r h t => by
    unfold medeLoopS
    exact KCS.bind' (hI.lift _) fun _ => KCS.bind' (kcs_medeLoopS o a h) fun _ => kcs_medeLoopS o b t

theorem kcs_medeLS (th : Jmp) (som : Noun) (laz : Lazy S) : KCS I (medeLS th som laz : CMS Map Nat) := by
  unfold medeLS; kcs_run

theorem kcs_collapseGateS (r o oLaz : Nat) (sur : Sure S) : KCS I (collapseGateS r o oLaz sur : CMS Map Unit) := by
  unfold collapseGateS; kcs_run

theorem kcs_collapseLazyAtomLS (nex : NextL S) :
    KCS I (collapseLazyAtomLS nex : CMS Map (Option (Nat × Nat))) := by
  unfold collapseLazyAtomLS
  kcs_run
  all_goals exact kcs_walkLazyS hI (fun _ _ => kcs_collapseGateS hI _ _ _ _) _ _

end ask

section run

variable {env : CallEnv} {I : GenSf Map → Prop} (hI : KeptRun env I)
include hI

variable {rp rq rr : CGoalL S → List Nat → CMS Map (NextL S)}

theorem kcs_sixNextForkCS (hrp : ∀ g r, KCS I (rp g r)) (hrq : ∀ g r, KCS I (rq g r))
    (hrr : ∀ g r, KCS I (rr g r)) (cod : Bell → Option Bool) (p : Nomm) (laz : Lazy S) (th : Jmp)
    (region : List Nat) : KCS I (sixNextForkCS cod rp rq rr p laz th region) := by
  unfold sixNextForkCS; kcs_run

theorem kcs_sixNextSimpleCS (hrp : ∀ g r, KCS I (rp g r)) (hrq : ∀ g r, KCS I (rq g r))
    (hrr : ∀ g r, KCS I (rr g r)) (cod : Bell → Option Bool) (p : Nomm) (laz : Lazy S) (th : Jmp)
    (region : List Nat) : KCS I (sixNextSimpleCS cod rp rq rr p laz th region) := by
  unfold sixNextSimpleCS; kcs_run

theorem kcs_sixNextLCS (hrp : ∀ g r, KCS I (rp g r)) (hrq : ∀ g r, KCS I (rq g r))
    (hrr : ∀ g r, KCS I (rr g r)) (cod : Bell → Option Bool) (snd : Nomm → NeedOrd → Bool) (p q r : Nomm) :
    ∀ (fuel : Nat) (laz : Lazy S) (th : Jmp) (region : List Nat),
      KCS I (sixNextLCS cod snd rp rq rr p q r fuel laz th region)
  | 0, _, _, _ => by unfold sixNextLCS; exact KCS.none'
  | fuel + 1, laz, th, region => by
    unfold sixNextLCS
    have ih := kcs_sixNextLCS hrp hrq hrr cod snd p q r fuel
    have hf := kcs_sixNextForkCS hI hrp hrq hrr cod p laz th region
    have hs := kcs_sixNextSimpleCS hI hrp hrq hrr cod p laz th region
    kcs_run
    all_goals first | exact ih _ _ _ | assumption

theorem kcs_keyBlockS (b : Bell) (k : Noun) (subV : List Nat) (goal : CGoalL S) :
    KCS I (keyBlockS b k subV goal : CMS Map Nat) := by
  unfold keyBlockS; kcs_run

set_option maxHeartbeats 400000 in
theorem kcs_callLS (hrp : ∀ g r, KCS I (rp g r)) (hrq : ∀ g r, KCS I (rq g r)) (p q : Nomm)
    (info : Option (Bell × Option Noun)) (sup : Option Nomm) (goal : CGoalL S) (region : List Nat) :
    KCS I (callLS env rp rq p q info sup goal region) := by
  unfold callLS; kcs_run

/-- The runs of the parts, generalized: a failed `exact hrp _ _` on the run of another part then
does not unfold `runLCS2`. -/
theorem kcs_runLCS2 (snd : Nomm → NeedOrd → Bool) :
    ∀ (nm : Nomm) (sup : Option Nomm) (goal : CGoalL S) (region : List Nat),
      KCS I (runLCS2 env snd sup nm goal region) := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro sup goal region; simp only [runLCS2]
    have hrp : ∀ g r, KCS I (runLCS2 env snd sup p g r) := fun g r => ihp _ _ _
    have hrq : ∀ g r, KCS I (runLCS2 env snd sup q g r) := fun g r => ihq _ _ _
    generalize (runLCS2 (S := S) (Map := Map) env snd sup p) = rp at hrp ⊢
    generalize (runLCS2 (S := S) (Map := Map) env snd sup q) = rq at hrq ⊢
    kcs_run
  | n0 _ => intro sup goal region; simp only [runLCS2]; exact hI.lift _
  | n1 _ => intro sup goal region; simp only [runLCS2]; kcs_run
  | n2 p q info ihp ihq =>
    intro sup goal region; simp only [runLCS2]
    exact kcs_callLS hI (fun g r => ihp _ _ _) (fun g r => ihq _ _ _) p q info sup goal region
  | n3 p ihp =>
    intro sup goal region; simp only [runLCS2]
    have hrp : ∀ g r, KCS I (runLCS2 env snd sup p g r) := fun g r => ihp _ _ _
    generalize (runLCS2 (S := S) (Map := Map) env snd sup p) = rp at hrp ⊢
    kcs_run
  | n4 p ihp =>
    intro sup goal region; simp only [runLCS2]
    cases goal with
    | done =>
      exact KCS.bind' (hI.lift _) fun _ => KCS.bind' (hI.lift _) fun _ => KCS.bind' (hI.lift _) fun _ => ihp _ _ _
    | pick z o =>
      exact KCS.bind' (hI.lift _) fun _ => KCS.bind' (hI.lift _) fun _ => KCS.bind' (hI.lift _) fun _ => ihp _ _ _
    | next laz th =>
      refine KCS.bind' (kcs_collapseLazyAtomLS hI.toKeptAsk _) fun a => KCS.bind' ?_ fun x => ?_
      · rcases a with _ | x
        · exact KCS.bind' (hI.lift _) fun _ => KCS.ite' _ (KCS.pure' _) KCS.none'
        · exact KCS.pure' _
      · obtain ⟨pro, th'⟩ := x
        exact KCS.bind' (hI.lift _) fun _ => KCS.bind' (hI.lift _) fun _ => ihp _ _ _
  | n5 p q ihp ihq =>
    intro sup goal region; simp only [runLCS2]
    have hrp : ∀ g r, KCS I (runLCS2 env snd sup p g r) := fun g r => ihp _ _ _
    have hrq : ∀ g r, KCS I (runLCS2 env snd sup q g r) := fun g r => ihq _ _ _
    generalize (runLCS2 (S := S) (Map := Map) env snd sup p) = rp at hrp ⊢
    generalize (runLCS2 (S := S) (Map := Map) env snd sup q) = rq at hrq ⊢
    kcs_run
  | n6 p q r ihp ihq ihr =>
    intro sup goal region; simp only [runLCS2]
    have hrp : ∀ g r, KCS I (runLCS2 env snd sup p g r) := fun g r => ihp _ _ _
    have hrq : ∀ g r, KCS I (runLCS2 env snd sup q g r) := fun g r => ihq _ _ _
    have hrr : ∀ g r', KCS I (runLCS2 env snd sup r g r') := fun g r' => ihr _ _ _
    generalize (runLCS2 (S := S) (Map := Map) env snd sup p) = rp at hrp ⊢
    generalize (runLCS2 (S := S) (Map := Map) env snd sup q) = rq at hrq ⊢
    generalize (runLCS2 (S := S) (Map := Map) env snd sup r) = rr at hrr ⊢
    cases goal with
    | next laz th => exact kcs_sixNextLCS hI hrp hrq hrr _ _ _ _ _ _ _ _ _
    | _ =>
      exact KCS.bind' (hrr _ _) fun _ => KCS.bind' (hrq _ _) fun _ => KCS.bind' (hI.lift _) fun _ =>
        KCS.bind' (hI.lift _) fun _ => KCS.bind' (hI.lift _) fun _ => KCS.bind' (hI.lift _) fun _ =>
        KCS.ite' _ KCS.none' (KCS.ite' _ KCS.none' (KCS.bind' (hI.lift _) fun _ => KCS.bind' (hrp _ _) fun _ =>
        KCS.withSoft' fun _ => KCS.ite' _ (hI.lift _) (KCS.bind' (hI.lift _) fun _ =>
        KCS.bind' (kcs_lazyShutS hI.toKeptAsk _ _) fun _ => hI.lift _)))
  | n7 p q ihp ihq =>
    intro sup goal region; simp only [runLCS2]
    exact KCS.bind' (ihq _ _ _) fun _ => ihp _ _ _
  | n10 a v q ihv ihq =>
    intro sup goal region; simp only [runLCS2]
    have hrp : ∀ g r, KCS I (runLCS2 env snd sup v g r) := fun g r => ihv _ _ _
    have hrq : ∀ g r, KCS I (runLCS2 env snd sup q g r) := fun g r => ihq _ _ _
    generalize (runLCS2 (S := S) (Map := Map) env snd sup v) = rp at hrp ⊢
    generalize (runLCS2 (S := S) (Map := Map) env snd sup q) = rq at hrq ⊢
    kcs_run
  | n11s tag q body ihq =>
    intro sup goal region; simp only [runLCS2]
    refine KCS.ite' _ (ihq _ _ _) ?_
    exact KCS.bind' (hI.lift _) fun _ => KCS.bind' (hI.lift _) fun _ => KCS.bind' (hI.lift _) fun _ =>
      KCS.bind' (ihq _ _ _) fun _ => KCS.bind' (hI.lift _) fun _ => KCS.bind' (hI.lift _) fun _ => KCS.pure' _
  | n11d tag h q body ihh ihq =>
    intro sup goal region; simp only [runLCS2]
    refine KCS.ite' _ ?_ ?_
    · refine KCS.bind' (ihq _ _ _) fun nexFol => KCS.ite' _ (KCS.pure' _) ?_
      exact KCS.bind' (hI.lift _) fun _ => KCS.bind' (ihh _ _ _) fun _ => hI.lift _
    · exact KCS.bind' (hI.lift _) fun _ => KCS.bind' (hI.lift _) fun _ => KCS.bind' (hI.lift _) fun _ =>
        KCS.bind' (hI.lift _) fun _ => KCS.bind' (ihq _ _ _) fun _ => KCS.bind' (hI.lift _) fun _ =>
        KCS.bind' (hI.lift _) fun _ => KCS.bind' (ihh _ _ _) fun _ => hI.lift _
  | mean p b q body k ihp ihq =>
    intro sup goal region; simp only [runLCS2]
    split
    · exact KCS.none'
    · exact KCS.bind' (hI.lift _) fun _ => KCS.bind' (hI.lift _) fun _ => KCS.bind' (hI.lift _) fun _ =>
        KCS.bind' (hI.lift _) fun _ => KCS.bind' (ihq _ _ _) fun _ => KCS.bind' (hI.lift _) fun _ =>
        KCS.bind' (hI.lift _) fun _ =>
        KCS.bind' (KCS.ite' _ (KCS.pure' _) (KCS.bind' (hI.mean _ _ _ _ _ _) fun _ => hI.bond _ _)) fun _ =>
        KCS.bind' (ihp _ _ _) fun _ => hI.lift _
  | n12 p q ihp ihq =>
    intro sup goal region; simp only [runLCS2]
    refine KCS.bind' (hI.lift _) fun _ => KCS.bind' (kcs_kerfS hI.toKeptAsk _) fun x => ?_
    obtain ⟨out, pro⟩ := x
    exact KCS.bind' (hI.lift _) fun _ => KCS.bind' (hI.lift _) fun _ => KCS.bind' (hI.lift _) fun _ =>
      KCS.bind' (ihq _ _ _) fun _ => KCS.bind' (hI.lift _) fun _ => KCS.bind' (ihp _ _ _) fun _ => hI.lift _

end run

/-! ## `SoftOkS2` -/

theorem softAll_ofGen (P : SoftCall → Prop) (g : Gen Map) : SoftAll P (GenSf.ofGen g) := by
  intro o c e
  simp [GenSf.ofGen, HoonMap.get_empty] at e

/-- **`SoftOkS2` from the rings of `env`**: the run from an empty `soft.gen` and `+coerce-lazy` keep
`SoftAll SoftKR` (`kcs_runLCS2`, `kcs_coerceLazyLS` at `keptRun_soft`), so every entry left is `SeOk`. -/
theorem softOkS2_of (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (hring : ∀ b, RinOk (env.ring b)) :
    SoftOkS2 env snd := by
  intro nm nex g1 hrun ord nedF g2 halloc less u st hco p hp
  have hK := keptRun_soft (Map := TreapMap mugF) env hring
  have h1 : SoftAll (fun c => SoftKR c ∨ c.kin = 2) g1 :=
    (kcs_runLCS2 hK snd nm Option.none CGoalL.done []).keep _ _ _ hrun (softAll_ofGen _ gen0)
  have h2 : SoftAll (fun c => SoftKR c ∨ c.kin = 2) st :=
    (kcs_coerceLazyLS hK.keptI nedF less nex.th.there nex.laz).keep ⟨g2, g1.soft⟩ u st hco h1
  exact h2 p.1 p.2 ((TreapMap.mem_tap st.soft p.1 p.2).1 hp)

/-- **`FinGateS2` from the rings of `env`** (`softOkS2_of`, `finGateS2`), on `~` and (`pes`) on a
pessimized need of the door's bell. -/
theorem finGateS2_of (env : CallEnv) (snd : Nomm → NeedOrd → Bool) {ctx : Noun} (h7 : slot? 7 ctx = some compK)
    (hring : ∀ b, RinOk (env.ring b)) (pes : Option (Bell × NeedOrd) := Option.none)
    (hps : ∀ b np, pes = some (b, np) → slot? 223 ctx = some b.toNoun ∧ ColeIs ctx b (env.ring b) := by
      intro b np h; cases h) : FinGateS2 env snd ctx pes :=
  finGateS2 env snd h7 (softOkS2_of env snd hring) pes fun b np h => ⟨(hps b np h).1, (hps b np h).2, hring b⟩

/-- **`FinGateS2` in the door of a member, from `call.cole`** (track I11: cut out of
`csi_gate_ranked_soft2F` and `calleeCompiled_oneS`, which had it inline): in the door `memDCtx` of
the bell `bl`, on `~` or on a pessimized need of `bl`, when the rings of `env` are ring nouns and
the entries of `call.cole` (axis 190 of `[jets calls]`). -/
theorem finGateS2_cole (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (hring : ∀ b, RinOk (env.ring b))
    {JETS CALLS COLE : Noun} (hcs : slot? 190 (C JETS CALLS) = some COLE)
    (hcole : ∀ b : Bell, getF mugF b.toNoun COLE = some (unitNoun id (env.ring b)))
    (SCC CODE JH ML : Noun) (bl : Bell) (pes : Option NeedOrd) :
    FinGateS2 env snd (memDCtx SCC (C CODE (C JETS CALLS)) JH ML (A 0) bl.toNoun) (pes.map fun np => (bl, np)) :=
  finGateS2_of env snd rfl hring (pes.map fun np => (bl, np)) fun b np h => by
    have hbl : b = bl := by
      cases pes with
      | none => cases h
      | some np' => simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h; exact h.1.symm
    subst hbl
    have hc6 : slot? 6846 (memDCtx SCC (C CODE (C JETS CALLS)) JH ML (A 0) b.toNoun) = some COLE := by
      have h0 := hcs
      simp only [nock_exec] at h0
      simp only [memDCtx, nock_exec]
      exact h0
    exact ⟨by simp only [memDCtx, nock_exec], ⟨COLE, hc6, hcole b⟩⟩

end Compiler
end Formalization
