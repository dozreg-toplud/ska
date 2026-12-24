import lemmas.Link.GrowSf
import lemmas.Link.GrowSfK
import lemmas.Link.Drv.RunForm
import lemmas.Link.Drv.NeedRead
import lemmas.Link.Drv.GrowK
import lemmas.Run.Model.Ska.SoundFar

/-!
# Support facts for the case `%mean` and for the direct call of `%2` of the trap of `+run` (track CAS C)

The second half (section `CallRead`, the tactic `l2_growC`) is shared with track CAS A: the model side of the
direct call of `%2` at `mono` `|` behind the drop test, by the kind of the key.

* `soundFar_none`: `+sound-far` at the need `[%none ~]` says `&` at every nomm (Hoon: the first branch of the
  arm; model `sfAt`, first pattern).  At a `%mean` with a constant the need of the trap's arm is `[%none ~]`
  (Hoon 4314), so the test `(sound p.nomm b-ned)` of Hoon 4337 is `&` there and the branch with `+soft-new` and
  `+soft-bond` is not taken: the case `..$@Rmeank` has ONE branch.
* `armGrow_meanRead`: the model of `$` at a `%mean` with NO constant, at `mono` `|` (`runLCS2`), in the growing
  form: under every environment the conclusion of the case speaks of, `+mean-konst` gives no constant (the field
  `konst` is that of the driving environment `e0`: `RunLawsM.konst`), so the model is the read of the need of the
  trap's arm bound to the rest of the branch (track DRV's `runLCS2_meanRead`, lemmas/Link/Drv/NeedRead.lean).  The
  case opens its model with this before the composition (key `cache.unfold`): the front part of the first bind is
  then the read `fun s => ((env e).need b).map fun v => (v, s)`, the piece that the leaf `hcn` (the link of
  `+callee-need`) leaves in the context, with the monotony `RunLaws.monoNeed`.
  The test `(sound p.nomm b-ned)` (Hoon 4337) is written right behind the read, the rest of the branch under each
  of its values without an inner `if`: the composition splits it once, at the need the read returned, and then
  meets plain binds (`+soft-new` and `+soft-bond` as two binds of the `|` branch).
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp

/-- **`+sound-far` at the need `%none` is `&`**, at every nomm and depth 3 (the depth of `+sound`). -/
theorem soundFar_none (cod : Bell → Option Nomm) (p : Nomm) : soundFar cod 3 p NeedOrd.none = some true := by
  show sfAt cod 3 (soundFar cod 2) p NeedOrd.none = some true
  cases p <;> simp [sfAt]

/-- `+sound` at the need `%none`. -/
theorem sndOf_none (cod : Bell → Option Nomm) (p : Nomm) : sndOf cod p NeedOrd.none = true := by
  simp [sndOf, soundFar_none]

section MeanRead

variable {ε κ ι : Type} {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map] {S : Type} [HoonSet S]

/-- **`%mean` with no constant at `mono` `|`, as the read of the need bound to the rest, in the growing form.**
The test `(sound p.nomm b-ned)` (Hoon 4337) stands right behind the read, with the rest of the branch written out
under each of its values: a case settles it once, by the need that the read returned. -/
theorem armGrow_meanRead {Le : ε → ε → Prop} {R : κ → List ι → κ → Prop} {P : κ → Prop} {E : κ → ε}
    {B : List ι → κ → ε → Prop} (L : GrowLaws Le R E B) {env : ε → CallEnv} {e0 : ε}
    (W : RunLawsM Le P E env e0) {c : κ} (hP : P c) {snd : Nomm → NeedOrd → Bool} {sup : Option Nomm} {p : Nomm}
    {b : Bell} {q : Nomm} {body : Noun} {k : Option Noun} {goal : CGoalL S} {region : List Nat}
    (hk0 : (env e0).konst b = Option.none) {g : GenSf Map} {r : NextL S × GenSf Map} {run : κ → Prop}
    (h : ArmGrow R P E B (fun e =>
      ((fun s => ((env e).need b).map fun v => (v, s) : CMS Map NeedOrd) >>= fun bNed =>
        if snd p bNed then do
          let subNed ← liftS (needOrdAllocRegs bNed)
          let nex ← liftS (simpleNextL goal)
          let nex ← liftS (pastIfL snd nex q region)
          let epil ← liftS (emit ⟨[], [Pole.hme b (flattenNeed subNed) body], Termin.hop nex.th⟩)
          let nexFol1 ← runLCS2 (env e) snd sup q (CGoalL.next nex.laz (jmp0 epil)) region
          let nexFol2 ← liftS (lazyBound nexFol1 region)
          let prol ← liftS (emit ⟨[], [Pole.hmp b (flattenNeed subNed) body], Termin.hop nexFol2.th⟩)
          let nexTrap ← runLCS2 (env e) snd sup p (CGoalL.next (Lazy.ofSure ⟨subNed, HoonSet.empty⟩) (jmp0 prol)) region
          copyLS nexTrap nexFol2.laz
        else do
          let subNed ← liftS (needOrdAllocRegs bNed)
          let nex ← liftS (simpleNextL goal)
          let nex ← liftS (pastIfL snd nex q region)
          let epil ← liftS (emit ⟨[], [Pole.hme b (flattenNeed subNed) body], Termin.hop nex.th⟩)
          let nexFol1 ← runLCS2 (env e) snd sup q (CGoalL.next nex.laz (jmp0 epil)) region
          let nexFol2 ← liftS (lazyBound nexFol1 region)
          let prol ← liftS (emit ⟨[], [Pole.hmp b (flattenNeed subNed) body], Termin.hop nexFol2.th⟩)
          softNew prol 2 b Option.none subNed NeedOrd.none 0 nexFol2.th.there (some (epil, body))
          let nexArg ← softBond (⟨Lazy.ofSure ⟨subNed, HoonSet.empty⟩, jmp0 prol⟩ : NextL S) region
          let nexTrap ← runLCS2 (env e) snd sup p (CGoalL.next nexArg.laz nexArg.th) region
          copyLS nexTrap nexFol2.laz)) g c r run) :
    ArmGrow R P E B (fun e => runLCS2 (Map := Map) (env e) snd sup (Nomm.mean p b q body k) goal region) g c r run :=
  armGrow_congr L h (fun e hl => by
    rw [runLCS2_meanRead (env e) snd sup p b q body k goal region
      (by show (env e).konst b = Option.none; rw [W.konst hP hl]; exact hk0)]
    exact congrFun (bind_congr (fun bNed => by cases hsn : snd p bNed <;> simp [hsn])) g)

end MeanRead

/-! ## The direct call of `%2` at `mono` `|` (Hoon 3982 to 4107), shared by tracks CAS A and CAS C -/

section CallRead

open Formalization.SkaModel.Total (SLe)

variable {ε κ ι σ α β : Type} {Map : Type → Type} [HoonMap Map] {S : Type} [HoonSet S]

/-- A test in the front part of a bind goes over the bind (the composition splits a test that stands first). -/
theorem ite_bindS {m : Type → Type} [Monad m] {α β : Type} (c : Prop) [Decidable c] (a b : m α) (k : α → m β) :
    (if c then a else b) >>= k = if c then a >>= k else b >>= k := by
  split <;> rfl

/-- `(~(has by soft.gen) o)` where it is `&`: the step of the model is the `&` branch. -/
theorem withSoft_pos {α : Type} {o : Nat} {A B : CMS Map α} {s : GenSf Map} {r : α × GenSf Map}
    (h : s.isSoft o = true) (he : A s = some r) : withSoft (fun sf => if sf o then A else B) s = some r := by
  show (if s.isSoft o = true then A else B) s = some r
  rw [if_pos h]; exact he

/-- `(~(has by soft.gen) o)` where it is `|`: the step of the model is the `|` branch. -/
theorem withSoft_neg {α : Type} {o : Nat} {A B : CMS Map α} {s : GenSf Map} {r : α × GenSf Map}
    (h : s.isSoft o = false) (he : B s = some r) : withSoft (fun sf => if sf o then A else B) s = some r := by
  show (if s.isSoft o = true then A else B) s = some r
  rw [if_neg (by rw [h]; exact Bool.false_ne_true)]; exact he

/-- The block that `+soft-new` has just entered is soft. -/
theorem isSoft_put (s : GenSf Map) (o : Nat) (v : SoftCall) :
    GenSf.isSoft ({ s with soft := HoonMap.put s.soft o v } : GenSf Map) o = true := by
  simp [GenSf.isSoft, HoonMap.get_put]

/-- **The environment behind the read of a callee's need**: `c1` is the cache at which the piece of the leaf
`hcn` stands (`hG`: the read returned at its environment), `h0` the branch the model took at `e0`.  Under every
environment above `E c1` the sure need of the callee and the test `sof` at the callee are those of `e0`
(`RunLaws.sure`, `RunLaws.sof`): a part `M` that reads them is the part `M'` with those of `e0` (`heq`, closed by
rewriting with the two facts).  At the cache of the entry this does not hold: the composition takes this step
right behind the bind of the read (`l2_growC`). -/
theorem armGrow_sureAt {Le : ε → ε → Prop} {R : κ → List ι → κ → Prop} {P : κ → Prop} {E : κ → ε}
    {B : List ι → κ → ε → Prop} (L : GrowLaws Le R E B) {env : ε → CallEnv} {e0 : ε}
    (W : RunLaws Le P E env e0) {c1 : κ} {b : Bell} {nd : NeedOrd} {g0 g1 : σ} {Bx : ε → Prop}
    (hG : Grow (readM fun e => (env e).need b) g0 (E c1) Bx (nd, g1)) (hP : P c1)
    (h0 : (env e0).need b = some nd) {M M' : ε → StateT σ Option α} {g : σ} {r : α × σ} {run : κ → Prop}
    (heq : ∀ e, (env e).sure b = (env e0).sure b →
      (∀ m p q nd', (env e).sof m p q b nd' = (env e0).sof m p q b nd') → M e = M' e)
    (h : ArmGrow R P E B M' g c1 r run) : ArmGrow R P E B M g c1 r run := by
  have h1 : (env (E c1)).need b = some nd := by
    have h' : ((env (E c1)).need b).map (fun v => (v, g0)) = some (nd, g1) := hG.1
    cases hn : (env (E c1)).need b with
    | none => rw [hn] at h'; cases h'
    | some v => rw [hn] at h'; cases h'; rfl
  exact armGrow_congr L h (fun e hl => by
    rw [heq e (W.sure hP h1 h0 hl) (fun m p q nd' => W.sof hP h1 h0 hl m p q nd')])

/-- **The tie `hsur` at the piece of the read**: the link of `+callee-sure` gives the sure need at the cache `c1`
behind the read (`X c1 b`, the trap's `calleeSureX`); with the piece of the leaf `hcn` it is the model's
`(env e0).sure b`.  An `alts` step of a case: `rw [sure_of_piece hsur (by assumption) (by assumption) (by assumption)]`. -/
theorem sure_of_piece {P : κ → Prop} {E : κ → ε} {env : ε → CallEnv} {e0 : ε} {X : κ → Bell → NeedOrd}
    (hsur : ∀ (c1 : κ) (b : Bell) (nd : NeedOrd), P c1 → (env (E c1)).need b = some nd →
      (env e0).need b = some nd → X c1 b = (env e0).sure b)
    {c1 : κ} {b : Bell} {nd : NeedOrd} {g0 g1 : σ} {Bx : ε → Prop}
    (hG : Grow (readM fun e => (env e).need b) g0 (E c1) Bx (nd, g1)) (hP : P c1)
    (h0 : (env e0).need b = some nd) : X c1 b = (env e0).sure b := by
  refine hsur c1 b nd hP ?_ h0
  have h' : ((env (E c1)).need b).map (fun v => (v, g0)) = some (nd, g1) := hG.1
  cases hn : (env (E c1)).need b with
  | none => rw [hn] at h'; cases h'
  | some v => rw [hn] at h'; cases h'; rfl

variable [HoonMapKeys Map]

/-- **The direct call with an ATOM key, behind the drop test, as a read of the callee's need bound to the rest**
(the twin of track DRV's `callLS_needRead`: `memoNeed` at an atom key is the need read). -/
theorem callLS_needReadAtom (env : CallEnv) (rp rq : CGoalL S → List Nat → CMS Map (NextL S)) (p q : Nomm)
    (b : Bell) (a : Nat) (sup : Option Nomm) (goal : CGoalL S) (region : List Nat)
    (hd : ∀ laz th, goal = CGoalL.next laz th → (env.pure b && Lazy.noneEquivalentL laz) = false) :
    callLS env rp rq p q (some (b, some (Noun.atom a))) sup goal region =
      ((fun s => (env.need b).map fun v => (v, s) : CMS Map NeedOrd) >>= fun bNed => do
        let subNed ← liftS (needOrdAllocRegs bNed)
        let callBlock ← keyBlockS env (env.sof (made p sup) p q b bNed) b (Noun.atom a) subNed goal
        let nexArg0 : NextL S := ⟨Lazy.ofSure ⟨subNed, HoonSet.empty⟩, jmp0 callBlock⟩
        let nexArg ← withSoft fun sf => if sf callBlock then softBond nexArg0 region else pure nexArg0
        let nexFol ← (if safeFolFol q then pure ⟨Lazy.ofSure Sure.bunt, nexArg.th⟩
          else rq (CGoalL.next (Lazy.ofSure Sure.bunt) nexArg.th) region : CMS Map (NextL S))
        let nexFol ← liftS (pastL env.cod nexFol p region)
        let nexSub ← rp (CGoalL.next nexArg.laz nexFol.th) region
        copyLS nexSub nexFol.laz) := by
  unfold callLS
  cases goal with
  | next laz th =>
    simp only [hd laz th rfl, Bool.false_eq_true, if_false, memoNeed]
    cases hn : env.need b with
    | none => rw [read_none_bind]
    | some v => rw [read_some_bind]
  | done =>
    simp only [memoNeed]
    cases hn : env.need b with
    | none => rw [read_none_bind]
    | some v => rw [read_some_bind]
  | pick z o =>
    simp only [memoNeed]
    cases hn : env.need b with
    | none => rw [read_none_bind]
    | some v => rw [read_some_bind]

/-- **The direct call with a CELL key, behind the drop test**: no need is read, `b-ned` is `this` (Hoon 4003). -/
theorem callLS_cell (env : CallEnv) (rp rq : CGoalL S → List Nat → CMS Map (NextL S)) (p q : Nomm)
    (b : Bell) (k1 k2 : Noun) (sup : Option Nomm) (goal : CGoalL S) (region : List Nat)
    (hd : ∀ laz th, goal = CGoalL.next laz th → (env.pure b && Lazy.noneEquivalentL laz) = false) :
    callLS env rp rq p q (some (b, some (Noun.cell k1 k2))) sup goal region = (do
        let subNed ← liftS (needOrdAllocRegs NeedOrd.this)
        let callBlock ← keyBlockS env (env.sof (made p sup) p q b NeedOrd.this) b (Noun.cell k1 k2) subNed goal
        let nexArg0 : NextL S := ⟨Lazy.ofSure ⟨subNed, HoonSet.empty⟩, jmp0 callBlock⟩
        let nexArg ← withSoft fun sf => if sf callBlock then softBond nexArg0 region else pure nexArg0
        let nexFol ← (if safeFolFol q then pure ⟨Lazy.ofSure Sure.bunt, nexArg.th⟩
          else rq (CGoalL.next (Lazy.ofSure Sure.bunt) nexArg.th) region : CMS Map (NextL S))
        let nexFol ← liftS (pastL env.cod nexFol p region)
        let nexSub ← rp (CGoalL.next nexArg.laz nexFol.th) region
        copyLS nexSub nexFol.laz) := by
  unfold callLS
  cases goal with
  | next laz th => simp only [hd laz th rfl, Bool.false_eq_true, if_false, memoNeed]
  | done => simp only [memoNeed]
  | pick z o => simp only [memoNeed]

variable {Le : ε → ε → Prop} {R : κ → List ι → κ → Prop} {P : κ → Prop} {E : κ → ε} {B : List ι → κ → ε → Prop}

/-- **The direct call with NO key at `mono` `|`, behind the drop test, in the growing form**: the read of the
callee's need bound to the rest of the branch (track DRV's `callLS_needRead`), for ANY goal (`hd` is void at
`%done` and `%pick`).  The ring of the callee and the table of `+past` are those of the driving environment `e0`
(`RunLawsM.ring`, `.cod`, `.pure`); the sure need and the test `sof` are still read at `env e`: they are those of
`e0` only behind the read (`armGrow_sureAt`, taken by `l2_growC`).  Key `cache.unfold` of a case:
`refine Formalization.Link.armGrow_callRead L W.toM hP hd ?_`. -/
theorem armGrow_callRead (L : GrowLaws Le R E B) {env : ε → CallEnv} {e0 : ε} (W : RunLawsM Le P E env e0) {c : κ}
    (hP : P c) {snd : Nomm → NeedOrd → Bool} {sup : Option Nomm} {p q : Nomm} {b : Bell} {goal : CGoalL S}
    {region : List Nat}
    (hd : ∀ laz th, goal = CGoalL.next laz th → ((env e0).pure b && Lazy.noneEquivalentL laz) = false)
    {g : GenSf Map} {r : NextL S × GenSf Map} {run : κ → Prop}
    (h : ArmGrow R P E B (fun e =>
      ((fun s => ((env e).need b).map fun v => (v, s) : CMS Map NeedOrd) >>= fun bNed => do
        let subNed ← liftS (needOrdAllocRegs bNed)
        let callBlock ← (match (generalizing := false) goal with
          | CGoalL.done => do
              let o ← liftS (emit ⟨[], [], jumpOpR b ((env e0).ring b) Option.none (flattenNeed subNed)⟩)
              if (env e).sof (made p sup) p q b bNed then
                softNew o 1 b ((env e0).ring b) subNed ((env e).sure b) 0 0
              pure o
          | g => do
              let nex ← liftS (simpleNextL g)
              let (out, pro) ← kerfS nex
              let o ← liftS (emit ⟨[], [callOpR b ((env e0).ring b) Option.none Option.none (flattenNeed subNed) pro],
                Termin.hop (jmp0 out)⟩)
              if (env e).sof (made p sup) p q b bNed then
                softNew o 0 b ((env e0).ring b) subNed ((env e).sure b) pro out
              pure o : CMS Map Nat)
        let nexArg0 : NextL S := ⟨Lazy.ofSure ⟨subNed, HoonSet.empty⟩, jmp0 callBlock⟩
        let nexArg ← withSoft fun sf => if sf callBlock then softBond nexArg0 region else pure nexArg0
        let nexFol ← (if safeFolFol q then pure ⟨Lazy.ofSure Sure.bunt, nexArg.th⟩
          else runLCS2 (env e) snd sup q (CGoalL.next (Lazy.ofSure Sure.bunt) nexArg.th) region : CMS Map (NextL S))
        let nexFol ← liftS (pastL (env e0).cod nexFol p region)
        let nexSub ← runLCS2 (env e) snd sup p (CGoalL.next nexArg.laz nexFol.th) region
        copyLS nexSub nexFol.laz)) g c r run) :
    ArmGrow R P E B (fun e => runLCS2 (Map := Map) (env e) snd sup (Nomm.n2 p q (some (b, Option.none))) goal region)
      g c r run :=
  armGrow_congr L h (fun e hl => by
    have hd' : ∀ laz th, goal = CGoalL.next laz th → ((env e).pure b && Lazy.noneEquivalentL laz) = false := by
      intro laz th hg; rw [W.pure hP hl]; exact hd laz th hg
    rw [runLCS2, callLS_needRead (env e) _ _ p q b sup goal region hd', W.ring hP hl, W.cod hP hl]
    cases goal <;> rfl)

/-- **The direct call with an ATOM key at `mono` `|`, behind the drop test, in the growing form** (the block of
the call is `keyBlockS`, written out; `%cam` has no ring, the entry of `+soft-new` has it). -/
theorem armGrow_callReadAtom (L : GrowLaws Le R E B) {env : ε → CallEnv} {e0 : ε} (W : RunLawsM Le P E env e0)
    {c : κ} (hP : P c) {snd : Nomm → NeedOrd → Bool} {sup : Option Nomm} {p q : Nomm} {b : Bell} {a : Nat}
    {goal : CGoalL S} {region : List Nat}
    (hd : ∀ laz th, goal = CGoalL.next laz th → ((env e0).pure b && Lazy.noneEquivalentL laz) = false)
    {g : GenSf Map} {r : NextL S × GenSf Map} {run : κ → Prop}
    (h : ArmGrow R P E B (fun e =>
      ((fun s => ((env e).need b).map fun v => (v, s) : CMS Map NeedOrd) >>= fun bNed => do
        let subNed ← liftS (needOrdAllocRegs bNed)
        let callBlock ← (do
          let nex ← liftS (simpleNextL goal)
          let (out, pro) ← kerfS nex
          let o ← liftS (emit ⟨[], [callOp b (some (Noun.atom a)) Option.none (flattenNeed subNed) pro],
            Termin.hop (jmp0 out)⟩)
          if (env e).sof (made p sup) p q b bNed then
            softNew o 0 b ((env e0).ring b) subNed ((env e).sure b) pro out Option.none (some (Noun.atom a))
          pure o : CMS Map Nat)
        let nexArg0 : NextL S := ⟨Lazy.ofSure ⟨subNed, HoonSet.empty⟩, jmp0 callBlock⟩
        let nexArg ← withSoft fun sf => if sf callBlock then softBond nexArg0 region else pure nexArg0
        let nexFol ← (if safeFolFol q then pure ⟨Lazy.ofSure Sure.bunt, nexArg.th⟩
          else runLCS2 (env e) snd sup q (CGoalL.next (Lazy.ofSure Sure.bunt) nexArg.th) region : CMS Map (NextL S))
        let nexFol ← liftS (pastL (env e0).cod nexFol p region)
        let nexSub ← runLCS2 (env e) snd sup p (CGoalL.next nexArg.laz nexFol.th) region
        copyLS nexSub nexFol.laz)) g c r run) :
    ArmGrow R P E B (fun e => runLCS2 (Map := Map) (env e) snd sup (Nomm.n2 p q (some (b, some (Noun.atom a)))) goal
      region) g c r run :=
  armGrow_congr L h (fun e hl => by
    rw [runLCS2, callLS_needReadAtom (env e) _ _ p q b a sup goal region
      (by intro laz th hg; rw [W.pure hP hl]; exact hd laz th hg)]
    simp only [keyBlockS]
    rw [W.ring hP hl, W.cod hP hl] <;> rfl)

/-- **The direct call with a CELL key at `mono` `|`, behind the drop test, in the growing form**: no need is
read (`b-ned` is `this`), and the test `sof` is `|` at the need `this` under every environment in play
(`RunLaws.sofThis`, `CallAgree.sofThis`): the block of the call has no `+soft-new`.  `keyBlockS` at `false`
stays folded: a case opens it (`simp only [keyBlockS, Bool.false_eq_true, ↓reduceIte, ..]`). -/
theorem armGrow_callCell (L : GrowLaws Le R E B) {env : ε → CallEnv} {e0 : ε} (W : RunLaws Le P E env e0)
    {c : κ} (hP : P c) {snd : Nomm → NeedOrd → Bool} {sup : Option Nomm} {p q : Nomm} {b : Bell} {k1 k2 : Noun}
    {goal : CGoalL S} {region : List Nat}
    (hd : ∀ laz th, goal = CGoalL.next laz th → ((env e0).pure b && Lazy.noneEquivalentL laz) = false)
    {g : GenSf Map} {r : NextL S × GenSf Map} {run : κ → Prop}
    (h : ArmGrow R P E B (fun e => (do
        let subNed ← liftS (needOrdAllocRegs NeedOrd.this)
        let callBlock ← keyBlockS (env e) false b (Noun.cell k1 k2) subNed goal
        let nexArg0 : NextL S := ⟨Lazy.ofSure ⟨subNed, HoonSet.empty⟩, jmp0 callBlock⟩
        let nexArg ← withSoft fun sf => if sf callBlock then softBond nexArg0 region else pure nexArg0
        let nexFol ← (if safeFolFol q then pure ⟨Lazy.ofSure Sure.bunt, nexArg.th⟩
          else runLCS2 (env e) snd sup q (CGoalL.next (Lazy.ofSure Sure.bunt) nexArg.th) region : CMS Map (NextL S))
        let nexFol ← liftS (pastL (env e0).cod nexFol p region)
        let nexSub ← runLCS2 (env e) snd sup p (CGoalL.next nexArg.laz nexFol.th) region
        copyLS nexSub nexFol.laz : CMS Map (NextL S))) g c r run) :
    ArmGrow R P E B (fun e => runLCS2 (Map := Map) (env e) snd sup (Nomm.n2 p q (some (b, some (Noun.cell k1 k2))))
      goal region) g c r run :=
  armGrow_congr L h (fun e hl => by
    rw [runLCS2, callLS_cell (env e) _ _ p q b k1 k2 sup goal region
      (by intro laz th hg; rw [W.pure hP hl]; exact hd laz th hg),
      W.sofThis hP hl, (W.drv c hP).sofThis, W.cod hP hl] <;> rfl)

end CallRead

open Lean Elab Tactic Meta in
/-- **The model's test `(~(has by soft.gen) o)` opened by the case of the loop**: the loop has split the run at the
Nock's test (`l2_split_sym`: the case is `l2c` or `l2s`, `HoonMap.get soft o = none`, `(HoonMap.get soft o).isSome = true`
or a negation), and the model's piece
`withSoft (fun sf => if sf o then softBond .. else pure ..) s = some r` still holds both branches, so the link of
`+soft-bond` (or the next callee) finds no hypothesis.  This step takes the branch of the case in every hypothesis
that holds `withSoft`, and only there.  It fails where there is no case hypothesis or no such hypothesis. -/
elab "l2_softOpen" : tactic => withMainContext do
  let lctx ← getLCtx
  let cs := [`l2c, `l2s].filter fun n => (lctx.findFromUserName? n).isSome
  if cs.isEmpty then throwError "l2_softOpen: no case hypothesis `l2c` or `l2s`"
  let mut hs : Array Term := #[]
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if (ty.find? fun e => e.isConstOf ``withSoft).isSome then hs := hs.push (← Term.exprToSyntax d.toExpr)
  if hs.isEmpty then throwError "l2_softOpen: no hypothesis holds `withSoft`"
  let ids : Array Term := (cs.map fun n => (mkIdent n : Term)).toArray
  evalTactic (← `(tactic| ((simp only [withSoft, GenSf.isSoft, Option.isSome_iff_ne_none, ne_eq, $[$ids:term],*, Option.isSome_none, Option.isSome_some, not_true_eq_false, not_false_eq_true, Bool.false_eq_true, ↓reduceIte, StateT.pure, pure, Option.some.injEq, Prod.mk.injEq] at $hs*) <;> (try l2_hyps))))

open Lean Elab Tactic Meta in
/-- **A test of the model opened by the case of the loop** (`l2_softOpen` for any test).  The loop has split the run
at a test of the Nock (`l2_split_sym`: the case hypothesis is `l2c`, and `l2s` where the test is an equation), and a
piece of the model `(if c then A else B) s = some r` still holds both branches: the link of the next callee finds no
hypothesis.  This step takes the branch of the case in every hypothesis that is no `∀` and holds an `if` or
`withSoft`, then `l2_hyps`.  It fails where there is no case hypothesis, and where nothing moves. -/
elab "l2_caseOpen" : tactic => withMainContext do
  let lctx ← getLCtx
  let cs := [`l2c, `l2s].filter fun n => (lctx.findFromUserName? n).isSome
  if cs.isEmpty then throwError "l2_caseOpen: no case hypothesis `l2c` or `l2s`"
  let mut hs : Array Term := #[]
  for d in lctx do
    if d.isImplementationDetail then continue
    if cs.contains d.userName then continue
    let ty ← instantiateMVars d.type
    if ty.isForall then continue
    unless ← isProp ty do continue
    if (ty.find? fun e => e.isConstOf ``withSoft || e.isConstOf ``ite).isSome then
      hs := hs.push (← Term.exprToSyntax d.toExpr)
  if hs.isEmpty then throwError "l2_caseOpen: no hypothesis holds a test"
  let ids : Array Term := (cs.map fun n => (mkIdent n : Term)).toArray
  evalTactic (← `(tactic| ((simp only [withSoft, GenSf.isSoft, Option.isSome_iff_ne_none, ne_eq, $[$ids:term],*, Option.isSome_none, Option.isSome_some, not_true_eq_false, not_false_eq_true, Bool.false_eq_true, ↓reduceIte, StateT.pure, pure, Option.some.injEq, Prod.mk.injEq] at $hs*) <;> (try l2_hyps))))

/-- Two branches of a test that are both values are one value (the Nock's `?&`, `?|` over flags: the paths
rejoin at once, the run goes on ONCE). -/
theorem ite_zero (c : Prop) [Decidable c] (a b : Noun) :
    (if c then some (Tone.zero a) else some (Tone.zero b)) = some (Tone.zero (if c then a else b)) := by
  by_cases h : c <;> simp [h]

/-- **The test `sof` of a direct call** (Hoon 4020 to 4026) from the four answers the Nock may ask for: `+sound`,
`+need-soft`, `+hinted` at `p`, `+hinted` at `q`.  A name that no simp set opens: the loop decides the test
`=?  gen  sof` by a case on it, not on the four. -/
def sofB (s n x y : Bool) : Bool := !s && (n || (x || y))

open Lean Elab Tactic Meta in
/-- **A `match` on a test, as the test of two matches**: `match (if c then a else b) with ..` anywhere in the goal
(the `%6` of the Nock on a flag that is not decided, `flag v` with `v` a variable) becomes `if c then (match a with
..) else (match b with ..)` (`apply_ite`).  The loop's `simp` then evaluates both branches in the one goal; where
both end in a value, `ite_zero` makes them one value and the run goes on once.  Where a branch needs a fact of its
case (a callee's equation), the loop stands and `l2_split_sym` splits there, as before. -/
elab "l2_iteMatch" : tactic => withMainContext do
  let goal ← getMainGoal
  let t ← instantiateMVars (← goal.getType)
  let env ← getEnv
  let isHit (e : Expr) : Bool :=
    !e.hasLooseBVars && (match isMatcherAppCore? env e with
      | some info => info.numDiscrs == 1 && e.getAppNumArgs ≥ info.arity &&
          (e.getArg! info.getFirstDiscrPos).consumeMData.isAppOfArity ``ite 5
      | none => false)
  let some e := t.find? isHit | throwError "l2_iteMatch: no `match` on a test in the goal"
  let some info := isMatcherAppCore? env e | throwError "l2_iteMatch: no matcher"
  let pos := info.getFirstDiscrPos
  let args := e.getAppArgs
  let d := args[pos]!.consumeMData
  let dty ← inferType d
  let f ← withLocalDeclD `x dty fun x => mkLambdaFVars #[x] (mkAppN e.getAppFn (args.set! pos x))
  let c := d.getArg! 1; let inst := d.getArg! 2; let a := d.getArg! 3; let b := d.getArg! 4
  let pf ← mkAppOptM ``apply_ite #[none, none, f, c, inst, a, b]
  let rhs ← mkAppOptM ``ite #[none, c, inst, (f.beta #[a]), (f.beta #[b])]
  let pf ← mkExpectedTypeHint pf (← mkEq e rhs)
  let r ← goal.rewrite t pf
  replaceMainGoal ((← goal.replaceTargetEq r.eNew r.eqProof) :: r.mvarIds)

/-- The conjunction of two flags under a name that no simp set opens (the drop test of a direct call: the callee's
pure flag and `+none-equivalent` of the goal's need). -/
def andB (a b : Bool) : Bool := a && b

/-- **Two nested tests with the same `|` branch are one test** (`?:  &(a b)  x  y` is `[6 a [6 b x y] y]`: the
Nock holds `y` twice).  Behind `l2_iteMatch` the loop holds both copies in one goal; with `andB a b = false` in
context the run goes on ONCE, at `y`, whichever of the two flags failed. -/
theorem ite_andB {α : Sort _} (a b : Bool) (x y : α) :
    (if a = true then (if b = true then x else y) else y) = if andB a b = true then x else y := by
  cases a <;> cases b <;> simp [andB]

/-- The noun of `sof` as the loop leaves it (the five paths of the Nock merged by `ite_zero`) is the flag of `sofB`. -/
theorem sofV_eq (s n x y : Bool) :
    (if s = true then A 1 else if n = true then A 0 else if x = true then A 0 else if y = true then A 0 else A 1) =
      if sofB s n x y = true then A 0 else A 1 := by
  cases s <;> cases n <;> cases x <;> cases y <;> decide

open Lean Elab Tactic Meta in
/-- **`l2_ctx` for a read inside a branch**: a read `slot? n v` of a variable `v` that is a part of the noun of a
hypothesis `den st k X`, ANYWHERE in the goal (not only where the run stands: behind `l2_iteMatch` the next read of
the context is inside a branch of a test, where `l2_ctx` does not look).  The part gets a name as in `l2_ctx`. -/
elab "l2_ctxAny" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  -- the variables that are parts of the noun of a `den` hypothesis, each with its hypothesis and its axis there
  let rec parts (fuel : Nat) (x : Expr) (ax : Nat) (h : Name) (acc : Array (Expr × Name × Nat)) :
      MetaM (Array (Expr × Name × Nat)) := do
    if x.isFVar then return acc.push (x, h, ax)
    match fuel with
    | 0 => return acc
    | fuel + 1 =>
      let x' ← whnfR x
      if x'.isAppOfArity ``Nock.Noun.cell 2 then
        let acc ← parts fuel (x'.getArg! 0) (2 * ax) h acc
        parts fuel (x'.getArg! 1) (2 * ax + 1) h acc
      else return acc
  let mut ps : Array (Expr × Name × Nat) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Formalization.Link.den 3 do continue
    ps ← parts 12 (ty.getArg! 2) 1 d.userName ps
  let vars := ps.map (·.1)
  let some g := t.find? (fun e => e.isAppOfArity ``Nock.slot? 2 && (e.getArg! 1).isFVar &&
      ((e.getArg! 0).nat?).isSome && vars.contains (e.getArg! 1))
    | throwError "l2_ctxAny: no read of a part of the context in the goal"
  let some n := (g.getArg! 0).nat? | throwError "l2_ctxAny: the axis is not a numeral"
  unless n ≥ 1 do throwError "l2_ctxAny: axis 0"
  let some (_, hn, a) := ps.find? (·.1 == g.getArg! 1) | throwError "l2_ctxAny: the variable is lost"
  let k := Nat.log2 n
  let m := a * 2 ^ k + (n - 2 ^ k)
  let h := mkIdent hn
  evalTactic (← `(tactic|
    (obtain ⟨y, hy, hyd⟩ := slot_some_of_den (mkStore_ok _) (ax := $(quote m)) (by rfl) (by rfl) $h:ident
     try simp only [nock_exec] at hy)))

open Lean Elab Tactic Meta in
/-- **The piece of `+soft-new` opened behind its link**: `softNew .. s = some r` is `r = ((), {s with soft := put
..})`; substituted, the Nock's test `(~(has by soft.gen) o)` behind it is `&` by `HoonMap.get_put` (no split), and
the model's piece `withSoft ..` at that state takes its `&` branch.  The composition takes `softNew` by `rfl` and
the test by `isSoft_put`. -/
elab "l2_softPut" : tactic => do
  let collect (c : Name) : TacticM (Array Term) := withMainContext do
    let mut hs : Array Term := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if ty.isForall then continue
      unless ← isProp ty do continue
      if (ty.find? fun e => e.isConstOf c).isSome then hs := hs.push (← Term.exprToSyntax d.toExpr)
    return hs
  let hs ← collect ``softNew
  if hs.isEmpty then throwError "l2_softPut: no hypothesis holds `softNew`"
  evalTactic (← `(tactic| ((simp only [softNew, Option.some.injEq, Prod.mk.injEq] at $hs*) <;> (try l2_hyps))))
  let ws ← collect ``withSoft
  unless ws.isEmpty do
    evalTactic (← `(tactic| try (simp only [withSoft, GenSf.isSoft, HoonMap.get_put, Option.isSome_some, ↓reduceIte] at $ws*)))

/-- **The composition of a branch of the direct call** (`l2_growK` of lemmas/Link/GrowSfK.lean with two more
steps).  Right behind the bind of the read of a callee's need (the piece of the leaf `hcn`): `armGrow_sureAt`, the
sure need and the test `sof` of the callee at `e0`.  A front part that is the test `(~(has by soft.gen) o)`
(`withSoft`): the branch that the hypotheses give (`s.isSoft o = ..`, or the block that `+soft-new` has just
entered). -/
syntax "l2_growC " "(" term ")" " (" tacticSeq ")" : tactic
macro_rules
  | `(tactic| l2_growC ($L) ($mono)) => `(tactic|
      ((try subst_vars); (try dsimp only);
       first
        | (refine armGrow_bind_at $L (by assumption) (by assumption) (by assumption) (by $mono) ?_;
           (try (refine armGrow_sureAt $L (by assumption) (by assumption) (by assumption) (by assumption) (fun e hs hf => by (simp only [hs, hf]) <;> rfl) ?_));
           l2_growC ($L) ($mono))
        | (refine armGrow_bind_past $L (by assumption) (by assumption) (by assumption) (by assumption) ?_;
           l2_growC ($L) ($mono))
        | (refine armGrow_bind_const $L (by first | assumption | (exact liftS_some (by assumption)) | (exact withSoft_pos (by first | assumption | (exact isSoft_put _ _ _) | (simp_all [GenSf.isSoft, HoonMap.get_put]; done)) (by assumption)) | (exact withSoft_neg (by first | assumption | (simp_all [GenSf.isSoft]; done)) (by first | assumption | rfl)) | rfl) (by assumption) ?_;
           l2_growC ($L) ($mono))
        | (refine armGrow_piece (by assumption) (by assumption) (by assumption) ?_)
        | (refine armGrow_const $L (by assumption) (by first | assumption | (exact liftS_some (by assumption)) | rfl) ?_)
        | (l2_gmD; l2_growC ($L) ($mono))
        | (split <;> first | contradiction | (simp_all; done) | l2_growC ($L) ($mono))))

end Link
end Formalization

#print axioms Formalization.Link.soundFar_none
#print axioms Formalization.Link.sndOf_none
#print axioms Formalization.Link.armGrow_meanRead
#print axioms Formalization.Link.ite_bindS
#print axioms Formalization.Link.withSoft_pos
#print axioms Formalization.Link.withSoft_neg
#print axioms Formalization.Link.isSoft_put
#print axioms Formalization.Link.armGrow_sureAt
#print axioms Formalization.Link.callLS_needReadAtom
#print axioms Formalization.Link.callLS_cell
#print axioms Formalization.Link.armGrow_callRead
#print axioms Formalization.Link.armGrow_callReadAtom
#print axioms Formalization.Link.armGrow_callCell
#print axioms Formalization.Link.sure_of_piece
