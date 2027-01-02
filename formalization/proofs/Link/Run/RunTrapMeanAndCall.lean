import proofs.Link.Support.GrowFormSoft
import proofs.Link.Run.RunTrapHintsCons
import proofs.Link.Compile.RunForm
import proofs.Link.Compile.NeedRead
import proofs.Link.Compile.GrowK
import proofs.Model.Ska.SoundFar

/-!
# Support facts for the case `%mean` of the trap of `+run`, and the model side of its direct call of `%2`

The second half (section `CallRead`, the tactic `link_grow_call`) is the model side of the direct call of `%2` at `mono` `|`
behind the drop test, by the kind of the key.

* `soundFar_none`: `+sound-far` at the need `[%none ~]` says `&` at every nomm (Hoon: the first branch of the
  arm; model `sfAt`, first pattern).  At a `%mean` with a constant the need of the trap's arm is `[%none ~]`
  (Hoon 5005), so the test `(sound p.nomm b-ned)` of Hoon 5025 is `&` there and the branch with `+soft-new` and
  `+soft-bond` is not taken: the case `..$@both-mean-const` has ONE branch.
* `armGrow_meanRead`: the model of `$` at a `%mean` with NO constant, at `mono` `|` (`runLCS2`), in the growing
  form: under every environment the conclusion of the case speaks of, `+mean-konst` gives no constant (the field
  `konst` is that of the driving environment `e0`: `RunLawsM.konst`), so the model is the read of the need of the
  trap's arm bound to the rest of the branch (`runLCS2_meanRead`, proofs/Link/Compile/NeedRead.lean).  The
  case opens its model with this before the composition (key `cache.unfold`): the front part of the first bind is
  then the read `fun s => ((env e).need b).map fun v => (v, s)`, the piece that the leaf `hcn` (the link of
  `+callee-need`) leaves in the context, with the monotony `RunLaws.monoNeed`.
  The test `(sound p.nomm b-ned)` (Hoon 5025) is written right behind the read, the rest of the branch under each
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
The test `(sound p.nomm b-ned)` (Hoon 5025) stands right behind the read, with the rest of the branch written out
under each of its values: a case settles it once, by the need that the read returned. -/
theorem armGrow_meanRead {Le : ε → ε → Prop} {R : κ → List ι → κ → Prop} {P : κ → Prop} {E : κ → ε}
    {B : List ι → κ → ε → Prop} (L : GrowLaws Le R E B) {env : ε → CallEnv} {e0 : ε}
    (W : RunLawsM Le P E env e0) {c : κ} (hP : P c) {snd : Nomm → NeedOrd → Bool} {p : Nomm}
    {b : Bell} {q : Nomm} {body : Noun} {k : Option Noun} {goal : CGoalL S} {region : List Nat}
    (hk0 : (env e0).konst b = Option.none) {g : GenSf Map} {r : NextL S × GenSf Map} {run : κ → Prop}
    (h : ArmGrow R P E B (fun e =>
      ((fun s => ((env e).need b).map fun v => (v, s) : CMS Map NeedOrd) >>= fun bNed =>
        if snd p bNed then do
          let subNed ← liftS (needOrdAllocRegs bNed)
          let nex ← liftS (simpleNextM (env e0).mine goal)
          let nex ← liftS (pastIfL snd nex q region)
          let epil ← liftS (emit ⟨[], [Pole.hte], Termin.hop nex.th⟩)
          let nexFol1 ← runLCS2 (env e) snd q (CGoalL.next nex.laz (jmp0 epil)) region
          let nexFol2 ← liftS (lazyBound nexFol1 region)
          let prol ← liftS (emit ⟨[], [Pole.hmp b (flattenNeed subNed) body], Termin.hop nexFol2.th⟩)
          let nexTrap ← runLCS2 (env e) snd p (CGoalL.next (Lazy.ofSure ⟨subNed, HoonSet.empty⟩) (jmp0 prol)) region
          copyLS nexTrap nexFol2.laz
        else do
          let subNed ← liftS (needOrdAllocRegs bNed)
          let nex ← liftS (simpleNextM (env e0).mine goal)
          let nex ← liftS (pastIfL snd nex q region)
          let epil ← liftS (emit ⟨[], [Pole.hte], Termin.hop nex.th⟩)
          let nexFol1 ← runLCS2 (env e) snd q (CGoalL.next nex.laz (jmp0 epil)) region
          let nexFol2 ← liftS (lazyBound nexFol1 region)
          let prol ← liftS (emit ⟨[], [Pole.hmp b (flattenNeed subNed) body], Termin.hop nexFol2.th⟩)
          softNew prol 2 b Option.none subNed NeedOrd.none [] Rets.one nexFol2.th.there (some body)
          let nexArg ← softBond (⟨Lazy.ofSure ⟨subNed, HoonSet.empty⟩, jmp0 prol⟩ : NextL S) region
          let nexTrap ← runLCS2 (env e) snd p (CGoalL.next nexArg.laz nexArg.th) region
          copyLS nexTrap nexFol2.laz)) g c r run) :
    ArmGrow R P E B (fun e => runLCS2 (Map := Map) (env e) snd (Nomm.mean p b q body k) goal region) g c r run :=
  armGrow_congr L h (fun e hl => by
    rw [runLCS2_meanRead (env e) snd p b q body k goal region
      (by show (env e).konst b = Option.none; rw [W.konst hP hl]; exact hk0), W.mine hP hl]
    exact congrFun (bind_congr (fun bNed => by cases hsn : snd p bNed <;> simp [hsn])) g)

end MeanRead

/-! ## The direct call of `%2` at `mono` `|` (Hoon 4654 to 4795) -/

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
  rw [ite_eq_left h]; exact he

/-- `(~(has by soft.gen) o)` where it is `|`: the step of the model is the `|` branch. -/
theorem withSoft_neg {α : Type} {o : Nat} {A B : CMS Map α} {s : GenSf Map} {r : α × GenSf Map}
    (h : s.isSoft o = false) (he : B s = some r) : withSoft (fun sf => if sf o then A else B) s = some r := by
  show (if s.isSoft o = true then A else B) s = some r
  rw [ite_eq_right (by rw [h]; exact Bool.false_ne_true)]; exact he

/-- The block that `+soft-new` has just entered is soft. -/
theorem isSoft_put (s : GenSf Map) (o : Nat) (v : SoftCall) :
    GenSf.isSoft ({ s with soft := HoonMap.put s.soft o v } : GenSf Map) o = true := by
  simp [GenSf.isSoft, HoonMap.get_put]

/-- **The environment behind the read of a callee's need**: `c1` is the cache at which the piece of the leaf
`hcn` stands (`hG`: the read returned at its environment), `h0` the branch the model took at `e0`.  Under every
environment above `E c1` the sure need of the callee and the test `sof` at the callee are those of `e0`
(`RunLaws.sure`, `RunLaws.sof`): a part `M` that reads them is the part `M'` with those of `e0` (`heq`, closed by
rewriting with the two facts).  At the cache of the entry this does not hold: the composition takes this step
right behind the bind of the read (`link_grow_call`). -/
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

/-! ### The direct call behind the drop test, by the way its product comes back

The text of `callLS` behind the drop test in three parts: the read of the callee's need, the blocks of the call
(`tailBlk`: the tail call, where the callee returns in the shape of this function, `=(ret mine)`; `recvBlk`: the
product received in the parts of the callee's shape, `+spread`, `rtls`) and the rest (`callFrom`). -/

/-- The block of a tail call, and the entry of `+soft-new` where the need is bound at the call. -/
def tailBlk (b : Bell) (rin : Option Ring) (sof : Bool) (sur : NeedOrd) (ret : Rets) (subNed : Need) :
    CMS Map Nat := do
  let o ← liftS (emit ⟨[], [], jumpOpR b rin Option.none (flattenNeed subNed)⟩)
  if sof then softNew o 1 b rin subNed sur [] ret 0
  pure o

/-- The block of a call whose product is received in the parts of `ret`, and the entry of `+soft-new`. -/
def recvBlk (mine ret : Rets) (op : List Nat → Nat → Pole) (b : Bell) (rin : Option Ring) (key : Option Noun)
    (sof : Bool) (sur : NeedOrd) (goal : CGoalL S) (subNed : Need) : CMS Map Nat := do
  let nex ← liftS (simpleNextM mine goal)
  let (regs, out) ← spreadS nex ret
  let (r0, rest) ← liftS (lest regs)
  let o ← liftS (emit ⟨[], op (flattenNeed subNed) r0 :: rtls rest, Termin.hop (jmp0 out)⟩)
  if sof then softNew o 0 b rin subNed sur regs ret out Option.none key
  pure o

/-- The direct call behind the read of the callee's need `bNed`: `blk` writes the block of the call. -/
def callFrom (cod : Bell → Option Bool) (rp rq : CGoalL S → List Nat → CMS Map (NextL S)) (p q : Nomm)
    (region : List Nat) (blk : Need → CMS Map Nat) (bNed : NeedOrd) : CMS Map (NextL S) := do
  let subNed ← liftS (needOrdAllocRegs bNed)
  let callBlock ← blk subNed
  let nexArg0 : NextL S := ⟨Lazy.ofSure ⟨subNed, HoonSet.empty⟩, jmp0 callBlock⟩
  let nexArg ← withSoft fun sf => if sf callBlock then softBond nexArg0 region else pure nexArg0
  let nexFol ← (if safeFolFol q then pure ⟨Lazy.ofSure Sure.bunt, nexArg.th⟩
    else rq (CGoalL.next (Lazy.ofSure Sure.bunt) nexArg.th) region : CMS Map (NextL S))
  let nexFol ← liftS (pastL cod nexFol p region)
  let nexSub ← rp (CGoalL.next nexArg.laz nexFol.th) region
  copyLS nexSub nexFol.laz

/-- A shape that is there, read in the model, binds to the rest at the shape. -/
theorem liftO_bind {α β : Type} (a : α) (f : α → CMS Map β) :
    ((liftS (liftO (some a)) : CMS Map α) >>= f) = f a := rfl

/-- What `lest` returns: the list was not empty and the state is the same. -/
theorem lest_eq {regs : List Nat} {g : Gen Map} {r : (Nat × List Nat) × Gen Map} (h : lest regs g = some r) :
    regs = r.1.1 :: r.1.2 ∧ r.2 = g := by
  cases regs with
  | nil => cases h
  | cons a l => cases h; exact ⟨rfl, rfl⟩

/-- The block of a memo-keyed call is `recvBlk` at the shape `~` (`+spread` at `~` is `+kerf`). -/
theorem keyBlockS_recv (env : CallEnv) (sof : Bool) (b : Bell) (k : Noun) (subNed : Need) (goal : CGoalL S) :
    (keyBlockS env sof b k subNed goal : CMS Map Nat) =
      recvBlk env.mine Rets.one (callOp b (some k) Option.none) b (env.ring b) (some k) sof (env.sure b) goal
        subNed := by
  unfold keyBlockS recvBlk
  congr 1
  funext nex s
  simp only [spreadS, bind_assoc, pure_bind]
  rfl

/-- **The tail call** (no key, goal `%done`, the callee returns in the shape of this function). -/
theorem callLS_tail (env : CallEnv) (rp rq : CGoalL S → List Nat → CMS Map (NextL S)) (p q : Nomm)
    (b : Bell) (m : SiteK) (region : List Nat) (hrt : env.rets b = some env.mine) :
    callLS env rp rq p q (some (b, Option.none, m)) CGoalL.done region =
      ((fun s => (env.need b).map fun v => (v, s) : CMS Map NeedOrd) >>= fun bNed =>
        callFrom env.cod rp rq p q region
          (tailBlk b (env.ring b) (env.sof m p q b bNed) (env.sure b) env.mine) bNed) := by
  rw [callLS_needRead env rp rq p q b m CGoalL.done region (by intro _ _ h; cases h)]
  congr 1
  funext bNed
  unfold callFrom tailBlk
  simp only [calleeRets, hrt, liftO_bind, decide_true]

/-- **The direct call with no key whose product is received in parts**: any goal but `%done` at the shape of this
function. -/
theorem callLS_recv (env : CallEnv) (rp rq : CGoalL S → List Nat → CMS Map (NextL S)) (p q : Nomm)
    (b : Bell) (m : SiteK) (goal : CGoalL S) (region : List Nat) (rt : Rets)
    (hd : ∀ laz th, goal = CGoalL.next laz th → (env.pure b && Lazy.noneEquivalentL laz) = false)
    (hrt : env.rets b = some rt) (hne : goal = CGoalL.done → rt ≠ env.mine) :
    callLS env rp rq p q (some (b, Option.none, m)) goal region =
      ((fun s => (env.need b).map fun v => (v, s) : CMS Map NeedOrd) >>= fun bNed =>
        callFrom env.cod rp rq p q region
          (recvBlk env.mine rt (callOpR b (env.ring b) Option.none Option.none) b (env.ring b) Option.none
            (env.sof m p q b bNed) (env.sure b) goal) bNed) := by
  rw [callLS_needRead env rp rq p q b m goal region hd]
  congr 1
  funext bNed
  unfold callFrom recvBlk
  simp only [calleeRets, hrt, liftO_bind, recvBlockS]
  cases goal with
  | done => simp only [decide_eq_false (hne rfl), bind_assoc, pure_bind]
  | next laz th => simp only [bind_assoc, pure_bind]
  | pick z o => simp only [bind_assoc, pure_bind]

/-- **The direct call with an ATOM key, behind the drop test** (`memoNeed` at an atom key is the need read; a
memoized call returns one noun). -/
theorem callLS_atom (env : CallEnv) (rp rq : CGoalL S → List Nat → CMS Map (NextL S)) (p q : Nomm)
    (b : Bell) (a : Nat) (m : SiteK) (goal : CGoalL S) (region : List Nat)
    (hd : ∀ laz th, goal = CGoalL.next laz th → (env.pure b && Lazy.noneEquivalentL laz) = false) :
    callLS env rp rq p q (some (b, some (Noun.atom a), m)) goal region =
      ((fun s => (env.need b).map fun v => (v, s) : CMS Map NeedOrd) >>= fun bNed =>
        callFrom env.cod rp rq p q region
          (recvBlk env.mine Rets.one (callOp b (some (Noun.atom a)) Option.none) b (env.ring b)
            (some (Noun.atom a)) (env.sof m p q b bNed) (env.sure b) goal) bNed) := by
  unfold callLS callFrom
  simp only [← keyBlockS_recv]
  cases goal with
  | next laz th =>
    simp only [hd laz th rfl, Bool.false_eq_true, ite_false, memoNeed]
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

/-- **The direct call with a CELL key, behind the drop test**: no need is read, `b-ned` is `this`. -/
theorem callLS_cell (env : CallEnv) (rp rq : CGoalL S → List Nat → CMS Map (NextL S)) (p q : Nomm)
    (b : Bell) (k1 k2 : Noun) (m : SiteK) (goal : CGoalL S) (region : List Nat)
    (hd : ∀ laz th, goal = CGoalL.next laz th → (env.pure b && Lazy.noneEquivalentL laz) = false) :
    callLS env rp rq p q (some (b, some (Noun.cell k1 k2), m)) goal region =
      callFrom env.cod rp rq p q region
        (recvBlk env.mine Rets.one (callOp b (some (Noun.cell k1 k2)) Option.none) b (env.ring b)
          (some (Noun.cell k1 k2)) (env.sof m p q b NeedOrd.this) (env.sure b) goal) NeedOrd.this := by
  unfold callLS callFrom
  simp only [← keyBlockS_recv]
  cases goal with
  | next laz th => simp only [hd laz th rfl, Bool.false_eq_true, ite_false, memoNeed]
  | done => simp only [memoNeed]
  | pick z o => simp only [memoNeed]

/-- Where the need is not bound at the call, the ring and the sure need of the callee are in no block. -/
theorem recvBlk_hard (mine ret : Rets) (op : List Nat → Nat → Pole) (b : Bell) (rin rin' : Option Ring)
    (key : Option Noun) (sur sur' : NeedOrd) (goal : CGoalL S) :
    (recvBlk mine ret op b rin key false sur goal : Need → CMS Map Nat) =
      recvBlk mine ret op b rin' key false sur' goal := rfl

/-- Two shapes with one noun are one shape (`=(ret mine)`). -/
theorem Rets.toNoun_inj : ∀ {a b : Rets}, a.toNoun = b.toNoun → a = b
  | Rets.one, Rets.one, _ => rfl
  | Rets.one, Rets.pair _ _, h => by simp [SkaModel.Rets.toNoun] at h
  | Rets.pair _ _, Rets.one, h => by simp [SkaModel.Rets.toNoun] at h
  | Rets.pair p q, Rets.pair p' q', h => by
    simp only [SkaModel.Rets.toNoun, Noun.cell.injEq, true_and] at h
    rw [Rets.toNoun_inj h.1, Rets.toNoun_inj h.2]

/-- `lest` as the two facts it says. -/
theorem lest_iff {regs : List Nat} {g : Gen Map} {r : (Nat × List Nat) × Gen Map} :
    lest regs g = some r ↔ regs = r.1.1 :: r.1.2 ∧ r.2 = g :=
  ⟨lest_eq, fun h => by obtain ⟨⟨a, l⟩, g'⟩ := r; obtain ⟨h1, h2⟩ := h; cases h1; cases h2; rfl⟩

/-- Behind the drop test the direct call with no key returns only where the shape of the callee is there. -/
theorem runLCS2_norets (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (p q : Nomm) (b : Bell) (m : SiteK)
    (goal : CGoalL S) (region : List Nat)
    (hd : ∀ laz th, goal = CGoalL.next laz th → (env.pure b && Lazy.noneEquivalentL laz) = false)
    (hrt : env.rets b = Option.none) (g : GenSf Map) (r : NextL S × GenSf Map) :
    ¬ (runLCS2 env snd (Nomm.n2 p q (some (b, Option.none, m))) goal region g = some r) := by
  rw [runLCS2, callLS_needRead env _ _ p q b m goal region hd]
  cases hn : env.need b with
  | none => rw [read_none_bind]; intro h; cases h
  | some v =>
    rw [read_some_bind]
    simp only [calleeRets, hrt]
    intro h
    simp only [bind, StateT.bind, liftS, liftO, Option.map_none, Option.bind_none] at h
    cases hx : needOrdAllocRegs (Map := Map) v g.g <;> simp [hx] at h

variable {Le : ε → ε → Prop} {R : κ → List ι → κ → Prop} {P : κ → Prop} {E : κ → ε} {B : List ι → κ → ε → Prop}

/-- **The tail call at `mono` `|`, in the growing form**: the read of the callee's need bound to the rest of the
branch.  The ring and the shape of the callee, the shape of this function and the table of `+past` are those of the
driving environment `e0` (`RunLawsM`); the sure need and the test `sof` are still read at `env e`: they are those
of `e0` only behind the read (`armGrow_sureAt`, taken by `link_grow_call`).  Key `cache.unfold` of a case. -/
theorem armGrow_callTail (L : GrowLaws Le R E B) {env : ε → CallEnv} {e0 : ε} (W : RunLawsM Le P E env e0) {c : κ}
    (hP : P c) {snd : Nomm → NeedOrd → Bool} {p q : Nomm} {b : Bell} {m : SiteK} {region : List Nat} {mine : Rets}
    (hm : (env e0).mine = mine) (hrt : (env e0).rets b = some mine)
    {g : GenSf Map} {r : NextL S × GenSf Map} {run : κ → Prop}
    (h : ArmGrow R P E B (fun e =>
      ((fun s => ((env e).need b).map fun v => (v, s) : CMS Map NeedOrd) >>= fun bNed =>
        callFrom (env e0).cod (runLCS2 (env e) snd p) (runLCS2 (env e) snd q) p q region
          (tailBlk b ((env e0).ring b) ((env e).sof m p q b bNed) ((env e).sure b) mine) bNed)) g c r run) :
    ArmGrow R P E B (fun e => runLCS2 (Map := Map) (env e) snd (Nomm.n2 p q (some (b, Option.none, m)))
      CGoalL.done region) g c r run :=
  armGrow_congr L h (fun e hl => by
    have hm' : (env e).mine = mine := (W.mine hP hl).trans hm
    rw [runLCS2, callLS_tail (env e) _ _ p q b m region (by rw [W.rets hP hl, hrt, hm']), W.ring hP hl,
      W.cod hP hl, hm'])

/-- **The direct call with no key at `mono` `|` whose product is received in parts, in the growing form.** -/
theorem armGrow_callRecv (L : GrowLaws Le R E B) {env : ε → CallEnv} {e0 : ε} (W : RunLawsM Le P E env e0) {c : κ}
    (hP : P c) {snd : Nomm → NeedOrd → Bool} {p q : Nomm} {b : Bell} {m : SiteK} {goal : CGoalL S}
    {region : List Nat} {mine rt : Rets} (hm : (env e0).mine = mine)
    (hd : ∀ laz th, goal = CGoalL.next laz th → ((env e0).pure b && Lazy.noneEquivalentL laz) = false)
    (hrt : (env e0).rets b = some rt) (hne : goal = CGoalL.done → rt ≠ mine)
    {g : GenSf Map} {r : NextL S × GenSf Map} {run : κ → Prop}
    (h : ArmGrow R P E B (fun e =>
      ((fun s => ((env e).need b).map fun v => (v, s) : CMS Map NeedOrd) >>= fun bNed =>
        callFrom (env e0).cod (runLCS2 (env e) snd p) (runLCS2 (env e) snd q) p q region
          (recvBlk mine rt (callOpR b ((env e0).ring b) Option.none Option.none) b ((env e0).ring b) Option.none
            ((env e).sof m p q b bNed) ((env e).sure b) goal) bNed)) g c r run) :
    ArmGrow R P E B (fun e => runLCS2 (Map := Map) (env e) snd (Nomm.n2 p q (some (b, Option.none, m))) goal region)
      g c r run :=
  armGrow_congr L h (fun e hl => by
    have hm' : (env e).mine = mine := (W.mine hP hl).trans hm
    rw [runLCS2, callLS_recv (env e) _ _ p q b m goal region rt
      (by intro laz th hg; rw [W.pure hP hl]; exact hd laz th hg) (by rw [W.rets hP hl, hrt])
      (by rw [hm']; exact hne), W.ring hP hl, W.cod hP hl, hm'])

/-- **The direct call with an ATOM key at `mono` `|`, behind the drop test, in the growing form** (`%cam` has no
ring, the entry of `+soft-new` has it). -/
theorem armGrow_callReadAtom (L : GrowLaws Le R E B) {env : ε → CallEnv} {e0 : ε} (W : RunLawsM Le P E env e0)
    {c : κ} (hP : P c) {snd : Nomm → NeedOrd → Bool} {p q : Nomm} {b : Bell} {a : Nat} {m : SiteK}
    {goal : CGoalL S} {region : List Nat} {mine : Rets} (hm : (env e0).mine = mine)
    (hd : ∀ laz th, goal = CGoalL.next laz th → ((env e0).pure b && Lazy.noneEquivalentL laz) = false)
    {g : GenSf Map} {r : NextL S × GenSf Map} {run : κ → Prop}
    (h : ArmGrow R P E B (fun e =>
      ((fun s => ((env e).need b).map fun v => (v, s) : CMS Map NeedOrd) >>= fun bNed =>
        callFrom (env e0).cod (runLCS2 (env e) snd p) (runLCS2 (env e) snd q) p q region
          (recvBlk mine Rets.one (callOp b (some (Noun.atom a)) Option.none) b ((env e0).ring b)
            (some (Noun.atom a)) ((env e).sof m p q b bNed) ((env e).sure b) goal) bNed)) g c r run) :
    ArmGrow R P E B (fun e => runLCS2 (Map := Map) (env e) snd (Nomm.n2 p q (some (b, some (Noun.atom a), m))) goal
      region) g c r run :=
  armGrow_congr L h (fun e hl => by
    rw [runLCS2, callLS_atom (env e) _ _ p q b a m goal region
      (by intro laz th hg; rw [W.pure hP hl]; exact hd laz th hg), W.ring hP hl, W.cod hP hl,
      (W.mine hP hl).trans hm])

/-- **The direct call with a CELL key at `mono` `|`, behind the drop test, in the growing form**: no need is
read (`b-ned` is `this`), and the test `sof` is `|` at the need `this` under every environment in play
(`RunLaws.sofThis`, `CallAgree.sofThis`): the block of the call has no `+soft-new`, so the sure need is not read. -/
theorem armGrow_callCell (L : GrowLaws Le R E B) {env : ε → CallEnv} {e0 : ε} (W : RunLaws Le P E env e0)
    {c : κ} (hP : P c) {snd : Nomm → NeedOrd → Bool} {p q : Nomm} {b : Bell} {k1 k2 : Noun} {m : SiteK}
    {goal : CGoalL S} {region : List Nat} {mine : Rets} (hm : (env e0).mine = mine)
    (hd : ∀ laz th, goal = CGoalL.next laz th → ((env e0).pure b && Lazy.noneEquivalentL laz) = false)
    {g : GenSf Map} {r : NextL S × GenSf Map} {run : κ → Prop}
    (h : ArmGrow R P E B (fun e =>
        callFrom (env e0).cod (runLCS2 (env e) snd p) (runLCS2 (env e) snd q) p q region
          (recvBlk mine Rets.one (callOp b (some (Noun.cell k1 k2)) Option.none) b Option.none
            (some (Noun.cell k1 k2)) false NeedOrd.none goal) NeedOrd.this) g c r run) :
    ArmGrow R P E B (fun e => runLCS2 (Map := Map) (env e) snd (Nomm.n2 p q (some (b, some (Noun.cell k1 k2), m)))
      goal region) g c r run :=
  armGrow_congr L h (fun e hl => by
    rw [runLCS2, callLS_cell (env e) _ _ p q b k1 k2 m goal region
      (by intro laz th hg; rw [W.pure hP hl]; exact hd laz th hg),
      W.sofThis hP hl, (W.drv c hP).sofThis, W.cod hP hl, (W.mine hP hl).trans hm,
      recvBlk_hard mine Rets.one _ b _ Option.none _ _ NeedOrd.none goal])

end CallRead

open Lean Elab Tactic Meta in
/-- **The model's test `(~(has by soft.gen) o)` opened by the case of the loop**: the loop has split the run at the
Nock's test (`link_split_sym`: the case is `link_case` or `link_case_sym`, `HoonMap.get soft o = none`, `(HoonMap.get soft o).isSome = true`
or a negation), and the model's piece
`withSoft (fun sf => if sf o then softBond .. else pure ..) s = some r` still holds both branches, so the link of
`+soft-bond` (or the next callee) finds no hypothesis.  This step takes the branch of the case in every hypothesis
that holds `withSoft`, and only there.  It fails where there is no case hypothesis or no such hypothesis. -/
elab "link_soft_open" : tactic => withMainContext do
  let lctx ← getLCtx
  let cs := [`link_case, `link_case_sym].filter fun n => (lctx.findFromUserName? n).isSome
  if cs.isEmpty then throwError "link_soft_open: no case hypothesis `link_case` or `link_case_sym`"
  let mut hs : Array Term := #[]
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if (ty.find? fun e => e.isConstOf ``withSoft).isSome then hs := hs.push (← Term.exprToSyntax d.toExpr)
  if hs.isEmpty then throwError "link_soft_open: no hypothesis holds `withSoft`"
  let ids : Array Term := (cs.map fun n => (mkIdent n : Term)).toArray
  evalTactic (← `(tactic| ((simp only [withSoft, GenSf.isSoft, Option.isSome_iff_ne_none, ne_eq, $[$ids:term],*, Option.isSome_none, Option.isSome_some, not_true_eq_false, not_false_eq_true, Bool.false_eq_true, ↓reduceIte, StateT.pure, pure, Option.some.injEq, Prod.mk.injEq] at $hs*) <;> (try link_hyps))))

open Lean Elab Tactic Meta in
/-- **A test of the model opened by the case of the loop** (`link_soft_open` for any test).  The loop has split the run
at a test of the Nock (`link_split_sym`: the case hypothesis is `link_case`, and `link_case_sym` where the test is an equation), and a
piece of the model `(if c then A else B) s = some r` still holds both branches: the link of the next callee finds no
hypothesis.  This step takes the branch of the case in every hypothesis that is no `∀` and holds an `if` or
`withSoft`, then `link_hyps`.  It fails where there is no case hypothesis, and where nothing moves. -/
elab "link_case_open" : tactic => withMainContext do
  let lctx ← getLCtx
  let cs := [`link_case, `link_case_sym].filter fun n => (lctx.findFromUserName? n).isSome
  if cs.isEmpty then throwError "link_case_open: no case hypothesis `link_case` or `link_case_sym`"
  let mut hs : Array Term := #[]
  for d in lctx do
    if d.isImplementationDetail then continue
    if cs.contains d.userName then continue
    let ty ← instantiateMVars d.type
    if ty.isForall then continue
    unless ← isProp ty do continue
    if (ty.find? fun e => e.isConstOf ``withSoft || e.isConstOf ``ite).isSome then
      hs := hs.push (← Term.exprToSyntax d.toExpr)
  if hs.isEmpty then throwError "link_case_open: no hypothesis holds a test"
  let ids : Array Term := (cs.map fun n => (mkIdent n : Term)).toArray
  evalTactic (← `(tactic| ((simp only [withSoft, GenSf.isSoft, Option.isSome_iff_ne_none, ne_eq, $[$ids:term],*, Option.isSome_none, Option.isSome_some, not_true_eq_false, not_false_eq_true, Bool.false_eq_true, ↓reduceIte, StateT.pure, pure, Option.some.injEq, Prod.mk.injEq] at $hs*) <;> (try link_hyps))))

/-- Two branches of a test that are both values are one value (the Nock's `?&`, `?|` over flags: the paths
rejoin at once, the run goes on ONCE). -/
theorem ite_zero (c : Prop) [Decidable c] (a b : Noun) :
    (if c then some (Tone.zero a) else some (Tone.zero b)) = some (Tone.zero (if c then a else b)) := by
  by_cases h : c <;> simp [h]

/-- **The test `sof` of a direct call** (Hoon 4691 to 4697) from the four answers the Nock may ask for: `+cell-sound`,
`+need-soft`, `+hinted` at `p`, `+hinted` at `q`.  A name that no simp set opens: the loop decides the test
`=?  gen  sof` by a case on it, not on the four. -/
def sofB (s n x y : Bool) : Bool := !s && (n || (x || y))

open Lean Elab Tactic Meta in
/-- **A `match` on a test, as the test of two matches**: `match (if c then a else b) with ..` anywhere in the goal
(the `%6` of the Nock on a flag that is not decided, `flag v` with `v` a variable) becomes `if c then (match a with
..) else (match b with ..)` (`apply_ite`).  The loop's `simp` then evaluates both branches in the one goal; where
both end in a value, `ite_zero` makes them one value and the run goes on once.  Where a branch needs a fact of its
case (a callee's equation), the loop stands and `link_split_sym` splits there, as before. -/
elab "link_ite_match" : tactic => withMainContext do
  let goal ← getMainGoal
  let t ← instantiateMVars (← goal.getType)
  let env ← getEnv
  let isHit (e : Expr) : Bool :=
    !e.hasLooseBVars && (match isMatcherAppCore? env e with
      | some info => info.numDiscrs == 1 && e.getAppNumArgs ≥ info.arity &&
          (e.getArg! info.getFirstDiscrPos).consumeMData.isAppOfArity ``ite 5
      | none => false)
  let some e := t.find? isHit | throwError "link_ite_match: no `match` on a test in the goal"
  let some info := isMatcherAppCore? env e | throwError "link_ite_match: no matcher"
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
Nock holds `y` twice).  Behind `link_ite_match` the loop holds both copies in one goal; with `andB a b = false` in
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
/-- **`link_context` for a read inside a branch**: a read `slot? n v` of a variable `v` that is a part of the noun of a
hypothesis `fits st k X`, ANYWHERE in the goal (not only where the run stands: behind `link_ite_match` the next read of
the context is inside a branch of a test, where `link_context` does not look).  The part gets a name as in `link_context`. -/
elab "link_context_any" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  -- the variables that are parts of the noun of a `fits` hypothesis, each with its hypothesis and its axis there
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
    unless ty.isAppOfArity ``Formalization.Link.fits 3 do continue
    ps ← parts 12 (ty.getArg! 2) 1 d.userName ps
  let vars := ps.map (·.1)
  let some g := t.find? (fun e => e.isAppOfArity ``Nock.slot? 2 && (e.getArg! 1).isFVar &&
      ((e.getArg! 0).nat?).isSome && vars.contains (e.getArg! 1))
    | throwError "link_context_any: no read of a part of the context in the goal"
  let some n := (g.getArg! 0).nat? | throwError "link_context_any: the axis is not a numeral"
  unless n ≥ 1 do throwError "link_context_any: axis 0"
  let some (_, hn, a) := ps.find? (·.1 == g.getArg! 1) | throwError "link_context_any: the variable is lost"
  let k := Nat.log2 n
  let m := a * 2 ^ k + (n - 2 ^ k)
  let h := mkIdent hn
  evalTactic (← `(tactic|
    (obtain ⟨y, hy, hyd⟩ := slot_some_of_fits (mkStore_ok _) (ax := $(quote m)) (by rfl) (by rfl) $h:ident
     try simp only [nock_exec] at hy)))

open Lean Elab Tactic Meta in
/-- **The piece of `+soft-new` opened behind its link**: `softNew .. s = some r` is `r = ((), {s with soft := put
..})`; substituted, the Nock's test `(~(has by soft.gen) o)` behind it is `&` by `HoonMap.get_put` (no split), and
the model's piece `withSoft ..` at that state takes its `&` branch.  The composition takes `softNew` by `rfl` and
the test by `isSoft_put`. -/
elab "link_soft_put" : tactic => do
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
  if hs.isEmpty then throwError "link_soft_put: no hypothesis holds `softNew`"
  evalTactic (← `(tactic| ((simp only [softNew, Option.some.injEq, Prod.mk.injEq] at $hs*) <;> (try link_hyps))))
  let ws ← collect ``withSoft
  unless ws.isEmpty do
    evalTactic (← `(tactic| try (simp only [withSoft, GenSf.isSoft, HoonMap.get_put, Option.isSome_some, ↓reduceIte] at $ws*)))

open Lean Elab Tactic Meta in
/-- **`?>  ?=(^ regs)` by the model's `lest`**: a hypothesis `lest regs g = some r` is `regs = r0 :: rest` and the same
state, substituted.  Fails where there is none. -/
elab "link_lest" : tactic => withMainContext do
  let mut hs : Array Term := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isForall then continue
    unless ← isProp ty do continue
    if (ty.find? fun e => e.isConstOf ``Comp.lest).isSome then hs := hs.push (← Term.exprToSyntax d.toExpr)
  if hs.isEmpty then throwError "link_lest: no hypothesis holds `lest`"
  evalTactic (← `(tactic| ((simp only [lest_iff] at $hs*) <;> (try link_hyps))))

/-- **The composition of a branch of the direct call** (`link_grow_past` of proofs/Link/Run/RunTrapHintsCons.lean with two more
steps).  Right behind the bind of the read of a callee's need (the piece of the leaf `hcn`): `armGrow_sureAt`, the
sure need and the test `sof` of the callee at `e0`.  A front part that is the test `(~(has by soft.gen) o)`
(`withSoft`): the branch that the hypotheses give (`s.isSoft o = ..`, or the block that `+soft-new` has just
entered). -/
syntax "link_grow_call " "(" term ")" " (" tacticSeq ")" : tactic
macro_rules
  | `(tactic| link_grow_call ($L) ($mono)) => `(tactic|
      ((try subst_vars); (try dsimp only);
       first
        | (refine armGrow_bind_at $L (by assumption) (by assumption) (by assumption) (by $mono) ?_;
           (try (refine armGrow_sureAt $L (by assumption) (by assumption) (by assumption) (by assumption) (fun e hs hf => by (simp only [hs, hf]) <;> rfl) ?_));
           link_grow_call ($L) ($mono))
        | (link_goal_front_past; refine armGrow_bind_past $L (by assumption) (by assumption) (by assumption) (by assumption) ?_;
           link_grow_call ($L) ($mono))
        | (refine armGrow_bind_const $L (by first | assumption | (exact liftS_some (by assumption)) | (exact withSoft_pos (by first | assumption | (exact isSoft_put _ _ _) | (simp_all [GenSf.isSoft, HoonMap.get_put]; done)) (by assumption)) | (exact withSoft_neg (by first | assumption | (simp_all [GenSf.isSoft]; done)) (by first | assumption | rfl)) | rfl) (by assumption) ?_;
           link_grow_call ($L) ($mono))
        | (refine armGrow_piece (by assumption) (by assumption) (by assumption) ?_)
        | (refine armGrow_const $L (by assumption) (by first | assumption | (exact liftS_some (by assumption)) | rfl) ?_)
        | (link_goal_match_soft; link_grow_call ($L) ($mono))
        | (split <;> first | contradiction | (simp_all; done) | link_grow_call ($L) ($mono))))

end Link
end Formalization
