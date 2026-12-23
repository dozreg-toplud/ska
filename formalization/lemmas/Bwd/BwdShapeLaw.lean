import lemmas.Fin.FinShapeRun
import lemmas.Bwd.BwdSure
import lemmas.Bwd.BwdFol

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (SHAPE-SURE-T): the node laws (track BWD, run two, 2026-12-22)

Track FIN's L1 (`lemmas/Fin/FinShapeLaw.lean`) says of the sure need of `+run-shape`: on a subject that does not
have what it asks, the nomm, WHENEVER its run ends, crashes with the trace it was entered with, or returns a
product that does not have what the sure need of its goal asks.  The converse of the contract needs the total
form: on such a subject the run ENDS so (eventually in the fuel).  It is what makes the compiled code right
when it crashes at a call whose callee it does not enter (`+need-soft` at `|`): the reference of the callee
returns that crash, it does not loop.

This file is the twin of `FinShapeLaw.lean`, node by node, with `Ev` (`lemmas/Ska/NommAgree.lean`) in the place
of "whenever it ends":

    TLaw code t x nm lack  :=  ∃ r, Ev (fun m => nommF libT (A 0) code m t x nm) r ∧ Out t lack r
    Out t lack r           :=  r = Tone.two t ∨ ∃ v, r = Tone.zero v ∧ lack v

What a node law takes beyond the forward one: a part that the sure need rides over (`Past`: not `+hinted`)
RETURNS ((HINT-T), `hinted_term` of `BwdHint.lean`, from (PURE-T)); a safe hint formula returns
(`nommF_noCall`); at a direct call that is not soft the callee returns the crash ((SURE-READ-T) of the callee's
sure need, the field `sure` of `ShEnvT`: the induction over the compiles gives it for the callees compiled
before).  The facts about needs (`past_lacks`, `copy_lacks`, `lazeSplitSure_has`, ..) are track FIN's as they
are. -/

namespace Formalization.SkaModel.RunSpec
variable {gul : Noun}

namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler

variable {S : Type} [HoonSet S]

/-! ## 1. The statement -/

/-- What the total law takes of the environment of `+run-shape`: `ShEnv` with (PURE-T) and (SURE-READ-T). -/
structure ShEnvT (env : ShapeEnv) (gul : Noun := A 0) : Prop where
  hc : CodeOK libT env.cod
  pure : ∀ b, env.pure b = some true → PureBellT (gul := gul) env.cod b
  sure : ∀ b, SureReadAtT (gul := gul) env.cod b (if env.jet b then NeedOrd.none else env.sure b)
  nolax : ∀ b nd, env.need b = some nd → ordNoLax nd = true

/-- The crash with the entry trace, or a product with `lack`. -/
def Out (t : Trace) (lack : Noun → Prop) (r : Tone) : Prop := r = Tone.two t ∨ ∃ v, r = Tone.zero v ∧ lack v

/-- The run of the nomm on `x` with the trace `t` ENDS in the crash with `t` or in a product with `lack`. -/
def TLaw (code : Bell → Option Nomm) (t : Trace) (x : Noun) (nm : Nomm) (lack : Noun → Prop) (gul : Noun := A 0) : Prop :=
  ∃ r, SkaModel.Ev (fun m => nommF libT gul code m t x nm) r ∧ Out t lack r

/-- **The total sure law of one result**: on a subject that does not have what `s` asks. -/
def SureLawT (code : Bell → Option Nomm) (sup : Option Nomm) (nm : Nomm) (lack : Noun → Prop) (s : SureO S) (gul : Noun := A 0) :
    Prop :=
  ∀ x, Ann code nm x → SupAt (gul := gul) code sup x → ¬ HasS s x → ∀ t, TLaw (gul := gul) code t x nm lack

theorem SureLawT.mono {code : Bell → Option Nomm} {sup : Option Nomm} {nm : Nomm} {lack lack' : Noun → Prop}
    {s : SureO S} (h : SureLawT (gul := gul) code sup nm lack s) (hl : ∀ v, lack v → lack' v) :
    SureLawT (gul := gul) code sup nm lack' s := fun x ha hs hx t => by
  obtain ⟨r, hr, ho⟩ := h x ha hs hx t
  exact ⟨r, hr, ho.imp id (fun ⟨v, e, l⟩ => ⟨v, e, hl v l⟩)⟩

/-- A sure need that asks nothing claims nothing. -/
theorem sureLawT_bunt {code : Bell → Option Nomm} {sup : Option Nomm} {nm : Nomm} {lack : Noun → Prop}
    {s : SureO S} (h : s = SureO.bunt) : SureLawT (gul := gul) code sup nm lack s := fun x _ _ hx => by
  rw [h] at hx; exact absurd (hasS_bunt x) hx

/-- The total law gives the forward one. -/
theorem SureLawT.toSureLaw {code : Bell → Option Nomm} {sup : Option Nomm} {nm : Nomm} {lack : Noun → Prop}
    {s : SureO S} (h : SureLawT (gul := gul) code sup nm lack s) : SureLaw (gul := gul) code sup nm lack s := fun x ha hs hx t m r hr => by
  obtain ⟨r', hr', ho⟩ := h x ha hs hx t
  obtain ⟨m', hm'⟩ := hr'.exists
  rw [nommF_det code gul hr hm']
  exact ho

/-! ## 2. The runs of the parts -/

/-- A step of the reference that ends so: the nomm does. -/
theorem TLaw.of_step {code : Bell → Option Nomm} {t : Trace} {x : Noun} {nm : Nomm} {lack : Noun → Prop}
    (h : ∃ r, SkaModel.Ev (fun m => nommStep libT gul code (nommF libT gul code m) (minkF libT gul m) t x nm)
      r ∧ Out t lack r) : TLaw (gul := gul) code t x nm lack := by
  obtain ⟨r, hr, ho⟩ := h
  exact ⟨r, Ev.succ (F := fun m => nommF libT gul code m t x nm) hr, ho⟩

/-- A `tbind` whose head ends in the crash with `t` or in a product with `L`: the whole ends in the crash, or
as the tail does on that product. -/
theorem out_tbind {F : Nat → Option Tone} {K : Noun → Nat → Option Tone} {t : Trace} {L : Noun → Prop}
    {R : Tone → Prop} (hF : ∃ w, SkaModel.Ev F w ∧ Out t L w) (h2 : R (Tone.two t))
    (hK : ∀ a, SkaModel.Ev F (Tone.zero a) → L a → ∃ r, SkaModel.Ev (K a) r ∧ R r) :
    ∃ r, SkaModel.Ev (fun m => tbind (F m) (fun p => K p m)) r ∧ R r := by
  obtain ⟨w, hw, ho⟩ := hF
  rcases ho with rfl | ⟨a, rfl, la⟩
  · obtain ⟨m0, h0⟩ := hw
    exact ⟨Tone.two t, ⟨m0, fun m hm => by show tbind (F m) _ = _; rw [h0 m hm]; rfl⟩, h2⟩
  · obtain ⟨r, hr, hR⟩ := hK a hw la
    exact ⟨r, ev_tbind_z hw hr, hR⟩

/-- (HINT-T) with (HINTED-LAW): a nomm that is not hinted ends in the crash with the entry trace or in a
product. -/
theorem cleanT {env : ShapeEnv} (H : ShEnvT (gul := gul) env) {nm : Nomm} (h : hinted env.pure nm = some false)
    {x : Noun} (ha : Ann env.cod nm x) (t : Trace) : TLaw (gul := gul) env.cod t x nm (fun _ => True) := by
  obtain ⟨r, hr⟩ := hinted_term (gul := gul) H.hc (fun b nb hb hnb x hx t => by
    obtain ⟨v, hv⟩ := H.pure b hb nb hnb x hx t
    obtain ⟨m, hm⟩ := hv.exists
    exact ⟨m, v, hm⟩) nm h x ha t
  obtain ⟨m, hm⟩ := hr.exists
  exact ⟨r, hr, (hinted_law H.hc (fun b hb => (H.pure b hb).toPure) nm h x ha m t r hm).imp id
    (fun ⟨v, e⟩ => ⟨v, e, trivial⟩)⟩

/-- A safe nomm ends in a product. -/
theorem safeT {code : Bell → Option Nomm} {h : Nomm} (hsafe : safeNomm h = true) (t : Trace) (x : Noun) :
    TLaw (gul := (A 0)) code t x h (fun _ => True) := by
  obtain ⟨m, r, hm⟩ := nommF_noCall code (safeNomm_noCall h hsafe) t x
  obtain ⟨v, rfl⟩ := safeNomm_zero h hsafe m t x r hm
  exact ⟨_, Ev.nommF hm, Or.inr ⟨v, rfl, trivial⟩⟩

/-- Two parts in a row, run for goals that cannot be lacked, the need of `b` past `a`: the whole ends in the
crash. -/
theorem bin_T {env : ShapeEnv} (H : ShEnvT (gul := gul) env) {sup : Option Nomm} {a b : Nomm} {l1 l2 l2' l : Laze S}
    {x : Noun} (t : Trace) {lack : Noun → Prop} {K : Noun → Noun → Nat → Option Tone}
    (hl : Copy l1 l2' l) (hp : Past env a l2 l2')
    (h1 : SureLawT (gul := gul) env.cod sup a (fun _ => False) l1.sure) (h2 : SureLawT (gul := gul) env.cod sup b (fun _ => False) l2.sure)
    (haA : Ann env.cod a x) (haB : Ann env.cod b x) (hs : SupAt (gul := gul) env.cod sup x) (hx : ¬ HasS l.sure x) :
    ∃ r, SkaModel.Ev (fun m => tbind (nommF libT gul env.cod m t x a) fun u =>
      tbind (nommF libT gul env.cod m t x b) fun w => K u w m) r ∧ Out t lack r := by
  by_cases hA : HasS l1.sure x
  · obtain ⟨hx2, hh⟩ := past_lacks hp (copy_lacks hl hx hA)
    exact out_tbind (cleanT H hh haA t) (Or.inl rfl) fun u _ _ =>
      out_tbind (h2 x haB hs hx2 t) (Or.inl rfl) fun w _ lw => lw.elim
  · exact out_tbind (h1 x haA hs hA t) (Or.inl rfl) fun u _ lu => lu.elim

/-! ## 3. The law at each node, from the laws of its parts -/

/-- `[p q]` under `%pick`. -/
theorem cons_pick_lawT {env : ShapeEnv} (H : ShEnvT (gul := gul) env) {sup : Option Nomm} {p q : Nomm} {l1 l2 l2' l : Laze S}
    {lack : Noun → Prop} (hl : Copy l1 l2' l) (hp : Past env p l2 l2')
    (h1 : SureLawT (gul := gul) env.cod sup p (fun _ => False) l1.sure) (h2 : SureLawT (gul := gul) env.cod sup q (fun _ => False) l2.sure) :
    SureLawT (gul := gul) env.cod sup (Nomm.cons p q) lack l.sure := by
  intro x ha hs hx t
  obtain ⟨hap, haq⟩ := ha.cons
  refine TLaw.of_step ?_
  simp only [nommStep]
  exact bin_T (gul := gul) H t hl hp h1 h2 hap haq hs hx

/-- `[%5 p q]`. -/
theorem five_lawT {env : ShapeEnv} (H : ShEnvT (gul := gul) env) {sup : Option Nomm} {p q : Nomm} {l1 l2 l2' l : Laze S}
    {lack : Noun → Prop} (hl : Copy l1 l2' l) (hp : Past env p l2 l2')
    (h1 : SureLawT (gul := gul) env.cod sup p (fun _ => False) l1.sure) (h2 : SureLawT (gul := gul) env.cod sup q (fun _ => False) l2.sure) :
    SureLawT (gul := gul) env.cod sup (Nomm.n5 p q) lack l.sure := by
  intro x ha hs hx t
  obtain ⟨hap, haq⟩ := ha.five
  refine TLaw.of_step ?_
  simp only [nommStep]
  exact bin_T (gul := gul) H t hl hp h1 h2 hap haq hs hx

/-- `[%12 p q]`. -/
theorem twelve_lawT {env : ShapeEnv} (H : ShEnvT (gul := gul) env) {sup : Option Nomm} {p q : Nomm} {l1 l2 l2' l : Laze S}
    {lack : Noun → Prop} (hl : Copy l1 l2' l) (hp : Past env p l2 l2')
    (h1 : SureLawT (gul := gul) env.cod sup p (fun _ => False) l1.sure) (h2 : SureLawT (gul := gul) env.cod sup q (fun _ => False) l2.sure) :
    SureLawT (gul := gul) env.cod sup (Nomm.n12 p q) lack l.sure := by
  intro x ha hs hx t
  obtain ⟨hap, haq⟩ := ha.twelve
  refine TLaw.of_step ?_
  simp only [nommStep]
  exact bin_T (gul := gul) H t hl hp h1 h2 hap haq hs hx

/-- The indirect call `[%2 p q ~]`. -/
theorem two_lawT {env : ShapeEnv} (H : ShEnvT (gul := gul) env) {sup : Option Nomm} {p q : Nomm} {l1 l2 l2' l : Laze S}
    {lack : Noun → Prop} (hl : Copy l1 l2' l) (hp : Past env p l2 l2')
    (h1 : SureLawT (gul := gul) env.cod sup p (fun _ => False) l1.sure) (h2 : SureLawT (gul := gul) env.cod sup q (fun _ => False) l2.sure) :
    SureLawT (gul := gul) env.cod sup (Nomm.n2 p q none) lack l.sure := by
  intro x ha hs hx t
  obtain ⟨hap, haq⟩ := ha.two
  refine TLaw.of_step ?_
  simp only [nommStep]
  exact bin_T (gul := gul) H t hl hp h1 h2 hap haq hs hx

/-- `[p q]` under `[%next laz]`: the halves of `+laze-split`. -/
theorem consNext_lawT {env : ShapeEnv} (H : ShEnvT (gul := gul) env) {sup : Option Nomm} {p q : Nomm}
    {laz hed tel hed' l1 l2 l2' l : Laze S} (hsp : lazeSplit laz = some (hed, tel)) (hph : Past env q hed hed')
    (h2 : SureLawT (gul := gul) env.cod sup q (fun v => ¬ HasS tel.sure v) l2.sure) (hp2 : Past env p l2 l2')
    (h1 : SureLawT (gul := gul) env.cod sup p (fun v => ¬ HasS hed'.sure v) l1.sure) (hl : Copy l1 l2' l) :
    SureLawT (gul := gul) env.cod sup (Nomm.cons p q) (fun v => ¬ HasS laz.sure v) l.sure := by
  intro x ha hs hx t
  obtain ⟨hap, haq⟩ := ha.cons
  have hsplit := lazeSplit_sure hsp
  refine TLaw.of_step ?_
  simp only [nommStep]
  by_cases hA : HasS l1.sure x
  · obtain ⟨hx2, hh⟩ := past_lacks hp2 (copy_lacks hl hx hA)
    exact out_tbind (cleanT H hh hap t) (Or.inl rfl) fun a _ _ =>
      out_tbind (h2 x haq hs hx2 t) (Or.inl rfl) fun b _ lb =>
        ⟨_, Ev.const _, Or.inr ⟨_, rfl, fun hh => lb (lazeSplitSure_has hsplit hh).2⟩⟩
  · refine out_tbind (h1 x hap hs hA t) (Or.inl rfl) fun a _ la => ?_
    obtain ⟨la', hh⟩ := past_lacks hph la
    exact out_tbind (cleanT H hh haq t) (Or.inl rfl) fun b _ _ =>
      ⟨_, Ev.const _, Or.inr ⟨_, rfl, fun hh => la' (lazeSplitSure_has hsplit hh).1⟩⟩

/-- `[%0 1]`. -/
theorem zero_one_lawT {code : Bell → Option Nomm} {sup : Option Nomm} {g : Laze S} :
    SureLawT (gul := gul) code sup (Nomm.n0 1) (fun v => ¬ HasS g.sure v) g.sure := by
  intro x _ _ hx t
  refine TLaw.of_step ?_
  simp only [nommStep, slot?_one]
  exact ⟨_, Ev.const _, Or.inr ⟨x, rfl, hx⟩⟩

/-- `[%0 ax]`: `+laze-from`. -/
theorem zero_lawT {code : Bell → Option Nomm} {sup : Option Nomm} {ax : Nat} {g l : Laze S}
    (hf : lazeFrom ax g = some l) : SureLawT (gul := gul) code sup (Nomm.n0 ax) (fun v => ¬ HasS g.sure v) l.sure := by
  intro x _ _ hx t
  have hfs := lazeFrom_sure hf
  refine TLaw.of_step ?_
  cases hsl : slot? ax x with
  | none =>
    simp only [nommStep, hsl]
    exact ⟨_, Ev.const _, Or.inl rfl⟩
  | some v =>
    simp only [nommStep, hsl]
    exact ⟨_, Ev.const _, Or.inr ⟨v, rfl, fun hh => hx (fromSureS_has hfs hsl hh)⟩⟩

/-- `[%3 p]`. -/
theorem three_lawT {code : Bell → Option Nomm} {sup : Option Nomm} {p : Nomm} {lack : Noun → Prop} {s : SureO S}
    (h : SureLawT (gul := gul) code sup p (fun _ => False) s) : SureLawT (gul := gul) code sup (Nomm.n3 p) lack s := by
  intro x ha hs hx t
  refine TLaw.of_step ?_
  simp only [nommStep]
  exact out_tbind (h x ha.three hs hx t) (Or.inl rfl) fun a _ la => la.elim

/-- `[%4 p]`. -/
theorem four_lawT {code : Bell → Option Nomm} {sup : Option Nomm} {p : Nomm} {lack : Noun → Prop} {s : SureO S}
    (h : SureLawT (gul := gul) code sup p (fun _ => False) s) : SureLawT (gul := gul) code sup (Nomm.n4 p) lack s := by
  intro x ha hs hx t
  refine TLaw.of_step ?_
  simp only [nommStep]
  exact out_tbind (h x ha.four hs hx t) (Or.inl rfl) fun a _ la => la.elim

/-- `[%6 p q r]`: the sure need is that of the test under `%pick`. -/
theorem six_lawT {code : Bell → Option Nomm} {sup : Option Nomm} {p q r' : Nomm} {lack : Noun → Prop}
    {lc lz l : Laze S} (h : SureLawT (gul := gul) code sup p (fun _ => False) lc.sure) (hl : Copy lc lz l)
    (hz : lz.sure = SureO.bunt) : SureLawT (gul := gul) code sup (Nomm.n6 p q r') lack l.sure := by
  intro x ha hs hx t
  refine TLaw.of_step ?_
  simp only [nommStep]
  exact out_tbind (h x ha.six.1 hs (copy_bunt_lacks hl hz hx) t) (Or.inl rfl) fun a _ la => la.elim

/-- `[%7 p q]`. -/
theorem seven_lawT {code : Bell → Option Nomm} (hc : CodeOK libT code) {sup : Option Nomm} {p q : Nomm}
    {lack : Noun → Prop} {lq l : Laze S} (hq : SureLawT (gul := gul) code (some p) q lack lq.sure)
    (hp : SureLawT (gul := gul) code sup p (fun v => ¬ HasS lq.sure v) l.sure) :
    SureLawT (gul := gul) code sup (Nomm.n7 p q) lack l.sure := by
  intro x ha hs hx t
  obtain ⟨hap, haq⟩ := ha.seven hc
  refine TLaw.of_step ?_
  simp only [nommStep]
  refine out_tbind (hp x hap hs hx t) (Or.inl rfl) fun a ea la => ?_
  obtain ⟨n, hpa⟩ := ea.exists
  exact hq a (haq n t a hpa) (fun s e => by cases e; exact ⟨x, n, t, hpa⟩) la t

/-- `[%10 [a v] q]`: `+laze-into`. -/
theorem ten_lawT {env : ShapeEnv} (H : ShEnvT (gul := gul) env) {sup : Option Nomm} {a : Nat} {v q : Nomm}
    {g don rec rec' lDon lDon' lRec l : Laze S} (hin : lazeInto a g = some (don, rec))
    (hpr : Past env v rec rec') (hd : SureLawT (gul := gul) env.cod sup v (fun u => ¬ HasS don.sure u) lDon.sure)
    (hpd : Past env q lDon lDon') (hrc : SureLawT (gul := gul) env.cod sup q (fun u => ¬ HasS rec'.sure u) lRec.sure)
    (hl : Copy lRec lDon' l) : SureLawT (gul := gul) env.cod sup (Nomm.n10 a v q) (fun u => ¬ HasS g.sure u) l.sure := by
  intro x ha hs hx t
  obtain ⟨hav, haq⟩ := ha.ten
  have hinto := lazeInto_sure hin
  refine TLaw.of_step ?_
  by_cases h0 : a = 0
  · simp only [nommStep, if_pos h0]
    exact ⟨_, Ev.const _, Or.inl rfl⟩
  simp only [nommStep, if_neg h0]
  have fin : ∀ xv tq, (¬ HasS don.sure xv ∨ ¬ HasS rec.sure tq) →
      ∃ r, SkaModel.Ev (fun _ : Nat => match edit? a xv tq with
        | none => some (Tone.two t)
        | some r => some (Tone.zero r)) r ∧ Out t (fun u => ¬ HasS g.sure u) r := by
    intro xv tq hlk
    cases he : edit? a xv tq with
    | none => exact ⟨_, Ev.const _, Or.inl rfl⟩
    | some e =>
      refine ⟨_, Ev.const _, Or.inr ⟨e, rfl, fun hh => ?_⟩⟩
      obtain ⟨k1, k2⟩ := lazeIntoSure_has hinto he hh
      exact hlk.elim (fun h => h k1) (fun h => h k2)
  by_cases hR : HasS lRec.sure x
  · obtain ⟨hxd, hh⟩ := past_lacks hpd (copy_lacks hl hx hR)
    exact out_tbind (cleanT H hh haq t) (Or.inl rfl) fun tq _ _ =>
      out_tbind (hd x hav hs hxd t) (Or.inl rfl) fun xv _ lv => fin xv tq (Or.inl lv)
  · refine out_tbind (hrc x haq hs hR t) (Or.inl rfl) fun tq _ lt => ?_
    obtain ⟨lt', hh⟩ := past_lacks hpr lt
    exact out_tbind (cleanT H hh hav t) (Or.inl rfl) fun xv _ _ => fin xv tq (Or.inr lt')

/-- A static hint that is not of `$hint-static`: the law of its body. -/
theorem hintS_lawT {code : Bell → Option Nomm} {sup : Option Nomm} {tag : Nat} {q : Nomm} {body : Noun}
    {lack : Noun → Prop} {s : SureO S} (h : SureLawT (gul := gul) code sup q lack s) :
    SureLawT (gul := gul) code sup (Nomm.n11s tag q body) lack s := by
  intro x ha hs hx t
  refine TLaw.of_step ?_
  simp only [nommStep]
  exact out_tbind (h x ha.hintS hs hx t) (Or.inl rfl) fun a _ la => ⟨_, Ev.const _, Or.inr ⟨a, rfl, la⟩⟩

/-- A dynamic hint that is not of `$hint-dynamic`, with a safe hint formula: the law of its body. -/
theorem hintD_safe_lawT {code : Bell → Option Nomm} {sup : Option Nomm} {tag : Nat} {h q : Nomm} {body : Noun}
    {lack : Noun → Prop} {s : SureO S} (hd : hintDynamic tag = false) (hsafe : safeNomm h = true)
    (hq : SureLawT (gul := (A 0)) code sup q lack s) : SureLawT (gul := (A 0)) code sup (Nomm.n11d tag h q body) lack s := by
  intro x ha hs hx t
  refine TLaw.of_step ?_
  simp only [nommStep, stopTag_dynamic hd, Bool.false_eq_true, if_false]
  exact out_tbind (safeT hsafe t x) (Or.inl rfl) fun c _ _ =>
    out_tbind (hq x ha.hintD.2 hs hx t) (Or.inl rfl) fun a _ la => ⟨_, Ev.const _, Or.inr ⟨a, rfl, la⟩⟩

/-- A dynamic hint that is not of `$hint-dynamic`: the need of the body past the hint formula. -/
theorem hintD_lawT {env : ShapeEnv} (H : ShEnvT (gul := gul) env) {sup : Option Nomm} {tag : Nat} {h q : Nomm} {body : Noun}
    {lack : Noun → Prop} {lf lf' lt l : Laze S} (hd : hintDynamic tag = false)
    (hq : SureLawT (gul := gul) env.cod sup q lack lf.sure) (hp : Past env h lf lf')
    (ht : SureLawT (gul := gul) env.cod sup h (fun _ => False) lt.sure) (hl : Copy lt lf' l) :
    SureLawT (gul := gul) env.cod sup (Nomm.n11d tag h q body) lack l.sure := by
  intro x ha hs hx t
  obtain ⟨hah, haq⟩ := ha.hintD
  refine TLaw.of_step ?_
  simp only [nommStep, stopTag_dynamic hd, Bool.false_eq_true, if_false]
  by_cases hT : HasS lt.sure x
  · obtain ⟨hxf, hh⟩ := past_lacks hp (copy_lacks hl hx hT)
    exact out_tbind (cleanT H hh hah t) (Or.inl rfl) fun c _ _ =>
      out_tbind (hq x haq hs hxf t) (Or.inl rfl) fun a _ la => ⟨_, Ev.const _, Or.inr ⟨a, rfl, la⟩⟩
  · exact out_tbind (ht x hah hs hT t) (Or.inl rfl) fun c _ la => la.elim

/-- A dynamic hint of `$hint-dynamic`: the sure need is that of the hint formula. -/
theorem hintDyn_lawT {code : Bell → Option Nomm} {sup : Option Nomm} {tag : Nat} {h q : Nomm} {body : Noun}
    {lack : Noun → Prop} {lt lz l : Laze S} (ht : SureLawT (gul := gul) code sup h (fun _ => False) lt.sure)
    (hl : Copy lt lz l) (hz : lz.sure = SureO.bunt) :
    SureLawT (gul := gul) code sup (Nomm.n11d tag h q body) lack l.sure := by
  intro x ha hs hx t
  refine TLaw.of_step ?_
  simp only [nommStep]
  exact out_tbind (ht x ha.hintD.1 hs (copy_bunt_lacks hl hz hx) t) (Or.inl rfl) fun c _ la => la.elim

/-- `%mean`: the sure need is that of the formula of the trap; its goal is the need of the bell where `+sound`
holds, and then no product lacks it. -/
theorem mean_lawT {code : Bell → Option Nomm} {sup : Option Nomm} {p q : Nomm} {b : Bell} {body : Noun}
    {k : Option Noun} {lack : Noun → Prop} {la lt lz l : Laze S}
    (hla : la.sure = SureO.bunt ∨
      ∃ ned, la.sure = ⟨ned, HoonSet.empty⟩ ∧ soundFar code 3 p ned = some true ∧ ordNoLax ned = true)
    (ht : SureLawT (gul := gul) code sup p (fun v => ¬ HasS la.sure v) lt.sure) (hl : Copy lt lz l)
    (hz : lz.sure = SureO.bunt) : SureLawT (gul := gul) code sup (Nomm.mean p b q body k) lack l.sure := by
  intro x ha hs hx t
  refine TLaw.of_step ?_
  simp only [nommStep]
  refine out_tbind (ht x ha.mean.1 hs (copy_bunt_lacks hl hz hx) t) (Or.inl rfl) fun a ea la' => ?_
  obtain ⟨n, hpa⟩ := ea.exists
  exfalso
  rcases hla with e | ⟨ned, e, hsd, hnl⟩
  · rw [e] at la'; exact la' (hasS_bunt a)
  · rw [e] at la'
    exact la' (hasS_ned (hasO_of_parts ned a hnl (soundFar_sound code 3 p ned hsd n t x a hpa)))

/-- **The direct call**: where the need of the callee is the goal of the subject formula (the call is not
soft), a subject that lacks it crashes the callee at once, and the callee RETURNS that crash: `+sound` excludes
the lack, or `+need-soft` is `|` and neither part is hinted, and then (SURE-READ-T) of the callee's sure need
applies. -/
theorem call_lawT {env : ShapeEnv} (H : ShEnvT (gul := gul) env) {sup : Option Nomm} {p q : Nomm} {b : Bell} {k : Option Noun}
    {lack : Noun → Prop} {lf0 lf ls l : Laze S}
    (h0 : SureLawT (gul := gul) env.cod sup q (fun _ => False) lf0.sure) (hpf : Past env p lf0 lf)
    (hls : SureLawT (gul := gul) env.cod sup p (fun v => ∃ ned, ¬ hasO ned v ∧ ordNoLax ned = true ∧
      softTest env p q b k ned (if env.jet b then NeedOrd.none else env.sure b) sup = some false) ls.sure)
    (hl : Copy ls lf l) : SureLawT (gul := gul) env.cod sup (Nomm.n2 p q (some (b, k))) lack l.sure := by
  intro x ha hs hx t
  obtain ⟨hap, haq, nb, hnb, hfit⟩ := ha.direct H.hc
  refine TLaw.of_step ?_
  simp only [nommStep, hnb, Option.bind_some]
  by_cases hA : HasS ls.sure x
  · obtain ⟨hx0, hh⟩ := past_lacks hpf (copy_lacks hl hx hA)
    exact out_tbind (cleanT H hh hap t) (Or.inl rfl) fun a _ _ =>
      out_tbind (h0 x haq hs hx0 t) (Or.inl rfl) fun _ _ lb => lb.elim
  · refine out_tbind (hls x hap hs hA t) (Or.inl rfl) fun a ea hlk => ?_
    obtain ⟨ned, hna, hnl, hst⟩ := hlk
    obtain ⟨n, hpa⟩ := ea.exists
    unfold softTest at hst
    cases hsd : soundS env (made p sup) ned with
    | none => rw [hsd] at hst; cases hst
    | some sd =>
      rw [hsd] at hst
      simp only [Option.bind_some] at hst
      cases sd with
      | true =>
        exfalso
        obtain ⟨x0, m', t', hm⟩ := made_prod (gul := gul) hpa hs
        exact hna (hasO_of_parts ned a hnl (soundFar_sound env.cod 3 _ ned hsd m' t' x0 a hm))
      | false =>
        simp only [Bool.false_eq_true, if_false] at hst
        obtain ⟨hns, hpq⟩ := orB_false hst
        obtain ⟨-, hhq⟩ := orB_false hpq
        refine out_tbind (cleanT H hhq haq t) (Or.inl rfl) fun g _ _ => ?_
        have hparts : hasPartsOrd ned a = false := by
          cases hpp : hasPartsOrd ned a with
          | false => rfl
          | true => exact absurd (hasO_of_parts ned a hnl hpp) hna
        obtain ⟨m1, hm1⟩ := sureAtT_of_sureReadAtT (gul := gul) (H.sure b) hns nb hnb a (hfit n t a hpa) hparts t
        exact ⟨_, Ev.nommF hm1, Or.inl rfl⟩

end Drv
end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec.Drv in
#print axioms call_lawT
open Formalization.SkaModel.RunSpec.Drv in
#print axioms ten_lawT
open Formalization.SkaModel.RunSpec.Drv in
#print axioms consNext_lawT
