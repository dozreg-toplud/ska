import proofs.Link.Interpreter.EvalPole
import proofs.generated.Pill.Arm.Eval_blob
import proofs.generated.Pill.Arm.Eval_top
import proofs.Link.Hoon.TreapList
import proofs.Link.Interpreter.MinkPill
import proofs.Sound.Interpreter.Interp
import core.Statement
import proofs.Nock.Hot
import proofs.Nock.Spec
import proofs.Link.Interpreter.DireLaws
import proofs.Link.Interpreter.EvalParts
import proofs.Link.Interpreter.EvalSane
import proofs.Total.InterpKeeps

/-!
# The ops of `+eval-pole` that leave the function

`%nok` slams `+eval-top`, the calls poke the compiler with `%dire` and run the
callee with `+eval-blob`.  Here what `+eval-top` and `+eval-blob` compute is a
parameter: an oracle of `Interp.lean` whose answers are what the pill's gates
return on the same nouns.  The compiler's state is the noun `cr` of the
compiler's core, the tail of the interpreter core `icore cr`; each call
returns a new one, which the gate installs (`10 [31 0 5]`) before it goes on.

What the arms read through `cr` is layer 2 at `read.layer2.axis` of the
interpreter core (`CorIn`): the oracles must return cores that keep it.

The model is the interpreter with its assertions (`proofs/Sound/Interpreter/Checked.lean`): the gate
`+eval-blob` is `execBlobC` with `evalSane` for the check of the function, its loop is `execBlobH`.
-/

namespace Formalization
namespace Compiler

open Nock Pill SkaModel Hoon

/-- The interpreter core with the compiler's core `cr` as its tail. -/
abbrev icore (cr : Noun) : Noun := C interp.battery cr

/-- `(poke ovo)` on the compiler's core `cr`, as the interpreter's arms run it:
pull the arm at `axPoke` of `core/Statement.lean`, put the sample in, kick. -/
def pokeN (cr ovo : Noun) : Option Noun :=
  ((slot? Ska.axPoke cr).bind fun a => nock cr a).bind fun g =>
    (edit? 6 ovo g).bind fun g' => (slot? 2 g').bind fun f => nock g' f

/-- The compilers' cores that the pill's `cor` becomes by the pokes that are issued
(`Ska.Issued`): `%full` and `%fast` from outside (`Outer` of `core/Statement.lean`), `%full`
and `%dire` by the interpreter.  The code of `+poke` is part of the core it runs on, so a
statement about the poke of every core holds only on cores whose code is the pill's: these
are. -/
inductive PokeReach : Noun → Prop where
  | start : PokeReach cor
  | poke {c ovo p c' : Noun} : PokeReach c → pokeN c ovo = some (C p c') → Ska.Issued ovo →
      PokeReach c'

/-- What the interpreter's arms read through the compiler's core: layer 2 at
`read.layer2.axis` of the interpreter core, and layer 4 (where `+eval-top`
pulls `+mink`) two cores above it; and the core is one that the pill's
compiler reaches by pokes (`PokeReach`), so that what its `+poke` does is
the pill's. -/
def CorIn (cr : Noun) : Prop :=
  slot? read.layer2.axis (icore cr) = some layer2 ∧
    slot? (read.layer2.axis / 4) (icore cr) = some layer4 ∧ PokeReach cr

theorem regsIn_icore {cr : Noun} (h : CorIn cr) : RegsIn mugF (icore cr) :=
  ⟨layer2, h.1, by.arm_at, need.arm_at, someIn_layer2, gorIn_morIn_layer2.1, gorIn_morIn_layer2.2⟩


theorem evalPoleIn_icore {cr : Noun} (h : CorIn cr) : EvalPoleIn (icore cr) := by
  refine ⟨?_, ?_, ?_, regsIn_icore h⟩
  · have := move.arm_at; rw [interp_eq] at this; simpa [move.axis, nock_exec] using this
  · have := read.arm_at; rw [interp_eq] at this; simpa [read.axis, nock_exec] using this
  · have := store.arm_at; rw [interp_eq] at this; simpa [store.axis, nock_exec] using this

/-- The product of `+eval-pole` with the compiler's core it ends with. -/
def poleOutS (r : Tone × TreapMap mugF (Option Noun) × Trace × Noun) : Noun :=
  C r.1.toNoun (C (HoonMap.toNoun (unitNoun id) r.2.1) (C (listNoun Frame.toNoun r.2.2.1) r.2.2.2))

/-- The noun of a result of `+eval-top` or `+eval-blob`: `[tone cor]`. -/
def resN (r : Tone × Noun) : Noun := C r.1.toNoun r.2

/-- The sample of `+eval-pole`, in its context `icore cr`. -/
abbrev poleS (cr : Noun) (pole : Pole) (regs : TreapMap mugF (Option Noun)) (trace : Trace) (scry : Noun) :
    Noun :=
  C eval_pole.battery (C (C pole.toNoun
    (C (C (HoonMap.toNoun (unitNoun id) regs) (listNoun Frame.toNoun trace)) scry)) (icore cr))

/-- The gate of `+eval-top` slammed on `[[u f] scry]` in `icore cr`. -/
abbrev topS (cr u f scry : Noun) : Noun :=
  C eval_top.battery (C (C (C u f) scry) (icore cr))

@[nock_exec] theorem eval_top_arm (c : Noun) :
    nock c eval_top.arm = some (C eval_top.battery (C (C (C (A 0) (A 0)) (A 0)) c)) := by
  nock_open eval_top.arm; simp only [nock_exec]

theorem weld_listNoun (c : Noun) (l l' : Trace) :
    nock (C weld.battery (C (C (listNoun Frame.toNoun l) (listNoun Frame.toNoun l')) c))
      weld.battery = some (listNoun Frame.toNoun (l ++ l')) := by
  rw [listNoun_eq_listN, listNoun_eq_listN, weld_gate_list, listNoun_eq_listN, List.map_append]

set_option maxHeartbeats 4000000 in
/-- `+eval-pole` on `%nok`: `+eval-top` on the two registers, whose tone is
stored, ends the block or has the trace welded on. -/
theorem eval_pole_nok (cr : Noun) (hc : CorIn cr) (lib : Lib) (O : Oracle Noun) (scry : Noun)
    (u f d : Nat) (regs : TreapMap mugF (Option Noun)) (trace : Trace)
    (htop : ∀ vu vf, SkaModel.read u regs = some vu → SkaModel.read f regs = some vf →
      nock (topS cr vu vf scry) eval_top.battery = (O.nok cr vu vf scry).map resN)
    (hgood : ∀ vu vf r, SkaModel.read u regs = some vu → SkaModel.read f regs = some vf →
      O.nok cr vu vf scry = some r → CorIn r.2) :
    nock (poleS cr (Pole.nok u f d) regs trace scry) eval_pole.battery
      = (execPole lib O scry cr (Pole.nok u f d) regs trace).map poleOutS := by
  have hpi := evalPoleIn_icore hc
  obtain ⟨_, hrd, _, hrc⟩ := hpi
  have hld := eval_pole_load (icore cr) hrd hrc regs
  have htarm := eval_top.arm_at cr
  simp only [eval_top.axis] at htarm
  cases e1 : SkaModel.read u regs with
  | none =>
    nock_open eval_pole.battery
    simp [nock_exec, Pole.toNoun, Tag.nok, hld, e1, execPole, htarm]
  | some vu =>
  cases e2 : SkaModel.read f regs with
  | none =>
    nock_open eval_pole.battery
    simp [nock_exec, Pole.toNoun, Tag.nok, hld, e1, e2, execPole, htarm]
  | some vf =>
  have ht := htop vu vf e1 e2
  cases e3 : O.nok cr vu vf scry with
  | none =>
    rw [e3] at ht
    nock_open eval_pole.battery
    simp [nock_exec, Pole.toNoun, Tag.nok, hld, e1, e2, e3, execPole, htarm, ht]
  | some r =>
    obtain ⟨ton, cr'⟩ := r
    have hc' := hgood vu vf _ e1 e2 e3
    rw [e3] at ht
    have hsm := store_model (icore cr') (regsIn_icore hc')
    have hl2 : slot? read.layer2.axis (icore cr') = some layer2 := hc'.1
    simp only [read.layer2.axis, icore, nock_exec] at hl2
    rcases ton with p | b | tr
    · nock_open eval_pole.battery
      simp [nock_exec, Pole.toNoun, Tag.nok, hld, e1, e2, e3, execPole, htarm, ht, resN,
        Tone.toNoun, hsm, poleOutS, store_arm]
    · nock_open eval_pole.battery
      simp [nock_exec, Pole.toNoun, Tag.nok, hld, e1, e2, e3, execPole, htarm, ht, resN,
        Tone.toNoun, poleOutS]
    · nock_open eval_pole.battery
      simp [nock_exec, Pole.toNoun, Tag.nok, hld, e1, e2, e3, execPole, htarm, ht, resN,
        Tone.toNoun, poleOutS, hl2, weld.arm_at, weld_arm, weld_listNoun]

/-! ## The calls -/

/-- **The pill link of `+poke` at the core `cr`.**  On the ova that come from outside (`Ska.Outer`: `%full`,
`%fast`) the poke of `cr` IS the model `pk`, an equality of options.  On a `%dire` ovum, which only the
interpreter issues, it is ONE-WAY: where the model returns, the Nock returns that.  (Nothing is asked of a
`%dire` poke where the model does not return: the interpreter pokes `%dire` at the bells of the call ops of
straights that a poke returned, where the model does return: `SkaModel.DireLaws`.) -/
def PokeAt (pk : Noun → Ovum → Option (SkaModel.Prod (TreapMap mugF) × Noun)) (cr : Noun) : Prop :=
  (∀ ov, Ska.Outer ov.toNoun → pokeN cr ov.toNoun = (pk cr ov).map fun r => C r.1.toNoun r.2) ∧
    ∀ b m r, pk cr (Ovum.dire b m) = some r → pokeN cr (Ovum.dire b m).toNoun = some (C r.1.toNoun r.2)

/-- The poke of `cr` is the model `pk` as `PokeAt` says, and every core it returns on an issued ovum (`%full`,
`%fast`, `%dire`: `Ska.Issued`) keeps what the interpreter reads through it. -/
def PokeIs (pk : Noun → Ovum → Option (SkaModel.Prod (TreapMap mugF) × Noun)) (cr : Noun) : Prop :=
  PokeAt pk cr ∧ ∀ ov r, pk cr ov = some r → Ska.Issued ov.toNoun → CorIn r.2

theorem iss_dire (b : Bell) (m : Bool) : Ska.Issued (Ovum.dire b m).toNoun :=
  Or.inr ⟨b.toNoun, flag m, rfl⟩

theorem iss_full (s f : Noun) : Ska.Issued (Ovum.full s f).toNoun :=
  Or.inl (Or.inl ⟨s, f, rfl⟩)

theorem out_full (s f : Noun) : Ska.Outer (Ovum.full s f).toNoun := Or.inl ⟨s, f, rfl⟩

theorem out_fast (r : Bool) (p : Noun) : Ska.Outer (Ovum.fast r p).toNoun := Or.inr ⟨flag r, p, rfl⟩

/-- Where the model returns on an issued ovum, the Nock returns that. -/
theorem PokeAt.some {pk : Noun → Ovum → Option (SkaModel.Prod (TreapMap mugF) × Noun)} {cr : Noun}
    (h : PokeAt pk cr) {ov : Ovum} (hiss : Ska.Issued ov.toNoun) {r : SkaModel.Prod (TreapMap mugF) × Noun}
    (e : pk cr ov = some r) : pokeN cr ov.toNoun = some (C r.1.toNoun r.2) := by
  cases ov with
  | full s f => rw [h.1 _ (out_full s f), e]; rfl
  | fast rs p => rw [h.1 _ (out_fast rs p), e]; rfl
  | dire b m => exact h.2 b m r e
  | jets p =>
    rcases hiss with (⟨s, f, e'⟩ | ⟨r', q, e'⟩) | ⟨b, m, e'⟩ <;>
      simp [Ovum.toNoun, T3, Tag.jets, Ska.full, Ska.fast, Ska.dire] at e'

/-- The gate of `+eval-blob` on `[[regs trace] b s params scry ret]` in `icore cr`. -/
abbrev blobS (cr : Noun) (regs : TreapMap mugF (Option Noun)) (trace : Trace) (b : Blob)
    (s : Straight (TreapMap mugF)) (params : List (Option Nat)) (scry : Noun) (ret : Rets) : Noun :=
  C eval_blob.battery (C (C (C (HoonMap.toNoun (unitNoun id) regs) (listNoun Frame.toNoun trace))
    (C b.toNoun (C s.toNoun (C (argsN params) (C scry ret.toNoun))))) (icore cr))

set_option maxHeartbeats 4000000 in
/-- The loop of `%cal` that puts the values of the registers `v` in the
registers `r, r+1, ...` of `out`, reading them through `+read` of `regs`.  Where the list ends it asserts
that the next register is the count `n` of the callee's arguments, which it reads in the product
`[x0 x1 [nd n bl] nw]` of the poke. -/
theorem eval_pole_loop (cr : Noun) (hc : CorIn cr) (x0 x1 nd bl nw an : Noun) (n : Nat) (d : Nat)
    (regs : TreapMap mugF (Option Noun)) (tn scry : Noun) :
    ∀ (v : List Nat) (r : Nat) (out : TreapMap mugF (Option Noun)),
    nock (C eval_pole.loop (C (A r) (C (HoonMap.toNoun (unitNoun id) out)
        (C (C x0 (C x1 (C (C nd (C (A n) bl)) nw))) (C eval_pole.battery
        (C (C (C (A Tag.cal) (C an (C (listNoun A v) (A d)))) (C (C (HoonMap.toNoun (unitNoun id) regs) tn) scry))
          (icore cr))))))) eval_pole.loop
      = (v.mapM (SkaModel.read · regs)).bind fun vs =>
          if n = r + vs.length then some (HoonMap.toNoun (unitNoun id) (regsFrom r vs out)) else none := by
  have hpi := evalPoleIn_icore hc
  obtain ⟨_, hrd, _, hrc⟩ := hpi
  have hld := eval_pole_load (icore cr) hrd hrc regs
  have hl2 : slot? read.layer2.axis (icore cr) = some layer2 := hc.1
  simp only [read.layer2.axis, icore, nock_exec] at hl2
  obtain ⟨hgor, hmor⟩ := gorIn_morIn_layer2
  intro v
  induction v with
  | nil =>
    intro r out
    nock_open eval_pole.loop
    by_cases hn : n = r
    · subst hn
      simp [nock_exec, listNoun, regsFrom]
    · have hn' : ¬ r = n := fun h => hn h.symm
      simp [nock_exec, listNoun, regsFrom, hn, hn']
  | cons x v ih =>
    intro r out
    cases e : SkaModel.read x regs with
    | none =>
      nock_open eval_pole.loop
      simp [nock_exec, listNoun, hld, e]
    | some vx =>
      have hput := putF_hoonMap (unitNoun id) out r (some vx)
      simp only [unitNoun, id_eq] at hput
      nock_open eval_pole.loop
      simp [nock_exec, listNoun, hld, e, hl2, by.arm_at, by_arm, by.put.arm_at, put_arm,
        put_gate layer2 ⟨hgor, hmor⟩ _ _ _ _ hput, ih, List.mapM_cons]
      cases List.mapM (fun x => SkaModel.read x regs) v <;> simp [regsFrom, Nat.add_assoc, Nat.add_comm 1]

/-- What `+eval-pole` reads through a core after a call: layer 2, as facts in
the form the executor leaves them. -/
theorem corIn_facts {cr : Noun} (hc : CorIn cr) :
    (∀ r v (regs : TreapMap mugF (Option Noun)),
      nock (C store.battery (C (C (A r) (C v (HoonMap.toNoun (unitNoun id) regs))) (icore cr))) store.battery
        = some (HoonMap.toNoun (unitNoun id) (SkaModel.store r v regs))) ∧
    slot? read.layer2.axis (icore cr) = some layer2 :=
  ⟨store_model (icore cr) (regsIn_icore hc), hc.1⟩

/-- What `+eval-blob` reads through the compiler's core for the products in parts: the library core, where it
pulls `+eval-parts` and `+eval-box`, and the map `rets.cache` of the state, whose entries are those of the
reader `rt`. -/
def RetsIn (rt : Noun → Bell → Option Rets) (cr : Noun) : Prop :=
  slot? 15 cr = some lib4 ∧
    ∃ m, slot? 1918 cr = some m ∧ ∀ a : Bell, getF mugF a.toNoun m = some (unitNoun Rets.toNoun (rt cr a))

/-- `(~(gut by rets.cache.state) a ~)`: the shape of the callee `a`, `~` for a callee with no entry. -/
theorem gut_rets (m : Noun) (R : Bell → Option Rets)
    (hm : ∀ a : Bell, getF mugF a.toNoun m = some (unitNoun Rets.toNoun (R a))) (a : Bell) :
    nock (C by.gut.battery (C (C a.toNoun (A 0)) (C by.battery (C m layer2)))) by.gut.battery
      = some ((R a).getD Rets.one).toNoun := by
  have hf : FallIn layer2 ∧ SomeIn layer2 ∧ GorIn mugF layer2 :=
    ⟨fall.arm_at, someIn_layer2, gorIn_morIn_layer2.1⟩
  cases e : R a with
  | none =>
    have h := gut_gate layer2 hf a.toNoun (A 0) m (A 0) (by simpa [e, unitNoun] using hm a) (Or.inl rfl)
    simpa [Rets.toNoun] using h
  | some x =>
    have h := gut_gate layer2 hf a.toNoun (A 0) m (C (A 0) x.toNoun) (by simpa [e, unitNoun] using hm a)
      (Or.inr ⟨_, rfl⟩)
    simpa using h

set_option maxHeartbeats 8000000 in
/-- `+eval-pole` on `%cal`: poke `%dire`, put the arguments in registers
`0 ..`, run block `0` of the callee with `+eval-blob`, and store the product. -/
theorem eval_pole_cal (cr : Noun) (hc : CorIn cr) (lib : Lib)
    (pk : Noun → Ovum → Option (SkaModel.Prod (TreapMap mugF) × Noun)) (hpk : PokeIs pk cr)
    (OR : RetMode → Oracle Noun) (nk : Noun → Noun → Noun → Noun → Option (Tone × Noun))
    (rt : Noun → Bell → Option Rets)
    (scry : Noun) (a : Bell) (v : List Nat) (d : Nat) (regs : TreapMap mugF (Option Noun)) (trace : Trace)
    (hret : ∃ r, pk cr (Ovum.dire a false) = some r)
    (hR : ∀ p cr', pk cr (Ovum.dire a false) = some (p, cr') → RetsIn rt cr')
    (hO : ∀ b c new cr' vs b0, pk cr (Ovum.dire a false) = some (SkaModel.Prod.ir b c new, cr') →
      v.mapM (SkaModel.read · regs) = some vs → HoonMap.get c.blocks 0 = some b0 →
      nock (blobS cr' (regsOf vs) trace b0 c [] scry ((rt cr' a).getD Rets.one)) eval_blob.battery
        = (execBlobC lib evalSane OR c scry ((rt cr' a).getD Rets.one) cr' (regsOf vs) trace b0 []).map resN ∧
      ∀ r, execBlobC lib evalSane OR c scry ((rt cr' a).getD Rets.one) cr' (regsOf vs) trace b0 [] = some r →
        CorIn r.2 ∧ RetsIn rt r.2) :
    nock (poleS cr (Pole.cal a v d) regs trace scry) eval_pole.battery
      = (execPole lib ⟨callBodyH lib pk rt evalSane OR RetMode.own, nk, rt⟩ scry cr (Pole.cal a v d) regs
          trace).map poleOutS := by
  obtain ⟨hpkN, hpkG⟩ := hpk
  obtain ⟨⟨p, cr'⟩, e1⟩ := hret
  obtain ⟨-, m, hm, hget⟩ := hR _ _ e1
  have hgut := gut_rets m (rt cr') hget a
  have hp := hpkN.2 a false _ e1
  simp only [pokeN, Ska.axPoke, Ovum.toNoun, flag, Bool.false_eq_true, ite_false, Tag.dire] at hp
  have hc' := hpkG _ _ e1 (iss_dire _ _)
  have hpi := evalPoleIn_icore hc'
  obtain ⟨_, hrd, _, hrc⟩ := hpi
  have hl2 : slot? read.layer2.axis (icore cr') = some layer2 := hc'.1
  simp only [read.layer2.axis, icore, nock_exec] at hl2
  have hneed : NeedIn layer2 := need.arm_at
  have hsome := someIn_layer2
  have hgor := gorIn_morIn_layer2.1
  rcases p with _ | ⟨b, c, new⟩ | ps
  · nock_open eval_pole.battery
    simp [nock_exec, Pole.toNoun, Tag.cal, Tag.nok, Tag.dire, hp, execPole, callBodyH, e1,
      SkaModel.Prod.toNoun]
  rotate_left
  · nock_open eval_pole.battery
    simp [nock_exec, Pole.toNoun, Tag.cal, Tag.nok, Tag.dire, Tag.ir, Tag.drop, hp, execPole,
      callBodyH, e1, SkaModel.Prod.toNoun]
  have hloop := eval_pole_loop cr' hc' (A Tag.ir) b.toNoun c.need.toNoun
    (HoonMap.toNoun Blob.toNoun c.blocks) new a.toNoun c.nargs d
    regs (listNoun Frame.toNoun trace) scry v 0 HoonMap.empty
  simp only [Tag.ir, Tag.cal, icore, HoonMap.toNoun_empty, Nat.zero_add] at hloop
  cases e2 : v.mapM (SkaModel.read · regs) with
  | none =>
    rw [e2] at hloop
    nock_open eval_pole.battery
    simp [nock_exec, Pole.toNoun, Tag.cal, Tag.nok, Tag.dire, Tag.ir, hp, execPole, callBodyH, e1,
      SkaModel.Prod.toNoun, hloop, e2, Straight.toNoun]
  | some vs =>
  rw [e2] at hloop
  simp only [Option.bind_some] at hloop
  rw [show regsFrom 0 vs HoonMap.empty = regsOf vs from rfl] at hloop
  by_cases hn : c.nargs = vs.length
  rotate_left
  · rw [ite_eq_right hn] at hloop
    have hif : (c.nargs = vs.length) = False := eq_false hn
    nock_open eval_pole.battery
    simp [nock_exec, Pole.toNoun, Tag.cal, Tag.nok, Tag.dire, Tag.ir, hp, execPole, callBodyH, e1,
      SkaModel.Prod.toNoun, hloop, e2, Straight.toNoun, hif]
  rw [ite_eq_left hn] at hloop
  have hif : (c.nargs = vs.length) = True := eq_true hn
  have hg := getF_hoonMap Blob.toNoun c.blocks 0
  cases e3 : HoonMap.get c.blocks 0 with
  | none =>
    rw [e3] at hg
    nock_open eval_pole.battery
    simp [nock_exec, Pole.toNoun, Tag.cal, Tag.nok, Tag.dire, Tag.ir, hp, execPole, callBodyH, e1,
      SkaModel.Prod.toNoun, hloop, e2, Straight.toNoun, hl2, by.arm_at, by_arm, by.got.arm_at,
      got_arm, got_gate_nil layer2 ⟨hneed, hsome, hgor⟩ _ _ hg, execEntryH, e3, by.gut.arm_at, gut_arm, hm, hgut,
      hif]
  | some b0 =>
  rw [e3] at hg
  obtain ⟨hb, hbg⟩ := hO b c new cr' vs b0 e1 e2 e3
  cases e4 : execBlobC lib evalSane OR c scry ((rt cr' a).getD Rets.one) cr' (regsOf vs) trace b0 [] with
  | none =>
    rw [e4] at hb
    simp only [blobS, icore, Straight.toNoun, argsN, listNoun] at hb
    nock_open eval_pole.battery
    simp [nock_exec, Pole.toNoun, Tag.cal, Tag.nok, Tag.dire, Tag.ir, hp, execPole, callBodyH, e1,
      SkaModel.Prod.toNoun, hloop, e2, Straight.toNoun, hl2, by.arm_at, by_arm, by.got.arm_at,
      got_arm, got_gate layer2 ⟨hneed, hsome, hgor⟩ _ _ _ hg, execEntryH, e3, unitNoun,
      eval_blob.arm, hb, argsN, listNoun, e4, by.gut.arm_at, gut_arm, hm, hgut, hif]
  | some r =>
  obtain ⟨ton, cr''⟩ := r
  obtain ⟨hc'', hR''⟩ := hbg _ e4
  obtain ⟨-, m2, hm2, hget2⟩ := hR''
  have hgut2 := gut_rets m2 (rt cr'') hget2 a
  rw [e4] at hb
  simp only [blobS, icore, Straight.toNoun, argsN, listNoun] at hb
  obtain ⟨hsm, hl2''⟩ := corIn_facts hc''
  simp only at hsm hl2''
  simp only [read.layer2.axis, icore, nock_exec] at hl2''
  rcases ton with q | q | q
  · by_cases hst : (rt cr'' a).getD Rets.one = (rt cr' a).getD Rets.one
    · rw [hst] at hgut2
      nock_open eval_pole.battery
      simp [nock_exec, Pole.toNoun, Tag.cal, Tag.nok, Tag.dire, Tag.ir, hp, execPole, callBodyH, e1,
        SkaModel.Prod.toNoun, hloop, e2, Straight.toNoun, hl2, by.arm_at, by_arm, by.got.arm_at,
        got_arm, got_gate layer2 ⟨hneed, hsome, hgor⟩ _ _ _ hg, execEntryH, e3, unitNoun,
        eval_blob.arm, hb, argsN, listNoun, resN, Tone.toNoun, afterCall, poleOutS, hsm, e4,
        store_arm, by.gut.arm_at, gut_arm, hm, hgut, hl2'', hm2, hgut2, hst, hif]
    · have hne : ¬ ((rt cr' a).getD Rets.one).toNoun = ((rt cr'' a).getD Rets.one).toNoun :=
        fun h => hst (Rets.noun_inj h).symm
      have hne' : ¬ ((rt cr'' a).getD Rets.one).toNoun = ((rt cr' a).getD Rets.one).toNoun :=
        fun h => hst (Rets.noun_inj h)
      nock_open eval_pole.battery
      simp [nock_exec, Pole.toNoun, Tag.cal, Tag.nok, Tag.dire, Tag.ir, hp, execPole, callBodyH, e1,
        SkaModel.Prod.toNoun, hloop, e2, Straight.toNoun, hl2, by.arm_at, by_arm, by.got.arm_at,
        got_arm, got_gate layer2 ⟨hneed, hsome, hgor⟩ _ _ _ hg, execEntryH, e3, unitNoun,
        eval_blob.arm, hb, argsN, listNoun, resN, Tone.toNoun, afterCall, poleOutS, hsm, e4,
        store_arm, by.gut.arm_at, gut_arm, hm, hgut, hl2'', hm2, hgut2, hst, hne, hne', hif]
  all_goals
    nock_open eval_pole.battery
    simp [nock_exec, Pole.toNoun, Tag.cal, Tag.nok, Tag.dire, Tag.ir, hp, execPole, callBodyH, e1,
      SkaModel.Prod.toNoun, hloop, e2, Straight.toNoun, hl2, by.arm_at, by_arm, by.got.arm_at,
      got_arm, got_gate layer2 ⟨hneed, hsome, hgor⟩ _ _ _ hg, execEntryH, e3, unitNoun,
      eval_blob.arm, hb, argsN, listNoun, resN, Tone.toNoun, afterCall, poleOutS, hsm, e4,
      store_arm, by.gut.arm_at, gut_arm, hm, hgut, hif]

set_option maxHeartbeats 8000000 in
/-- `+eval-pole` on `%csl`: poke `%dire` for a call whose subject goes whole,
in register `0`, run block `0` of the callee and store the product. -/
theorem eval_pole_csl (cr : Noun) (hc : CorIn cr) (lib : Lib)
    (pk : Noun → Ovum → Option (SkaModel.Prod (TreapMap mugF) × Noun)) (hpk : PokeIs pk cr)
    (OR : RetMode → Oracle Noun) (nk : Noun → Noun → Noun → Noun → Option (Tone × Noun))
    (rt : Noun → Bell → Option Rets)
    (scry : Noun) (a : Bell) (sr : Nat) (d : Nat) (regs : TreapMap mugF (Option Noun)) (trace : Trace)
    (hret : ∃ r, pk cr (Ovum.dire a true) = some r)
    (hO : ∀ b c new cr' vs0 b0, pk cr (Ovum.dire a true) = some (SkaModel.Prod.ir b c new, cr') →
      SkaModel.read sr regs = some vs0 → HoonMap.get c.blocks 0 = some b0 →
      nock (blobS cr' (regsOf [vs0]) trace b0 c [] scry Rets.one) eval_blob.battery
        = (execBlobC lib evalSane OR c scry Rets.one cr' (regsOf [vs0]) trace b0 []).map resN ∧
      ∀ r, execBlobC lib evalSane OR c scry Rets.one cr' (regsOf [vs0]) trace b0 [] = some r → CorIn r.2) :
    nock (poleS cr (Pole.csl a sr d) regs trace scry) eval_pole.battery
      = (execPole lib ⟨callBodyH lib pk rt evalSane OR RetMode.own, nk, rt⟩ scry cr (Pole.csl a sr d) regs
          trace).map poleOutS := by
  obtain ⟨hpkN, hpkG⟩ := hpk
  obtain ⟨⟨p, cr'⟩, e1⟩ := hret
  have hp := hpkN.2 a true _ e1
  simp only [pokeN, Ska.axPoke, Ovum.toNoun, flag, ite_true, Tag.dire] at hp
  have hc' := hpkG _ _ e1 (iss_dire _ _)
  have hpi := evalPoleIn_icore hc'
  obtain ⟨_, hrd, _, hrc⟩ := hpi
  have hl2 : slot? read.layer2.axis (icore cr') = some layer2 := hc'.1
  simp only [read.layer2.axis, icore, nock_exec] at hl2
  have hneed : NeedIn layer2 := need.arm_at
  have hsome := someIn_layer2
  have hgor := gorIn_morIn_layer2.1
  rcases p with _ | ⟨b, c, new⟩ | ps
  · nock_open eval_pole.battery
    simp [nock_exec, Pole.toNoun, Tag.csl, Tag.cal, Tag.nok, Tag.dire, hp, execPole, callBodyH, e1,
      SkaModel.Prod.toNoun]
  rotate_left
  · nock_open eval_pole.battery
    simp [nock_exec, Pole.toNoun, Tag.csl, Tag.cal, Tag.nok, Tag.dire, Tag.ir, Tag.drop, hp, execPole,
      callBodyH, e1, SkaModel.Prod.toNoun]
  have hpi' := evalPoleIn_icore hc'
  obtain ⟨_, hrd', _, hrc'⟩ := hpi'
  have hld := eval_pole_load (icore cr') hrd' hrc' regs
  by_cases hn : c.nargs = 1
  rotate_left
  · have hif : (c.nargs = 1) = False := eq_false hn
    have hif' : (1 = c.nargs) = False := eq_false fun h => hn h.symm
    nock_open eval_pole.battery
    simp [nock_exec, Pole.toNoun, Tag.csl, Tag.csl, Tag.cal, Tag.nok, Tag.dire, Tag.ir, hp, execPole,
      callBodyH, e1, SkaModel.Prod.toNoun, hld, Straight.toNoun, hif, hif']
  have hif : (c.nargs = 1) = True := eq_true hn
  have hif' : (1 = c.nargs) = True := eq_true hn.symm
  cases e2 : SkaModel.read sr regs with
  | none =>
    nock_open eval_pole.battery
    simp [nock_exec, Pole.toNoun, Tag.csl, Tag.csl, Tag.cal, Tag.nok, Tag.dire, Tag.ir, hp, execPole,
      callBodyH, e1, SkaModel.Prod.toNoun, hld, e2, Straight.toNoun, hif, hif']
  | some vs0 =>
  have hreg : HoonMap.toNoun (unitNoun id) (regsOf [vs0] : TreapMap mugF (Option Noun))
      = C (C (A 0) (C (A 0) vs0)) (C (A 0) (A 0)) := rfl
  have hg := getF_hoonMap Blob.toNoun c.blocks 0
  cases e3 : HoonMap.get c.blocks 0 with
  | none =>
    rw [e3] at hg
    nock_open eval_pole.battery
    simp [nock_exec, Pole.toNoun, Tag.csl, Tag.cal, Tag.nok, Tag.dire, Tag.ir, hp, execPole, callBodyH, e1,
      SkaModel.Prod.toNoun, hld, e2, hreg, Straight.toNoun, hl2, by.arm_at, by_arm, by.got.arm_at,
      got_arm, got_gate_nil layer2 ⟨hneed, hsome, hgor⟩ _ _ hg, execEntryH, e3, hif, hif']
  | some b0 =>
  rw [e3] at hg
  obtain ⟨hb, hbg⟩ := hO b c new cr' vs0 b0 e1 e2 e3
  cases e4 : execBlobC lib evalSane OR c scry Rets.one cr' (regsOf [vs0]) trace b0 [] with
  | none =>
    rw [e4] at hb
    simp only [blobS, icore, Straight.toNoun, argsN, listNoun, hreg, Rets.toNoun] at hb
    nock_open eval_pole.battery
    simp [nock_exec, Pole.toNoun, Tag.csl, Tag.cal, Tag.nok, Tag.dire, Tag.ir, hp, execPole, callBodyH, e1,
      SkaModel.Prod.toNoun, hld, e2, hreg, Straight.toNoun, hl2, by.arm_at, by_arm, by.got.arm_at,
      got_arm, got_gate layer2 ⟨hneed, hsome, hgor⟩ _ _ _ hg, execEntryH, e3, unitNoun,
      eval_blob.arm, hb, argsN, listNoun, e4, hif, hif']
  | some r =>
  obtain ⟨ton, cr''⟩ := r
  have hc'' := hbg _ e4
  rw [e4] at hb
  simp only [blobS, icore, Straight.toNoun, argsN, listNoun, hreg, Rets.toNoun] at hb
  obtain ⟨hsm, hl2''⟩ := corIn_facts hc''
  simp only at hsm hl2''
  rcases ton with q | q | q
  all_goals
    nock_open eval_pole.battery
    simp [nock_exec, Pole.toNoun, Tag.csl, Tag.cal, Tag.nok, Tag.dire, Tag.ir, hp, execPole, callBodyH, e1,
      SkaModel.Prod.toNoun, hld, e2, hreg, Straight.toNoun, hl2, by.arm_at, by_arm, by.got.arm_at,
      got_arm, got_gate layer2 ⟨hneed, hsome, hgor⟩ _ _ _ hg, execEntryH, e3, unitNoun,
      eval_blob.arm, hb, argsN, listNoun, resN, Tone.toNoun, afterCall, poleOutS, hsm, e4,
      store_arm, hif, hif']

/-- `%caf`, `%cam`, `%csf` and `%csm` run `+eval-pole` again on the plain call. -/
theorem eval_pole_caf (cr : Noun) (a : Bell) (v : List Nat) (d : Nat) (n : Ring)
    (regs : TreapMap mugF (Option Noun)) (trace : Trace) (scry : Noun) :
    nock (poleS cr (Pole.caf a v d n) regs trace scry) eval_pole.battery
      = nock (poleS cr (Pole.cal a v d) regs trace scry) eval_pole.battery := by
  nock_open eval_pole.battery
  simp [nock_exec, Pole.toNoun, Tag.caf, Tag.cal, Tag.nok, Tag.imm, Tag.mov, Tag.inc, Tag.con,
    Tag.hed, Tag.tal, Tag.cel, Tag.lob, Tag.equ, Tag.hsp, Tag.hse, Tag.hdp, Tag.hde, Tag.hmp,
    Tag.htp, Tag.hcp, Tag.hte, Tag.spy, Tag.cam, Tag.csl, Tag.csf, Tag.csm]
  rfl

theorem eval_pole_cam (cr : Noun) (a : Bell) (v : List Nat) (d : Nat) (k : Noun)
    (regs : TreapMap mugF (Option Noun)) (trace : Trace) (scry : Noun) :
    nock (poleS cr (Pole.cam a v d k) regs trace scry) eval_pole.battery
      = nock (poleS cr (Pole.cal a v d) regs trace scry) eval_pole.battery := by
  nock_open eval_pole.battery
  simp [nock_exec, Pole.toNoun, Tag.caf, Tag.cal, Tag.nok, Tag.imm, Tag.mov, Tag.inc, Tag.con,
    Tag.hed, Tag.tal, Tag.cel, Tag.lob, Tag.equ, Tag.hsp, Tag.hse, Tag.hdp, Tag.hde, Tag.hmp,
    Tag.htp, Tag.hcp, Tag.hte, Tag.spy, Tag.cam, Tag.csl, Tag.csf, Tag.csm]
  rfl

theorem eval_pole_csf (cr : Noun) (a : Bell) (sr d : Nat) (n : Ring)
    (regs : TreapMap mugF (Option Noun)) (trace : Trace) (scry : Noun) :
    nock (poleS cr (Pole.csf a sr d n) regs trace scry) eval_pole.battery
      = nock (poleS cr (Pole.csl a sr d) regs trace scry) eval_pole.battery := by
  nock_open eval_pole.battery
  simp [nock_exec, Pole.toNoun, Tag.caf, Tag.cal, Tag.nok, Tag.imm, Tag.mov, Tag.inc, Tag.con,
    Tag.hed, Tag.tal, Tag.cel, Tag.lob, Tag.equ, Tag.hsp, Tag.hse, Tag.hdp, Tag.hde, Tag.hmp,
    Tag.htp, Tag.hcp, Tag.hte, Tag.spy, Tag.cam, Tag.csl, Tag.csf, Tag.csm]
  rfl

theorem eval_pole_csm (cr : Noun) (a : Bell) (sr d : Nat) (k : Noun)
    (regs : TreapMap mugF (Option Noun)) (trace : Trace) (scry : Noun) :
    nock (poleS cr (Pole.csm a sr d k) regs trace scry) eval_pole.battery
      = nock (poleS cr (Pole.csl a sr d) regs trace scry) eval_pole.battery := by
  nock_open eval_pole.battery
  simp [nock_exec, Pole.toNoun, Tag.caf, Tag.cal, Tag.nok, Tag.imm, Tag.mov, Tag.inc, Tag.con,
    Tag.hed, Tag.tal, Tag.cel, Tag.lob, Tag.equ, Tag.hsp, Tag.hse, Tag.hdp, Tag.hde, Tag.hmp,
    Tag.htp, Tag.hcp, Tag.hte, Tag.spy, Tag.cam, Tag.csl, Tag.csf, Tag.csm]
  rfl

/-! ## What the model returns, the pill returns -/

/-- What `execBlob` with the oracle `O` returns, the pill's `+eval-blob`
returns, on the cores that keep what the interpreter reads and have the invariant `K` (where the
pill link of `+poke` is asked); and it returns cores that keep what the interpreter reads. -/
def BlobLe (lib : Lib) (K : Noun → Prop) (OR : RetMode → Oracle Noun) : Prop :=
  ∀ cr, CorIn cr → K cr → ∀ regs trace b s params scry ret r,
    execBlobC lib evalSane OR s scry ret cr regs trace b params = some r →
    nock (blobS cr regs trace b s params scry ret) eval_blob.battery = some (resN r) ∧ CorIn r.2

/-- Every call that `O` answers is one that `callBodyH` answers the same way in the mode `md`,
over oracles below the pill's `+eval-blob`. -/
def CallLe (lib : Lib) (pk : Noun → Ovum → Option (SkaModel.Prod (TreapMap mugF) × Noun))
    (rt : Noun → Bell → Option Rets) (K : Noun → Prop) (md : RetMode) (O : Oracle Noun) : Prop :=
  ∀ cr a mono vs trace scry r, O.call cr a mono vs trace scry = some r →
    ∃ Ob, BlobLe lib K Ob ∧ callBodyH lib pk rt evalSane Ob md cr a mono vs trace scry = some r

/-- What the oracle's `nok` returns, the pill's `+eval-top` returns. -/
def TopLe (K : Noun → Prop) (O : Oracle Noun) : Prop :=
  ∀ cr, CorIn cr → K cr → ∀ vu vf scry r, O.nok cr vu vf scry = some r →
    nock (topS cr vu vf scry) eval_top.battery = some (resN r) ∧ CorIn r.2

theorem eval_pole_nok_le (cr : Noun) (hc : CorIn cr) (lib : Lib) (O : Oracle Noun) {K : Noun → Prop}
    (hK : K cr) (hnok : TopLe K O)
    (scry : Noun) (u f d : Nat) (regs : TreapMap mugF (Option Noun)) (trace : Trace) (r)
    (h : execPole lib O scry cr (Pole.nok u f d) regs trace = some r) :
    nock (poleS cr (Pole.nok u f d) regs trace scry) eval_pole.battery = some (poleOutS r) ∧
      CorIn r.2.2.2 := by
  simp only [execPole, Option.bind_eq_some_iff] at h
  obtain ⟨vu, e1, vf, e2, ⟨ton, cr'⟩, e3, h⟩ := h
  obtain ⟨hT, hC⟩ := hnok cr hc hK vu vf scry _ e3
  refine ⟨?_, ?_⟩
  · rw [eval_pole_nok cr hc lib O scry u f d regs trace
      (fun vu' vf' e1' e2' => by
        rw [e1, Option.some.injEq] at e1'; rw [e2, Option.some.injEq] at e2'
        subst e1' e2'; rw [hT, e3]; rfl)
      (fun vu' vf' r' e1' e2' e3' => by
        rw [e1, Option.some.injEq] at e1'; rw [e2, Option.some.injEq] at e2'
        subst e1' e2'; rw [e3, Option.some.injEq] at e3'; subst e3'; exact hC)]
    simp only [execPole, e1, e2, e3, Option.bind_some]
    rw [h]; rfl
  · cases ton <;> simp at h <;> subst h <;> exact hC

/-- From a call that the model makes: the poke, the callee's block `0` and its
run. -/
theorem callBody_some {lib : Lib} {pk : Noun → Ovum → Option (SkaModel.Prod (TreapMap mugF) × Noun)}
    {rt : Noun → Bell → Option Rets} {Ob : RetMode → Oracle Noun} {md : RetMode} {cr : Noun} {a : Bell}
    {mono : Bool} {vs : List Noun} {trace : Trace} {scry : Noun} {r : Tone × Noun}
    (h : callBodyH lib pk rt evalSane Ob md cr a mono vs trace scry = some r) :
    ∃ b c new cr' b0, pk cr (Ovum.dire a mono) = some (SkaModel.Prod.ir b c new, cr') ∧
      HoonMap.get c.blocks 0 = some b0 ∧
      execBlobC lib evalSane Ob c scry (retOf rt md mono a b cr') cr' (regsOf vs) trace b0 [] = some r ∧
      retStable rt md mono a (retOf rt md mono a b cr') r = true ∧ c.nargs = vs.length := by
  simp only [callBodyH, Option.bind_eq_some_iff] at h
  obtain ⟨⟨p, cr'⟩, e1, h⟩ := h
  rcases p with _ | ⟨b, c, new⟩ | _
  · simp at h
  · simp only at h
    by_cases hn : c.nargs = vs.length
    · rw [ite_eq_left hn] at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, h2⟩ := h
      simp only [execEntryH, Option.bind_eq_some_iff] at hx
      obtain ⟨b0, e2, hx⟩ := hx
      by_cases hs : retStable rt md mono a (retOf rt md mono a b cr') x = true
      · rw [ite_eq_left hs, Option.some.injEq] at h2; subst h2
        exact ⟨b, c, new, cr', b0, e1, e2, hx, hs, hn⟩
      · rw [ite_eq_right hs] at h2; cases h2
    · rw [ite_eq_right hn] at h
      cases h
  · simp at h

theorem eval_pole_cal_le (cr : Noun) (hc : CorIn cr) (lib : Lib)
    (pk : Noun → Ovum → Option (SkaModel.Prod (TreapMap mugF) × Noun)) (hpk : PokeIs pk cr)
    {K : Noun → Prop} (hKp : PokeKeeps pk K) (hK : K cr)
    (rt : Noun → Bell → Option Rets) (hR : ∀ cr, CorIn cr → K cr → RetsIn rt cr)
    (O : Oracle Noun) (hOk : OracleKeeps K O) (hcall : CallLe lib pk rt K RetMode.own O)
    (scry : Noun) (a : Bell) (v : List Nat) (d : Nat) (regs : TreapMap mugF (Option Noun)) (trace : Trace) (r)
    (h : execPole lib O scry cr (Pole.cal a v d) regs trace = some r) :
    nock (poleS cr (Pole.cal a v d) regs trace scry) eval_pole.battery = some (poleOutS r) ∧
      CorIn r.2.2.2 := by
  simp only [execPole, Option.bind_eq_some_iff] at h
  obtain ⟨vs, e2, ⟨ton, cr''⟩, e3, h⟩ := h
  obtain ⟨Ob, hOb, e3'⟩ := hcall _ _ _ _ _ _ _ e3
  obtain ⟨b, c, new, cr', b0, e1, e4, e5, -, hn⟩ := callBody_some e3'
  have hC' := hpk.2 _ _ e1 (iss_dire _ _)
  have hK' := hKp.dire _ _ _ _ _ hK e1
  rw [retOf_own] at e5
  obtain ⟨hB, hC⟩ := hOb cr' hC' hK' _ _ _ _ _ _ _ _ e5
  have hK'' : K cr'' := hOk.call _ _ _ _ _ _ _ _ hK e3
  refine ⟨?_, ?_⟩
  · rw [eval_pole_cal cr hc lib pk hpk Ob O.nok rt scry a v d regs trace ⟨_, e1⟩
      (fun p' cr₁ e1' => by
        rw [e1, Option.some.injEq, Prod.mk.injEq] at e1'
        obtain ⟨-, rfl⟩ := e1'
        exact hR _ hC' hK')
      (fun b' c' new' cr₁ vs' b0' e1' e2' e4' => by
        rw [e1, Option.some.injEq, Prod.mk.injEq, SkaModel.Prod.ir.injEq] at e1'
        obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := e1'
        rw [e2, Option.some.injEq] at e2'; subst e2'
        rw [e4, Option.some.injEq] at e4'; subst e4'
        refine ⟨by rw [hB, e5]; rfl, fun r' e => ?_⟩
        rw [e5, Option.some.injEq] at e; subst e; exact ⟨hC, hR _ hC hK''⟩)]
    simp only [execPole, e2, e3', Option.bind_some]
    rw [h]; rfl
  · cases ton <;> simp [afterCall] at h <;> subst h <;> exact hC

theorem eval_pole_csl_le (cr : Noun) (hc : CorIn cr) (lib : Lib)
    (pk : Noun → Ovum → Option (SkaModel.Prod (TreapMap mugF) × Noun)) (hpk : PokeIs pk cr)
    {K : Noun → Prop} (hKp : PokeKeeps pk K) (hK : K cr)
    (rt : Noun → Bell → Option Rets)
    (O : Oracle Noun) (hcall : CallLe lib pk rt K RetMode.own O)
    (scry : Noun) (a : Bell) (sr : Nat) (d : Nat) (regs : TreapMap mugF (Option Noun)) (trace : Trace) (r)
    (h : execPole lib O scry cr (Pole.csl a sr d) regs trace = some r) :
    nock (poleS cr (Pole.csl a sr d) regs trace scry) eval_pole.battery = some (poleOutS r) ∧
      CorIn r.2.2.2 := by
  simp only [execPole, Option.bind_eq_some_iff] at h
  obtain ⟨vs0, e2, ⟨ton, cr''⟩, e3, h⟩ := h
  obtain ⟨Ob, hOb, e3'⟩ := hcall _ _ _ _ _ _ _ e3
  obtain ⟨b, c, new, cr', b0, e1, e4, e5, -, hn⟩ := callBody_some e3'
  rw [retOf_own_mono] at e5
  obtain ⟨hB, hC⟩ := hOb cr' (hpk.2 _ _ e1 (iss_dire _ _)) (hKp.dire _ _ _ _ _ hK e1) _ _ _ _ _ _ _ _ e5
  refine ⟨?_, ?_⟩
  · rw [eval_pole_csl cr hc lib pk hpk Ob O.nok rt scry a sr d regs trace ⟨_, e1⟩
      (fun b' c' new' cr₁ vs' b0' e1' e2' e4' => by
        rw [e1, Option.some.injEq, Prod.mk.injEq, SkaModel.Prod.ir.injEq] at e1'
        obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := e1'
        rw [e2, Option.some.injEq] at e2'; subst e2'
        rw [e4, Option.some.injEq] at e4'; subst e4'
        refine ⟨by rw [hB, e5]; rfl, fun r' e => ?_⟩
        rw [e5, Option.some.injEq] at e; subst e; exact hC)]
    simp only [execPole, e2, e3', Option.bind_some]
    rw [h]; rfl
  · cases ton <;> simp [afterCall] at h <;> subst h <;> exact hC

/-- What `execPole` returns, the pill's `+eval-pole` returns, on every op. -/
theorem eval_pole_le (cr : Noun) (hc : CorIn cr) (lib : Lib) (hslam : SlamIsNock lib)
    (pk : Noun → Ovum → Option (SkaModel.Prod (TreapMap mugF) × Noun)) (hpk : PokeIs pk cr)
    {K : Noun → Prop} (hKp : PokeKeeps pk K) (hK : K cr)
    (rt : Noun → Bell → Option Rets) (hR : ∀ cr, CorIn cr → K cr → RetsIn rt cr)
    (O : Oracle Noun) (hOk : OracleKeeps K O) (hcall : CallLe lib pk rt K RetMode.own O)
    (hnok : TopLe K O) (scry : Noun) (pole : Pole) (regs : TreapMap mugF (Option Noun)) (trace : Trace) (r)
    (h : execPole lib O scry cr pole regs trace = some r) :
    nock (poleS cr pole regs trace scry) eval_pole.battery = some (poleOutS r) ∧
      CorIn r.2.2.2 := by
  have hcor : slot? 3 (icore cr) = some cr := by simp [nock_exec]
  have hpi := evalPoleIn_icore hc
  have hl2 : slot? read.layer2.axis (icore cr) = some layer2 := hc.1
  have loc : ∀ (e : nock (poleS cr pole regs trace scry) eval_pole.battery
      = (localPole lib scry pole regs trace).map (poleOut cr)),
      execPole lib O scry cr pole regs trace = (localPole lib scry pole regs trace).map
        (fun r => (r.1, r.2.1, r.2.2, cr)) →
      nock (poleS cr pole regs trace scry) eval_pole.battery = some (poleOutS r) ∧
        CorIn r.2.2.2 := by
    intro e hx
    rw [hx] at h
    obtain ⟨r', h1, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [e, h1]
    exact ⟨rfl, hc⟩
  cases pole with
  | nok u f d => exact eval_pole_nok_le cr hc lib O hK hnok scry u f d regs trace r h
  | cal a v d => exact eval_pole_cal_le cr hc lib pk hpk hKp hK rt hR O hOk hcall scry a v d regs trace r h
  | caf a v d n =>
    rw [eval_pole_caf]; exact eval_pole_cal_le cr hc lib pk hpk hKp hK rt hR O hOk hcall scry a v d regs trace r h
  | cam a v d k =>
    rw [eval_pole_cam]; exact eval_pole_cal_le cr hc lib pk hpk hKp hK rt hR O hOk hcall scry a v d regs trace r h
  | csl a sr d => exact eval_pole_csl_le cr hc lib pk hpk hKp hK rt O hcall scry a sr d regs trace r h
  | csf a sr d n =>
    rw [eval_pole_csf]; exact eval_pole_csl_le cr hc lib pk hpk hKp hK rt O hcall scry a sr d regs trace r h
  | csm a sr d k =>
    rw [eval_pole_csm]; exact eval_pole_csl_le cr hc lib pk hpk hKp hK rt O hcall scry a sr d regs trace r h
  | hmp a v f =>
    exact loc (eval_pole_hmp (icore cr) cr hcor hpi layer2 hl2 turn.arm_at homoIn_layer2 lib scry a v f
      regs trace) rfl
  | spy e p d =>
    exact loc (eval_pole_spy (icore cr) cr hcor hpi lib hslam scry e p d regs trace) rfl
  | rtl i d => simp [execPole, localPole] at h
  | _ =>
    exact loc (eval_pole_local (icore cr) cr hcor hpi lib scry _ (by simp [PlainLocal]) regs trace)
      rfl

/-! ## `+eval-blob` -/

/-- The interpreter with the assertions keeps what the one without them keeps: it answers less. -/
theorem interpH_keeps (lib : Lib) {pk : Noun → Ovum → Option (SkaModel.Prod (TreapMap mugF) × Noun)}
    {Inv : Noun → Prop} (hP : PokeKeeps pk Inv) (rets : Noun → Bell → Option Rets)
    (sane : Straight (TreapMap mugF) → Bool) (k : Nat) (md : RetMode) :
    OracleKeeps Inv (interpH lib pk rets sane k md) :=
  ⟨fun _ _ _ _ _ _ _ _ hI h => (interp_keeps lib hP k).call _ _ _ _ _ _ _ _ hI
      ((interpH_le lib pk rets sane k md).call _ _ _ _ _ _ _ h),
   fun _ _ _ _ _ _ hI h => (interp_keeps lib hP k).nok _ _ _ _ _ _ hI
      ((interpH_le lib pk rets sane k md).nok _ _ _ _ _ h)⟩

/-- The interpreter core holds what the arms of the assertions read. -/
theorem saneIn_icore {cr : Noun} (h : CorIn cr) : SaneIn (icore cr) := by
  refine ⟨h.1, ?_, ?_, ?_, ?_, ?_⟩
  · have := eval_exits.arm_at; rw [interp_eq] at this; simpa [eval_exits.axis, nock_exec] using this
  · have := eval_writes.arm_at; rw [interp_eq] at this; simpa [eval_writes.axis, nock_exec] using this
  · have := eval_topo.arm_at; rw [interp_eq] at this; simpa [eval_topo.axis, nock_exec] using this
  · have := eval_ends.arm_at; rw [interp_eq] at this; simpa [eval_ends.axis, nock_exec] using this
  · have := eval_flow.arm_at; rw [interp_eq] at this; simpa [eval_flow.axis, nock_exec] using this

theorem eval_sane_at (cr : Noun) : slot? eval_sane.axis (icore cr) = some eval_sane.arm := by
  have := eval_sane.arm_at; rw [interp_eq] at this; simpa [eval_sane.axis, nock_exec] using this

theorem eval_pair_at (cr : Noun) : slot? eval_pair.axis (icore cr) = some eval_pair.arm := by
  have := eval_pair.arm_at; rw [interp_eq] at this; simpa [eval_pair.axis, nock_exec] using this

/-- The loop of `+eval-blob` with the open hints `hin`, in the gate on `[[regs trace] b s params scry ret]`. -/
abbrev mainS (cr : Noun) (regs : TreapMap mugF (Option Noun)) (trace : Trace) (b : Blob)
    (s : Straight (TreapMap mugF)) (params : List (Option Nat)) (scry : Noun) (ret : Rets) (hin : List Hin) :
    Noun :=
  C eval_blob.main (C (hinN hin) (blobS cr regs trace b s params scry ret))

/-- **The gate `+eval-blob`**: the check of the function, then the loop with no hint open. -/
theorem eval_blob_entry (cr : Noun) (hc : CorIn cr) (regs : TreapMap mugF (Option Noun)) (trace : Trace)
    (b : Blob) (s : Straight (TreapMap mugF)) (params : List (Option Nat)) (scry : Noun) (ret : Rets) :
    nock (blobS cr regs trace b s params scry ret) eval_blob.battery
      = if evalSane s then nock (mainS cr regs trace b s params scry ret []) eval_blob.main else none := by
  have hs := eval_sane_gate (icore cr) (saneIn_icore hc) s
  simp only [icore, Straight.toNoun] at hs
  unfold evalSane
  nock_open eval_blob.battery
  cases e : evalSaneM s with
  | none =>
    rw [e] at hs
    simp [nock_exec, nock_ite, blobS, mainS, hinN, listNoun, Straight.toNoun, icore, eval_sane_arm, hs]
  | some r =>
    rw [e] at hs
    cases r <;>
      simp [nock_exec, nock_ite, blobS, mainS, hinN, listNoun, Straight.toNoun, icore, eval_sane_arm, hs, loob]

/-- The tags of the ends of a block, for the dispatch of `+eval-blob`; the gate of the alias `load` is opened
in place. -/
macro "blob_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (nock_open eval_blob.main
   simp [nock_exec, eval_blob.load, Tag.lti, Tag.clq, Tag.eqq, Tag.brn,
     Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, argsN, listNoun, hinN,
     $ts,*]))

/-! ### The products in parts

Behind a `%cal` or `%caf` that returned `%0`, `+eval-blob` looks the callee up in `rets.cache` of the state that
the call left (`gut` of the door `by`, with `~`), takes the product apart by `+eval-parts` of the library core,
and hands the parts to the `%rtl` ops right behind; `%dox` conses the parts by `+eval-box`. -/

/-- The head of the noun of an op: a tag, which is `%cal` or `%caf` only on the ops whose product is taken
apart. -/
theorem pole_tag (p : Pole) (h : p.partsOf = none) :
    ∃ t rest, p.toNoun = C (A t) rest ∧ ¬ (0x6c6163 = t) ∧ ¬ (0x666163 = t) := by
  cases p <;> first
    | (simp [Pole.partsOf] at h; done)
    | exact ⟨_, _, rfl, by
        simp [Tag.imm, Tag.mov, Tag.inc, Tag.con, Tag.hed, Tag.tal, Tag.cel, Tag.lob, Tag.equ, Tag.hsp,
          Tag.hse, Tag.hdp, Tag.hde, Tag.hmp, Tag.htp, Tag.hcp, Tag.hte, Tag.spy, Tag.nok, Tag.cam, Tag.csl,
          Tag.csf, Tag.csm, Tag.rtl]⟩

/-- The noun of an op whose product is taken apart: `[%cal a v d]` or `[%caf a v d n]`. -/
theorem pole_parts_noun (p : Pole) (a : Bell) (d : Nat) (h : p.partsOf = some (a, d)) :
    ∃ vn dn, p.toNoun = C (A 0x6c6163) (C a.toNoun (C vn (A d))) ∨
      p.toNoun = C (A 0x666163) (C a.toNoun (C vn (C (A d) dn))) := by
  cases p <;> simp only [Pole.partsOf, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  · obtain ⟨rfl, rfl⟩ := h; exact ⟨_, A 0, Or.inl rfl⟩
  · obtain ⟨rfl, rfl⟩ := h; exact ⟨_, _, Or.inr rfl⟩

/-- The gate of the alias `load` of `+eval-blob`, which runs `+read` on the registers of the gate's sample. -/
theorem eval_blob_load (ctx : Noun) (hrd : slot? read.axis ctx = some read.arm)
    (hrc : RegsIn mugF ctx) (regs : TreapMap mugF (Option Noun)) (M H B T Y : Noun) (r : Nat) :
    nock (C eval_blob.load (C (A r) (C M (C H (C B (C (C (C (HoonMap.toNoun (unitNoun id) regs) T) Y) ctx))))))
      eval_blob.load = SkaModel.read r regs := by
  nock_open eval_blob.load; simp [nock_exec, hrd, read_arm, read_model ctx hrc]

/-- `(turn v load)` in `+eval-blob`: the values of the registers `v`, a crash on an empty one. -/
theorem eval_blob_turn (ctx : Noun) (hrd : slot? read.axis ctx = some read.arm)
    (hrc : RegsIn mugF ctx) (regs : TreapMap mugF (Option Noun)) (M H B T Y : Noun) (v : List Nat) :
    nock (C turn.battery (C (C (listN (v.map A)) (C eval_blob.load (C (A 0)
        (C M (C H (C B (C (C (C (HoonMap.toNoun (unitNoun id) regs) T) Y) ctx))))))) layer2)) turn.battery
      = (v.mapM (fun r => SkaModel.read r regs)).map listN := by
  rw [turn_gate_mapM layer2 homoIn_layer2 _ _ _
    (fun x => match x with | Noun.atom r => SkaModel.read r regs | _ => none) _ (by
      intro x hx; obtain ⟨r, _, rfl⟩ := List.mem_map.1 hx; exact eval_blob_load ctx hrd hrc regs M H B T Y r)]
  rw [mapM_map_A _ (fun r => SkaModel.read r regs) (fun r => rfl)]

set_option maxHeartbeats 4000000 in
/-- The loop behind a call that hands the parts of the product to the `%rtl` ops right behind it
(`rtlLoop`), and goes on with the ops behind them: a crash on an index past the parts. -/
theorem eval_blob_rtl_loop (cr : Noun) (hc : CorIn cr) (parts : List Noun)
    (dN sapN opN X hn tn parN bodyN finN restS : Noun) :
    ∀ (bod : List Pole) (regs : TreapMap mugF (Option Noun)),
    nock (C eval_blob.loop1 (C (listN parts) (C dN (C sapN (C opN (C (listNoun Pole.toNoun bod) (C X
        (C eval_blob.main (C hn (C eval_blob.battery (C (C (C (HoonMap.toNoun (unitNoun id) regs) tn)
          (C (C parN (C bodyN finN)) restS)) (icore cr)))))))))))) eval_blob.loop1
      = (rtlLoop parts regs bod).bind fun y =>
          nock (C eval_blob.main (C hn (C eval_blob.battery (C (C (C (HoonMap.toNoun (unitNoun id) y.1) tn)
            (C (C parN (C (listNoun Pole.toNoun y.2) finN)) restS)) (icore cr))))) eval_blob.main := by
  have hpi := evalPoleIn_icore hc
  obtain ⟨_, _, _, hrc⟩ := hpi
  have hsm := store_model (icore cr) hrc
  have hl2 : slot? read.layer2.axis (icore cr) = some layer2 := hc.1
  simp only [read.layer2.axis, icore, nock_exec] at hl2
  have hsn := snag_gate layer2 decIn_below_layer2
  intro bod
  induction bod with
  | nil =>
    intro regs
    nock_open eval_blob.loop1
    simp [nock_exec, listNoun, rtlLoop_nil]
  | cons p bod ih =>
    intro regs
    cases p with
    | rtl i d =>
      rw [rtlLoop_rtl]
      nock_open eval_blob.loop1
      cases e : parts[i]? with
      | none =>
        simp [nock_exec, listNoun, Pole.toNoun, Tag.rtl, store_arm, hl2, snag.arm_at, snag_arm, hsn, e]
      | some v =>
        simp [nock_exec, listNoun, Pole.toNoun, Tag.rtl, store_arm, hsm, hl2, snag.arm_at, snag_arm,
          hsn, e, ih]
    | _ =>
      rw [rtlLoop_stop parts regs (by simp [rtlHead, Pole.isRtl])]
      nock_open eval_blob.loop1
      simp [nock_exec, listNoun, Pole.toNoun, Tag.imm, Tag.mov, Tag.inc, Tag.con, Tag.hed, Tag.tal, Tag.cel,
        Tag.lob, Tag.equ, Tag.hsp, Tag.hse, Tag.hdp, Tag.hde, Tag.hmp, Tag.htp, Tag.hcp, Tag.hte, Tag.spy,
        Tag.nok, Tag.cal, Tag.caf, Tag.cam, Tag.csl, Tag.csf, Tag.csm]

set_option maxHeartbeats 4000000 in
/-- The loop of `%jmp` that puts the values of the registers `v` in the
registers `r, r+1, ...` of `out`. -/
theorem eval_blob_loop (cr : Noun) (hc : CorIn cr) (x0 x1 nd bl nw an hn : Noun) (n : Nat)
    (regs : TreapMap mugF (Option Noun)) (tn sN scry : Noun) :
    ∀ (v : List Nat) (r : Nat) (out : TreapMap mugF (Option Noun)),
    nock (C eval_blob.loop0 (C (A r) (C (HoonMap.toNoun (unitNoun id) out)
        (C (C x0 (C x1 (C (C nd (C (A n) bl)) nw))) (C eval_blob.main (C hn
        (C eval_blob.battery
        (C (C (C (HoonMap.toNoun (unitNoun id) regs) tn) (C (C (A 0) (C (A 0) (C (A Tag.jmp)
          (C an (listNoun A v))))) (C sN (C (A 0) scry)))) (icore cr))))))))) eval_blob.loop0
      = (v.mapM (SkaModel.read · regs)).bind fun vs =>
          if n = r + vs.length then some (HoonMap.toNoun (unitNoun id) (regsFrom r vs out)) else none := by
  have hpi := evalPoleIn_icore hc
  obtain ⟨_, hrd, _, hrc⟩ := hpi
  have hrm := read_model (icore cr) hrc
  have hl2 : slot? read.layer2.axis (icore cr) = some layer2 := hc.1
  simp only [read.layer2.axis, icore, nock_exec] at hl2
  simp only [read.axis, icore, nock_exec] at hrd
  obtain ⟨hgor, hmor⟩ := gorIn_morIn_layer2
  intro v
  induction v with
  | nil =>
    intro r out
    nock_open eval_blob.loop0
    by_cases hq : n = r
    · subst hq
      simp [nock_exec, listNoun, regsFrom]
    · have hq' : ¬ r = n := fun h => hq h.symm
      simp [nock_exec, listNoun, regsFrom, hq, hq']
  | cons x v ih =>
    intro r out
    cases e : SkaModel.read x regs with
    | none =>
      nock_open eval_blob.loop0
      simp [nock_exec, eval_blob.load, listNoun, hrd, read_arm, hrm, e]
    | some vx =>
      have hput := putF_hoonMap (unitNoun id) out r (some vx)
      simp only [unitNoun, id_eq] at hput
      nock_open eval_blob.loop0
      simp [nock_exec, eval_blob.load, listNoun, hrd, read_arm, hrm, e, hl2, by.arm_at, by_arm, by.put.arm_at,
        put_arm, put_gate layer2 ⟨hgor, hmor⟩ _ _ _ _ hput, ih, List.mapM_cons]
      cases List.mapM (fun x => SkaModel.read x regs) v <;> simp [regsFrom, Nat.add_assoc, Nat.add_comm 1]

set_option maxHeartbeats 8000000 in
/-- `%jmp` at the end of a block, with no hint open: poke `%dire`, put the arguments in registers
`0 ..` and run block `0` of the callee, whose result is the block's. -/
theorem eval_blob_jmp_le (cr : Noun) (hc : CorIn cr) (lib : Lib)
    (pk : Noun → Ovum → Option (SkaModel.Prod (TreapMap mugF) × Noun)) (hpk : PokeIs pk cr)
    {K : Noun → Prop} (hKp : PokeKeeps pk K) (hK : K cr)
    (rt : Noun → Bell → Option Rets) (ret : Rets)
    (O : Oracle Noun) (hcall : CallLe lib pk rt K (RetMode.caller ret) O)
    (s : Straight (TreapMap mugF)) (scry : Noun) (a : Bell) (v : List Nat)
    (regs : TreapMap mugF (Option Noun)) (trace : Trace) (r : Tone × Noun)
    (h : (v.mapM (SkaModel.read · regs)).bind (fun vs => O.call cr a false vs trace scry) = some r) :
    nock (mainS cr regs trace ⟨[], [], Termin.jmp a v⟩ s [] scry ret []) eval_blob.main
      = some (resN r) ∧ CorIn r.2 := by
  obtain ⟨vs, e2, e3⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨Ob, hOb, e3'⟩ := hcall _ _ _ _ _ _ _ e3
  obtain ⟨b, c, new, cr', b0, e1, e4, e5, -, hn⟩ := callBody_some e3'
  rw [retOf_caller] at e5
  have hc' := hpk.2 _ _ e1 (iss_dire _ _)
  obtain ⟨hB, hC⟩ := hOb cr' hc' (hKp.dire _ _ _ _ _ hK e1) _ _ _ _ _ _ _ _ e5
  refine ⟨?_, hC⟩
  have hp := hpk.1.2 a false _ e1
  simp only [pokeN, Ska.axPoke, Ovum.toNoun, flag, Bool.false_eq_true, ite_false, Tag.dire] at hp
  have hl2 : slot? read.layer2.axis (icore cr') = some layer2 := hc'.1
  simp only [read.layer2.axis, icore, nock_exec] at hl2
  have hloop := eval_blob_loop cr' hc' (A Tag.ir) b.toNoun c.need.toNoun
    (HoonMap.toNoun Blob.toNoun c.blocks) new a.toNoun (A 0) c.nargs
    regs (listNoun Frame.toNoun trace) s.toNoun (C scry ret.toNoun) v 0 HoonMap.empty
  rw [e2, Option.bind_some, Nat.zero_add, ite_eq_left hn] at hloop
  rw [show regsFrom 0 vs HoonMap.empty = regsOf vs from rfl] at hloop
  simp only [Tag.ir, Tag.jmp, icore, HoonMap.toNoun_empty, Straight.toNoun]
    at hloop
  have hg := getF_hoonMap Blob.toNoun c.blocks 0
  rw [e4] at hg
  simp only [blobS, icore, Straight.toNoun, argsN, listNoun] at hB
  simp only [mainS, blobS, Blob.toNoun, Termin.toNoun, listNoun]
  blob_simp [hp, hloop, SkaModel.Prod.toNoun, Straight.toNoun, Tag.ir, hl2, by.arm_at, by_arm,
    by.got.arm_at, got_arm, got_gate layer2 ⟨need.arm_at, someIn_layer2, gorIn_morIn_layer2.1⟩ _ _ _ hg,
    unitNoun, eval_blob.arm, hB]

set_option maxHeartbeats 8000000 in
/-- `%jsp` at the end of a block, with no hint open: poke `%dire` for a call whose subject goes
whole, in register `0`, and run block `0` of the callee. -/
theorem eval_blob_jsp_le (cr : Noun) (hc : CorIn cr) (lib : Lib)
    (pk : Noun → Ovum → Option (SkaModel.Prod (TreapMap mugF) × Noun)) (hpk : PokeIs pk cr)
    {K : Noun → Prop} (hKp : PokeKeeps pk K) (hK : K cr)
    (rt : Noun → Bell → Option Rets)
    (O : Oracle Noun) (hcall : CallLe lib pk rt K RetMode.own O)
    (s : Straight (TreapMap mugF)) (scry : Noun) (a : Bell) (sr : Nat)
    (regs : TreapMap mugF (Option Noun)) (trace : Trace) (r : Tone × Noun)
    (h : (SkaModel.read sr regs).bind (fun vs => O.call cr a true [vs] trace scry) = some r) :
    nock (mainS cr regs trace ⟨[], [], Termin.jsp a sr⟩ s [] scry Rets.one []) eval_blob.main
      = some (resN r) ∧ CorIn r.2 := by
  obtain ⟨vs, e2, e3⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨Ob, hOb, e3'⟩ := hcall _ _ _ _ _ _ _ e3
  obtain ⟨b, c, new, cr', b0, e1, e4, e5, -, hn⟩ := callBody_some e3'
  rw [retOf_own_mono] at e5
  have hc' := hpk.2 _ _ e1 (iss_dire _ _)
  obtain ⟨hB, hC⟩ := hOb cr' hc' (hKp.dire _ _ _ _ _ hK e1) _ _ _ _ _ _ _ _ e5
  refine ⟨?_, hC⟩
  have hp := hpk.1.2 a true _ e1
  simp only [pokeN, Ska.axPoke, Ovum.toNoun, flag, ite_true, Tag.dire] at hp
  have hl2 : slot? read.layer2.axis (icore cr') = some layer2 := hc'.1
  simp only [read.layer2.axis, icore, nock_exec] at hl2
  have hpi' := evalPoleIn_icore hc'
  obtain ⟨_, hrd', _, hrc'⟩ := hpi'
  have hrm := read_model (icore cr') hrc'
  simp only [read.axis, icore, nock_exec] at hrd'
  have hreg : HoonMap.toNoun (unitNoun id) (regsOf [vs] : TreapMap mugF (Option Noun))
      = C (C (A 0) (C (A 0) vs)) (C (A 0) (A 0)) := rfl
  have hg := getF_hoonMap Blob.toNoun c.blocks 0
  rw [e4] at hg
  simp only [blobS, icore, Straight.toNoun, argsN, listNoun, hreg, Rets.toNoun] at hB
  simp only [mainS, blobS, Blob.toNoun, Termin.toNoun, listNoun, Rets.toNoun]
  have hif : (1 = c.nargs) = True := eq_true (by simpa using hn.symm)
  blob_simp [hp, hrd', read_arm, hrm, e2, SkaModel.Prod.toNoun, Straight.toNoun, Tag.ir, hl2, by.arm_at, by_arm,
    by.got.arm_at, got_arm, got_gate layer2 ⟨need.arm_at, someIn_layer2, gorIn_morIn_layer2.1⟩ _ _ _ hg,
    unitNoun, eval_blob.arm, hB, hif]

set_option maxHeartbeats 16000000 in
/-- What the loop `execBlobH` returns, the loop of the pill's `+eval-blob` returns: by the partial
correctness of `execBlobH`, one case of the loop at a time, with the open hints by `eval_pair_gate`, the
ops by `eval_pole_le`, the calls at the end of a block by `eval_blob_jmp_le` and
`eval_blob_jsp_le`, and the jumps within the function by the hypothesis of the
induction. -/
theorem eval_blob_main_le (lib : Lib) (hslam : SlamIsNock lib)
    (pk : Noun → Ovum → Option (SkaModel.Prod (TreapMap mugF) × Noun))
    {K : Noun → Prop} (hpk : ∀ cr, CorIn cr → K cr → PokeIs pk cr) (hKp : PokeKeeps pk K)
    (OR : RetMode → Oracle Noun) (hOK : ∀ md, OracleKeeps K (OR md))
    (rt : Noun → Bell → Option Rets) (hrt : (OR RetMode.own).rets = rt)
    (hcall : ∀ md, CallLe lib pk rt K md (OR md))
    (hnok : TopLe K (OR RetMode.own)) (hR : ∀ cr, CorIn cr → K cr → RetsIn rt cr)
    (s : Straight (TreapMap mugF)) (scry : Noun) (ret : Rets) :
    ∀ cr regs trace b params hin r,
      execBlobH lib OR s scry ret cr regs trace b params hin = some r → CorIn cr → K cr →
      nock (mainS cr regs trace b s params scry ret hin) eval_blob.main = some (resN r) ∧ CorIn r.2 := by
  subst hrt
  intro cr regs trace b params hin r h
  refine execBlobH.partial_correctness lib OR s scry ret
    (fun st regs trace b params hin r => CorIn st → K st →
      nock (mainS st regs trace b s params scry ret hin) eval_blob.main = some (resN r) ∧ CorIn r.2)
    ?_ cr regs trace b params hin r h
  intro rec ih st regs trace b params hin r h hc hK
  have hpi := evalPoleIn_icore hc
  have hpair := eval_pair_gate (icore st) hpi
  have hpat := eval_pair_at st
  obtain ⟨hmv, hrd, _, hrc⟩ := hpi
  have hrm := read_model (icore st) hrc
  have htu := eval_blob_turn (icore st) hrd hrc regs
  simp only [eval_blob.load] at htu
  have hl1 := slot_tail_of hc.1 layer2_layer1
  have hl2 : slot? read.layer2.axis (icore st) = some layer2 := hc.1
  have hep := eval_pass_gate (icore st) ⟨hmv, hrc, layer2, hc.1, levy.arm_at, lien.arm_at⟩
  simp only [read.layer2.axis, icore, Nat.reduceMul, Nat.reduceAdd] at hl1
  simp only [nock_exec] at hl1
  simp only [read.layer2.axis, icore, nock_exec] at hl2
  simp only [read.axis, icore, nock_exec] at hrd
  simp only [eval_pair.axis, icore, nock_exec] at hpat
  simp only [icore] at hpair
  have hlth := arith_layer1.2.2.2.1
  have hgot : ∀ j : Nat, ∀ b' : Blob, HoonMap.get s.blocks j = some b' →
      getF mugF (A j) (HoonMap.toNoun Blob.toNoun s.blocks) = some (C (A 0) b'.toNoun) := by
    intro j b' e; have := getF_hoonMap Blob.toNoun s.blocks j; rw [e] at this; exact this
  have hnd : NeedIn layer2 ∧ SomeIn layer2 ∧ GorIn mugF layer2 :=
    ⟨need.arm_at, someIn_layer2, gorIn_morIn_layer2.1⟩
  -- a jump within the function
  have hop : ∀ (j : Jmp), (∃ b', HoonMap.get s.blocks j.there = some b' ∧
      rec st regs trace b' j.args hin = some r) →
      ∃ b' : Blob, getF mugF (A j.there) (HoonMap.toNoun Blob.toNoun s.blocks) = some (C (A 0) b'.toNoun) ∧
        nock (C eval_blob.main (C (listNoun Hin.toNoun hin) (C eval_blob.battery
          (C (C (C (HoonMap.toNoun (unitNoun id) regs) (listNoun Frame.toNoun trace))
          (C b'.toNoun (C s.toNoun (C (listNoun (unitNoun A) j.args) (C scry ret.toNoun))))) (C interp.battery st)))))
          eval_blob.main = some (resN r) ∧ CorIn r.2 := by
    intro j hj
    obtain ⟨b', e, hr⟩ := hj
    exact ⟨b', hgot _ _ e, ih _ _ _ _ _ _ _ hr hc hK⟩
  obtain ⟨bpar, bbody, bfin⟩ := b
  simp only [Option.bind_eq_bind] at h
  by_cases hp : params ≠ [] ∨ bpar ≠ []
  · rw [ite_eq_left hp, Option.bind_eq_some_iff] at h
    obtain ⟨regs', e1, h⟩ := h
    obtain ⟨hI, hC⟩ := ih _ _ _ _ _ _ _ h hc hK
    refine ⟨?_, hC⟩
    have hp2 := hep params bpar regs
    rw [e1, Option.map_some] at hp2
    simp only [mainS, blobS, icore, Blob.toNoun, argsN, listNoun, hinN] at hI
    rcases params with _ | ⟨p0, ps⟩ <;> rcases bpar with _ | ⟨q0, qs⟩
    · simp at hp
    all_goals
      simp only [argsN, parN, listNoun] at hp2
      simp only [mainS, blobS, icore, Blob.toNoun, argsN, listNoun]
      blob_simp [hp2, hI, eval_pass_arm]
  have hp' : params = [] ∧ bpar = [] := by simpa using hp
  obtain ⟨rfl, rfl⟩ := hp'
  rw [ite_eq_right hp] at h
  cases bbody with
  | cons p rest =>
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨hin', e0, ⟨ton, regs', trace', st'⟩, e1, h⟩ := h
    have hpr := hpair p hin regs
    rw [e0, Option.map_some] at hpr
    simp only [hinN] at hpr
    obtain ⟨hP, hC'⟩ :=
      eval_pole_le st hc lib hslam pk (hpk st hc hK) hKp hK _ hR (OR RetMode.own) (hOK RetMode.own)
        (hcall RetMode.own) hnok scry p regs trace _ e1
    have hK' : K st' := execPole_state (r := (ton, regs', trace', st')) K hK
      (fun _ _ _ _ _ _ h => (hOK RetMode.own).call _ _ _ _ _ _ _ _ hK h) (fun _ _ _ _ h => (hOK RetMode.own).nok _ _ _ _ _ _ hK h) e1
    simp only [poleS, icore, poleOutS] at hP
    simp only [mainS, blobS, icore, Blob.toNoun, argsN, listNoun]
    cases ton with
    | zero q =>
      obtain ⟨⟨regs2, rest2⟩, hy, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨hI, hC⟩ := ih _ _ _ _ _ _ _ h hC' hK'
      simp only [mainS, blobS, icore, Blob.toNoun, argsN, listNoun, hinN] at hI
      refine ⟨?_, hC⟩
      cases hpo : p.partsOf with
      | none =>
        rw [takeParts_none _ hpo] at hy
        cases hy
        obtain ⟨t, rs, ep, ht1, ht2⟩ := pole_tag p hpo
        rw [ep] at hP hpr ⊢
        blob_simp [hpat, eval_pair_arm, hpr, hP, hI, eval_pole.arm, Tone.toNoun, ht1, ht2]
      | some x =>
        obtain ⟨a, d⟩ := x
        rw [takeParts_eq, hpo] at hy
        dsimp only at hy
        obtain ⟨hlib, m, hm, hget⟩ := hR st' hC' hK'
        have hgut := gut_rets m ((OR RetMode.own).rets st') hget a
        obtain ⟨_, hrd', hst', hrc'⟩ := evalPoleIn_icore hC'
        have hrm' := read_model (icore st') hrc'
        have hsm' := store_model (icore st') hrc'
        have hl2' : slot? read.layer2.axis (icore st') = some layer2 := hC'.1
        simp only [read.layer2.axis, icore, nock_exec] at hl2'
        simp only [read.axis, icore, nock_exec] at hrd'
        simp only [store.axis, icore, nock_exec] at hst'
        have hep4 := lib4_evalParts
        simp only [armtab.«s4/eval-parts».cax] at hep4
        obtain ⟨vn, dn, ep⟩ := pole_parts_noun p a d hpo
        rcases eS : ((OR RetMode.own).rets st' a).getD Rets.one with _ | ⟨sp, sq⟩
        · -- a callee whose product is one noun: nothing is taken apart
          rw [eS] at hy hgut
          simp only [takeCall, Option.some.injEq, Prod.mk.injEq] at hy
          obtain ⟨rfl, rfl⟩ := hy
          simp only [Rets.toNoun] at hgut
          rcases ep with ep | ep <;> rw [ep] at hP hpr ⊢ <;>
            blob_simp [hpat, eval_pair_arm, hpr, hP, hI, eval_pole.arm, Tone.toNoun, hl2', by.arm_at, by_arm, by.gut.arm_at, gut_arm,
              hm, hgut]
        · -- a product in parts: `+eval-parts`, part 0 into `d`, the `%rtl` ops behind
          rw [eS] at hy hgut
          simp only [takeCall, Option.bind_eq_some_iff] at hy
          obtain ⟨w, ew, parts, epa, v, ev, hy⟩ := hy
          have ev' : parts.head? = some v := by cases parts <;> simp_all
          have hpg := eval_parts_gate lib4 lib4_layer2 (Rets.pair sp sq) w
          rw [epa, Option.map_some] at hpg
          obtain ⟨sx, sy, es⟩ : ∃ sx sy, (Rets.pair sp sq).toNoun = C sx sy := ⟨_, _, rfl⟩
          rw [es] at hgut hpg
          rcases ep with ep | ep <;> rw [ep] at hP hpr ⊢ <;>
            blob_simp [hpat, eval_pair_arm, hpr, hP, hI, eval_pole.arm, Tone.toNoun, hl2', by.arm_at, by_arm, by.gut.arm_at, gut_arm,
              hm, hgut, hlib, hep4, eval_parts_arm, hpg, hrd', read_arm, hrm', ew, hst', store_arm, hsm',
              snag.arm_at, snag_arm, snag_gate layer2 decIn_below_layer2, ev, ev',
              eval_blob_rtl_loop st' hC' parts, hy]
    | one q =>
      simp only [Option.some.injEq] at h; subst h
      refine ⟨?_, hC'⟩
      blob_simp [hpat, eval_pair_arm, hpr, hP, eval_pole.arm, Tone.toNoun, resN]
    | two q =>
      simp only [Option.some.injEq] at h; subst h
      refine ⟨?_, hC'⟩
      blob_simp [hpat, eval_pair_arm, hpr, hP, eval_pole.arm, Tone.toNoun, resN]
  | nil =>
  cases bfin with
  | jmp a v =>
    by_cases hh : hin = []
    · subst hh
      simp only [ite_true] at h
      exact eval_blob_jmp_le st hc lib pk (hpk st hc hK) hKp hK _ ret _ (hcall (RetMode.caller ret)) s scry a v
        regs trace r h
    · simp [hh] at h
  | jsp a sr =>
    by_cases hh : hin = [] ∧ ret = Rets.one
    · obtain ⟨rfl, rfl⟩ := hh
      simp only [and_self, ite_true] at h
      exact eval_blob_jsp_le st hc lib pk (hpk st hc hK) hKp hK _ _ (hcall RetMode.own) s scry a sr regs trace
        r h
    · simp [hh] at h
  | jmf a v n =>
    by_cases hh : hin = []
    · subst hh
      simp only [ite_true] at h
      have e : nock (mainS st regs trace ⟨[], [], Termin.jmf a v n⟩ s [] scry ret []) eval_blob.main
          = nock (mainS st regs trace ⟨[], [], Termin.jmp a v⟩ s [] scry ret []) eval_blob.main := by
        simp only [mainS, blobS, icore, Blob.toNoun, argsN, listNoun, Termin.toNoun]
        blob_simp []
      rw [e]
      exact eval_blob_jmp_le st hc lib pk (hpk st hc hK) hKp hK _ ret _ (hcall (RetMode.caller ret)) s scry a v
        regs trace r h
    · simp [hh] at h
  | jsf a sr n =>
    by_cases hh : hin = [] ∧ ret = Rets.one
    · obtain ⟨rfl, rfl⟩ := hh
      simp only [and_self, ite_true] at h
      have e : nock (mainS st regs trace ⟨[], [], Termin.jsf a sr n⟩ s [] scry Rets.one []) eval_blob.main
          = nock (mainS st regs trace ⟨[], [], Termin.jsp a sr⟩ s [] scry Rets.one []) eval_blob.main := by
        simp only [mainS, blobS, icore, Blob.toNoun, argsN, listNoun, Termin.toNoun]
        blob_simp []
      rw [e]
      exact eval_blob_jsp_le st hc lib pk (hpk st hc hK) hKp hK _ _ (hcall RetMode.own) s scry a sr regs trace
        r h
    · simp [hh] at h
  | hop t =>
    obtain ⟨b', hg, hI, hC⟩ := hop t (Option.bind_eq_some_iff.1 h)
    refine ⟨?_, hC⟩
    simp only [mainS, blobS, icore, Blob.toNoun, argsN, listNoun, Termin.toNoun, Jmp.toNoun]
    blob_simp [hl2, by.arm_at, by_arm, by.got.arm_at, got_arm, got_gate layer2 hnd _ _ _ hg, hI]
  | don sr =>
    by_cases hh : hin = [] ∧ ret = Rets.one
    · obtain ⟨rfl, rfl⟩ := hh
      simp only [and_self, ite_true, Option.bind_eq_some_iff] at h
      obtain ⟨v, e1, h⟩ := h
      simp only [Option.some.injEq] at h; subst h
      refine ⟨?_, hc⟩
      simp only [mainS, blobS, icore, Blob.toNoun, argsN, listNoun, Termin.toNoun, Rets.toNoun]
      blob_simp [hrd, read_arm, hrm, e1, resN, Tone.toNoun]
    · simp [hh] at h
  | dox v n =>
    by_cases hh : hin = [] ∧ n = ret
    · obtain ⟨rfl, rfl⟩ := hh
      simp only [and_self, ite_true, Option.bind_eq_some_iff] at h
      obtain ⟨vs, e1, w, e2, h⟩ := h
      simp only [Option.some.injEq] at h; subst h
      refine ⟨?_, hc⟩
      obtain ⟨hlib, -⟩ := hR st hc hK
      have hbx := eval_box_gate lib4 n vs
      rw [e2] at hbx
      have heb4 := lib4_evalBox
      simp only [armtab.«s4/eval-box».cax] at heb4
      simp only [mainS, blobS, icore, Blob.toNoun, argsN, listNoun, Termin.toNoun]
      blob_simp [hlib, heb4, eval_box_arm, hl2, turn.arm_at, turn_arm, listNoun_eq_listN, htu, e1, hbx, resN,
        Tone.toNoun]
    · simp [hh] at h
  | bom o =>
    simp only [Option.some.injEq] at h; subst h
    refine ⟨?_, hc⟩
    simp only [mainS, blobS, icore, Blob.toNoun, argsN, listNoun, Termin.toNoun]
    cases o <;> blob_simp [resN, Tone.toNoun, unitNoun]
  | lti n sr z o =>
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨v, e1, h⟩ := h
    simp only [mainS, blobS, icore, Blob.toNoun, argsN, listNoun, Termin.toNoun, Jmp.toNoun]
    rcases v with a | ⟨v1, v2⟩
    · by_cases hlt : a < n
      · simp only [hlt, decide_true, ite_true] at h
        obtain ⟨b', hg, hI, hC⟩ := hop z (by simpa using h)
        refine ⟨?_, hC⟩
        blob_simp [hrd, read_arm, hrm, e1, hl1, lth.arm_at, lth_arm, lth_gate layer1 hlth.2, hlt,
          hl2, by.arm_at, by_arm, by.got.arm_at, got_arm, got_gate layer2 hnd _ _ _ hg, hI]
      · simp only [hlt, decide_false, Bool.false_eq_true, ite_false] at h
        obtain ⟨b', hg, hI, hC⟩ := hop o (by simpa using h)
        refine ⟨?_, hC⟩
        blob_simp [hrd, read_arm, hrm, e1, hl1, lth.arm_at, lth_arm, lth_gate layer1 hlth.2, hlt,
          hl2, by.arm_at, by_arm, by.got.arm_at, got_arm, got_gate layer2 hnd _ _ _ hg, hI]
    · obtain ⟨b', hg, hI, hC⟩ := hop o (by simpa using h)
      refine ⟨?_, hC⟩
      blob_simp [hrd, read_arm, hrm, e1, hl2, by.arm_at, by_arm, by.got.arm_at, got_arm,
        got_gate layer2 hnd _ _ _ hg, hI]
  | clq sr z o =>
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨v, e1, h⟩ := h
    simp only [mainS, blobS, icore, Blob.toNoun, argsN, listNoun, Termin.toNoun, Jmp.toNoun]
    rcases v with a | ⟨v1, v2⟩
    · obtain ⟨b', hg, hI, hC⟩ := hop o (by simpa using h)
      refine ⟨?_, hC⟩
      blob_simp [hrd, read_arm, hrm, e1, hl2, by.arm_at, by_arm, by.got.arm_at, got_arm,
        got_gate layer2 hnd _ _ _ hg, hI]
    · obtain ⟨b', hg, hI, hC⟩ := hop z (by simpa using h)
      refine ⟨?_, hC⟩
      blob_simp [hrd, read_arm, hrm, e1, hl2, by.arm_at, by_arm, by.got.arm_at, got_arm,
        got_gate layer2 hnd _ _ _ hg, hI]
  | eqq l rr z o =>
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨x, e1, y, e2, h⟩ := h
    simp only [mainS, blobS, icore, Blob.toNoun, argsN, listNoun, Termin.toNoun, Jmp.toNoun]
    by_cases hxy : x = y
    · subst hxy
      obtain ⟨b', hg, hI, hC⟩ := hop z (by simpa using h)
      refine ⟨?_, hC⟩
      blob_simp [hrd, read_arm, hrm, e1, e2, hl2, by.arm_at, by_arm, by.got.arm_at, got_arm,
        got_gate layer2 hnd _ _ _ hg, hI]
    · obtain ⟨b', hg, hI, hC⟩ := hop o (by simpa [hxy] using h)
      refine ⟨?_, hC⟩
      blob_simp [hrd, read_arm, hrm, e1, e2, hl2, by.arm_at, by_arm, by.got.arm_at, got_arm,
        got_gate layer2 hnd _ _ _ hg, hI, hxy]
  | brz sr z o =>
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨v, e1, h⟩ := h
    simp only [mainS, blobS, icore, Blob.toNoun, argsN, listNoun, Termin.toNoun, Jmp.toNoun]
    by_cases hv : v = A 0
    · subst hv
      obtain ⟨b', hg, hI, hC⟩ := hop z (by simpa using h)
      refine ⟨?_, hC⟩
      blob_simp [hrd, read_arm, hrm, e1, hl2, by.arm_at, by_arm, by.got.arm_at, got_arm,
        got_gate layer2 hnd _ _ _ hg, hI]
    · obtain ⟨b', hg, hI, hC⟩ := hop o (by simpa [hv] using h)
      refine ⟨?_, hC⟩
      have hv' : ¬ A 0 = v := fun e => hv e.symm
      blob_simp [hrd, read_arm, hrm, e1, hl2, by.arm_at, by_arm, by.got.arm_at, got_arm,
        got_gate layer2 hnd _ _ _ hg, hI, hv']
  | brn sr z o =>
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨v, e1, h⟩ := h
    simp only [mainS, blobS, icore, Blob.toNoun, argsN, listNoun, Termin.toNoun, Jmp.toNoun]
    rcases v with (_ | _ | k) | ⟨v1, v2⟩
    · obtain ⟨b', hg, hI, hC⟩ := hop z (by simpa [Option.bind_eq_some_iff] using h)
      refine ⟨?_, hC⟩
      blob_simp [hrd, read_arm, hrm, e1, hl2, by.arm_at, by_arm, by.got.arm_at, got_arm,
        got_gate layer2 hnd _ _ _ hg, hI]
    · obtain ⟨b', hg, hI, hC⟩ := hop o (by simpa [Option.bind_eq_some_iff] using h)
      refine ⟨?_, hC⟩
      blob_simp [hrd, read_arm, hrm, e1, hl2, by.arm_at, by_arm, by.got.arm_at, got_arm,
        got_gate layer2 hnd _ _ _ hg, hI]
    · simp at h; subst h
      refine ⟨?_, hc⟩
      blob_simp [hrd, read_arm, hrm, e1, resN, Tone.toNoun]
    · simp at h; subst h
      refine ⟨?_, hc⟩
      blob_simp [hrd, read_arm, hrm, e1, resN, Tone.toNoun]

/-- What `execBlobC` returns, the pill's `+eval-blob` returns: the check of the function passes, and the
loop is `eval_blob_main_le`. -/
theorem eval_blob_le (lib : Lib) (hslam : SlamIsNock lib)
    (pk : Noun → Ovum → Option (SkaModel.Prod (TreapMap mugF) × Noun))
    {K : Noun → Prop} (hpk : ∀ cr, CorIn cr → K cr → PokeIs pk cr) (hKp : PokeKeeps pk K)
    (OR : RetMode → Oracle Noun) (hOK : ∀ md, OracleKeeps K (OR md))
    (rt : Noun → Bell → Option Rets) (hrt : (OR RetMode.own).rets = rt)
    (hcall : ∀ md, CallLe lib pk rt K md (OR md))
    (hnok : TopLe K (OR RetMode.own)) (hR : ∀ cr, CorIn cr → K cr → RetsIn rt cr) : BlobLe lib K OR := by
  intro cr hc hK regs trace b s params scry ret r h
  rw [eval_blob_entry cr hc]
  unfold execBlobC at h
  by_cases hs : evalSane s = true
  · rw [if_pos hs] at h ⊢
    exact eval_blob_main_le lib hslam pk hpk hKp OR hOK rt hrt hcall hnok hR s scry ret cr regs trace b params []
      r h hc hK
  · rw [if_neg hs] at h; cases h

/-! ## `+eval-top` and the induction over the depth of calls -/

theorem isBare_cases (f : Noun) :
    (∃ rest, f = C (A 11) (C (A Tag.bare) rest)) ∨ isBare f = false := by
  unfold isBare
  split
  · rename_i t rest
    by_cases ht : t = Tag.bare
    · subst ht; left; exact ⟨rest, rfl⟩
    · right; simpa using ht
  · right; rfl

set_option maxHeartbeats 16000000 in
/-- What `topBodyH` returns, the pill's `+eval-top` returns: an atom formula
crashes, a `%bare` one is run by `+mink`, any other is compiled by a `%full`
poke and its block `0` run by `+eval-blob`. -/
theorem eval_top_le (lib : Lib) (hslam : SlamIsNock lib)
    (pk : Noun → Ovum → Option (SkaModel.Prod (TreapMap mugF) × Noun))
    {K : Noun → Prop} (hpk : ∀ cr, CorIn cr → K cr → PokeIs pk cr) (hKp : PokeKeeps pk K)
    (OR : RetMode → Oracle Noun) (hO : BlobLe lib K OR) (k : Nat)
    (cr : Noun) (hc : CorIn cr) (hK : K cr) (s f scry : Noun) (r : Tone × Noun)
    (h : topBodyH lib pk evalSane OR k cr s f scry = some r) :
    nock (topS cr s f scry) eval_top.battery = some (resN r) ∧ CorIn r.2 := by
  have hl4 : slot? (read.layer2.axis / 4) (icore cr) = some layer4 := hc.2.1
  simp only [read.layer2.axis, icore, Nat.reduceDiv, nock_exec] at hl4
  rcases f with fa | ⟨fh, ft⟩
  · simp only [topBodyH, Option.some.injEq] at h; subst h
    refine ⟨?_, hc⟩
    nock_open eval_top.battery
    simp [nock_exec, resN, Tone.toNoun, listNoun]
  rcases isBare_cases (C fh ft) with ⟨rest, e⟩ | hb
  · simp only [Noun.cell.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    simp only [topBodyH, isBare, Tag.bare, beq_self_eq_true, ite_true, Option.map_eq_some_iff] at h
    obtain ⟨t, ht, rfl⟩ := h
    refine ⟨?_, hc⟩
    have hm := mink_gate_of_model lib layer4 minkIn_layer4 hslam s _ scry t ⟨k, ht⟩
    nock_open eval_top.battery
    simp [nock_exec, resN, hl4, mink.arm_at, mink_arm, hm, Tag.bare]
  · simp only [topBodyH, hb, Bool.false_eq_true, ite_false, Option.bind_eq_some_iff] at h
    obtain ⟨⟨p, cr'⟩, e1, h⟩ := h
    rcases p with _ | ⟨b, c, new⟩ | _
    · simp at h
    rotate_left
    · simp at h
    obtain ⟨hn, h⟩ : (c.nargs = 1 ∧ c.need = NeedOrd.this) ∧
        ((HoonMap.get c.blocks 0).bind fun b => if b.par = [] then
          execBlobC lib evalSane OR c scry Rets.one cr' (regsOf [s]) [] b [] else none) = some r := by
      by_cases hn : c.nargs = 1 ∧ c.need = NeedOrd.this
      · simp only [hn, and_self, ite_true] at h; exact ⟨hn, h⟩
      · simp only [hn, ite_false] at h; simp at h
    obtain ⟨b0, e2, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨par0, body0, fin0⟩ := b0
    by_cases hp0 : par0 = []
    rotate_left
    · simp [hp0] at h
    subst hp0
    simp only [ite_true] at h
    have hc' := (hpk cr hc hK).2 _ _ e1 (iss_full _ _)
    obtain ⟨hB, hC⟩ := hO cr' hc' (hKp.full _ _ _ _ _ hK e1) _ _ _ _ _ _ _ _ h
    refine ⟨?_, hC⟩
    have hreg : HoonMap.toNoun (unitNoun id) (regsOf [s] : TreapMap mugF (Option Noun))
        = C (C (A 0) (C (A 0) s)) (C (A 0) (A 0)) := rfl
    simp only [blobS, icore, Straight.toNoun, argsN, listNoun, hreg, Blob.toNoun, hn.1, hn.2,
      NeedOrd.toNoun, Tag.this, Rets.toNoun] at hB
    have hp := (hpk cr hc hK).1.1 (Ovum.full s (C fh ft)) (out_full _ _)
    simp only [pokeN, Ska.axPoke, Ovum.toNoun, Tag.full, e1, Option.map_some] at hp
    have hl2 : slot? read.layer2.axis (icore cr') = some layer2 := hc'.1
    simp only [read.layer2.axis, icore, nock_exec] at hl2
    have hg := getF_hoonMap Blob.toNoun c.blocks 0
    rw [e2] at hg
    simp only [unitNoun, Blob.toNoun, listNoun] at hg
    have hnd : NeedIn layer2 ∧ SomeIn layer2 ∧ GorIn mugF layer2 :=
      ⟨need.arm_at, someIn_layer2, gorIn_morIn_layer2.1⟩
    by_cases h11 : fh = A 11
    · subst h11
      rcases ft with t | ⟨th, tt⟩
      · nock_open eval_top.battery
        simp [nock_exec, resN, hp, SkaModel.Prod.toNoun, Straight.toNoun, Tag.ir, hn.1, hn.2,
          NeedOrd.toNoun, Tag.this, hl2, by.arm_at, by_arm, by.got.arm_at, got_arm,
          got_gate layer2 hnd _ _ _ hg, eval_blob.arm, hB, Tag.full]
      · have hth : ¬ A Tag.bare = th := by
          intro e; subst e; simp [isBare] at hb
        simp only [Tag.bare] at hth
        nock_open eval_top.battery
        simp [nock_exec, resN, hp, SkaModel.Prod.toNoun, Straight.toNoun, Tag.ir, hn.1, hn.2,
          NeedOrd.toNoun, Tag.this, hl2, by.arm_at, by_arm, by.got.arm_at, got_arm,
          got_gate layer2 hnd _ _ _ hg, eval_blob.arm, hB, Tag.full, hth]
    · have h11' : ¬ A 11 = fh := fun e => h11 e.symm
      nock_open eval_top.battery
      simp [nock_exec, resN, hp, SkaModel.Prod.toNoun, Straight.toNoun, Tag.ir, hn.1, hn.2,
        NeedOrd.toNoun, Tag.this, hl2, by.arm_at, by_arm, by.got.arm_at, got_arm,
        got_gate layer2 hnd _ _ _ hg, eval_blob.arm, hB, Tag.full, h11']

/-- At every depth of calls, what the interpreter's model returns, the pill's
`+eval-blob` and `+eval-top` return. -/
theorem interp_le (lib : Lib) (hslam : SlamIsNock lib)
    (pk : Noun → Ovum → Option (SkaModel.Prod (TreapMap mugF) × Noun))
    {rets : Noun → Bell → Option Rets}
    {K : Noun → Prop} (hpk : ∀ cr, CorIn cr → K cr → PokeIs pk cr) (hKp : PokeKeeps pk K)
    (hR : ∀ cr, CorIn cr → K cr → RetsIn rets cr) :
    ∀ m, BlobLe lib K (SkaModel.interpH lib pk rets evalSane m) ∧
      TopLe K (SkaModel.interpH lib pk rets evalSane m RetMode.own)
  | 0 => by
    have hcall : ∀ md, CallLe lib pk rets K md (SkaModel.interpH lib pk rets evalSane 0 md) :=
      fun _ _ _ _ _ _ _ _ h => by simp [SkaModel.interpH] at h
    have hnok : TopLe K (SkaModel.interpH lib pk rets evalSane 0 RetMode.own) :=
      fun _ _ _ _ _ _ _ h => by simp [SkaModel.interpH] at h
    exact ⟨eval_blob_le lib hslam pk hpk hKp _ (interpH_keeps lib hKp rets evalSane 0) rets rfl hcall hnok hR,
      hnok⟩
  | m + 1 => by
    obtain ⟨hB, _⟩ := interp_le lib hslam pk hpk hKp hR m
    have hcall : ∀ md, CallLe lib pk rets K md (SkaModel.interpH lib pk rets evalSane (m + 1) md) :=
      fun _ _ _ _ _ _ _ _ h => ⟨interpH lib pk rets evalSane m, hB, h⟩
    have hnok : TopLe K (SkaModel.interpH lib pk rets evalSane (m + 1) RetMode.own) :=
      fun cr hc hK vu vf scry r h =>
        eval_top_le lib hslam pk hpk hKp (SkaModel.interpH lib pk rets evalSane m) hB m cr hc hK vu vf scry r h
    exact ⟨eval_blob_le lib hslam pk hpk hKp _ (interpH_keeps lib hKp rets evalSane (m + 1)) rets rfl hcall
      hnok hR, hnok⟩

/-- What the model's `EvalTop` relation says the interpreter returns, the
pill's `+eval-top` returns: slammed on `[[s f] gul]` in the interpreter core
over a compiler's core `cr` that keeps layers 2 and 4, with a poke that the
model `pk` computes and that keeps them. -/
theorem eval_top_of_model (lib : Lib) (hslam : SlamIsNock lib)
    (pk : Noun → Ovum → Option (SkaModel.Prod (TreapMap mugF) × Noun))
    {rets : Noun → Bell → Option Rets}
    {K : Noun → Prop} (hpk : ∀ cr, CorIn cr → K cr → PokeIs pk cr) (hKp : PokeKeeps pk K)
    (hR : ∀ cr, CorIn cr → K cr → RetsIn rets cr)
    (cr : Noun) (hc : CorIn cr) (hK : K cr) (s f gul : Noun)
    (ton : Tone) (cr' : Noun) (h : EvalTopH lib pk rets evalSane cr s f gul ton cr') :
    nock (topS cr s f gul) eval_top.battery = some (C ton.toNoun cr') ∧ CorIn cr' := by
  obtain ⟨k, hk⟩ := h
  exact (interp_le lib hslam pk hpk hKp hR k).2 cr hc hK s f gul (ton, cr') hk

end Compiler
end Formalization
