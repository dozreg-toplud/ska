import proofs.Link.Analysis.EvState
import proofs.Link.Molds.RegsTyped
import proofs.Link.State.Inj
import proofs.Link.Library.All
import proofs.Total.EvalM
import proofs.Link.Support.MoldsGen

/-!
# The registrations in the links of the door `+ev`

`+chain-cape` takes the lists of a path's templates and of a battery's paths by `+get:ju` and `+tap:in`.  The
theorems here say what these two return on the noun of typed registrations.
-/

set_option autoImplicit false

noncomputable section

namespace Formalization
namespace Link

open Nock Formalization.SkaModel Formalization.SkaModel.Ana Formalization.SkaModel.Jug Formalization.Compiler

theorem paths_noun (s : FinMap Total.Pax Unit) :
    listNoun TKey.enc ((Treap.tap s).map Prod.fst) = listNoun Total.Pax.toNoun ((Treap.tap s).map Prod.fst) := rfl

theorem tems_noun (s : FinMap Total.Tem Unit) :
    listNoun TKey.enc ((Treap.tap s).map Prod.fst) = listNoun Sock.toNoun ((Treap.tap s).map fun t => t.1.1) := by
  generalize Treap.tap s = l
  induction l with
  | nil => rfl
  | cons t l ih => simp only [List.map_cons, listNoun, ih]; rfl

/-- The templates at a path, in the order of `+tap:in`. -/
def regsTems (r : Total.Regs) (p : Total.Pax) : List Sock := (Treap.tap (getJu r.core p)).map fun t => t.1.1

/-- The paths of a battery, in the order of `+tap:in`. -/
def regsPaths (r : Total.Regs) (b : Noun) : List Total.Pax := (Treap.tap (getJu r.batt b)).map Prod.fst

/-- The inner loop of `+chain-cape` with what the outer one returns where no template fits. -/
def chainTemsK (P : Option (Option Cape)) (bus : Sock) : List Sock → Option (Option Cape)
  | [] => P
  | Sock.void :: l => chainTemsK P bus l
  | Sock.mk c d :: l => (So.huge (Sock.mk c d) bus).bind fun h => if h then some (some c) else chainTemsK P bus l

/-- The outer loop, which the inner one goes back to. -/
def chainPathsK (tems : Total.Pax → List Sock) (bus : Sock) : List Total.Pax → Option (Option Cape)
  | [] => some none
  | p :: l => chainTemsK (chainPathsK tems bus l) bus (tems p)

theorem chainTemsK_eq (P : Option (Option Cape)) (bus : Sock) : ∀ l, chainTemsK P bus l
    = (chainTems bus l).bind fun r => match r with
      | some c => some (some c)
      | none => P
  | [] => rfl
  | Sock.void :: l => chainTemsK_eq P bus l
  | Sock.mk c d :: l => by
    unfold chainTemsK chainTems
    cases So.huge (Sock.mk c d) bus with
    | none => rfl
    | some h => cases h
                · exact chainTemsK_eq P bus l
                · rfl

theorem chainPathsK_eq (tems : Total.Pax → List Sock) (bus : Sock) : ∀ l, chainPathsK tems bus l = chainPaths tems bus l
  | [] => rfl
  | p :: l => by unfold chainPathsK chainPaths; rw [chainTemsK_eq, chainPathsK_eq tems bus l]; rfl

theorem regs_chainCape (r : Total.Regs) :
    r.chainCape = fun bus => match bus, So.hed bus with
    | Sock.mk c (Noun.cell dh dt), Sock.mk bc (Noun.cell bh bt) =>
      if Ca.all bc = false then some none else
      if (Treap.has r.root (C dh dt) && Ca.all c) = true then some (some Cape.yes) else
      chainPathsK (regsTems r) bus (regsPaths r (C bh bt))
    | _, _ => some none := by
  funext bus; simp only [chainPathsK_eq]; rfl

theorem regs_open (r : Total.Regs) : r.toNoun = C r.root.jugNoun (C r.core.jugNoun (C r.batt.jugNoun
    (C r.arms.jugNoun (listNoun Total.newNoun r.new)))) := rfl

/-- `+huge:so` on two socks as a run holds them, opened to the cape and the data. -/
theorem soHuge_mk_link (lib : Lib) (c bc : Cape) (d bd : Noun) (b : Bool) (ctx gul : Noun) (tr : Trace)
    (h : So.huge (Sock.mk c d) (Sock.mk bc bd) = some b) :
    minkR lib gul tr (C Pill.so.huge.battery (C (C (C c.toNoun d) (C bc.toNoun bd)) ctx)) Pill.so.huge.battery
      = some (Tone.zero (flag b)) :=
  soHuge_link lib (Sock.mk c d) (Sock.mk bc bd) b ctx gul tr h

theorem capeNo_ne {c : Cape} (h : ¬ c = Cape.no) : ¬ A 1 = c.toNoun := by
  cases c <;> simp_all [Cape.toNoun]

theorem capeYes_noun : Cape.yes.toNoun = A 0 := rfl

theorem capeCell_noun (h t : Cape) : (Cape.cell h t).toNoun = C h.toNoun t.toNoun := rfl

theorem capeNo_noun : Cape.no.toNoun = A 1 := rfl

/-! `+all:ca` on a cape that a run has opened. -/

theorem caAll_yes_link (lib : Lib) (ctx gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.ca.all.battery (C (A 0) ctx)) Pill.ca.all.battery = some (Tone.zero (A 0)) :=
  caAll_link lib Cape.yes ctx gul tr

theorem caAll_no_link (lib : Lib) (ctx gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.ca.all.battery (C (A 1) ctx)) Pill.ca.all.battery = some (Tone.zero (A 1)) :=
  caAll_link lib Cape.no ctx gul tr

theorem caAll_cell_link (lib : Lib) (h t : Cape) (ctx gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.ca.all.battery (C (C h.toNoun t.toNoun) ctx)) Pill.ca.all.battery
      = some (Tone.zero (flag (Ca.all (Cape.cell h t)))) :=
  caAll_link lib (Cape.cell h t) ctx gul tr

/-- `+pat:ca` with a cape of everything. -/
theorem caPat_yes_link (lib : Lib) (a : Nat) (r : Cape) (gul : Noun) (tr : Trace) (h : Ca.pat Cape.yes a = some r) :
    minkR lib gul tr (C Pill.ca.pat.battery (C (C (A 0) (A a)) (C Pill.ca.battery Pill.lib))) Pill.ca.pat.battery
      = some (Tone.zero r.toNoun) := caPat_link lib Cape.yes r a gul tr h

/-- `+hed:so` on a sock of a cell of which nothing is known. -/
theorem soHed_no_link (lib : Lib) (h t ctx gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.so.hed.battery (C (C (A 1) (C h t)) ctx)) Pill.so.hed.battery
      = some (Tone.zero (C (A 1) (A 0))) :=
  soHed_link lib (Sock.mk Cape.no (C h t)) ctx gul tr

/-- `+hed:so` on a sock of a cell of which something is known. -/
theorem soHed_ne_link (lib : Lib) (c : Cape) (h t ctx gul : Noun) (tr : Trace) (hc : c ≠ Cape.no) :
    minkR lib gul tr (C Pill.so.hed.battery (C (C c.toNoun (C h t)) ctx)) Pill.so.hed.battery
      = some (Tone.zero (C (Ca.hed c).toNoun h)) := by
  have h := soHed_link lib (Sock.mk c (C h t)) ctx gul tr
  cases c with
  | no => exact absurd rfl hc
  | yes => exact h
  | cell _ _ => exact h

/-- `+chain-cape` where it asks for the registrations. -/
theorem chainCape_cell (r : Total.Regs) (c : Cape) (hc : c ≠ Cape.no) (bh bt dt : Noun) :
    r.chainCape (Sock.mk c (C (C bh bt) dt)) =
      if Ca.all (Ca.hed c) = false then some none else
      if (Treap.has r.root (C (C bh bt) dt) && Ca.all c) = true then some (some Cape.yes) else
      chainPathsK (regsTems r) (Sock.mk c (C (C bh bt) dt)) (regsPaths r (C bh bt)) := by
  rw [regs_chainCape]
  cases c with
  | no => exact absurd rfl hc
  | yes => rfl
  | cell _ _ => rfl

theorem chainCape_atom (r : Total.Regs) (c : Cape) (a : Nat) : r.chainCape (Sock.mk c (A a)) = some none := by
  cases c <;> rfl

theorem chainCape_head (r : Total.Regs) (c : Cape) (a : Nat) (t : Noun) :
    r.chainCape (Sock.mk c (C (A a) t)) = some none := by
  cases c <;> rfl

theorem chainCape_no (r : Total.Regs) (d : Noun) : r.chainCape (Sock.mk Cape.no d) = some none := by
  cases d <;> rfl

/-- `+get:ju` on `core.reg`. -/
theorem getCore_link (lib : Lib) (r : Total.Regs) (p : Total.Pax) (B gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.ju.get.battery (C p.toNoun (C B (C r.core.jugNoun Pill.layer2)))) Pill.ju.get.battery
      = some (Tone.zero (Treap.setNoun (getJu r.core p))) :=
  (getJuT_link lib _ r.core p B gul tr).trans (by rw [getJuT_set]; rfl)

/-- `+get:ju` on `batt.reg`. -/
theorem getBatt_link (lib : Lib) (r : Total.Regs) (b : Noun) (B gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.ju.get.battery (C b (C B (C r.batt.jugNoun Pill.layer2)))) Pill.ju.get.battery
      = some (Tone.zero (Treap.setNoun (getJu r.batt b))) :=
  (getJuT_link lib _ r.batt b B gul tr).trans (by rw [getJuT_set]; rfl)

/-- `+tap:in` on the set that `+get:ju` returns. -/
theorem tems_list (r : Total.Regs) (p : Total.Pax) :
    listNoun TKey.enc ((Treap.tap (getJu r.core p)).map Prod.fst) = listNoun Sock.toNoun (regsTems r p) :=
  tems_noun _

theorem paths_list (r : Total.Regs) (b : Noun) :
    listNoun TKey.enc ((Treap.tap (getJu r.batt b)).map Prod.fst) = listNoun Total.Pax.toNoun (regsPaths r b) :=
  paths_noun _

/-- A set of axes in the order of `+tap:in`. -/
theorem axes_list (s : FinMap Nat Unit) :
    listNoun TKey.enc ((Treap.tap s).map Prod.fst) = listNoun A ((Treap.tap s).map Prod.fst) := rfl

theorem evLast_ne_zero : ∀ (c : Cape) (d : Noun) (a r : Nat), evLast c d a = some r → a ≠ 0 → r ≠ 0 := by
  intro c d a
  fun_induction evLast c d a <;> intro r h h0
  all_goals simp_all [Ana.peg_ne_zero]

/-- `+has:in` on a set of axes. -/
theorem hasAx_link (lib : Lib) (s : FinMap Nat Unit) (n : Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.in.has.battery (C (A n) (C Pill.in.battery (C (Treap.setNoun s) Pill.layer2))))
      Pill.in.has.battery = some (Tone.zero (flag (Treap.has s n))) := hasInT_link lib s n gul tr

/-- `+has:by` on `root.reg`. -/
theorem hasRoot_link (lib : Lib) (r : Total.Regs) (d : Noun) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.by.has.battery (C d (C Pill.by.battery (C r.root.jugNoun Pill.layer2))))
      Pill.by.has.battery = some (Tone.zero (flag (Treap.has r.root d))) :=
  hasByT_link lib _ r.root d gul tr

/-- The arm with the formula `f` returns on the axis `a` what `up` returns (kept folded: a statement over every `Bool`
is split by `simp` into its two cases). -/
def UpRuns (lib : Lib) (f ctx : Noun) (cal : FinMap Nat Unit) (up : Nat → Option Bool) : Prop :=
  ∀ a b, a ≠ 0 → up a = some b → ∀ (gul : Noun) (tr : Trace),
    minkR lib gul tr (C f (C (C (A a) (Treap.setNoun cal)) ctx)) f = some (Tone.zero (flag b))

theorem UpRuns.run {lib : Lib} {f ctx : Noun} {cal : FinMap Nat Unit} {up : Nat → Option Bool}
    (h : UpRuns lib f ctx cal up) {a : Nat} {b : Bool} (hu : up a = some b) (ha : a ≠ 0) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C f (C (C (A a) (Treap.setNoun cal)) ctx)) f = some (Tone.zero (flag b)) :=
  h a b ha hu gul tr

/-- One pass of `+code`: the walk from the subject, with `up` for a start at another axis. -/
def codePass (D : EvDoor) (cal : FinMap Nat Unit) (up : Nat → Option Bool) (a : Nat) : Option Bool := D.codeWalk cal up 1 a

/-- If a pass runs whenever its restarts do, `+code` runs. -/
theorem code_of_passes {lib : Lib} {f ctx : Noun} {D : EvDoor} {cal : FinMap Nat Unit}
    (h : ∀ up, UpRuns lib f ctx cal up → UpRuns lib f ctx cal (codePass D cal up)) (a : Nat) (b : Bool) (ha : a ≠ 0)
    (he : D.code a cal = some b) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C f (C (C (A a) (Treap.setNoun cal)) ctx)) f = some (Tone.zero (flag b)) := by
  have hg : ∀ g, UpRuns lib f ctx cal (D.codeF cal g) := by
    intro g
    induction g with
    | zero => exact h _ (fun _ _ _ hu => by cases hu)
    | succ g ih => exact h _ ih
  exact hg _ a b ha he gul tr

/-- `ev_step` in the loop of a generated link. -/
macro "ev_next" : tactic => `(tactic| first
  | (ev_step <;> (try subst_vars))
  | ((with_reducible rename _ ∨ _ => ho_); rcases ho_ with ho_ | ho_)
  | ((with_reducible rename _ ∧ _ => ho_); obtain ⟨_, _⟩ := ho_)
  | ((with_reducible rename ∃ _, _ => ho_); obtain ⟨_, _⟩ := ho_))

/-- At `hot = ~` no arm of a registered core is native.  (By recursion on the path, as the generator of the links of
inner gates asks for an induction.) -/
def evNoJet : Total.Pax → Bool
  | ⟨_, []⟩ => false
  | ⟨h, _ :: l⟩ => evNoJet ⟨h, l⟩
termination_by p => p.tail.length

/-- `+pure:ev` at `hot = ~`, at whatever noun. -/
def evNotPure (_ : Noun) : Bool := false

theorem evNoJet_false (p : Total.Pax) : evNoJet p = false := by
  fun_induction evNoJet p <;> simp_all

theorem paths_filter (l : List Total.Pax) : l.filter evNoJet = [] := by
  simp [List.filter_eq_nil_iff, evNoJet_false]

theorem paths_any (l : List Total.Pax) : l.any evNoJet = false := by
  simp [evNoJet_false]

/-- `+has:in` on the empty set. -/
theorem hasHot_link (lib : Lib) (k gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.in.has.battery (C k (C Pill.in.battery (C (A 0) Pill.layer2)))) Pill.in.has.battery
      = some (Tone.zero (A 1)) := by
  have h := hasInT_link lib (Treap.empty : FinMap Noun Unit) k gul tr
  have e : Treap.setNoun (Treap.empty : FinMap Noun Unit) = A 0 := Link.State.setNoun_empty
  rw [e] at h
  exact h

/-- `+peak:ev` at `hot = ~`, as the arm goes: the fuel that the try of `+jet` leaves. -/
def evPeak (D : Ana.EvDoor) (fol : Noun) (st : Ana.EvSt FinMap) : Option Nat :=
  match D.slot (EvVal.rest 1) 2 st with
  | Ana.EvRan.stop _ => some st.fel
  | Ana.EvRan.ran b bst => (D.real b bst true).bind fun z =>
    match z with
    | Ana.EvRan.stop _ => some st.fel
    | Ana.EvRan.ran z _ =>
      if z ≠ fol then some st.fel else
      match D.slot (EvVal.rest 1) 6 st with
      | Ana.EvRan.stop _ => some st.fel
      | Ana.EvRan.ran s sst =>
        match D.slot (EvVal.rest 1) 7 sst with
        | Ana.EvRan.stop _ => some st.fel
        | Ana.EvRan.ran c cst => D.jetFuel (EvVal.pair b (EvVal.pair s c)) cst

/-- What `+cell:ev` returns, `(unit [? ev-st])`: `~` where the model stops. -/
noncomputable def evCellNoun : Ana.EvRan FinMap Bool → Noun
  | Ana.EvRan.stop _ => A 0
  | Ana.EvRan.ran b st => C (A 0) (C (flag b) st.toNoun)

/-- The answer of `+real:ev` or of `+cell:ev` is taken by its two forms. -/
macro "ev_ran" : tactic => `(tactic| (rename Ana.EvRan FinMap _ => z_; cases z_))

/-- The value is taken by its three forms, once it is read. -/
macro "ev_val" : tactic => `(tactic|
  ((with_reducible rename EvVal.NoAx0 _ => hv_)
   rename EvVal => v_
   cases v_ with
   | konst => clear hv_
   | pair => clear hv_
   | rest => change _ ≠ 0 at hv_))

@[nock_exec] theorem isCellN_atom (a : Nat) : isCellN (Noun.atom a) = false := rfl
@[nock_exec] theorem isCellN_cell (a b : Noun) : isCellN (Noun.cell a b) = true := rfl

/-! A value stays folded where a run only reads it and hands it on. -/

@[nock_exec] theorem EvVal.slot2_konst (n : Noun) : slot? 2 (EvVal.konst n).toNoun = some (A 107) := by
  unfold EvVal.toNoun; simp only [nock_exec]
@[nock_exec] theorem EvVal.slot3_konst (n : Noun) : slot? 3 (EvVal.konst n).toNoun = some n := by
  unfold EvVal.toNoun; simp only [nock_exec]
@[nock_exec] theorem EvVal.slot2_pair (h t : EvVal) : slot? 2 (EvVal.pair h t).toNoun = some (A 99) := by
  unfold EvVal.toNoun; simp only [nock_exec]
@[nock_exec] theorem EvVal.slot2_rest (a : Nat) : slot? 2 (EvVal.rest a).toNoun = some (A 114) := by
  unfold EvVal.toNoun; simp only [nock_exec]
@[nock_exec] theorem EvVal.slot3_rest (a : Nat) : slot? 3 (EvVal.rest a).toNoun = some (A a) := by
  unfold EvVal.toNoun; simp only [nock_exec]

theorem EvVal.rest_fold (a : Nat) : C (A 114) (A a) = (EvVal.rest a).toNoun := rfl
theorem EvVal.pair_fold (h t : EvVal) : C (A 99) (C h.toNoun t.toNoun) = (EvVal.pair h t).toNoun := rfl

/-- `sta = |`, as the bells of the door hold it (`evalM`).  A name of its own, so that a `simp` at all hypotheses does
not use it up. -/
structure StaNo (D : Ana.EvDoor) : Prop where
  no : D.sta = false

/-- What is open at the start of a link of an arm that reads values: the flag `sta`, and the axis of a value. -/
macro "ev_open" : tactic => `(tactic| first
  | (rename StaNo _ => hsta_; simp only [hsta_.no, link_flag_true, link_flag_false] at *)
  | ((with_reducible rename EvVal.NoAx0 (EvVal.rest _) => hv_); change _ ≠ 0 at hv_))

/-- A flag that is a variable is parted, where nothing else is left to do. -/
macro "ev_bool" : tactic => `(tactic| (rename Bool => cod_; cases cod_))

open Lean Elab Tactic Meta in
/-- A test `k = t` of the run, `k` a constant: the cases of `t = k`.  In each the test is settled in the run, and
the case stays as a hypothesis, which the model's own tests are read against. -/
elab "ev_split" : tactic => withMainContext do
  let g ← instantiateMVars (← getMainTarget)
  let isLit (e : Expr) : Bool := !e.hasFVar && !e.hasLooseBVars
  let some x := g.find? (fun e => e.isAppOfArity ``ite 5 && !(e.getArg! 1).hasLooseBVars &&
      (e.getArg! 1).isAppOfArity ``Eq 3 && isLit ((e.getArg! 1).getArg! 1) && !isLit ((e.getArg! 1).getArg! 2))
    | throwError "ev_split: no test against a constant"
  let c := x.getArg! 1
  let k ← Term.exprToSyntax (c.getArg! 1)
  let t ← Term.exprToSyntax (c.getArg! 2)
  evalTactic (← `(tactic|
    (by_cases hq_ : $t = $k <;> first
      | contradiction
      | (have hq2_ : ¬ $k = $t := fun e => hq_ e.symm
         simp only [hq_, hq2_])
      | subst hq_
      | simp only [hq_])))

/-- What a hypothesis of the model says already. -/
macro "ev_test" : tactic => `(tactic| first
  | contradiction
  | (simp only [Bool.false_or, Bool.true_or, Bool.or_false, Bool.or_true, decide_eq_true_eq,
      decide_eq_false_iff_not] at *)
  | ev_split)

end Link
end Formalization
