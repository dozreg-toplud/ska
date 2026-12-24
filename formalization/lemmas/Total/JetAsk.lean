import lemmas.Total.ScanArmRet
import lemmas.Total.ColeMatch
import lemmas.Total.PokeFuelX

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The gate `jetted` against `+cole-match` (track TOT, run nineteen, task 2 c)

The gate `jetted` of `+ska-poke` (Hoon 1845 to 1850) is

    |=  c=bell  ?|  (~(has by call.cole.jets.lon) c)
                    ?=(^ (cole-match c ?~(d=(dat c) & seek.u.d) core.regs arms.regs hot))  ==

and `+cole-match` can crash (`+huge:so` of the bell's sock against a template).  The gate of the scan model is a
`Bool` (`BEnv.jetted`), so `jetX` (`ScanLoop.lean`) answers "no" where `+cole-match` would crash.  This file shows
that the answer there is never read:

* `jetR`: the gate as the Hoon runs it, with its crash (`none`).  `jetX_eq`: `jetX` is `jetR` with "no" for a crash.
* `jetR_ret`: at a bell with a tidy sock, on registrations whose templates are nouns of tidy socks (`RegsOK`),
  `jetR` returns.
* `bakeLoop_jet`, `bakeGraph_jet`, `bakeFuel_jet`: **`+bake-graph` reads the gate only at bells with a datum**.
  Two gates that agree on the bells with a datum give the same worklist at every fuel, the same variants and the
  same fuel `bakeFuel`.  (The worklist asks the gate at the callees it touches, `touchStep`; they are site bells of
  the datum of the bell under evaluation, `stepInv_step`, and a site bell has a datum, `BakeEnvOK.calls`.)
* `skaPokeB_jet`, `scanArmX_jet`: the same for the scan of a `%full` poke, from a state with `InvB`: two gates that
  agree at every bell with a datum and a tidy sock, on registrations with `RG`, give the same scan.  (A bell with a
  datum has a tidy sock, `poke_bakeTP`.)
* **`scanArmX_jetR`**: every gate that answers as the Hoon's wherever the Hoon's returns gives the scan of `jetX`.
  So the model's "no" at a crash is the answer of no call: where the bake asks, `+cole-match` returns.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Formalization.SkaModel.PokeM Formalization.SkaModel.PokeF Formalization.Tarjan

variable {M : Type → Type → Type} [Treap M] {R H : Type}

/-! ## `+bake-graph` reads the gate only at bells with a datum -/

/-- The environment of the bake with another gate `jetted`. -/
def withJet (E : BEnv M) (j : Bell → Bool) : BEnv M := { E with jetted := j }

theorem foldl_congr_mem {α β : Type} {f g : β → α → β} : ∀ (l : List α) (b : β),
    (∀ a ∈ l, ∀ b, f b a = g b a) → l.foldl f b = l.foldl g b
  | [], _, _ => rfl
  | a :: l, b, h => by
    simp only [List.foldl_cons]
    rw [h a List.mem_cons_self b]
    exact foldl_congr_mem l _ (fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- A touch reads the gate at the callee it touches only. -/
theorem touchStep_jet (E : BEnv M) (j' : Bell → Bool) (cur : Bell) (new : M Bell (List Sock))
    (acc : Option (List Bell × BSt M)) (c : Bell) (h : j' c = E.jetted c) :
    touchStep (withJet E j') cur new acc c = touchStep E cur new acc c := by
  unfold touchStep withJet
  simp only [h]

/-- **The worklist reads the gate only at bells with a datum.** -/
theorem bakeLoop_jet {E : BEnv M} (j' : Bell → Bool) (hE : BakeEnvOK E) (hv : VarsTidy E.vars) (hn : NoAx0Dat E)
    (hj : ∀ c d, E.dat c = some d → j' c = E.jetted c) :
    ∀ (n : Nat) (q : List Bell) (qs : M Bell Unit) (st : BSt M), StepInv E q st →
      bakeLoop (withJet E j') n q qs st = bakeLoop E n q qs st
  | 0, _, _, _, _ => rfl
  | _ + 1, [], _, _, _ => rfl
  | n + 1, cur :: rest, qs, st, hR => by
    obtain ⟨d, sites, new, changed, st3, hd, hsites, hnew, hL, hfold, hI⟩ := stepInv_step hE hv hn hR
    have hfold' : ((Treap.tap (uniIn (Treap.gut st.out cur Treap.empty) (keySet new))).map Prod.fst).foldl
        (touchStep (withJet E j') cur new)
        (some ([], { st with evals := st.evals + 1, out := Treap.put st.out cur (keySet new) })) = some (changed, st3) := by
      rw [← hfold]
      refine foldl_congr_mem _ _ (fun c hc acc => touchStep_jet E j' cur new acc c ?_)
      obtain ⟨d', hd'⟩ := hE.calls.2 cur d hd c (hL c hc)
      exact hj c d' hd'
    have h1 := bakeStep_of (rest := rest) (qs := qs) hsites hnew hfold
    have h2 := bakeStep_of (E := withJet E j') (rest := rest) (qs := qs) hsites hnew hfold'
    simp only [bakeLoop, h1, h2, Option.bind_some]
    exact bakeLoop_jet j' hE hv hn hj n _ _ _ (hI qs)

/-- **`+bake-graph` reads the gate only at bells with a datum.** -/
theorem bakeGraph_jet {E : BEnv M} (j' : Bell → Bool) (hE : BakeEnvOK E) (hv : VarsTidy E.vars) (hn : NoAx0Dat E)
    (hj : ∀ c d, E.dat c = some d → j' c = E.jetted c) (n : Nat) :
    bakeGraph (withJet E j') n = bakeGraph E n := by
  show (bakeLoop (withJet E j') n [E.root] (Treap.put Treap.empty E.root ()) (bakeInit E)).bind _ = _
  rw [bakeLoop_jet j' hE hv hn hj n _ _ _ (stepInv_init hE)]
  rfl

/-- A fuel chosen for a predicate of the fuel and the state: the form of `bakeFuel`. -/
noncomputable def chooseFuel (p : Nat → BSt M → Prop) : Nat := by
  classical
  exact if h : ∃ n st, p n st then Classical.choose h else 0

theorem bakeFuel_choose (E : BEnv M) :
    bakeFuel E = chooseFuel fun n st =>
      bakeLoop E n [E.root] (Treap.put Treap.empty E.root ()) (bakeInit E) = some st := rfl

/-- **The fuel of the worklist does not depend on the gate off the bells with a datum.** -/
theorem bakeFuel_jet {E : BEnv M} (j' : Bell → Bool) (hE : BakeEnvOK E) (hv : VarsTidy E.vars) (hn : NoAx0Dat E)
    (hj : ∀ c d, E.dat c = some d → j' c = E.jetted c) : bakeFuel (withJet E j') = bakeFuel E := by
  rw [bakeFuel_choose, bakeFuel_choose]
  congr 1
  funext n st
  show (bakeLoop (withJet E j') n [E.root] (Treap.put Treap.empty E.root ()) (bakeInit E) = some st) = _
  rw [bakeLoop_jet j' hE hv hn hj n _ _ _ (stepInv_init hE)]

/-! ## The scan of a poke -/

/-- **`+ska-poke` up to the code table reads the gate only at bells with a datum and a tidy sock**, on the
registrations the analysis leaves (which have `RG`). -/
theorem skaPokeB_jet {lib : Lib} (env : Env R) {RG : R → Prop} (hF : FastKeep env RG)
    {jet1 jet2 : (Bell → Option Datum) → R → Bell → Bool} (fold frozen : Bool) (n : Nat) {s f : Noun}
    {L : LongB M} {reg : R} (hI : InvB lib L) (hR : RG reg)
    (hj : ∀ (dat : Bell → Option Datum) (reg' : R) (c : Bell) (d : Datum), RG reg' → dat c = some d → Tidy c.less →
      jet1 dat reg' c = jet2 dat reg' c) :
    skaPokeB env jet1 fold frozen n bakeFuel (Sock.mk Cape.yes s, f) L reg =
      skaPokeB env jet2 fold frozen n bakeFuel (Sock.mk Cape.yes s, f) L reg := by
  unfold skaPokeB
  cases hs : skaPoke env n (Sock.mk Cape.yes s, f) L.memo reg with
  | none => rfl
  | some r =>
    obtain ⟨pr, dats, memo', rd, reg'⟩ := r
    simp only [Option.bind_some]
    have hRG : RG reg' := skaPoke_rg hF hR hs
    have hcalls := PokeM.poke_calls (jet := fun (_ : Unit) (_ : Unit) => jet2) (fold := fold) (frozen := frozen)
      (j := ()) (hot := ()) hI hs
    have htp := PokeM.poke_bakeTP (jet := fun (_ : Unit) (_ : Unit) => jet2) (fold := fold) (frozen := frozen)
      (j := ()) (hot := ()) hI hs
    have hn := (PokeM.poke_datFacts (jet := fun (_ : Unit) (_ : Unit) => jet2) (fold := fold) (frozen := frozen)
      (j := ()) (hot := ()) hI hs).2.2
    generalize hE2 : anaEnv (fun (_ : Unit) (_ : Unit) => jet2) fold frozen s f L () () dats memo' rd reg'
      = E2 at hcalls htp hn
    have hE2' : pokeEnv (jet2 (pokeDat dats memo') reg') fold frozen L.vars (Sock.mk Cape.yes s, f) dats memo' rd
        = E2 := by rw [← hE2]; rfl
    have hE1 : pokeEnv (jet1 (pokeDat dats memo') reg') fold frozen L.vars (Sock.mk Cape.yes s, f) dats memo' rd
        = withJet E2 (jet1 (pokeDat dats memo') reg') := by rw [← hE2]; rfl
    have hdat : E2.dat = pokeDat dats memo' := by rw [← hE2]; rfl
    have hjet : E2.jetted = jet2 (pokeDat dats memo') reg' := by rw [← hE2]; rfl
    have hvars : E2.vars = L.vars := by rw [← hE2]; rfl
    have hE : BakeEnvOK E2 := ⟨hcalls, htp⟩
    have hv : VarsTidy E2.vars := by rw [hvars]; exact hI.varsTidy
    have hjj : ∀ c d, E2.dat c = some d → jet1 (pokeDat dats memo') reg' c = E2.jetted c := fun c d hd => by
      rw [hjet]
      exact hj _ _ c d hRG (by rw [← hdat]; exact hd) (htp c d hd).1
    rw [hE1, hE2', bakeFuel_jet _ hE hv hn hjj, bakeGraph_jet _ hE hv hn hjj]
    rfl

/-- **The scan of a `%full` poke reads the gate only at bells with a datum and a tidy sock.** -/
theorem scanArmX_jet {lib : Lib} (env : Env R) {RG : R → Prop} (hF : FastKeep env RG) {X : RegsX R}
    (hX : RegsOK RG X) {jet1 jet2 : H → JX M R → (Bell → Option Datum) → R → Bell → Bool} (fold frozen : Bool)
    (fuel : Noun → Noun → LongB M → JX M R → Nat) (s f : Noun) {L : LongB M} (j : JX M R) (hot : H)
    (hI : InvB lib L) (hR : RG j.reg)
    (hj : ∀ (dat : Bell → Option Datum) (reg' : R) (c : Bell) (d : Datum), RG reg' → dat c = some d → Tidy c.less →
      jet1 hot j dat reg' c = jet2 hot j dat reg' c) :
    scanArmX env jet1 fold frozen fuel bakeFuel X s f L j hot = scanArmX env jet2 fold frozen fuel bakeFuel X s f L j hot := by
  cases f with
  | atom a => rfl
  | cell a b =>
    rw [scanArmX_cell, scanArmX_cell]
    unfold scanX
    rw [skaPokeB_jet env hF fold frozen _ hI (hX.fresh _ hR) hj]

/-! ## The gate as the Hoon runs it -/

/-- The `seek` the gate hands to `+cole-match`: `?~(d=(dat c) & seek.u.d)`. -/
def seekOr (dat : Bell → Option Datum) (c : Bell) : Cape :=
  match dat c with
  | none => Cape.yes
  | some d => d.seek

/-- **The gate `jetted` as the Hoon runs it** (1845 to 1850): a bell with a ring, else whether `+cole-match` gives
one; `none` where `+cole-match` crashes.  No ring is hot. -/
def jetR (X : RegsX R) (j : JX M R) (dat : Bell → Option Datum) (reg : R) (c : Bell) : Option Bool :=
  if (Treap.get j.cole c).isSome then some true
  else (coleMatch c (seekOr dat c) (X.core reg) (X.arms reg) (fun _ _ => false)).map Option.isSome

/-- The gate of the instance is the Hoon's, with "no" for a crash. -/
theorem jetX_eq (X : RegsX R) (h : H) (j : JX M R) (dat : Bell → Option Datum) (reg : R) (c : Bell) :
    jetX X h j dat reg c = (jetR X j dat reg c).getD false := by
  have key : ∀ x : Option (Option Noun),
      (match x with | some (some _) => true | _ => false) = (x.map Option.isSome).getD false := by
    intro x
    rcases x with _ | _ | _ <;> rfl
  unfold jetX jetR
  cases hg : (Treap.get j.cole c).isSome with
  | true => simp
  | false =>
    simp only [Bool.false_or, Bool.false_eq_true, if_false]
    exact key _

/-- **The Hoon's gate returns at a bell with a tidy sock**, on registrations with `RG`. -/
theorem jetR_ret {RG : R → Prop} {X : RegsX R} (hX : RegsOK RG X) {reg : R} (hR : RG reg) {c : Bell}
    (hc : Tidy c.less) (j : JX M R) (dat : Bell → Option Datum) : ∃ b, jetR X j dat reg c = some b := by
  obtain ⟨r, hr⟩ := coleMatch_ret hc (seekOr dat c) (hX.core reg hR) (X.arms reg) (fun _ _ => false)
  unfold jetR
  split
  · exact ⟨true, rfl⟩
  · exact ⟨r.isSome, by rw [hr]; rfl⟩

/-- **The bake never asks the gate where `+cole-match` crashes.**  Every gate that answers as the Hoon's wherever
the Hoon's returns gives the scan of the instance's gate `jetX` (which says "no" at a crash). -/
theorem scanArmX_jetR {lib : Lib} (env : Env R) {RG : R → Prop} (hF : FastKeep env RG) {X : RegsX R}
    (hX : RegsOK RG X) (jet' : H → JX M R → (Bell → Option Datum) → R → Bell → Bool) (fold frozen : Bool)
    (fuel : Noun → Noun → LongB M → JX M R → Nat) (s f : Noun) {L : LongB M} (j : JX M R) (hot : H)
    (hI : InvB lib L) (hR : RG j.reg)
    (hj' : ∀ (dat : Bell → Option Datum) (reg' : R) (c : Bell) (b : Bool),
      jetR X j dat reg' c = some b → jet' hot j dat reg' c = b) :
    scanArmX env jet' fold frozen fuel bakeFuel X s f L j hot =
      scanArmX env (jetX X) fold frozen fuel bakeFuel X s f L j hot := by
  refine scanArmX_jet env hF hX fold frozen fuel s f j hot hI hR (fun dat reg' c d hRG _ hc => ?_)
  obtain ⟨b, hb⟩ := jetR_ret hX hRG hc j dat
  rw [hj' dat reg' c b hb, jetX_eq, hb]
  rfl

/-- A `%full` poke reads the scan arm at its own state only. -/
theorem pokeSF_full_skaPoke {Map : Type → Type} [HoonMap Map] {J CR : Type} (A : Arms M Map J H CR)
    (opt : Straight Map → Option (Straight Map)) (st : CSt M Map J H CR) (s f : Noun)
    (k : Noun → Noun → LongB M → J → H → Option (Bell × LongB M × J × Noun))
    (h : k s f st.long st.jets st.hot = A.skaPoke s f st.long st.jets st.hot) :
    pokeSF { A with skaPoke := k } opt st (Ovum.full s f) = pokeSF A opt st (Ovum.full s f) := by
  show (k s f st.long st.jets st.hot).bind _ = (A.skaPoke s f st.long st.jets st.hot).bind _
  rw [h]
  rfl

open Formalization.SkaModel.Raw.RawStGenCheck in
/-- The instance with another gate is the instance with another scan arm. -/
theorem armsXC_jet (A0 : Arms M TM (JX M R) H (CRX M)) (env : Env R)
    (jet jet' : H → JX M R → (Bell → Option Datum) → R → Bell → Bool) (fold frozen : Bool) (X : RegsX R) :
    armsXC A0 env jet' fold frozen X =
      { armsXC A0 env jet fold frozen X with
        skaPoke := scanArmX env jet' fold frozen (anaFuel env (regX X)) bakeFuel X } := rfl

open Formalization.SkaModel.Raw.RawStGenCheck in
/-- **The `%full` poke of the instance with any gate that answers as the Hoon's wherever the Hoon's returns is the
poke with `jetX`**, from a state with `InvX`. -/
theorem pokeSF_jetR (A0 : Arms M TM (JX M R) H (CRX M)) {lib : Lib} {env : Env R} {RG : R → Prop}
    (hF : FastKeep env RG) {X : RegsX R} (hX : RegsOK RG X)
    (jet' : H → JX M R → (Bell → Option Datum) → R → Bell → Bool) (fold frozen : Bool)
    (opt : Straight TM → Option (Straight TM)) {st : CSt M TM (JX M R) H (CRX M)} (hI : InvX lib RG st)
    (hj' : ∀ (dat : Bell → Option Datum) (reg' : R) (c : Bell) (b : Bool),
      jetR X st.jets dat reg' c = some b → jet' st.hot st.jets dat reg' c = b) (s f : Noun) :
    pokeSF (armsXC A0 env jet' fold frozen X) opt st (Ovum.full s f) =
      pokeSF (armsXC A0 env (jetX X) fold frozen X) opt st (Ovum.full s f) := by
  rw [armsXC_jet A0 env (jetX X) jet']
  exact pokeSF_full_skaPoke _ opt st s f _
    (scanArmX_jetR env hF hX jet' fold frozen (anaFuel env (regX X)) s f st.jets st.hot hI.scan.invB hI.scan.rg hj')

end Formalization.SkaModel.Total
