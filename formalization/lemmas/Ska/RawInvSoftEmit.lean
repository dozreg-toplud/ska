import lemmas.Ska.TotInvFinDone
import lemmas.Ska.RawStSoftEmit
import lemmas.Ska.RunTotalDone

/-!
# The count of `+soft-emit` and `+soft-done` (track O47)

`SoftDoneCnt` (`TotInvFinDone.lean`): `+soft-done` takes the potential of the entries' req registers
(`reqPot`) to none, at the measure `defD` (the definitions of the blocks).

* `WO W m`: `m` writes blocks only at the labels `W` and at fresh ones (at or above `bo`).  The
  traversal `wo_softEmit` (`W` the labels of the entry, `SoftLab`) is the frame between entries.
* The leaves at a measure `D` (`DAx`): `+mono-try-call`, `+soft-try`, the loop of `flag`, the free
  path's fold, `+soft-cons`, `+soft-cut`: each counts its need's registers out (`topRegs`).
* The writes at `defD` that free the old block (`sar_dc_put`): `gxd_emirR` (`+emir` over a block whose
  definitions it keeps), and the two composite steps: the `%call` merge (`gxd_merge`: the merge block
  defines `pro` before `+emir` of `plain` frees it) and the `%mean` epilogue (`gxd_epil`: a copy of
  the epilogue before `+emir` of the epilogue frees it).
* **`gxd_softEmit`**: one entry from its req registers to none; **`gxd_softDoneL`** over a list;
  **`tapPot_le`** (the potential over `tapS` is at most `reqPot` when `tapS` lists each key once);
  **`softDoneCnt_of`**: `SoftDoneCnt` from the named premises `SoftCntSt` (`SoftCntEnt` at every
  entry where `+soft-done` starts).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map] [MapKeys Map]

/-! ## The labels a step writes -/

/-- **`m` writes blocks only at `W` and at fresh labels**: a run raises `bo` and keeps every block
below its start's `bo` outside `W`.  A structure, so that `intro` does not open it. -/
structure WO (W : Nat → Prop) {α : Type} (m : CM Map α) : Prop where
  wo : ∀ g x g', m g = some (x, g') → g.bo ≤ g'.bo ∧
    ∀ k, k < g.bo → ¬ W k → HoonMap.get g'.blocks k = HoonMap.get g.blocks k

namespace WO

variable {W : Nat → Prop}

theorem pure' {α : Type} (a : α) : WO W (pure a : CM Map α) :=
  ⟨fun g x g' h => by cases h; exact ⟨Nat.le_refl _, fun _ _ _ => rfl⟩⟩

theorem bind' {α β : Type} {m : CM Map α} {f : α → CM Map β} (hm : WO W m) (hf : ∀ a, WO W (f a)) :
    WO W (m >>= f) :=
  ⟨fun g x g' h => by
    obtain ⟨a, g1, h1, h2⟩ := bind_some h
    obtain ⟨b1, k1⟩ := hm.wo _ _ _ h1
    obtain ⟨b2, k2⟩ := (hf a).wo _ _ _ h2
    exact ⟨Nat.le_trans b1 b2, fun k hk hw => by rw [k2 k (Nat.lt_of_lt_of_le hk b1) hw, k1 k hk hw]⟩⟩

theorem crash {α : Type} : WO W (crashM : CM Map α) := ⟨fun _ _ _ h => by cases h⟩

theorem ofORM {α : Type} {m : CM Map α} (h : ORM m) : WO W m :=
  ⟨fun g x g' e => by obtain ⟨k, rfl, -⟩ := h.q _ _ _ e; exact ⟨Nat.le_refl _, fun _ _ _ => rfl⟩⟩

theorem emit' (b : Blob) : WO W (Comp.emit b : CM Map Nat) :=
  ⟨fun g x g' e => by
    rw [emit_apply] at e
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    refine ⟨Nat.le_succ _, fun k hk _ => ?_⟩
    simp only [Gen.emitted]
    split
    · rfl
    · exact get_put_ne (Nat.ne_of_lt hk)⟩

theorem emir' {a : Nat} (ha : W a) (b : Blob) : WO W (Comp.emir a b : CM Map Unit) :=
  ⟨fun g x g' e => by
    simp only [Comp.emir, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    split
    · exact ⟨Nat.le_refl _, fun _ _ _ => rfl⟩
    · exact ⟨Nat.le_refl _, fun k _ hw => get_put_ne fun e => hw (e ▸ ha)⟩⟩

theorem ite' {α : Type} (c : Prop) [Decidable c] {m1 m2 : CM Map α} (h1 : c → WO W m1) (h2 : ¬ c → WO W m2) :
    WO W (if c then m1 else m2) := by
  by_cases hc : c
  · rw [if_pos hc]; exact h1 hc
  · rw [if_neg hc]; exact h2 hc

theorem mono {α : Type} {W' : Nat → Prop} {m : CM Map α} (h : WO W m) (hw : ∀ k, W k → W' k) : WO W' m :=
  ⟨fun g x g' e => let ⟨b, k⟩ := h.wo g x g' e; ⟨b, fun k' hk hn => k k' hk fun hw' => hn (hw k' hw')⟩⟩

end WO

/-! ## The steps of `+soft-emit` write at its entry's labels only -/

theorem wo_monoTryLoop {W : Nat → Prop} (fail : Nat) :
    ∀ (ned : Need) (r x : Nat), WO W (monoTryLoop fail ned r x : CM Map Nat)
  | Need.none, _, _ => by unfold monoTryLoop; exact WO.pure' _
  | Need.this rn, r, x => by
    unfold monoTryLoop
    exact WO.ite' _ (fun _ => WO.crash) fun _ => WO.emit' _
  | Need.pair h t, r, x => by
    unfold monoTryLoop
    exact WO.bind' (WO.ofORM ORM.re') fun _ => WO.bind' (WO.ofORM ORM.re') fun _ =>
      WO.bind' (wo_monoTryLoop fail t _ _) fun _ => WO.bind' (wo_monoTryLoop fail h _ _) fun _ =>
      WO.bind' (WO.emit' _) fun _ => WO.emit' _
  | Need.both rn h t, r, x => by
    unfold monoTryLoop
    exact WO.bind' (WO.ofORM ORM.re') fun _ => WO.bind' (WO.ofORM ORM.re') fun _ =>
      WO.bind' (wo_monoTryLoop fail t _ _) fun _ => WO.bind' (wo_monoTryLoop fail h _ _) fun _ =>
      WO.ite' _ (fun _ => WO.crash) fun _ => WO.bind' (WO.emit' _) fun _ => WO.emit' _

theorem wo_softTry {W : Nat → Prop} (src : Nat) (ned : Need) (pre f nxt : Nat) :
    WO W (softTry src ned pre f nxt : CM Map Nat) := by
  unfold softTry
  exact WO.bind' (WO.emit' _) fun _ => WO.bind' (WO.ofORM (orm_needOrd _)) fun _ =>
    WO.bind' (WO.emit' _) fun _ => WO.bind' (WO.ofORM ORM.re') fun _ =>
    WO.bind' (WO.ofORM ORM.re') fun _ => WO.bind' (WO.emit' _) fun _ => wo_monoTryLoop _ _ _ _

theorem wo_softFlagLoop {W : Nat → Prop} (f0 : Nat) :
    ∀ (tops : List (Nat × Nat × Need)) (fla : List Nat) (nxt : Nat),
      WO W (softFlagLoop f0 tops fla nxt : CM Map (Nat × Nat))
  | [], _, _ => by unfold softFlagLoop; exact WO.pure' _
  | (_, r, ned) :: tops, fl :: fla, nxt => by
    unfold softFlagLoop
    exact WO.bind' (wo_softTry _ _ _ _ _) fun n => WO.bind' (wo_softFlagLoop f0 tops fla n) fun _ => WO.pure' _
  | _ :: _, [], _ => by unfold softFlagLoop; exact WO.crash

theorem wo_softFlag {W : Nat → Prop} (s : SoftCall) (ops : List Pole) (tries : List (Nat × Nat × Need))
    (ht lt : Jmp) (fail : Nat) (hh : W s.head) (hl : W s.last) :
    WO W (softFlag s ops tries ht lt fail : CM Map Nat) := by
  unfold softFlag
  exact WO.bind' (WO.ofORM ORM.re') fun _ => WO.bind' (WO.ofORM (orm_reN _)) fun _ =>
    WO.bind' (wo_softFlagLoop _ _ _ _) fun _ => WO.bind' (WO.emir' hh _) fun _ =>
    WO.bind' (WO.emir' hl _) fun _ => WO.pure' _

theorem wo_tryFold {W : Nat → Prop} (F : Nat → Nat × Nat × Need → CM Map Nat) (hF : ∀ nxt p, WO W (F nxt p)) :
    ∀ (tries : List (Nat × Nat × Need)) (nxt : Nat), WO W (tries.foldlM F nxt : CM Map Nat)
  | [], nxt => by rw [List.foldlM_nil]; exact WO.pure' _
  | p :: rest, nxt => by
    rw [List.foldlM_cons]; exact WO.bind' (hF _ _) fun y => wo_tryFold F hF rest y

theorem wo_softEmitMean {W : Nat → Prop} (aux : Option (Nat × Noun)) (out plain : Nat) (flag : Nat → CM Map Nat)
    (hflag : ∀ f, WO W (flag f)) (kon : List Pole) (rub : Nat) (hp : W plain)
    (he : ∀ a body, aux = some (a, body) → W a) :
    WO W (softEmitMean aux out plain flag kon rub : CM Map Unit) := by
  unfold softEmitMean
  split
  · exact WO.crash
  · rename_i epil body
    exact WO.bind' (WO.ofORM ORM.re') fun _ => WO.bind' (WO.emit' _) fun _ =>
      WO.bind' (WO.emit' _) fun _ => WO.bind' (WO.ofORM (orm_blobAt _)) fun _ =>
      WO.ite' _ (fun _ => WO.crash) fun _ => WO.bind' (WO.emir' hp _) fun _ =>
      WO.bind' (hflag _) fun _ => WO.bind' (WO.ofORM (orm_blobAt _)) fun _ =>
      WO.ite' _ (fun _ => WO.crash) fun _ =>
        WO.bind' (WO.emit' _) fun _ => WO.bind' (WO.emit' _) fun _ => WO.emir' (he _ _ rfl) _

/-- **`+soft-emit` writes at its entry's labels only** (`SoftLab`: `head`, `last`, `plain`, the
epilogue) and at fresh ones. -/
theorem wo_softEmit (x : Nat) (s : SoftCall) : WO (SoftLab s) (softEmit x s : CM Map Unit) := by
  have hh : SoftLab s s.head := Or.inl rfl
  have hl : SoftLab s s.last := Or.inr (Or.inl rfl)
  have hp : SoftLab s s.plain := Or.inr (Or.inr (Or.inl rfl))
  unfold softEmit
  split
  · exact WO.pure' _
  · refine WO.bind' (WO.ofORM (orm_softCutsM _ _ _ _ _)) fun cut => ?_
    refine WO.bind' (WO.ofORM (orm_hopOf _ _)) fun hh' => ?_
    refine WO.ite' _ (fun _ => WO.emir' hh _) fun _ => ?_
    refine WO.bind' (WO.ofORM (orm_hopOf _ _)) fun _ => ?_
    refine WO.bind' (WO.ofORM (orm_softConsM _ _ _ _)) fun _ => ?_
    refine WO.ite' _ (fun _ => wo_softEmitMean _ _ _ _ (fun _ => wo_softFlag _ _ _ _ _ _ hh hl) _ _ hp
      fun a body e => Or.inr (Or.inr (Or.inr ⟨body, e⟩))) fun _ => ?_
    refine WO.bind' (WO.ite' _ (fun _ => WO.emit' _) fun _ =>
      WO.ite' _ (fun _ => WO.bind' (WO.ofORM ORM.re') fun _ => WO.bind' (WO.ofORM ORM.re') fun _ =>
        WO.bind' (WO.ofORM ORM.re') fun _ => WO.bind' (WO.emit' _) fun _ =>
        WO.bind' (WO.emir' hp _) fun _ => WO.emit' _) fun _ => WO.crash) fun _ => ?_
    refine WO.bind' (WO.emit' _) fun _ => ?_
    refine WO.bind' (WO.ofORM ORM.get') fun _ => ?_
    split
    · exact WO.crash
    · exact WO.bind' (wo_softFlag _ _ _ _ _ _ hh hl) fun _ => WO.pure' _
    · exact WO.bind' (wo_tryFold _ (fun _ _ => wo_monoTryLoop _ _ _ _) _ _) fun _ =>
        WO.bind' (WO.emir' hh _) fun _ => WO.emir' hl _


/-! ## The count of the leaves at a measure -/

/-- The registers of the needs of `tops` (`+soft-cut`'s parts taken whole, the tries). -/
def topRegs (tops : List (Nat × Nat × Need)) : List Nat := tops.flatMap fun t => flattenNeed t.2.2

/-- The registers of the needs of a `req`. -/
def reqFlat (req : List (Nat × Need)) : List Nat := req.flatMap fun p => flattenNeed p.2


theorem topRegs_append (a b : List (Nat × Nat × Need)) : topRegs (a ++ b) = topRegs a ++ topRegs b :=
  List.flatMap_append

theorem defsOf_cons_cel (s : Nat) (l : List Pole) : defsOf (Pole.cel s :: l) = defsOf l := rfl

/-- A side of `+soft-cut` defines its fetch and its parts' ops. -/
theorem softSide_cnt (p : Pole) (d : Nat) (hp : aliasDst p = some d) (ops : List Pole)
    (tops : List (Nat × Nat × Need)) (y : Nat) :
    (defsOf (softSide p ops tops)).count y ≤ [d].count y + (defsOf ops).count y := by
  unfold softSide
  split
  · simp [defsOf]
  · rw [show defsOf (p :: ops) = [d] ++ defsOf ops from by simp [defsOf, List.filterMap_cons, hp]]
    simp only [List.count_append]; omega

section Leaves
variable {D : Comp.Gen Map → Nat → Nat}

/-- **A leaf of `+soft-emit`**: no state fact, the count from `ri` to `ro` at the measure `D`. -/
abbrev KD (D : Comp.Gen Map → Nat → Nat) {α : Type} (ri : List Nat) (m : CM Map α) (ro : α → List Nat) : Prop :=
  kurT id (fun _ => True) (fun _ => True) ri m (fun _ _ => True) ro D

/-- A leaf with the registers `extra` passed through. -/
theorem kd_frame {α : Type} {ri ri' : List Nat} {m : CM Map α} {ro : α → List Nat} (h : KD D ri m ro)
    (extra : List Nat) (hi : ∀ y, ri.count y + extra.count y ≤ ri'.count y) :
    KD D ri' m (fun x => ro x ++ extra) :=
  kur_conseq (kur_frame h extra (F := fun _ => True) fun _ _ _ _ => trivial) (fun _ _ => ⟨trivial, trivial⟩)
    (fun _ _ _ => trivial) (fun y => by have := hi y; simp only [List.count_append]; omega) (fun _ _ => Nat.le_refl _)

/-- A leaf at fewer registers out. -/
theorem kd_out {α : Type} {ri ri' : List Nat} {m : CM Map α} {ro ro' : α → List Nat} (h : KD D ri m ro)
    (hi : ∀ y, ri.count y ≤ ri'.count y) (ho : ∀ x y, (ro' x).count y ≤ (ro x).count y) : KD D ri' m ro' :=
  kur_conseq h (fun _ _ => trivial) (fun _ _ _ => trivial) hi ho

theorem kd_monoTryLoop (Dx : DAx (Map := Map) D) (fail : Nat) :
    ∀ (ned : Need) (r o : Nat), KD D (flattenNeed ned) (monoTryLoop fail ned r o : CM Map Nat) (fun _ => [])
  | Need.none, _, _ => by unfold monoTryLoop; exact kur_pure (fun _ _ => trivial) fun y => by simp
  | Need.this rn, r, o => by
    unfold monoTryLoop
    exact kur_ite _ kur_fail (Dx.emit _ _ _ fun y => by simp [blockDefs, aliasDst, flattenNeed])
  | Need.pair h t, r, o => by
    unfold monoTryLoop
    refine kur_bind (Dx.re' _) fun rt => kur_bind (Dx.re' _) fun rh => ?_
    refine kur_bind (kd_frame (kd_monoTryLoop Dx fail t rt o) (flattenNeed h ++ [rt] ++ [rh]) fun y => by
      simp only [flattenNeed, List.count_append]; omega) fun ot => ?_
    refine kur_bind (kd_frame (kd_monoTryLoop Dx fail h rh ot) ([rt] ++ [rh]) fun y => by
      simp only [List.nil_append, List.count_append]; omega) fun oh => ?_
    refine kur_bind (Dx.emit _ _ [] fun y => ?_) fun _ => Dx.emit0 _ rfl _
    rw [show blockDefs ⟨[], [Pole.hed r rh, Pole.tal r rt], Termin.hop (jmp0 oh)⟩ = [rh] ++ [rt] from rfl]
    simp only [List.nil_append, List.count_append, List.count_nil]; omega
  | Need.both rn h t, r, o => by
    unfold monoTryLoop
    refine kur_bind (Dx.re' _) fun rt => kur_bind (Dx.re' _) fun rh => ?_
    refine kur_bind (kd_frame (kd_monoTryLoop Dx fail t rt o) ([rn] ++ flattenNeed h ++ [rt] ++ [rh]) fun y => by
      simp only [flattenNeed, List.count_append, List.count_cons, List.count_nil]; omega) fun ot => ?_
    refine kur_bind (kd_frame (kd_monoTryLoop Dx fail h rh ot) ([rn] ++ [rt] ++ [rh]) fun y => by
      simp only [List.nil_append, List.count_append]; omega) fun oh => ?_
    refine kur_ite _ kur_fail ?_
    refine kur_bind (Dx.emit _ _ [] fun y => ?_) fun _ => Dx.emit0 _ rfl _
    rw [show blockDefs ⟨[], [Pole.hed r rh, Pole.tal r rt, Pole.mov r rn], Termin.hop (jmp0 oh)⟩
      = [rh] ++ [rt] ++ [rn] from rfl]
    simp only [List.nil_append, List.count_append, List.count_nil]; omega

theorem kd_softTry (Dx : DAx (Map := Map) D) (src : Nat) (ned : Need) (pre f nxt : Nat) :
    KD D (flattenNeed ned ++ [f]) (softTry src ned pre f nxt : CM Map Nat) (fun _ => []) := by
  unfold softTry
  refine kur_bind (Dx.emit _ _ [] fun y => by simp [blockDefs]) fun merge => ?_
  refine kur_bind (kus_needOrdAllocRegs Dx _) fun tem => ?_
  refine kur_bind (Dx.emit0 _ rfl _) fun good => ?_
  refine kur_bind (Dx.re' _) fun r0 => kur_bind (Dx.re' _) fun r1 => ?_
  refine kur_bind (Dx.emit _ _ (flattenNeed tem) fun y => ?_) fun bad => kd_monoTryLoop Dx _ _ _ _
  rw [show ∀ fin, blockDefs ⟨[], [Pole.imm (A 0) r0, Pole.imm (A 1) r1], fin⟩ = [r0] ++ [r1] from fun _ => rfl]
  simp only [List.count_append]; omega

theorem kd_softFlagLoop (Dx : DAx (Map := Map) D) (f0 : Nat) :
    ∀ (tops : List (Nat × Nat × Need)) (fla : List Nat) (nxt : Nat),
      KD D (topRegs tops ++ fla) (softFlagLoop f0 tops fla nxt : CM Map (Nat × Nat)) (fun _ => [])
  | [], _, _ => by unfold softFlagLoop; exact kur_pure (fun _ _ => trivial) fun y => by simp
  | (q, r, ned) :: tops, fl :: fla, nxt => by
    unfold softFlagLoop
    refine kur_bind (kd_frame (kd_softTry Dx r ned _ fl nxt) (topRegs tops ++ fla) fun y => by
      simp only [topRegs, List.flatMap_cons, List.count_append, List.count_cons, List.count_nil]; omega) fun n => ?_
    refine kur_bind (kd_out (kd_softFlagLoop Dx f0 tops fla n) (fun y => by simp) fun _ _ => Nat.le_refl _) fun _ => ?_
    exact kur_pure (fun _ _ => trivial) fun y => by simp
  | _ :: _, [], _ => by unfold softFlagLoop; exact kur_fail

/-- **A fold of leaves**, each from the registers of its need `N p` to none (track K1b: over any list
with a need, `N`; `+soft-emit`'s tries at `N := (·.2.2)` (`topRegs`), `+coerce-soft`'s req at
`N := (·.2)` (`reqFlat`)). -/
theorem kd_tryFold {ν : Type} (N : ν → Need) (F : Nat → ν → CM Map Nat)
    (hF : ∀ nxt p, KD D (flattenNeed (N p)) (F nxt p) (fun _ => [])) :
    ∀ (tries : List ν) (nxt : Nat),
      KD D (tries.flatMap fun t => flattenNeed (N t)) (tries.foldlM F nxt : CM Map Nat) (fun _ => [])
  | [], nxt => by rw [List.foldlM_nil]; exact kur_pure (fun _ _ => trivial) fun y => by simp
  | p :: rest, nxt => by
    rw [List.foldlM_cons]
    refine kur_bind (kd_frame (hF nxt p) (rest.flatMap fun t => flattenNeed (N t)) fun y => by
      simp only [List.flatMap_cons, List.count_append]; omega) fun y => ?_
    exact kd_out (kd_tryFold N F hF rest y) (fun y => by simp) fun _ _ => Nat.le_refl _

theorem kd_reN (Dx : DAx (Map := Map) D) : ∀ n : Nat, KD D [] (reN n : CM Map (List Nat)) (fun l => l)
  | 0 => by unfold reN; exact kur_pure (fun _ _ => trivial) fun y => by simp
  | n + 1 => by
    unfold reN
    refine kur_bind (Dx.re' []) fun r => ?_
    refine kur_bind (kd_frame (kd_reN Dx n) [r] fun y => by simp) fun rest => ?_
    exact kur_pure (fun _ _ => trivial) fun y => by simp only [List.count_cons, List.count_append]; omega

theorem kd_softConsM (Dx : DAx (Map := Map) D) (tom : List (Nat × Nat)) :
    ∀ (ned : Need) (axe : Nat) (k : Sock), KD D [] (softConsM tom ned axe k : CM Map (List Pole × Nat))
      (fun x => defsOf x.1)
  | ned, axe, k => by
    unfold softConsM
    split
    · exact kur_pure (fun _ _ => trivial) fun y => by simp [defsOf]
    · split
      · exact kur_pure (fun _ _ => trivial) fun y => by simp [defsOf]
      · exact kur_pure (fun _ _ => trivial) fun y => by simp [defsOf]
      · refine kur_bind (Dx.re' []) fun r => ?_
        split
        · exact kur_pure (fun _ _ => trivial) fun y => by simp [defsOf, aliasDst]
        · exact kur_fail
      · rename_i h t
        refine kur_bind (kd_softConsM Dx tom h _ _) fun ⟨oh, rh⟩ => ?_
        refine kur_bind (kd_frame (kd_softConsM Dx tom t _ _) (defsOf oh) fun y => by simp) fun ⟨ot, rt⟩ => ?_
        refine kur_bind (Dx.re' _) fun r => ?_
        exact kur_pure (fun _ _ => trivial) fun y => by
          simp only [defsOf_append]
          rw [show defsOf [Pole.con rh rt r] = [r] from rfl]
          simp only [List.count_append]; omega

theorem kd_softCutM (Dx : DAx (Map := Map) D) (axs : List (Nat × Nat)) (sur : NeedOrd) (k : Sock) :
    ∀ (src : Nat) (ned : Need), KD D (flattenNeed ned)
      (softCutM axs sur k src ned : CM Map (List Pole × List (Nat × Nat × Need)))
      (fun x => defsOf x.1 ++ topRegs x.2)
  | _, Need.none => by unfold softCutM; exact kur_pure (fun _ _ => trivial) fun y => by simp [defsOf, topRegs]
  | src, Need.this r => by
    unfold softCutM
    split
    · exact kur_pure (fun _ _ => trivial) fun y => by simp [defsOf, topRegs, flattenNeed]
    · exact kur_ite _ kur_fail (kur_pure (fun _ _ => trivial) fun y => by simp [defsOf, topRegs, flattenNeed, aliasDst])
  | src, Need.pair h t => by
    have go : KD D (flattenNeed (Need.pair h t)) ((do
        let rh ← re
        let rt ← re
        let (oh, th) ← softCutM axs sur k rh h
        let (ot, tt) ← softCutM axs sur k rt t
        pure (Pole.cel src :: (softSide (Pole.hed src rh) oh th ++ softSide (Pole.tal src rt) ot tt), th ++ tt)) :
          CM Map (List Pole × List (Nat × Nat × Need))) (fun x => defsOf x.1 ++ topRegs x.2) := by
      refine kur_bind (Dx.re' _) fun rh => kur_bind (Dx.re' _) fun rt => ?_
      refine kur_bind (kd_frame (kd_softCutM Dx axs sur k rh h) (flattenNeed t ++ [rh] ++ [rt]) fun y => by
        simp only [flattenNeed, List.count_append]; omega) fun ⟨oh, th⟩ => ?_
      refine kur_bind (kd_frame (kd_softCutM Dx axs sur k rt t) (defsOf oh ++ topRegs th ++ [rh] ++ [rt]) fun y => by
        simp only [List.count_append]; omega) fun ⟨ot, tt⟩ => ?_
      exact kur_pure (fun _ _ => trivial) fun y => by
        have h1 := softSide_cnt (Pole.hed src rh) rh rfl oh th y
        have h2 := softSide_cnt (Pole.tal src rt) rt rfl ot tt y
        simp only [defsOf_append, topRegs_append, List.count_append, defsOf_cons_cel] at h1 h2 ⊢; omega
    unfold softCutM
    split
    · exact kur_pure (fun _ _ => trivial) fun y => by simp [defsOf, topRegs]
    · split
      · exact kur_fail
      · exact kur_pure (fun _ _ => trivial) fun y => by simp [defsOf, topRegs]
      · exact go
    · exact go
  | src, Need.both r h t => by
    have go : KD D (flattenNeed (Need.both r h t)) ((if src = r then crashM else do
        let rh ← re
        let rt ← re
        let (oh, th) ← softCutM axs sur k rh h
        let (ot, tt) ← softCutM axs sur k rt t
        pure (Pole.mov src r :: Pole.cel src ::
          (softSide (Pole.hed src rh) oh th ++ softSide (Pole.tal src rt) ot tt), th ++ tt)) :
          CM Map (List Pole × List (Nat × Nat × Need))) (fun x => defsOf x.1 ++ topRegs x.2) := by
      refine kur_ite _ kur_fail ?_
      refine kur_bind (Dx.re' _) fun rh => kur_bind (Dx.re' _) fun rt => ?_
      refine kur_bind (kd_frame (kd_softCutM Dx axs sur k rh h) ([r] ++ flattenNeed t ++ [rh] ++ [rt]) fun y => by
        simp only [flattenNeed, List.count_append, List.count_cons, List.count_nil]; omega) fun ⟨oh, th⟩ => ?_
      refine kur_bind (kd_frame (kd_softCutM Dx axs sur k rt t) (defsOf oh ++ topRegs th ++ [r] ++ [rh] ++ [rt])
        fun y => by simp only [List.count_append]; omega) fun ⟨ot, tt⟩ => ?_
      exact kur_pure (fun _ _ => trivial) fun y => by
        have h1 := softSide_cnt (Pole.hed src rh) rh rfl oh th y
        have h2 := softSide_cnt (Pole.tal src rt) rt rfl ot tt y
        rw [show defsOf (Pole.mov src r :: Pole.cel src :: (softSide (Pole.hed src rh) oh th ++
          softSide (Pole.tal src rt) ot tt)) = [r] ++ (defsOf (softSide (Pole.hed src rh) oh th) ++
          defsOf (softSide (Pole.tal src rt) ot tt)) from by
            rw [← defsOf_append]; rfl]
        simp only [topRegs_append, List.count_append] at h1 h2 ⊢; omega
    unfold softCutM
    rcases hs : softAxis axs (Need.both r h t) with _ | _ | q
    · simp only [hs]; exact kur_pure (fun _ _ => trivial) fun y => by simp [defsOf, topRegs]
    · simp only [hs]; exact go
    · rcases hq : sureAt q sur k with _ | _ | _
      · simp only [hs, hq]; exact kur_fail
      · simp only [hs, hq]; exact kur_pure (fun _ _ => trivial) fun y => by simp [defsOf, topRegs]
      · simp only [hs, hq]; exact go

theorem kd_softCutsM (Dx : DAx (Map := Map) D) (axs : List (Nat × Nat)) (sur : NeedOrd) (k : Sock) :
    ∀ (req : List (Nat × Need)) (acc : List Pole × List (Nat × Nat × Need)),
      KD D (reqFlat req ++ (defsOf acc.1 ++ topRegs acc.2))
        (softCutsM axs sur k req acc : CM Map (List Pole × List (Nat × Nat × Need))) (fun x => defsOf x.1 ++ topRegs x.2)
  | [], acc => by unfold softCutsM; exact kur_pure (fun _ _ => trivial) fun y => by simp [reqFlat]
  | (src, ned) :: rest, acc => by
    unfold softCutsM
    refine kur_bind (kd_frame (kd_softCutM Dx axs sur k src ned) (reqFlat rest ++ (defsOf acc.1 ++ topRegs acc.2))
      fun y => by simp only [reqFlat, List.flatMap_cons, List.count_append]; omega) fun ⟨o, t⟩ => ?_
    exact kd_out (kd_softCutsM Dx axs sur k rest _) (fun y => by
      simp only [defsOf_append, topRegs_append, List.count_append]; omega) fun _ _ => Nat.le_refl _

end Leaves

/-- **The moves and the tries of `+soft-emit`** define at most the registers of the parts taken whole. -/
theorem moves_tries_cnt : ∀ (tops : List (Nat × Nat × Need)) (y : Nat),
    (defsOf (softMoves tops)).count y + (topRegs (softTriesP tops)).count y ≤ (topRegs tops).count y
  | [], y => by simp [softMoves, softTriesP, topRegs, defsOf]
  | (q, r, ned) :: tops, y => by
    have ih := moves_tries_cnt tops y
    have e1 : softMoves ((q, r, ned) :: tops) = (match ned with
      | Need.this d => if r = d then [] else [Pole.mov r d]
      | Need.both d _ _ => if r = d then [] else [Pole.mov r d]
      | _ => []) ++ softMoves tops := by
      cases ned with
      | this d => by_cases e : r = d <;> simp [softMoves, e]
      | both d h t => by_cases e : r = d <;> simp [softMoves, e]
      | _ => simp [softMoves]
    have e2 : softTriesP ((q, r, ned) :: tops) = (match ned with
      | Need.none => []
      | Need.this _ => []
      | Need.both _ h t => [(q, r, Need.pair h t)]
      | n => [(q, r, n)]) ++ softTriesP tops := by
      cases ned <;> simp [softTriesP, List.filterMap_cons]
    rw [e1, e2]
    simp only [defsOf_append, topRegs_append, List.count_append]
    simp only [topRegs, List.flatMap_cons, List.count_append] at ih ⊢
    cases ned with
    | none => simp [defsOf, flattenNeed] at ih ⊢; omega
    | this d => by_cases e : r = d <;> simp [e, defsOf, aliasDst, flattenNeed] at ih ⊢ <;> omega
    | pair h t => simp [defsOf, flattenNeed] at ih ⊢; omega
    | both d h t => by_cases e : r = d <;> simp [e, defsOf, aliasDst, flattenNeed, List.count_cons] at ih ⊢ <;> omega


/-! ## The writes at `defD` that free the old block -/

theorem sarF_get {bl bl' : Map Blob} {o : Nat} (h : HoonMap.get bl' o = HoonMap.get bl o) : sarF bl' o = sarF bl o := by
  simp only [sarF, h]

theorem count_single_le {a : Nat} {l : List Nat} (h : a ∈ l) (y : Nat) : [a].count y ≤ l.count y := by
  by_cases e : a = y
  · subst e; have := List.count_pos_iff.mpr h; simp; omega
  · rw [List.count_eq_zero.mpr (by simp only [List.mem_singleton]; exact fun h' => e h'.symm)]; exact Nat.zero_le _

theorem topRegs_reverse_count (l : List (Nat × Nat × Need)) (y : Nat) :
    (topRegs l.reverse).count y = (topRegs l).count y := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.reverse_cons, topRegs_append, List.count_append, ih]
    simp only [topRegs, List.flatMap_cons, List.flatMap_nil, List.count_append, List.count_nil]; omega

/-- A leaf at `defD` carries the potential at most one, with any registers `R` beside. -/
theorem gxdK {α : Type} {ri : List Nat} {m : CM Map α} {ro : α → List Nat} (h : KD defD ri m ro)
    {g g' : Comp.Gen Map} {x : α} (e : m g = some (x, g')) (R : List Nat) (hg : GXD defD g (ri ++ R)) :
    GXD defD g' (ro x ++ R) :=
  gxd_of_kurT (kur_frame h R (F := fun _ => True) fun _ _ _ _ => trivial) ⟨trivial, trivial⟩ e hg

/-- The potential at most one from fewer definitions, at the same `re`. -/
theorem gxd_of_le {g g' : Comp.Gen Map} {L R : List Nat} (hg : GXD defD g (L ++ R)) (hre : g'.re = g.re)
    (hc : ∀ y, sarDc g'.blocks y ≤ sarDc g.blocks y + L.count y) : GXD defD g' R := fun y => by
  have h1 := hg y; have h2 := hc y
  simp only [defD, List.count_append] at h1 ⊢
  rw [hre]; omega

/-- **`+emir` over the old block's definitions**: the new block's definitions beyond the old block's are
counted out of `L` (`sar_dc_put`: the old block's are freed). -/
theorem gxd_emirR {o : Nat} {b : Blob} {g g' : Comp.Gen Map} {u : Unit} {L R : List Nat}
    (e : (emir o b : CM Map Unit) g = some (u, g'))
    (hc : ∀ y, (blockDefs b).count y ≤ (sarF g.blocks o).count y + L.count y)
    (hg : GXD defD g (L ++ R)) : GXD defD g' R := by
  simp only [Comp.emir, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨-, rfl⟩ := e
  refine gxd_of_le hg (by split <;> rfl) fun y => ?_
  split
  · omega
  · have h2 := hc y; have h3 := sar_dc_put g.blocks o b y
    dsimp only; omega

/-- **`+emir` of a block with the old block's definitions** keeps every label's definitions. -/
theorem sarF_emir_keep {o : Nat} {b : Blob} {g g' : Comp.Gen Map} {u : Unit}
    (e : (emir o b : CM Map Unit) g = some (u, g')) (hb : blockDefs b = sarF g.blocks o) (k : Nat) :
    sarF g'.blocks k = sarF g.blocks k := by
  simp only [Comp.emir, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨-, rfl⟩ := e
  split
  · rfl
  · dsimp only
    by_cases hk : k = o
    · subst hk; rw [show sarF (HoonMap.put g.blocks k b) k = blockDefs b by simp [sarF, get_put_self]]; exact hb
    · exact sarF_get (get_put_ne hk)

/-- **The `%call` merge, one step** (`+soft-emit`, kin `0`): the merge block defines `pro` (and the fresh
`merged`) before `+emir` of `plain` (its call into `proOpt`) frees the call block's `pro`. -/
theorem gxd_merge {plain pro merged proOpt mg : Nat} {bm bp : Blob} {g g1 g2 : Comp.Gen Map} {u : Unit}
    {R : List Nat} (e1 : (emit bm : CM Map Nat) g = some (mg, g1))
    (e2 : (emir plain bp : CM Map Unit) g1 = some (u, g2))
    (hm : ∀ y, (blockDefs bm).count y ≤ [merged].count y + [pro].count y)
    (hp : ∀ y, (blockDefs bp).count y ≤ [proOpt].count y)
    (hlt : plain < g.bo) (hpro : pro ∈ sarF g.blocks plain)
    (hg : GXD defD g ([merged] ++ [proOpt] ++ R)) : GXD defD g2 R := by
  rw [emit_apply] at e1
  simp only [Option.some.injEq, Prod.mk.injEq] at e1
  obtain ⟨rfl, rfl⟩ := e1
  simp only [Comp.emir, Option.some.injEq, Prod.mk.injEq] at e2
  obtain ⟨-, rfl⟩ := e2
  refine gxd_of_le hg (by split <;> rfl) fun y => ?_
  have a4 := count_single_le hpro y
  have := hm y; have := hp y
  simp only [List.count_append]
  cases hd : g.drop
  · have hd1 : (g.emitted bm).drop = false := hd
    have hb1 : (g.emitted bm).blocks = HoonMap.put g.blocks g.bo bm := by simp [Gen.emitted, hd]
    rw [if_neg (by rw [hd1]; exact Bool.false_ne_true)]
    dsimp only
    rw [hb1]
    have a1 := sar_dc_put g.blocks g.bo bm y
    have a2 := sar_dc_put (HoonMap.put g.blocks g.bo bm) plain bp y
    rw [sarF_get (get_put_ne (Nat.ne_of_lt hlt))] at a2
    omega
  · have hd1 : (g.emitted bm).drop = true := hd
    have hb1 : (g.emitted bm).blocks = g.blocks := by simp [Gen.emitted, hd]
    rw [if_pos hd1, hb1]; omega

/-- **The `%mean` epilogue, one step** (`softEmitMean`): the copy `epa` of the epilogue `epi` and the pop
`epb` (no definition) before `+emir` of the epilogue frees `epi`'s definitions. -/
theorem gxd_epil {epil epa epb : Nat} {epi b2 b3 : Blob} {g g1 g2 g3 : Comp.Gen Map} {u : Unit} {R : List Nat}
    (e1 : (emit epi : CM Map Nat) g = some (epa, g1)) (e2 : (emit b2 : CM Map Nat) g1 = some (epb, g2))
    (e3 : (emir epil b3 : CM Map Unit) g2 = some (u, g3)) (hb2 : blockDefs b2 = []) (hb3 : blockDefs b3 = [])
    (hget : HoonMap.get g.blocks epil = some epi) (hlt : epil < g.bo) (hg : GXD defD g R) : GXD defD g3 R := by
  rw [emit_apply] at e1 e2
  simp only [Option.some.injEq, Prod.mk.injEq] at e1 e2
  obtain ⟨rfl, rfl⟩ := e1
  obtain ⟨rfl, rfl⟩ := e2
  simp only [Comp.emir, Option.some.injEq, Prod.mk.injEq] at e3
  obtain ⟨-, rfl⟩ := e3
  refine gxd_of_le (L := []) hg (by split <;> rfl) fun y => ?_
  simp only [List.count_nil, Nat.add_zero]
  cases hd : g.drop
  · have hd2 : ((g.emitted epi).emitted b2).drop = false := hd
    have hb1 : ((g.emitted epi).emitted b2).blocks =
        HoonMap.put (HoonMap.put g.blocks g.bo epi) (g.bo + 1) b2 := by simp [Gen.emitted, hd]
    rw [if_neg (by rw [hd2]; exact Bool.false_ne_true)]
    dsimp only
    rw [hb1]
    have a1 := sar_dc_put g.blocks g.bo epi y
    have a2 := sar_dc_put (HoonMap.put g.blocks g.bo epi) (g.bo + 1) b2 y
    have a3 := sar_dc_put (HoonMap.put (HoonMap.put g.blocks g.bo epi) (g.bo + 1) b2) epil b3 y
    have a4 : sarF (HoonMap.put (HoonMap.put g.blocks g.bo epi) (g.bo + 1) b2) epil = blockDefs epi := by
      rw [sarF_get (get_put_ne (by omega)), sarF_get (get_put_ne (by omega))]; simp [sarF, hget]
    have a5 : (sarF g.blocks g.bo).count y ≥ 0 := Nat.zero_le _
    rw [a4, hb3] at a3; rw [hb2] at a2
    simp only [List.count_nil] at a2 a3
    omega
  · have hd2 : ((g.emitted epi).emitted b2).drop = true := hd
    have hb1 : ((g.emitted epi).emitted b2).blocks = g.blocks := by simp [Gen.emitted, hd]
    rw [if_pos hd2, hb1]; omega

/-! ## `flag` and the `%mean` branch at `defD` -/

/-- **`flag` at `defD`** (`softFlag`): the tries' needs and the flags (`kd_softFlagLoop`), the head
re-made with the cut's ops `ops'` after its old body `hb` (whose definitions it keeps), then `last`. -/
theorem gxd_softFlag {s : SoftCall} {hb ops' : List Pole} {tries : List (Nat × Nat × Need)} {ht lt : Jmp}
    {fail f : Nat} {g g' : Comp.Gen Map} {R : List Nat}
    (e : (softFlag s (hb ++ ops') tries ht lt fail : CM Map Nat) g = some (f, g'))
    (hh : s.head < g.bo) (hs : sarF g.blocks s.head = defsOf hb)
    (hg : GXD defD g (defsOf ops' ++ topRegs tries ++ R)) : GXD defD g' R := by
  unfold softFlag at e
  obtain ⟨f0, g1, e1, e⟩ := bind_some e
  obtain ⟨fla, g2, e2, e⟩ := bind_some e
  obtain ⟨⟨first, f'⟩, g3, e3, e⟩ := bind_some e
  obtain ⟨u, g4, e4, e⟩ := bind_some e
  obtain ⟨u', g5, e5, e⟩ := bind_some e
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨-, rfl⟩ := e
  have G1 : GXD defD g1 ([f0] ++ (defsOf ops' ++ topRegs tries ++ R)) :=
    gxdK (dAx_defD.re' []) e1 (defsOf ops' ++ topRegs tries ++ R) hg
  have G2 := gxdK (kd_reN dAx_defD _) e2 ([f0] ++ (defsOf ops' ++ topRegs tries ++ R)) G1
  have G3 := gxdK (kd_softFlagLoop dAx_defD f0 tries.reverse fla.reverse ht.there) e3 (defsOf ops' ++ [f0] ++ R)
    (gxd_sub G2 fun y => by
      simp only [List.count_append, topRegs_reverse_count, List.count_reverse]; omega)
  have B1 := (WO.ofORM (W := fun _ => False) ORM.re').wo _ _ _ e1
  have B2 := (WO.ofORM (W := fun _ => False) (orm_reN _)).wo _ _ _ e2
  have B3 := (wo_softFlagLoop (W := fun _ => False) f0 _ _ _).wo _ _ _ e3
  have hs3 : sarF g3.blocks s.head = defsOf hb := by
    rw [sarF_get (B3.2 _ (by omega) id), sarF_get (B2.2 _ (by omega) id), sarF_get (B1.2 _ hh id)]; exact hs
  have G4 := gxd_emirR (L := defsOf ops' ++ [f0]) (R := R) e4 (fun y => by
    rw [hs3, show blockDefs ⟨[], hb ++ ops' ++ [Pole.imm (A 0) f0], Termin.hop (jmp0 first)⟩ =
      defsOf hb ++ defsOf ops' ++ [f0] from by simp [blockDefs, defsOf, aliasDst]]
    simp only [List.count_append]; omega) (gxd_sub G3 fun y => by simp only [List.count_append, List.nil_append]; omega)
  exact gxd_emirR (L := []) e5 (fun y => by simp [blockDefs]) G4


/-- A label below `bo` keeps its definitions through a step that does not write it. -/
theorem hk_wo {W : Nat → Prop} {α : Type} {m : CM Map α} (h : WO W m) {g g' : Comp.Gen Map} {x : α}
    (e : m g = some (x, g')) {k : Nat} {X : List Nat} (hw : ¬ W k) (hk : k < g.bo ∧ sarF g.blocks k = X) :
    k < g'.bo ∧ sarF g'.blocks k = X :=
  let ⟨b, kk⟩ := h.wo g x g' e; ⟨Nat.lt_of_lt_of_le hk.1 b, by rw [sarF_get (kk k hk.1 hw)]; exact hk.2⟩

/-- **The `%mean` branch at `defD`** (`softEmitMean`): `join` (the fresh `rum`), `fail` (the cons ops
`kon`), `plain` re-made with its own body, `flag` (`gxd_softFlag`), the epilogue (`gxd_epil`). -/
theorem gxd_softEmitMean {s : SoftCall} {hb ops' kon : List Pole} {tries : List (Nat × Nat × Need)}
    {ht lt : Jmp} {rub : Nat} {g g' : Comp.Gen Map} {u : Unit} {R : List Nat}
    (e : (softEmitMean s.aux s.out s.plain (fun fail => softFlag s (hb ++ ops') tries ht lt fail) kon rub :
      CM Map Unit) g = some (u, g'))
    (hh : s.head < g.bo ∧ sarF g.blocks s.head = defsOf hb)
    (hep : ∀ a body, s.aux = some (a, body) → a < g.bo)
    (hg : GXD defD g (defsOf kon ++ (defsOf ops' ++ topRegs tries ++ R))) : GXD defD g' R := by
  unfold softEmitMean at e
  cases heq : s.aux with
  | none => rw [heq] at e; cases e
  | some p =>
    obtain ⟨epil, body⟩ := p
    rw [heq] at e
    try dsimp only at e
    obtain ⟨rum, g1, e1, c1⟩ := bind_some e
    obtain ⟨join, g2, e2, c2⟩ := bind_some c1
    obtain ⟨fail, g3, e3, c3⟩ := bind_some c2
    obtain ⟨pla, g4, e4, c4⟩ := bind_some c3
    obtain ⟨rfl, hpla⟩ := blobAt_eq e4
    try dsimp only at c4
    split at c4
    · cases c4
    · rename_i hc
      have hpar : pla.par = [] := Classical.byContradiction fun hn => hc (Or.inl hn)
      obtain ⟨u1, g5, e5, c5⟩ := bind_some c4
      obtain ⟨f, g6, e6, c6⟩ := bind_some c5
      obtain ⟨epi, g7, e7, c7⟩ := bind_some c6
      obtain ⟨rfl, hepi⟩ := blobAt_eq e7
      try dsimp only at c7
      split at c7
      · cases c7
      · obtain ⟨epa, g8, e8, c8⟩ := bind_some c7
        obtain ⟨epb, g9, e9, c9⟩ := bind_some c8
        have G1 : GXD defD g1 ([rum] ++ (defsOf kon ++ (defsOf ops' ++ topRegs tries ++ R))) :=
          gxdK (dAx_defD.re' []) e1 _ hg
        have G2 : GXD defD g2 (defsOf kon ++ (defsOf ops' ++ topRegs tries ++ R)) :=
          gxdK (dAx_defD.emit _ [rum] [] fun y => by simp [blockDefs]) e2 _ G1
        have G3 := gxdK (dAx_defD.emit _ (defsOf kon) [] fun y => by
            simp [blockDefs, defsOf, List.filterMap_append, List.filterMap_cons,
              show aliasDst (Pole.hdp Tag.mean rub body) = none from rfl]) e3 (defsOf ops' ++ topRegs tries ++ R) G2
        have hk5 := (show ∀ bl : Map Blob, HoonMap.get bl s.plain = some pla →
            blockDefs ⟨[], pla.body, Termin.hop ⟨[Option.none], join⟩⟩ = sarF bl s.plain from
          fun bl h => by simp [blockDefs, sarF, h, hpar]) _ hpla
        have G5 := gxd_emirR (L := []) e5 (fun y => by rw [hk5]; simp) G3
        have B1 := hk_wo (WO.ofORM (W := fun _ => False) ORM.re') e1 id hh
        have B2 := hk_wo (WO.emit' (W := fun _ => False) _) e2 id B1
        have B3 := hk_wo (WO.emit' (W := fun _ => False) _) e3 id B2
        have b5 := ((WO.emir' (W := fun k => k = s.plain) rfl _).wo _ _ _ e5).1
        have H5 : s.head < g5.bo ∧ sarF g5.blocks s.head = defsOf hb :=
          ⟨Nat.lt_of_lt_of_le B3.1 b5, by rw [sarF_emir_keep e5 hk5]; exact B3.2⟩
        have G6 := gxd_softFlag e6 H5.1 H5.2 G5
        have b6 := ((wo_softFlag (W := fun k => k = s.head ∨ k = s.last) s _ _ _ _ _ (Or.inl rfl)
          (Or.inr rfl)).wo _ _ _ e6).1
        have l1 := ((WO.ofORM (W := fun _ => False) ORM.re').wo _ _ _ e1).1
        have l2 := ((WO.emit' (W := fun _ => False) _).wo _ _ _ e2).1
        have l3 := ((WO.emit' (W := fun _ => False) _).wo _ _ _ e3).1
        have hl := hep epil body heq
        exact gxd_epil e8 e9 c9 rfl rfl hepi (by omega) G6

/-! ## One entry, a list, `+soft-done` -/

/-- **What the count of `+soft-done` asks of an entry**, where `+soft-done` starts (named premises,
EXECUTED by `checks/Ska/SoftCntCheck.lean`):
* `src`: each requirement's source is no register of its need (W22's stronger form of `ReqCut`,
  EXECUTED there too; W25 proves it as a `SoftHeads` field);
* `plain`: at `%call` (kin `0`) the block `plain` is not the head and defines `pro` (it is made at
  line 4049 as `(emit ~ ~[(call-op ~ pro)] %hop ~ out)`; its only other writer is the entry's own
  `+soft-emit`). -/
structure SoftCntEnt (g : Comp.Gen Map) (c : SoftCall) : Prop where
  src : ∀ p ∈ c.req, ¬ NMem p.2 p.1
  plain : c.kin = 0 → c.plain ≠ c.head ∧ ∃ b, HoonMap.get g.blocks c.plain = some b ∧ c.pro ∈ blockDefs b

theorem reqRegs_self {src : Nat} {ned : Need} (h : ¬ NMem ned src) : reqRegs src ned = flattenNeed ned :=
  List.filter_eq_self.mpr fun a ha => bne_iff_ne.mpr fun e => h (e ▸ (mem_flatten ned a).1 ha)

theorem reqFlat_eq : ∀ (req : List (Nat × Need)), (∀ p ∈ req, ¬ NMem p.2 p.1) →
    req.flatMap (fun p => reqRegs p.1 p.2) = reqFlat req
  | [], _ => rfl
  | p :: rest, h => by
    have ih := reqFlat_eq rest fun q hq => h q (List.mem_cons_of_mem _ hq)
    unfold reqFlat at ih ⊢
    rw [List.flatMap_cons, List.flatMap_cons, reqRegs_self (h p List.mem_cons_self), ih]

/-- **One entry of `+soft-done` at `defD`**: `+soft-emit` takes its req registers to none (track O47).
The paths: no req; no tries (the head re-made, `gxd_emirR`); `%mean` (`gxd_softEmitMean`); `%tail` and
`%call` (the merge as one step, `gxd_merge`), then `fail`, then `flag` (`gxd_softFlag`) or the free path
(the tries' fold, the head, `last`). -/
theorem gxd_softEmit {g g' : Comp.Gen Map} {o : Nat} {s : SoftCall} {u : Unit} {R : List Nat}
    (hR : RG g) (E : SoftEnt g s) (C : SoftCntEnt g s)
    (e : (softEmit o s : CM Map Unit) g = some (u, g')) (hg : GXD defD g (reqRegsC s ++ R)) : GXD defD g' R := by
  have hq : reqRegsC s = reqFlat s.req := reqFlat_eq s.req C.src
  rw [hq] at hg
  unfold softEmit at e
  split at e
  · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    exact gxd_right hg
  · obtain ⟨⟨opsC, topsC⟩, g1, e1, c1⟩ := bind_some e
    have G1 := gxdK (kd_softCutsM dAx_defD _ _ _ s.req ([], [])) e1 R
      (gxd_sub hg fun y => by simp [defsOf, topRegs])
    have G1' : GXD defD g1 (defsOf (opsC ++ softMoves topsC) ++ topRegs (softTriesP topsC) ++ R) :=
      gxd_sub G1 fun y => by
        have := moves_tries_cnt topsC y; simp only [defsOf_append, List.count_append] at *; omega
    obtain ⟨⟨hed, ht⟩, g2, e2, c2⟩ := bind_some c1
    obtain ⟨rfl, hhed, hpar, -, -⟩ := hopOf_eq e2
    obtain ⟨k1, rfl, -⟩ := (orm_softCutsM _ _ _ _ _).q _ _ _ e1
    have H1 : s.head < g.bo ∧ sarF g.blocks s.head = defsOf hed.body :=
      ⟨hR.lab _ _ hhed, by simp [sarF, hhed, blockDefs, hpar, defsOf]⟩
    have hbd : ∀ (Y : List Pole) (f : Termin), blockDefs ⟨[], hed.body ++ Y, f⟩ = defsOf hed.body ++ defsOf Y :=
      fun Y f => by simp [blockDefs, defsOf, List.filterMap_append]
    try dsimp only at c2
    split at c2
    · rename_i hT
      refine gxd_emirR (L := defsOf (opsC ++ softMoves topsC)) (R := R) c2 (fun y => ?_) (gxd_sub G1' fun y => ?_)
      · rw [H1.2, hbd]; simp only [List.count_append]; omega
      · rw [hT]; simp [topRegs]
    · obtain ⟨⟨hl, lt⟩, g3, e3, c3⟩ := bind_some c2
      obtain ⟨rfl, -, -, -, -⟩ := hopOf_eq e3
      obtain ⟨⟨kon, rub⟩, g4, e4, c4⟩ := bind_some c3
      have G4 : GXD defD g4 (defsOf kon ++ (defsOf (opsC ++ softMoves topsC) ++ topRegs (softTriesP topsC) ++ R)) :=
        gxdK (kd_softConsM dAx_defD _ _ _ _) e4 _ G1'
      obtain ⟨k4, rfl, -⟩ := (orm_softConsM _ _ _ _).q _ _ _ e4
      try dsimp only at c4
      split at c4
      · rename_i hk
        exact gxd_softEmitMean c4 H1 (fun a body ha => E.epil hk a body ha) G4
      · obtain ⟨pes, g5, e5, c5⟩ := bind_some c4
        have P5 : GXD defD g5 (defsOf kon ++ (defsOf (opsC ++ softMoves topsC) ++ topRegs (softTriesP topsC) ++ R)) ∧
            s.head < g5.bo ∧ sarF g5.blocks s.head = defsOf hed.body := by
          split at e5
          · exact ⟨gxdK (dAx_defD.emit0 _ rfl []) e5 _ G4, hk_wo (WO.emit' (W := fun _ => False) _) e5 id H1⟩
          · split at e5
            · rename_i hk0
              obtain ⟨proOpt, ga, ea, e5⟩ := bind_some e5
              obtain ⟨proPes, gb, eb, e5⟩ := bind_some e5
              obtain ⟨merged, gc, ec, e5⟩ := bind_some e5
              obtain ⟨merge, gd, ed, e5⟩ := bind_some e5
              obtain ⟨u2, ge, ee, e5⟩ := bind_some e5
              have Ga := gxdK (dAx_defD.re' []) ea (defsOf kon ++ (defsOf (opsC ++ softMoves topsC) ++
                topRegs (softTriesP topsC) ++ R)) G4
              have Gb := gxdK (dAx_defD.re' []) eb ([proOpt] ++ (defsOf kon ++ (defsOf (opsC ++ softMoves topsC) ++
                topRegs (softTriesP topsC) ++ R))) Ga
              have Gc := gxdK (dAx_defD.re' []) ec ([proPes] ++ ([proOpt] ++ (defsOf kon ++
                (defsOf (opsC ++ softMoves topsC) ++ topRegs (softTriesP topsC) ++ R)))) Gb
              obtain ⟨hne, b, hb, hpro⟩ := C.plain hk0
              have Pa := hk_wo (WO.ofORM (W := fun _ => False) ORM.re') ea id
                (X := sarF g.blocks s.plain) ⟨hR.lab _ _ hb, rfl⟩
              have Pb := hk_wo (WO.ofORM (W := fun _ => False) ORM.re') eb id Pa
              have Pc := hk_wo (WO.ofORM (W := fun _ => False) ORM.re') ec id Pb
              have Ge := gxd_merge (merged := merged) (pro := s.pro) (proOpt := proOpt)
                (R := [proPes] ++ (defsOf kon ++ (defsOf (opsC ++ softMoves topsC) ++ topRegs (softTriesP topsC) ++ R)))
                ed ee (fun y => by
                  rw [show blockDefs ⟨[merged], [Pole.mov merged s.pro], Termin.hop (jmp0 s.out)⟩ =
                    [merged] ++ [s.pro] from rfl]; simp only [List.count_append]; omega)
                (fun y => by simp [blockDefs, aliasDst_callOpR]) Pc.1
                (by rw [Pc.2]; simp only [sarF, hb, Option.map_some, Option.getD_some]; exact hpro)
                (gxd_sub Gc fun y => by simp only [List.count_append, List.nil_append]; omega)
              have G5 := gxdK (dAx_defD.emit _ [proPes] [] fun y => by simp [blockDefs, aliasDst_callOpR]) e5
                (defsOf kon ++ (defsOf (opsC ++ softMoves topsC) ++ topRegs (softTriesP topsC) ++ R)) Ge
              have Ha := hk_wo (WO.ofORM (W := fun _ => False) ORM.re') ea id H1
              have Hb := hk_wo (WO.ofORM (W := fun _ => False) ORM.re') eb id Ha
              have Hc := hk_wo (WO.ofORM (W := fun _ => False) ORM.re') ec id Hb
              have Hd := hk_wo (WO.emit' (W := fun _ => False) _) ed id Hc
              have He := hk_wo (WO.emir' (W := fun k => k = s.plain) rfl _) ee (fun h => hne h.symm) Hd
              exact ⟨G5, hk_wo (WO.emit' (W := fun _ => False) _) e5 id He⟩
            · cases e5
        obtain ⟨G5, H5⟩ := P5
        obtain ⟨fail, g6, e6, c6⟩ := bind_some c5
        have G6 : GXD defD g6 (defsOf (opsC ++ softMoves topsC) ++ topRegs (softTriesP topsC) ++ R) :=
          gxdK (dAx_defD.emit _ (defsOf kon) [] fun y => by simp [blockDefs, defsOf]) e6 _ G5
        have H6 := hk_wo (WO.emit' (W := fun _ => False) _) e6 id H5
        obtain ⟨gx, g7, e7, c7⟩ := bind_some c6
        cases e7
        try dsimp only at c7
        generalize softFreeF (Map := Map) _ _ _ _ _ _ = sf at c7
        rcases sf with _ | _ | _
        · cases c7
        · obtain ⟨f, g8, e8, c8⟩ := bind_some c7
          simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at c8
          obtain ⟨-, rfl⟩ := c8
          exact gxd_softFlag e8 H6.1 H6.2 G6
        · obtain ⟨first, g8, e8, c9⟩ := bind_some c7
          obtain ⟨u3, g9, e9, c10⟩ := bind_some c9
          have G8 := gxdK (kd_tryFold (fun t : Nat × Nat × Need => t.2.2) _ (fun nxt p => by obtain ⟨q, r, n⟩ := p; exact kd_monoTryLoop dAx_defD _ _ _ _)
            _ _) e8 (defsOf (opsC ++ softMoves topsC) ++ R) (gxd_sub G6 fun y => by simp only [topRegs, List.count_append]; omega)
          have H8 := hk_wo (wo_tryFold (W := fun _ => False) _ (fun nxt p => by
            obtain ⟨q, r, n⟩ := p; exact wo_monoTryLoop _ _ _ _) _ _) e8 id H6
          have G9 := gxd_emirR (L := defsOf (opsC ++ softMoves topsC)) (R := R) e9 (fun y => by
            rw [H8.2, hbd]; simp only [List.count_append]; omega) G8
          exact gxd_emirR (L := []) c10 (fun y => by simp [blockDefs]) G9

/-- **`+soft-done` over a list at `defD`**: from the entries' req registers to none, each entry with its
needs at the start (`SoftEnt`, `SoftCntEnt`), no entry writing a later one's `plain` / `last`
(`SoftApart`; the frame: `wo_softEmit`, `rg_softEmit`). -/
theorem gxd_softDoneL : ∀ (l : List (Nat × SoftCall)) {g g' : Comp.Gen Map} {u : Unit} {R : List Nat}, RG g →
    (∀ p ∈ l, SoftEnt g p.2 ∧ SoftCntEnt g p.2) → l.Pairwise SoftApart →
    (softDoneL softEmit l : CM Map Unit) g = some (u, g') →
    GXD defD g (l.flatMap (fun p => reqRegsC p.2) ++ R) → GXD defD g' R
  | [], g, g', u, R, _, _, _, e, hg => by
    simp only [softDoneL, pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    exact hg
  | (o, s) :: rest, g, g', u, R, h, hE, hP, e, hg => by
    simp only [softDoneL] at e
    obtain ⟨u1, g1, e1, e2⟩ := bind_some e
    have E0 := hE _ List.mem_cons_self
    obtain ⟨R1, F1, K1⟩ := rg_softEmit h E0.1 e1
    rw [List.flatMap_cons, List.append_assoc] at hg
    have G1 := gxd_softEmit h E0.1 E0.2 e1 hg
    have hP' := List.pairwise_cons.mp hP
    have W1 := (wo_softEmit o s).wo _ _ _ e1
    refine gxd_softDoneL rest R1 (fun p hp => ?_) hP'.2 e2 G1
    have Ep := hE p (List.mem_cons_of_mem _ hp)
    refine ⟨Ep.1.keep h (fun x hlt hx => K1 x hlt fun hl => ?_) F1.bo, Ep.2.src, fun hk => ?_⟩
    · rcases hx with rfl | rfl
      · exact (hP'.1 p hp _ hl).1 rfl
      · exact (hP'.1 p hp _ hl).2 rfl
    · obtain ⟨hne, b, hb, hpro⟩ := Ep.2.plain hk
      refine ⟨hne, b, ?_, hpro⟩
      rw [W1.2 _ (h.lab _ _ hb) fun hl => (hP'.1 p hp _ hl).1 rfl]; exact hb

/-! ## The potential over `tapS` and `SoftDoneCnt` -/

/-- **The potential over a list of a map's entries, each key once** (`tapS`: aim 1 of track O47) is at
most the map's (`mapPot`, over `MapKeys.keys`). -/
theorem tapPot_le {ν : Type} (F : ν → List Nat) : ∀ (L : List (Nat × ν)) (m : Map ν),
    (L.map Prod.fst).Nodup → (∀ x ∈ L, HoonMap.get m x.1 = some x.2) →
    ∀ y, (L.flatMap fun p => F p.2).count y ≤ (mapPot F m).count y
  | [], m, _, _, y => by simp
  | (k, v) :: L, m, hN, hT, y => by
    have hk := List.nodup_cons.mp hN
    have ih := tapPot_le F L (HoonMap.del m k) hk.2 (fun x hx => by
      have hk1 : k ∉ L.map Prod.fst := hk.1
      rw [HoonMap.get_del, if_neg (fun (e : x.1 = k) => hk1 (by rw [← e]; exact List.mem_map_of_mem hx))]
      exact hT x (List.mem_cons_of_mem _ hx)) y
    have hd := mapPot_del F m k y
    rw [potAt_some (hT _ List.mem_cons_self)] at hd
    have e2 : (F ((k, v) : Nat × ν).2).count y = (F v).count y := rfl
    simp only [List.flatMap_cons, List.count_append]
    omega

variable {S : Type} [HoonSet S]

/-- **The named premises of `SoftDoneCnt`** (track O47): where `+soft-done` starts, every entry has
`SoftCntEnt` (EXECUTED: `checks/Ska/SoftCntCheck.lean`). -/
def SoftCntSt (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) (ord : NeedOrd) (less : Cape) : Prop :=
  ∀ (nex : NextL S) (g1 : GenSf Map) (nedFinal : Need) (g2 : Comp.Gen Map) (g3 : GenSf Map),
    runLCS2 env snd Option.none nm (CGoalL.done : CGoalL S) [] (GenSf.ofGen gen0) = some (nex, g1) →
    (needOrdAllocRegs ord : CM Map Need) g1.g = some (nedFinal, g2) →
    coerceLazyLS nedFinal less nex.th.there nex.laz ⟨g2, g1.soft⟩ = some ((), g3) →
    ∀ k c, HoonMap.get g3.soft k = some c → SoftCntEnt g3.g c

/-- **`SoftDoneCnt` from its named premises** (track O47): `RG` and the soft clause where `+soft-done`
starts (`runOK_runLCS2`, the quiet steps, `SoftMapOK.coerce`), the list of `tapS` (`softList_of_map`,
`tapPot_le`), the induction on it (`gxd_softDoneL`). -/
theorem softDoneCnt_of {env : CallEnv} {snd : Nomm → NeedOrd → Bool}
    {tapS : Map SoftCall → List (Nat × SoftCall)} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    (hT : ∀ m x, x ∈ tapS m → HoonMap.get m x.1 = some x.2) (hN : ∀ m, ((tapS m).map Prod.fst).Nodup)
    (hC : SoftCntSt (S := S) (Map := Map) env snd nm ord less) :
    SoftDoneCnt (S := S) env snd tapS nm ord less := by
  intro nex g1 nedFinal g2 g3 g3' h1 h2 h3 h4 R hg
  have P := runOK_runLCS2 env snd nm Option.none _ _ _ _ _ h1 rg_gen0
    ⟨trivial, (fun _ _ e => by cases e), (fun x hx => False.elim hx), softI_empty _, fun x hp => absurd hp (pl_empty x)⟩
  have q2 := (kdl_qm_needOrd ord).q _ _ _ h2
  obtain ⟨R2, -⟩ := rg_quiet (T := fun _ => True) P.rg q2
  obtain ⟨R3, -⟩ := rg_quiet (T := fun _ => True) R2 ((qs_coerceLazyLS nedFinal less _ _).q _ _ _ h3)
  have H2 : SoftMapOK (⟨g2, g1.soft⟩ : GenSf Map).g (⟨g2, g1.soft⟩ : GenSf Map).soft := P.soft.ok.quiet P.rg q2
  obtain ⟨hE, hP⟩ := softList_of_map hT (hN _) (SoftMapOK.coerce h3 R2 H2)
  unfold softDone at h4
  rw [if_neg (by rw [R3.drop]; exact Bool.false_ne_true)] at h4
  obtain ⟨⟨u', g'⟩, e, rfl⟩ := Option.map_eq_some_iff.mp h4
  refine gxd_softDoneL _ R3 (fun p hp => ⟨hE p hp, hC nex g1 nedFinal g2 g3 h1 h2 h3 p.1 p.2 (hT _ p hp)⟩) hP e
    (gxd_sub hg fun y => ?_)
  have := tapPot_le reqRegsC (tapS g3.soft) g3.soft (hN _) (hT _) y
  have e2 : (reqPot g3.soft).count y = (mapPot reqRegsC g3.soft).count y := rfl
  simp only [List.count_append]; omega

/-- **`SoftDoneCnt` on treaps** (`+tap:by` as `tapS`: each key once, `tap_keys_nodup`, `mem_tap`). -/
theorem softDoneCnt_treap {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    (hC : SoftCntSt (S := S) (Map := Compiler.TreapMap Hoon.mugF) env snd nm ord less) :
    SoftDoneCnt (S := S) (Map := Compiler.TreapMap Hoon.mugF) env snd Compiler.TreapMap.tap nm ord less :=
  softDoneCnt_of (fun m x hx => (Compiler.TreapMap.mem_tap m x.1 x.2).1 hx) (fun m => tap_keys_nodup m) hC

#check @gxd_softEmit
#check @gxd_softDoneL
#check @tapPot_le
#check @SoftCntEnt
#check @SoftCntSt
#check @softDoneCnt_of
#check @softDoneCnt_treap
#print axioms softDoneCnt_of
#print axioms softDoneCnt_treap
#check @WO
#check @wo_softEmit

end Raw
end SkaModel
end Formalization
