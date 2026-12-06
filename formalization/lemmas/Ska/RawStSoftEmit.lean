import lemmas.Ska.RawStSoftDone
import lemmas.Compiler.CompSccLoopSoftFinGate

/-!
# `+soft-emit` along `RG` (track O15)

The loops of `+soft-emit` in a batch (`BSt`, `RawStSoftDone.lean`): `+soft-try` (`bst_softTry`), the
loop of `flag` (`bst_softFlagLoop`) and `flag` itself (`bst_softFlag`: the tries in a segment of `cap`
`ρ0 head`, then `head` and `last` re-pointed); `bo` never falls along them (`BoM`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## `bo` never falls -/

/-- **Every run of `m` keeps or raises `bo`.**  A structure, so that `intro` does not open it. -/
structure BoM {α : Type} (m : CM Map α) : Prop where
  le : ∀ g x g', m g = some (x, g') → g.bo ≤ g'.bo

namespace BoM

theorem pure' {α : Type} (a : α) : BoM (pure a : CM Map α) :=
  ⟨fun g x g' h => by cases h; exact Nat.le_refl _⟩

theorem bind' {α β : Type} {m : CM Map α} {f : α → CM Map β} (hm : BoM m) (hf : ∀ a, BoM (f a)) :
    BoM (m >>= f) :=
  ⟨fun g x g' h => by
    obtain ⟨a, g1, h1, h2⟩ := bind_some h
    exact Nat.le_trans (hm.le _ _ _ h1) ((hf a).le _ _ _ h2)⟩

theorem ofQM {α : Type} {m : CM Map α} (h : QM m) : BoM m :=
  ⟨fun g x g' e => Nat.le_of_eq (h.q g x g' e).2.symm⟩

theorem crash {α : Type} : BoM (crashM : CM Map α) := ⟨fun _ _ _ h => by cases h⟩

theorem emit' (b : Blob) : BoM (Comp.emit b : CM Map Nat) :=
  ⟨fun g x g' h => by obtain ⟨-, rfl⟩ := emit_lab h; exact Nat.le_succ _⟩

theorem emir' (a : Nat) (b : Blob) : BoM (Comp.emir a b : CM Map Unit) :=
  ⟨fun g x g' h => by
    simp only [Comp.emir, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    split <;> exact Nat.le_refl _⟩

end BoM

theorem bom_monoTryLoop (fail : Nat) (ned : Need) (r o : Nat) : BoM (monoTryLoop fail ned r o : CM Map Nat) :=
  ⟨fun _ _ _ e => monoTryLoop_bo fail ned r o e⟩

theorem bom_softTry (src : Nat) (ned : Need) (pre f nxt : Nat) : BoM (softTry src ned pre f nxt : CM Map Nat) := by
  unfold softTry
  exact BoM.bind' (BoM.emit' _) fun _ => BoM.bind' (BoM.ofQM (kdl_qm_needOrd _)) fun _ =>
    BoM.bind' (BoM.emit' _) fun _ => BoM.bind' (BoM.ofQM QM.re') fun _ => BoM.bind' (BoM.ofQM QM.re') fun _ =>
    BoM.bind' (BoM.emit' _) fun _ => bom_monoTryLoop _ _ _ _

theorem bom_softFlagLoop (f0 : Nat) :
    ∀ (tops : List (Nat × Nat × Need)) (fla : List Nat) (nxt : Nat), BoM (softFlagLoop f0 tops fla nxt : CM Map (Nat × Nat))
  | [], _, _ => by unfold softFlagLoop; exact BoM.pure' _
  | (_, r, ned) :: tops, fl :: fla, nxt => by
    unfold softFlagLoop
    exact BoM.bind' (bom_softTry _ _ _ _ _) fun n => BoM.bind' (bom_softFlagLoop f0 tops fla n) fun _ => BoM.pure' _
  | _ :: _, [], _ => by unfold softFlagLoop; exact BoM.crash

/-! ## The quiet parts -/

theorem qm_reN : ∀ n : Nat, QM (reN n : CM Map (List Nat))
  | 0 => by unfold reN; exact QM.pure' _
  | n + 1 => by unfold reN; exact QM.bind' QM.re' fun _ => QM.bind' (qm_reN n) fun _ => QM.pure' _

/-- **`+soft-cut` makes no label.** -/
theorem qm_softCutM (axs : List (Nat × Nat)) (sur : NeedOrd) (k : Sock) :
    ∀ (src : Nat) (ned : Need), QM (softCutM axs sur k src ned : CM Map (List Pole × List (Nat × Nat × Need)))
  | _, Need.none => by unfold softCutM; exact QM.pure' _
  | src, Need.this r => by
    unfold softCutM
    split
    · exact QM.pure' _
    · exact QM.ite' _ QM.crash (QM.pure' _)
  | src, Need.pair h t => by
    have go : QM ((do
        let rh ← re
        let rt ← re
        let (oh, th) ← softCutM axs sur k rh h
        let (ot, tt) ← softCutM axs sur k rt t
        pure (Pole.cel src :: (softSide (Pole.hed src rh) oh th ++ softSide (Pole.tal src rt) ot tt), th ++ tt)) :
          CM Map (List Pole × List (Nat × Nat × Need))) :=
      QM.bind' QM.re' fun rh => QM.bind' QM.re' fun rt => QM.bind' (qm_softCutM axs sur k rh h) fun _ =>
        QM.bind' (qm_softCutM axs sur k rt t) fun _ => QM.pure' _
    unfold softCutM
    split
    · exact QM.pure' _
    · split
      · exact QM.crash
      · exact QM.pure' _
      · exact go
    · exact go
  | src, Need.both r h t => by
    have go : QM ((if src = r then crashM else do
        let rh ← re
        let rt ← re
        let (oh, th) ← softCutM axs sur k rh h
        let (ot, tt) ← softCutM axs sur k rt t
        pure (Pole.mov src r :: Pole.cel src ::
          (softSide (Pole.hed src rh) oh th ++ softSide (Pole.tal src rt) ot tt), th ++ tt)) :
          CM Map (List Pole × List (Nat × Nat × Need))) :=
      QM.ite' _ QM.crash (QM.bind' QM.re' fun rh => QM.bind' QM.re' fun rt =>
        QM.bind' (qm_softCutM axs sur k rh h) fun _ => QM.bind' (qm_softCutM axs sur k rt t) fun _ => QM.pure' _)
    unfold softCutM
    rcases hs : softAxis axs (Need.both r h t) with _ | _ | q
    · simp only [hs]; exact QM.pure' _
    · simp only [hs]; exact go
    · rcases hq : sureAt q sur k with _ | _ | _
      · simp only [hs, hq]; exact QM.crash
      · simp only [hs, hq]; exact QM.pure' _
      · simp only [hs, hq]; exact go

/-- **The loop of `+soft-emit` over `req` makes no label.** -/
theorem qm_softCutsM (axs : List (Nat × Nat)) (sur : NeedOrd) (k : Sock) :
    ∀ (req : List (Nat × Need)) (acc : List Pole × List (Nat × Nat × Need)),
      QM (softCutsM axs sur k req acc : CM Map (List Pole × List (Nat × Nat × Need)))
  | [], _ => by unfold softCutsM; exact QM.pure' _
  | (src, ned) :: rest, acc => by
    unfold softCutsM
    exact QM.bind' (qm_softCutM axs sur k src ned) fun _ => qm_softCutsM axs sur k rest _

/-! ## Facts of the batch -/

variable {g0 : Comp.Gen Map} {ρ0 cap : Nat → Nat} {R : Nat → Prop}

theorem twoWay_hop (t : Jmp) : Compiler.twoWay (Termin.hop t) = false := rfl

/-- **An old label keeps the parameters it had at the start of the batch.** -/
theorem BSt.oldPar {g : Comp.Gen Map} (B : BSt g0 ρ0 cap R g) {a : Nat} {b : Blob} (ha : a < g0.bo)
    (hb : HoonMap.get g.blocks a = some b) : ∃ b0, HoonMap.get g0.blocks a = some b0 ∧ b.par = b0.par := by
  by_cases hR : R a
  · obtain ⟨⟨b0, h0⟩, -⟩ := B.rep a b hR hb
    obtain ⟨b1, h1, p1⟩ := B.rpar a b0 hR h0
    rw [hb] at h1; cases h1
    exact ⟨b0, h0, p1⟩
  · cases e : HoonMap.get g0.blocks a with
    | none => rw [(B.old a ha hR).2 e] at hb; cases hb
    | some b0 =>
      obtain ⟨b1, h1, p1, -⟩ := (B.old a ha hR).1 b0 e
      rw [hb] at h1; cases h1
      exact ⟨b0, rfl, p1⟩

/-- **A jump of a block of the start state** is `BEx` at the `ρ0` of its label. -/
theorem bex_start (h : RG g0) (hρ : DownRk ρ0 g0.blocks) {a : Nat} {b : Blob}
    (hb : HoonMap.get g0.blocks a = some b) {j : Jmp} (hj : j ∈ finJumps b.fin) : BEx g0 ρ0 cap (ρ0 a) g0 j :=
  ⟨((hρ a b hb).2 j hj).1, Or.inr ⟨h.rk.2.2 a b hb j hj, ((hρ a b hb).2 j hj).2⟩,
    fun b2 hb2 => h.ar a b j b2 hb (by rw [getJmps_eq]; exact hj) hb2⟩

/-- **`+emir` at a re-pointed label** of a block with the parameters it had at the start, whose jumps
are `BEx` at the `ρ0` of the label (a two-way end passing nothing): a step of the batch. -/
theorem BSt.emirB {g g' : Comp.Gen Map} {a : Nat} {b' : Blob} {u : Unit} (B : BSt g0 ρ0 cap R g)
    (e : (Comp.emir a b' : CM Map Unit) g = some (u, g')) (hR : R a)
    (hp : ∃ b, HoonMap.get g0.blocks a = some b ∧ b.par = b'.par)
    (hj : ∀ j ∈ finJumps b'.fin, BEx g0 ρ0 cap (ρ0 a) g j)
    (h2 : Compiler.twoWay b'.fin = true → ∀ j ∈ finJumps b'.fin, j.args = []) : BMove g0 ρ0 cap R g g' := by
  obtain ⟨b0, h0, p0⟩ := hp
  obtain ⟨b1, h1, p1⟩ := B.rpar a b0 hR h0
  have B' := B.emir e hR ⟨b1, h1, p1.trans p0⟩ (fun j hj' => ⟨(hj j hj').1, (hj j hj').2.1⟩)
    (fun j hj' => (hj j hj').2.2) h2
  refine ⟨B', fun c j hx => ?_⟩
  have hd := B.drop
  simp only [Comp.emir, hd, Bool.false_eq_true, if_false, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨-, rfl⟩ := e
  refine ⟨hx.1, hx.2.1, fun b2 hb2 => ?_⟩
  simp only [HoonMap.get_put] at hb2
  split at hb2
  · rename_i en; cases hb2
    rw [← p0, ← p1]; exact hx.2.2 b1 (by rw [en]; exact h1)
  · exact hx.2.2 b2 hb2

/-! ## `+soft-try`, the loop of `flag`, `flag` -/

/-- The registers of `+need-ord-alloc-regs` of a need's shape: as many as the need's. -/
theorem alloc_len : ∀ (ned : Need) {g g' : Comp.Gen Map} {tem : Need},
    (needOrdAllocRegs (needToOrd ned) : CM Map Need) g = some (tem, g') →
      (flattenNeed tem).length = (flattenNeed ned).length
  | Need.none, g, g', tem, e => by
    simp only [needToOrd, needOrdAllocRegs, pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, -⟩ := e; rfl
  | Need.this r, g, g', tem, e => by
    simp only [needToOrd, needOrdAllocRegs] at e
    obtain ⟨r', g1, -, e⟩ := bind_some e
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, -⟩ := e; rfl
  | Need.pair h t, g, g', tem, e => by
    simp only [needToOrd, needOrdAllocRegs] at e
    obtain ⟨h', g1, e1, e⟩ := bind_some e
    obtain ⟨t', g2, e2, e⟩ := bind_some e
    split at e
    · cases e
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, -⟩ := e
    simp only [flattenNeed, List.length_append, alloc_len h e1, alloc_len t e2]
  | Need.both r h t, g, g', tem, e => by
    simp only [needToOrd, needOrdAllocRegs] at e
    obtain ⟨r', g0, e0, e⟩ := bind_some e
    obtain ⟨h', g1, e1, e⟩ := bind_some e
    obtain ⟨t', g2, e2, e⟩ := bind_some e
    split at e
    · cases e
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, -⟩ := e
    simp only [flattenNeed, List.length_cons, List.length_append, alloc_len h e1, alloc_len t e2]

/-- **`+soft-try` in a segment of `cap` `c`** (every label it makes below `hi`), going on to `nxt`:
the merge block (with the parameters of the need and the flag), the hop `good` passing the fresh
registers, the hop `bad` passing zeros and one, `+mono-try-call` between them; the jump into the block
it returns is `BEx`. -/
theorem bst_softTry (c hi : Nat) {src : Nat} {ned : Need} {pre f nxt x : Nat} {g g' : Comp.Gen Map}
    (B : BSt g0 ρ0 cap R g) (hc : ∀ n, g.bo ≤ n → n < hi → cap n = c) (Jn : BEx g0 ρ0 cap c g (jmp0 nxt))
    (e : (softTry src ned pre f nxt : CM Map Nat) g = some (x, g')) (hhi : g'.bo ≤ hi) :
    BMove g0 ρ0 cap R g g' ∧ BEx g0 ρ0 cap c g' (jmp0 x) := by
  unfold softTry at e
  obtain ⟨merge, g1, e1, e⟩ := bind_some e
  obtain ⟨tem, g2, e2, e⟩ := bind_some e
  obtain ⟨good, g3, e3, e⟩ := bind_some e
  obtain ⟨zr, g4, e4, e⟩ := bind_some e
  obtain ⟨one, g5, e5, e⟩ := bind_some e
  obtain ⟨bad, g6, e6, e7⟩ := bind_some e
  have q2 := (kdl_qm_needOrd _).q _ _ _ e2
  have q4 := QM.re'.q _ _ _ e4
  have q5 := QM.re'.q _ _ _ e5
  have hl := alloc_len ned e2
  have l7 := monoTryLoop_bo _ _ _ _ e7
  have r2 := q2.2; have r4 := q4.2; have r5 := q5.2
  have b1 : g1.bo = g.bo + 1 := by rw [(emit_lab e1).2]; rfl
  have b3 : g3.bo = g2.bo + 1 := by rw [(emit_lab e3).2]; rfl
  have b6 : g6.bo = g5.bo + 1 := by rw [(emit_lab e6).2]; rfl
  obtain ⟨M1, J1, -⟩ := B.emitB e1 (hc g.bo (Nat.le_refl _) (by omega))
    (fun j hj => by rw [finJumps_hop _ hj]; exact Jn) (fun h => by rw [twoWay_hop] at h; cases h)
  have M2 := M1.1.quietM q2
  obtain ⟨M3, J3, -⟩ := M2.1.emitB e3 (hc g2.bo (by omega) (by omega))
    (fun j hj => by
      rw [finJumps_hop _ hj]
      exact M2.2 _ _ (J1 _ (by simp only [List.length_append, List.length_map, List.length_cons,
        List.length_nil, hl])))
    (fun h => by rw [twoWay_hop] at h; cases h)
  have M5 := (M3.1.quietM q4).trans (M3.1.quiet q4 |>.quietM q5)
  obtain ⟨M6, J6, -⟩ := M5.1.emitB e6 (hc g5.bo (by omega) (by omega))
    (fun j hj => by
      rw [finJumps_hop _ hj]
      exact M5.2 _ _ (M3.2 _ _ (M2.2 _ _ (J1 _ (by simp only [List.length_append, List.length_map,
        List.length_cons, List.length_nil])))))
    (fun h => by rw [twoWay_hop] at h; cases h)
  obtain ⟨M7, J7⟩ := bst_monoTryLoop bad c hi tem src good M6.1 (fun n l u => hc n (by omega) u)
    (M6.2 _ _ (M5.2 _ _ (J3 [] rfl))) (J6 [] rfl) e7 hhi
  exact ⟨M1.trans (M2.trans (M3.trans (M5.trans (M6.trans M7)))), J7⟩

/-- **The loop of `flag` in a segment of `cap` `c`**, from `nxt`: the jump into the first block is
`BEx`. -/
theorem bst_softFlagLoop (c hi f0 : Nat) :
    ∀ (tops : List (Nat × Nat × Need)) (fla : List Nat) (nxt : Nat) {g g' : Comp.Gen Map} {fir fl : Nat},
    BSt g0 ρ0 cap R g → (∀ n, g.bo ≤ n → n < hi → cap n = c) → BEx g0 ρ0 cap c g (jmp0 nxt) →
    (softFlagLoop f0 tops fla nxt : CM Map (Nat × Nat)) g = some ((fir, fl), g') → g'.bo ≤ hi →
    BMove g0 ρ0 cap R g g' ∧ BEx g0 ρ0 cap c g' (jmp0 fir)
  | [], _, nxt, g, g', fir, fl, B, hc, Jn, e, hhi => by
    simp only [softFlagLoop, pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨⟨rfl, -⟩, rfl⟩ := e
    exact ⟨BMove.refl B, Jn⟩
  | (_, r, ned) :: tops, fl1 :: fla, nxt, g, g', fir, fl, B, hc, Jn, e, hhi => by
    simp only [softFlagLoop] at e
    obtain ⟨n, g1, e1, e⟩ := bind_some e
    obtain ⟨⟨fir', x⟩, g2, e2, e⟩ := bind_some e
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨⟨rfl, -⟩, rfl⟩ := e
    have l2 := (bom_softFlagLoop f0 tops fla n).le _ _ _ e2
    have l1 := (bom_softTry _ _ _ _ _).le _ _ _ e1
    obtain ⟨M1, J1⟩ := bst_softTry c hi B hc Jn e1 (by omega)
    obtain ⟨M2, J2⟩ := bst_softFlagLoop c hi f0 tops fla n M1.1 (fun k l u => hc k (by omega) u) J1 e2 hhi
    exact ⟨M1.trans M2, J2⟩
  | _ :: _, [], _, g, g', fir, fl, B, hc, Jn, e, hhi => by
    simp only [softFlagLoop, crashM] at e; cases e

/-- **`flag`** (line 5361): the tries in a segment of `cap` `ρ0 head` (from the old target `ht` of
`head`), `head` re-pointed to the first, `last` to the test of the flag (its old target `lt` or
`fail`, both `BEx` at `ρ0 last`). -/
theorem bst_softFlag {s : SoftCall} {ops : List Pole} {tries : List (Nat × Nat × Need)} {ht lt : Jmp}
    {fail f hi : Nat} {g g' : Comp.Gen Map} (B : BSt g0 ρ0 cap R g)
    (hc : ∀ n, g.bo ≤ n → n < hi → cap n = ρ0 s.head) (hRh : R s.head) (hRl : R s.last)
    (hph : ∃ b, HoonMap.get g0.blocks s.head = some b ∧ b.par = [])
    (hpl : ∃ b, HoonMap.get g0.blocks s.last = some b ∧ b.par = [])
    (Jh : BEx g0 ρ0 cap (ρ0 s.head) g ht) (hta : ht.args = [])
    (Jl : BEx g0 ρ0 cap (ρ0 s.last) g lt) (hla : lt.args = []) (Jf : BEx g0 ρ0 cap (ρ0 s.last) g (jmp0 fail))
    (e : (softFlag s ops tries ht lt fail : CM Map Nat) g = some (f, g')) (hhi : g'.bo ≤ hi) :
    BMove g0 ρ0 cap R g g' := by
  unfold softFlag at e
  obtain ⟨f0, g1, e1, e⟩ := bind_some e
  obtain ⟨fla, g2, e2, e⟩ := bind_some e
  obtain ⟨⟨first, fl⟩, g3, e3, e⟩ := bind_some e
  obtain ⟨u4, g4, e4, e⟩ := bind_some e
  obtain ⟨u5, g5, e5, e⟩ := bind_some e
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have q1 := QM.re'.q _ _ _ e1
  have q2 := (qm_reN _).q _ _ _ e2
  have M2 := (B.quietM q1).trans ((B.quiet q1).quietM q2)
  have l3 := (bom_softFlagLoop _ _ _ _).le _ _ _ e3
  have r4 := (BoM.emir' _ _).le _ _ _ e4
  have r5 := (BoM.emir' _ _).le _ _ _ e5
  have r1 := q1.2; have r2 := q2.2
  have ht' : ht = jmp0 ht.there := by cases ht; simp only [jmp0] at hta ⊢; rw [hta]
  obtain ⟨M3, J3⟩ := bst_softFlagLoop (ρ0 s.head) hi f0 tries.reverse fla.reverse ht.there M2.1
    (fun n l u => hc n (by omega) u) (by rw [← ht']; exact M2.2 _ _ Jh) e3 (by omega)
  obtain ⟨b0, h0, p0⟩ := hph
  obtain ⟨c0, k0, s0⟩ := hpl
  have M4 := M3.1.emirB e4 hRh ⟨b0, h0, p0⟩ (fun j hj => by rw [finJumps_hop _ hj]; exact J3)
    (fun h => by rw [twoWay_hop] at h; cases h)
  have M5 := M4.1.emirB e5 hRl ⟨c0, k0, s0⟩
    (fun j hj => by
      simp only [finJumps, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      · exact M4.2 _ _ (M3.2 _ _ (M2.2 _ _ Jl))
      · exact M4.2 _ _ (M3.2 _ _ (M2.2 _ _ Jf)))
    (fun _ j hj => by
      simp only [finJumps, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      · exact hla
      · rfl)
  exact M2.trans (M3.trans (M4.trans M5))

theorem bom_softFlag (s : SoftCall) (ops : List Pole) (tries : List (Nat × Nat × Need)) (ht lt : Jmp) (fail : Nat) :
    BoM (softFlag s ops tries ht lt fail : CM Map Nat) := by
  unfold softFlag
  exact BoM.bind' (BoM.ofQM QM.re') fun _ => BoM.bind' (BoM.ofQM (qm_reN _)) fun _ =>
    BoM.bind' (bom_softFlagLoop _ _ _ _) fun _ => BoM.bind' (BoM.emir' _ _) fun _ => BoM.bind' (BoM.emir' _ _) fun _ =>
    BoM.pure' _

/-! ## `+soft-emit` of one entry -/

theorem hopOf_eq {o : Nat} {g g' : Comp.Gen Map} {b : Blob} {t : Jmp}
    (e : (hopOf o : CM Map (Blob × Jmp)) g = some ((b, t), g')) :
    g' = g ∧ HoonMap.get g.blocks o = some b ∧ b.par = [] ∧ b.fin = Termin.hop t ∧ t.args = [] := by
  unfold hopOf at e
  obtain ⟨b', hb', e⟩ := Option.bind_eq_some_iff.mp e
  split at e
  · rename_i hc
    split at e
    · rename_i t' hf
      split at e
      · rename_i ha
        simp only [Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
        exact ⟨rfl, hb', hc.1, hf, ha⟩
      · cases e
    · cases e
  · cases e

theorem blobAt_eq {o : Nat} {g g' : Comp.Gen Map} {b : Blob} (e : (blobAt o : CM Map Blob) g = some (b, g')) :
    g' = g ∧ HoonMap.get g.blocks o = some b := by
  unfold blobAt at e
  obtain ⟨b', hb', e⟩ := Option.map_eq_some_iff.mp e
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨rfl, hb'⟩

theorem quiet_back {g g' : Comp.Gen Map} (q : Quiet g g') {k : Nat} {b' : Blob}
    (h : HoonMap.get g'.blocks k = some b') :
    ∃ b, HoonMap.get g.blocks k = some b ∧ b'.par = b.par ∧ b'.fin = b.fin := by
  rcases q.1.new k b' h with ⟨b, hb, p, f⟩ | ⟨l, u, -⟩
  · exact ⟨b, hb, p, f⟩
  · rw [q.2] at u; omega

theorem emit_get {g g' : Comp.Gen Map} {b : Blob} {o k : Nat} (e : (Comp.emit b : CM Map Nat) g = some (o, g'))
    (hk : k < g.bo) : HoonMap.get g'.blocks k = HoonMap.get g.blocks k := by
  obtain ⟨-, rfl⟩ := emit_lab e
  simp only [Gen.emitted]
  split
  · rfl
  · rw [HoonMap.get_put, if_neg (Nat.ne_of_lt hk)]

theorem emir_bo' {g g' : Comp.Gen Map} {a : Nat} {b : Blob} {u : Unit} (e : (Comp.emir a b : CM Map Unit) g = some (u, g')) :
    g'.bo = g.bo := by
  simp only [Comp.emir, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨-, rfl⟩ := e
  split <;> rfl

theorem emit_bo'' {g g' : Comp.Gen Map} {b : Blob} {o : Nat} (e : (Comp.emit b : CM Map Nat) g = some (o, g')) :
    g'.bo = g.bo + 1 := by
  rw [(emit_lab e).2]; rfl

theorem mem_hop {b : Blob} {t j : Jmp} (hf : b.fin = Termin.hop t) (h : j ∈ finJumps b.fin) : j = t := by
  rw [hf] at h; exact finJumps_hop _ h

theorem noTwo {b : Blob} {t : Jmp} (hf : b.fin = Termin.hop t) :
    Compiler.twoWay b.fin = true → ∀ j ∈ finJumps b.fin, j.args = [] := fun h => by rw [hf] at h; cases h

theorem noTwo_of_hopJmp {f : Termin} (h : hopJmp f ≠ Option.none) :
    Compiler.twoWay f = true → ∀ j ∈ finJumps f, j.args = [] := by
  cases f <;> first | exact absurd rfl h | (intro h2; cases h2)

theorem brzArgs {f : Nat} {z o : Nat} :
    Compiler.twoWay (Termin.brz f (jmp0 z) (jmp0 o)) = true → ∀ j ∈ finJumps (Termin.brz f (jmp0 z) (jmp0 o)), j.args = [] :=
  fun _ j hj => by
    simp only [finJumps, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> rfl

/-- **A jump of a block at a label of `R`** is `BEx` at the `ρ0` of the label. -/
theorem BSt.bexRep {g : Comp.Gen Map} (B : BSt g0 ρ0 cap R g) {a : Nat} {b : Blob} (hR : R a)
    (hb : HoonMap.get g.blocks a = some b) {j : Jmp} (hj : j ∈ finJumps b.fin) : BEx g0 ρ0 cap (ρ0 a) g j :=
  ⟨((B.rep a b hR hb).2 j hj).1, ((B.rep a b hR hb).2 j hj).2,
    fun b2 hb2 => B.ar a b j b2 hb (by rw [getJmps_eq]; exact hj) hb2⟩

theorem bom_tryFold (F : Nat → Nat × Nat × Need → CM Map Nat) (hF : ∀ nxt p, BoM (F nxt p)) :
    ∀ (tries : List (Nat × Nat × Need)) (nxt : Nat), BoM (tries.foldlM F nxt : CM Map Nat)
  | [], nxt => by rw [List.foldlM_nil]; exact BoM.pure' _
  | p :: rest, nxt => by
    rw [List.foldlM_cons]; exact BoM.bind' (hF _ _) fun y => bom_tryFold F hF rest y

/-- **The fold of `+mono-try-call` over the tries** (the `+soft-free` branch) in a segment of `cap`
`c`, from `nxt`, failing to `fail`: the jump into the block it returns is `BEx`. -/
theorem bst_tryFold (fail c hi : Nat) (F : Nat → Nat × Nat × Need → CM Map Nat)
    (hF : ∀ nxt q r n, F nxt (q, r, n) = monoTryCall n nxt r fail) :
    ∀ (tries : List (Nat × Nat × Need)) (nxt : Nat) {g g' : Comp.Gen Map} {x : Nat},
    BSt g0 ρ0 cap R g → (∀ n, g.bo ≤ n → n < hi → cap n = c) → BEx g0 ρ0 cap c g (jmp0 nxt) →
    BEx g0 ρ0 cap c g (jmp0 fail) → (tries.foldlM F nxt : CM Map Nat) g = some (x, g') → g'.bo ≤ hi →
    BMove g0 ρ0 cap R g g' ∧ BEx g0 ρ0 cap c g' (jmp0 x)
  | [], nxt, g, g', x, B, hc, Jn, Jf, e, hhi => by
    rw [List.foldlM_nil, pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨BMove.refl B, Jn⟩
  | (q, r, n) :: rest, nxt, g, g', x, B, hc, Jn, Jf, e, hhi => by
    rw [List.foldlM_cons] at e
    obtain ⟨y, g1, e1, e2⟩ := bind_some e
    rw [hF] at e1
    have l2 := (bom_tryFold F (fun nxt ⟨q, r, n⟩ => by rw [hF]; exact bom_monoTryLoop _ _ _ _) rest y).le _ _ _ e2
    obtain ⟨M1, J1⟩ := bst_monoTryLoop fail c hi n r nxt B hc Jn Jf e1 (by omega)
    have l1 := monoTryLoop_bo fail n r nxt e1
    obtain ⟨M2, J2⟩ := bst_tryFold fail c hi F hF rest y M1.1 (fun k l u => hc k (by omega) u) J1 (M1.2 _ _ Jf) e2 hhi
    exact ⟨M1.trans M2, J2⟩

/-- The labels of a soft entry that `+soft-emit` may re-point: `head`, `last`, `plain`, the
epilogue. -/
def SoftLab (s : SoftCall) (x : Nat) : Prop :=
  x = s.head ∨ x = s.last ∨ x = s.plain ∨ ∃ body, s.aux = some (x, body)

/-- **What `+soft-emit` needs of an entry** at the state where it starts (O14 3 (b), S2 to S4): the
call block `plain` (kin 0: no parameter, a hop to `out` passing nothing; kin 2: a hop to `out`), the
block `last` a hop to `plain` (kin 0, 2), the epilogue (kin 2) an old label. -/
structure SoftEnt (g : Comp.Gen Map) (s : SoftCall) : Prop where
  plain0 : s.kin = 0 → ∃ b, HoonMap.get g.blocks s.plain = some b ∧ b.par = [] ∧ b.fin = Termin.hop (jmp0 s.out)
  plain2 : s.kin = 2 → ∃ b t, HoonMap.get g.blocks s.plain = some b ∧ b.fin = Termin.hop t ∧ t.there = s.out
  last : s.kin = 0 ∨ s.kin = 2 → ∃ b t, HoonMap.get g.blocks s.last = some b ∧ b.fin = Termin.hop t ∧
    t.there = s.plain
  epil : s.kin = 2 → ∀ a body, s.aux = some (a, body) → a < g.bo

/-- **`+soft-emit` of one entry keeps `RG`** (aim 2), every old block off the entry's labels kept.
The rank is `rg_batch`'s, over `R` the entry's labels: the segments of fresh blocks have `cap` `ρ0`
of the label re-pointed into them (`plain` for `merge`, `pes`, `fail` / `join`, `fail`, `0` for the
`%tail` ones, `head` for the tries of `flag`, `last` for the fold of `+mono-try-call`, the epilogue
for its two copies). -/
theorem rg_softEmit {g g' : Comp.Gen Map} {o : Nat} {s : SoftCall} {u : Unit} (h : RG g) (E : SoftEnt g s)
    (e : (softEmit o s : CM Map Unit) g = some (u, g')) :
    RG g' ∧ Fr (fun _ => True) g g' ∧ ∀ x, x < g.bo → ¬ SoftLab s x → SameAt x g.blocks g'.blocks := by
  obtain ⟨ρ0, hρ⟩ := h.rk.2.1
  suffices H : ∃ cap, BSt g ρ0 cap (fun x => x < g.bo ∧ SoftLab s x) g' by
    obtain ⟨cap, B⟩ := H
    obtain ⟨R', F'⟩ := B.rg h hρ
    exact ⟨R', F', fun x hx hn => B.old x hx (fun hR => hn hR.2)⟩
  have B0 : ∀ cap, BSt g ρ0 cap (fun x => x < g.bo ∧ SoftLab s x) g := fun cap => BSt.start h hρ (fun a ha => ha.1)
  unfold softEmit at e
  split at e
  · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    exact ⟨fun _ => 0, B0 _⟩
  obtain ⟨⟨opsC, topsC⟩, g1, e1, k1⟩ := bind_some e
  have q1 : Quiet g g1 := (qm_softCutsM _ _ _ _ _).q _ _ _ e1
  obtain ⟨⟨hed, ht⟩, g2, e2, k2⟩ := bind_some k1
  obtain ⟨rfl, hh1, hhp, hhf, hha⟩ := hopOf_eq e2
  obtain ⟨hb, hhg, hhp', hhf'⟩ := quiet_back q1 hh1
  have hRh : s.head < g.bo ∧ SoftLab s s.head := ⟨h.lab _ _ hhg, Or.inl rfl⟩
  have Jh : ∀ cap, BEx g ρ0 cap (ρ0 s.head) g ht := fun cap =>
    bex_start h hρ hhg (by rw [← hhf', hhf]; exact List.mem_singleton_self _)
  have php : ∃ b, HoonMap.get g.blocks s.head = some b ∧ b.par = [] := ⟨hb, hhg, hhp'.symm.trans hhp⟩
  try dsimp only at k2
  split at k2
  · refine ⟨fun _ => 0, ?_⟩
    have M1 := (B0 (fun _ => 0)).quietM q1
    exact (M1.1.emirB k2 hRh php (fun j hj => by rw [mem_hop hhf hj]; exact M1.2 _ _ (Jh _)) (noTwo hhf)).1
  obtain ⟨⟨x3, lt⟩, g3, e3, k3⟩ := bind_some k2
  obtain ⟨rfl, hl1, hlp, hlf, hla⟩ := hopOf_eq e3
  obtain ⟨lb, hlg, hlp', hlf'⟩ := quiet_back q1 hl1
  have hRl : s.last < g.bo ∧ SoftLab s s.last := ⟨h.lab _ _ hlg, Or.inr (Or.inl rfl)⟩
  have Jl : ∀ cap, BEx g ρ0 cap (ρ0 s.last) g lt := fun cap =>
    bex_start h hρ hlg (by rw [← hlf', hlf]; exact List.mem_singleton_self _)
  have plp : ∃ b, HoonMap.get g.blocks s.last = some b ∧ b.par = [] := ⟨lb, hlg, hlp'.symm.trans hlp⟩
  obtain ⟨⟨kon, rub⟩, g4, e4, k4⟩ := bind_some k3
  have q4 : Quiet g g4 := q1.trans ((qm_softConsM _ _ _ _).q _ _ _ e4)
  have hpl : s.kin = 0 ∨ s.kin = 2 → ρ0 s.plain < ρ0 s.last := fun hk => by
    obtain ⟨b, t, hb', hf, ht'⟩ := E.last hk
    rw [hlg] at hb'; cases hb'
    have := ((hρ _ _ hlg).2 t (by rw [hf]; exact List.mem_singleton_self _)).2
    rw [ht'] at this; exact this
  have hlt0 : lt = jmp0 lt.there := by cases lt; simp only [jmp0] at hla ⊢; rw [hla]
  try dsimp only at k4
  split at k4
  · -- `%mean`
    rename_i hk2
    unfold softEmitMean at k4
    rcases haux : s.aux with _ | ⟨epil, body⟩
    · rw [haux] at k4; simp [crashM] at k4
    rw [haux] at k4
    try dsimp only at k4
    obtain ⟨rum, g5, e5, k5⟩ := bind_some k4
    obtain ⟨join, g6, e6, k6⟩ := bind_some k5
    obtain ⟨fail, g7, e7, k7⟩ := bind_some k6
    obtain ⟨pla, g7', e7', k8⟩ := bind_some k7
    obtain ⟨hg7, hpla⟩ := blobAt_eq e7'
    subst g7'
    try dsimp only at k8
    split at k8
    · cases k8
    rename_i hchk
    obtain ⟨u8, g8, e8, k9⟩ := bind_some k8
    obtain ⟨f9, g9, e9, k10⟩ := bind_some k9
    obtain ⟨epi, g9', e9', k11⟩ := bind_some k10
    obtain ⟨hg9, hepi⟩ := blobAt_eq e9'
    subst g9'
    try dsimp only at k11
    split at k11
    · cases k11
    rename_i hchk2
    obtain ⟨epa, g10, e10, k12⟩ := bind_some k11
    obtain ⟨epb, g11, e11, e12⟩ := bind_some k12
    have q5 : Quiet g4 g5 := QM.re'.q _ _ _ e5
    have Q5 := q4.trans q5
    -- the call block `plain`, kept until its `+emir`
    obtain ⟨bP, tP, hbP, hfP, htP⟩ := E.plain2 hk2
    have hPl : s.plain < g.bo := h.lab _ _ hbP
    have b6 := emit_bo'' e6; have b7 := emit_bo'' e7
    have r5 := q5.2; have r4 := q4.2
    have hpla5 : HoonMap.get g5.blocks s.plain = some pla := by
      rw [← emit_get e6 (by omega), ← emit_get e7 (by omega)]; exact hpla
    obtain ⟨bP', hbP', pP, fP⟩ := quiet_back Q5 hpla5
    rw [hbP] at hbP'; cases hbP'
    have hc1 : pla.par = [] := by
      by_cases hh : pla.par = []
      · exact hh
      · exact absurd (Or.inl hh) hchk
    have hc2 : (hopJmp pla.fin).map (·.args) = some [] := by
      by_cases hh : (hopJmp pla.fin).map (·.args) = some []
      · exact hh
      · exact absurd (Or.inr hh) hchk
    rw [fP, hfP] at hc2
    simp only [hopJmp, Option.map_some, Option.some.injEq] at hc2
    have ht0 : tP = jmp0 s.out := by cases tP; simp only [jmp0] at hc2 htP ⊢; rw [hc2, htP]
    have Jout : ∀ cap, BEx g ρ0 cap (ρ0 s.plain) g (jmp0 s.out) := fun cap => by
      rw [← ht0]; exact bex_start h hρ hbP (by rw [hfP]; exact List.mem_singleton_self _)
    -- the epilogue
    have hep : epi.par = [] := by
      by_cases hh : epi.par = []
      · exact hh
      · exact absurd (Or.inl hh) hchk2
    have hej : hopJmp epi.fin ≠ Option.none := fun hh => hchk2 (Or.inr hh)
    have hRe : epil < g.bo ∧ SoftLab s epil := ⟨E.epil hk2 _ _ haux, Or.inr (Or.inr (Or.inr ⟨body, haux⟩))⟩
    have hRp : s.plain < g.bo ∧ SoftLab s s.plain := ⟨hPl, Or.inr (Or.inr (Or.inl rfl))⟩
    have r8 := emir_bo' e8
    have l9 := (bom_softFlag _ _ _ _ _ _).le _ _ _ e9
    have b10 := emit_bo'' e10; have b11 := emit_bo'' e11
    refine ⟨fun n => if n < g7.bo then ρ0 s.plain else if n < g9.bo then ρ0 s.head else ρ0 epil, ?_⟩
    have M5 := (B0 (fun n => if n < g7.bo then ρ0 s.plain else if n < g9.bo then ρ0 s.head else ρ0 epil)).quietM Q5
    obtain ⟨Mj, Jj, -⟩ := M5.1.emitB e6 (c := ρ0 s.plain) (if_pos (by omega))
      (fun j hj => by rw [finJumps_hop _ hj]; exact M5.2 _ _ (Jout _)) (noTwo rfl)
    obtain ⟨Mf, Jf, -⟩ := Mj.1.emitB e7 (c := ρ0 s.plain) (if_pos (by omega))
      (fun j hj => by rw [finJumps_hop _ hj]; exact Jj _ rfl) (noTwo rfl)
    have Mp := Mf.1.emirB e8 hRp ⟨bP, hbP, pP.symm.trans hc1⟩
      (fun j hj => by rw [finJumps_hop _ hj]; exact Mf.2 _ _ (Jj _ rfl)) (noTwo rfl)
    have M57 := M5.trans (Mj.trans (Mf.trans Mp))
    have M9 := bst_softFlag (hi := g9.bo) Mp.1
      (fun n hn hn' => by (try dsimp only); rw [if_neg (by omega), if_pos hn']) hRh hRl php plp
      (M57.2 _ _ (Jh _)) hha (M57.2 _ _ (Jl _)) hla
      ((Mp.2 _ _ (Jf [] rfl)).mono (Nat.le_of_lt (hpl (Or.inr hk2)))) e9 (Nat.le_refl _)
    have Jep : ∀ j ∈ finJumps epi.fin, BEx g ρ0 _ (ρ0 epil) g9 j := fun j hj => M9.1.bexRep hRe hepi hj
    obtain ⟨Ma, Ja, -⟩ := M9.1.emitB e10 (c := ρ0 epil) (by (try dsimp only); rw [if_neg (by omega), if_neg (by omega)])
      Jep (noTwo_of_hopJmp hej)
    obtain ⟨Mb, Jb, -⟩ := Ma.1.emitB e11 (c := ρ0 epil) (by (try dsimp only); rw [if_neg (by omega), if_neg (by omega)])
      (fun j hj => Ma.2 _ _ (Jep j hj)) (noTwo_of_hopJmp hej)
    obtain ⟨b0e, h0e, p0e⟩ := M9.1.oldPar hRe.1 hepi
    have Me := Mb.1.emirB e12 hRe ⟨b0e, h0e, p0e.symm.trans hep⟩
      (fun j hj => by
        simp only [finJumps, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl
        · exact Mb.2 _ _ (Ja [] (by simp [hep]))
        · exact Jb [] rfl)
      brzArgs
    exact Me.1
  · -- `%call`, `%tail`
    rename_i hk2
    obtain ⟨pes, g5, e5, k14⟩ := bind_some k4
    obtain ⟨fail, g6, e6, k15⟩ := bind_some k14
    obtain ⟨gg, g7, e7, k16⟩ := bind_some k15
    rw [get_apply, Option.some.injEq, Prod.mk.injEq] at e7
    obtain ⟨rfl, rfl⟩ := e7
    have b6 := emit_bo'' e6
    have r4 := q4.2
    have PES : ∀ cap : Nat → Nat, (∀ n, g4.bo ≤ n → n < g6.bo → cap n = (if s.kin = 1 then 0 else ρ0 s.plain)) →
        BMove g ρ0 cap (fun x => x < g.bo ∧ SoftLab s x) g g6 ∧
          BEx g ρ0 cap (ρ0 s.last) g6 (jmp0 fail) := by
      intro cap hc
      have M4 := (B0 cap).quietM q4
      split at e5
      · rename_i hk1
        have hc1 : ∀ n, g4.bo ≤ n → n < g6.bo → cap n = 0 := fun n a b => by rw [hc n a b, if_pos hk1]
        have b5 := emit_bo'' e5
        obtain ⟨M5, J5, -⟩ := M4.1.emitB0 e5 (hc1 _ (Nat.le_refl _) (by omega)) rfl (fun j hj => by
          exfalso; unfold jumpOpR at hj; split at hj <;> simp [finJumps] at hj)
        obtain ⟨M6, J6, -⟩ := M5.1.emitB0 e6 (hc1 _ (by omega) (by omega)) rfl (fun j hj => by
          rw [finJumps_hop _ hj]; exact ⟨J5, rfl⟩)
        exact ⟨M4.trans (M5.trans M6), J6.mono (Nat.zero_le _)⟩
      · split at e5
        · rename_i hk1 hk0
          have hc0 : ∀ n, g4.bo ≤ n → n < g6.bo → cap n = ρ0 s.plain := fun n a b => by
            rw [hc n a b, if_neg hk1]
          obtain ⟨b0, hb0, hp0, hf0⟩ := E.plain0 hk0
          obtain ⟨proOpt, h1', f1, m1⟩ := bind_some e5
          obtain ⟨proPes, h2', f2, m2⟩ := bind_some m1
          obtain ⟨merged, h3', f3, m3⟩ := bind_some m2
          obtain ⟨merge, h4', f4, m4⟩ := bind_some m3
          obtain ⟨u5, h5', f5, m5⟩ := bind_some m4
          have qq := ((QM.re'.q _ _ _ f1).trans (QM.re'.q _ _ _ f2)).trans (QM.re'.q _ _ _ f3)
          have M3 := M4.1.quietM qq
          have r3 := qq.2
          have bm := emit_bo'' f4; have r5 := emir_bo' f5; have bs := emit_bo'' m5
          have Jout : BEx g ρ0 cap (ρ0 s.plain) g (jmp0 s.out) :=
            bex_start h hρ hb0 (by rw [hf0]; exact List.mem_singleton_self _)
          obtain ⟨Mm, Jm, -⟩ := M3.1.emitB f4 (hc0 _ (by omega) (by omega))
            (fun j hj => by rw [finJumps_hop _ hj]; exact (M4.trans M3).2 _ _ Jout) (noTwo rfl)
          have hRp : s.plain < g.bo ∧ SoftLab s s.plain := ⟨h.lab _ _ hb0, Or.inr (Or.inr (Or.inl rfl))⟩
          have Mp := Mm.1.emirB f5 hRp ⟨b0, hb0, hp0⟩ (fun j hj => by rw [finJumps_hop _ hj]; exact Jm _ rfl)
            (noTwo rfl)
          obtain ⟨Ms, Js, -⟩ := Mp.1.emitB m5 (hc0 _ (by omega) (by omega))
            (fun j hj => by rw [finJumps_hop _ hj]; exact Mp.2 _ _ (Jm _ rfl)) (noTwo rfl)
          obtain ⟨M6, J6, -⟩ := Ms.1.emitB0 e6 (hc0 _ (by omega) (by omega)) rfl
            (fun j hj => by rw [finJumps_hop _ hj]; exact ⟨Js [] rfl, rfl⟩)
          exact ⟨M4.trans (M3.trans (Mm.trans (Mp.trans (Ms.trans M6)))),
            J6.mono (Nat.le_of_lt (hpl (Or.inl hk0)))⟩
        · cases e5
    generalize softFreeF (Map := Map) g6.blocks s.last _ (softFuel g6.blocks) [o] [] = sf at k16
    rcases sf with _ | ⟨_ | _⟩
    · simp [crashM] at k16
    · try dsimp only at k16
      obtain ⟨f8, g8, e8, k17⟩ := bind_some k16
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at k17
      obtain ⟨-, rfl⟩ := k17
      refine ⟨fun n => if n < g6.bo then (if s.kin = 1 then 0 else ρ0 s.plain) else ρ0 s.head, ?_⟩
      obtain ⟨M6, Jf⟩ := PES _ (fun n _ hn => if_pos hn)
      exact (bst_softFlag (hi := g8.bo) M6.1 (fun n hn _ => if_neg (Nat.not_lt.mpr hn)) hRh hRl php plp
        (M6.2 _ _ (Jh _)) hha (M6.2 _ _ (Jl _)) hla Jf e8 (Nat.le_refl _)).1
    · try dsimp only at k16
      obtain ⟨first, g8, e8, k18⟩ := bind_some k16
      obtain ⟨u9, g9, e9, e10⟩ := bind_some k18
      refine ⟨fun n => if n < g6.bo then (if s.kin = 1 then 0 else ρ0 s.plain) else ρ0 s.last, ?_⟩
      obtain ⟨M6, Jf⟩ := PES _ (fun n _ hn => if_pos hn)
      have r9 := emir_bo' e9; have r10 := emir_bo' e10
      obtain ⟨M8, J8⟩ := bst_tryFold fail (ρ0 s.last) g'.bo _ (fun _ _ _ _ => rfl) _ lt.there M6.1
        (fun n hn _ => if_neg (Nat.not_lt.mpr hn)) (by rw [← hlt0]; exact M6.2 _ _ (Jl _)) Jf e8 (by omega)
      have M9 := M8.1.emirB e9 hRh php (fun j hj => by rw [mem_hop hhf hj]; exact M8.2 _ _ (M6.2 _ _ (Jh _)))
        (noTwo hhf)
      exact (M9.1.emirB e10 hRl plp (fun j hj => by rw [finJumps_hop _ hj]; exact M9.2 _ _ J8) (noTwo rfl)).1

/-! ## `+soft-done` over a list -/

/-- **An entry's needs are kept** by a step that keeps its `plain` and `last` and does not lower
`bo`. -/
theorem SoftEnt.keep {g g' : Comp.Gen Map} {s : SoftCall} (E : SoftEnt g s) (h : RG g)
    (hk : ∀ x, x < g.bo → (x = s.plain ∨ x = s.last) → SameAt x g.blocks g'.blocks) (hbo : g.bo ≤ g'.bo) :
    SoftEnt g' s where
  plain0 := fun k => by
    obtain ⟨b, hb, p, f⟩ := E.plain0 k
    obtain ⟨b', hb', p', f'⟩ := (hk _ (h.lab _ _ hb) (Or.inl rfl)).1 b hb
    exact ⟨b', hb', p'.trans p, f'.trans f⟩
  plain2 := fun k => by
    obtain ⟨b, t, hb, f, ht⟩ := E.plain2 k
    obtain ⟨b', hb', -, f'⟩ := (hk _ (h.lab _ _ hb) (Or.inl rfl)).1 b hb
    exact ⟨b', t, hb', f'.trans f, ht⟩
  last := fun k => by
    obtain ⟨b, t, hb, f, ht⟩ := E.last k
    obtain ⟨b', hb', -, f'⟩ := (hk _ (h.lab _ _ hb) (Or.inr rfl)).1 b hb
    exact ⟨b', t, hb', f'.trans f, ht⟩
  epil := fun k a body ha => Nat.lt_of_lt_of_le (E.epil k a body ha) hbo

/-- No label `+soft-emit` re-points for `p` is the `plain` or `last` of `q` (S5 for one ordered pair). -/
def SoftApart (p q : Nat × SoftCall) : Prop := ∀ x, SoftLab p.2 x → x ≠ q.2.plain ∧ x ≠ q.2.last

/-- **`+soft-done` over a list keeps `RG`**, given each entry's needs at the start and that no entry
re-points the `plain` / `last` of a later one. -/
theorem rg_softDoneL : ∀ (l : List (Nat × SoftCall)) {g g' : Comp.Gen Map} {u : Unit}, RG g →
    (∀ p ∈ l, SoftEnt g p.2) → l.Pairwise SoftApart →
    (softDoneL softEmit l : CM Map Unit) g = some (u, g') → RG g' ∧ Fr (fun _ => True) g g'
  | [], g, g', u, h, _, _, e => by
    simp only [softDoneL, pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    exact ⟨h, Fr.refl _ _⟩
  | (o, s) :: rest, g, g', u, h, hE, hP, e => by
    simp only [softDoneL] at e
    obtain ⟨u1, g1, e1, e2⟩ := bind_some e
    obtain ⟨R1, F1, K1⟩ := rg_softEmit h (hE _ List.mem_cons_self) e1
    have hP' := List.pairwise_cons.mp hP
    obtain ⟨R2, F2⟩ := rg_softDoneL rest R1 (fun p hp => (hE p (List.mem_cons_of_mem _ hp)).keep h
      (fun x hlt hx => K1 x hlt (fun hl => by
        rcases hx with rfl | rfl
        · exact (hP'.1 p hp _ hl).1 rfl
        · exact (hP'.1 p hp _ hl).2 rfl)) F1.bo) hP'.2 e2
    exact ⟨R2, F1.trans F2⟩

/-- **The soft clause on a map** at `g`: every entry has its needs (`SoftEnt`), and entries at
different keys are apart (S5). -/
def SoftMapOK (g : Comp.Gen Map) (sm : Map SoftCall) : Prop :=
  (∀ k e, HoonMap.get sm k = some e → SoftEnt g e) ∧
    ∀ k e k' e', HoonMap.get sm k = some e → HoonMap.get sm k' = some e' → k ≠ k' → SoftApart (k, e) (k', e')

/-- **The list of `+tap:by`** (entries of the map, `TapMap.mem`) of a map with the soft clause, each
key once: every listed entry has its needs, and no entry re-points the `plain` / `last` of a later
one. -/
theorem softList_of_map {tapS : Map SoftCall → List (Nat × SoftCall)}
    (hT : ∀ m x, x ∈ tapS m → HoonMap.get m x.1 = some x.2) {m : Map SoftCall}
    (hN : ((tapS m).map Prod.fst).Nodup) {g : Comp.Gen Map} (H : SoftMapOK g m) :
    (∀ p ∈ tapS m, SoftEnt g p.2) ∧ (tapS m).Pairwise SoftApart := by
  refine ⟨fun p hp => H.1 p.1 p.2 (hT m p hp), ?_⟩
  have h1 : (tapS m).Pairwise (fun a b => a.1 ≠ b.1) := List.pairwise_map.mp hN
  exact h1.imp_of_mem fun ha hb hne => H.2 _ _ _ _ (hT m _ ha) (hT m _ hb) hne

/-! ## The soft clause through `needOrdAllocRegs` and `+coerce-lazy` -/

theorem sameAt_quiet {g g' : Comp.Gen Map} (q : Quiet g g') {x : Nat} (hx : x < g.bo) :
    SameAt x g.blocks g'.blocks :=
  ⟨fun b hb => q.1.keep x b hx hb, fun hn => by
    cases e : HoonMap.get g'.blocks x with
    | none => rfl
    | some b' =>
      rcases q.1.new x b' e with ⟨b, hb, -⟩ | ⟨l, -, -⟩
      · rw [hn] at hb; cases hb
      · omega⟩

/-- A soft entry without its `req`. -/
def softBare (c : SoftCall) : SoftCall := { c with req := [] }

theorem SoftEnt.bare {g : Comp.Gen Map} {e e' : SoftCall} (hb : softBare e' = softBare e) (E : SoftEnt g e) :
    SoftEnt g e' := by
  have k : e'.kin = e.kin := (congrArg SoftCall.kin hb :)
  have p : e'.plain = e.plain := (congrArg SoftCall.plain hb :)
  have ou : e'.out = e.out := (congrArg SoftCall.out hb :)
  have l : e'.last = e.last := (congrArg SoftCall.last hb :)
  have a : e'.aux = e.aux := (congrArg SoftCall.aux hb :)
  exact ⟨by rw [k, p, ou]; exact E.plain0, by rw [k, p, ou]; exact E.plain2, by rw [k, l, p]; exact E.last,
    by rw [k, a]; exact E.epil⟩

theorem softApart_bare {k k' : Nat} {e1 e1' e2 e2' : SoftCall} (h1 : softBare e1' = softBare e1)
    (h2 : softBare e2' = softBare e2) (H : SoftApart (k, e1) (k', e2)) : SoftApart (k, e1') (k', e2') := by
  have a1 : e1'.head = e1.head := (congrArg SoftCall.head h1 :)
  have b1 : e1'.last = e1.last := (congrArg SoftCall.last h1 :)
  have c1 : e1'.plain = e1.plain := (congrArg SoftCall.plain h1 :)
  have d1 : e1'.aux = e1.aux := (congrArg SoftCall.aux h1 :)
  have p2 : e2'.plain = e2.plain := (congrArg SoftCall.plain h2 :)
  have l2 : e2'.last = e2.last := (congrArg SoftCall.last h2 :)
  intro x hx
  have hx' : SoftLab e1 x := by
    unfold SoftLab at hx ⊢; rw [a1, b1, c1, d1] at hx; exact hx
  show x ≠ e2'.plain ∧ x ≠ e2'.last
  rw [p2, l2]; exact H x hx'

/-- **The soft clause is kept by a quiet step** on the blocks. -/
theorem SoftMapOK.quiet {g g' : Comp.Gen Map} {sm : Map SoftCall} (H : SoftMapOK g sm) (R : RG g) (q : Quiet g g') :
    SoftMapOK g' sm :=
  ⟨fun k e he => (H.1 k e he).keep R (fun x hx _ => sameAt_quiet q hx) (Nat.le_of_eq q.2.symm), H.2⟩

/-- **The soft entries of `M0` but their `req`** (`+soft-ask` adds to `req` only). -/
def SoftAs (M0 : Map SoftCall) (s : GenSf Map) : Prop :=
  ∀ k, (HoonMap.get s.soft k).map softBare = (HoonMap.get M0 k).map softBare

theorem keptI_softAs (M0 : Map SoftCall) : KeptI (SoftAs M0) where
  lift := fun {α m} _ => ⟨fun s x s' h hI => by
    unfold liftS at h
    obtain ⟨⟨a, g1⟩, -, e⟩ := Option.map_eq_some_iff.mp h
    cases e; exact hI⟩
  ask := fun o src ned => ⟨fun s x s' h hI k => by
    unfold softAsk at h
    split at h
    · cases h; exact hI k
    · obtain ⟨c, hc, e⟩ := Option.map_eq_some_iff.mp h
      cases e
      rw [← hI k]
      show (HoonMap.get (HoonMap.put s.soft o { c with req := (src, ned) :: c.req }) k).map softBare = _
      rw [HoonMap.get_put]
      split
      · rename_i hk; rw [hk, hc]; rfl
      · rfl⟩

/-- **`+coerce-lazy` keeps the soft clause**: quiet on the blocks (`qs_coerceLazyLS`), the entries
but their `req` kept (`kcs_coerceLazyLS` of `SoftAs`). -/
theorem SoftMapOK.coerce {S : Type} [HoonSet S] {ned : Need} {less : Cape} {o : Nat} {l : Lazy S}
    {s s' : GenSf Map} {u : Unit} (h : (coerceLazyLS ned less o l : CMS Map Unit) s = some (u, s'))
    (R : RG s.g) (H : SoftMapOK s.g s.soft) : SoftMapOK s'.g s'.soft := by
  have q := (qs_coerceLazyLS ned less o l).q _ _ _ h
  have A := (kcs_coerceLazyLS (keptI_softAs s.soft) ned less o l).keep s u s' h (fun k => rfl)
  have back : ∀ k e', HoonMap.get s'.soft k = some e' → ∃ e, HoonMap.get s.soft k = some e ∧ softBare e' = softBare e :=
    fun k e' he' => by
      have hk := A k; rw [he'] at hk
      cases hs : HoonMap.get s.soft k with
      | none => rw [hs] at hk; cases hk
      | some e => rw [hs] at hk; exact ⟨e, rfl, Option.some.inj hk⟩
  have H' := H.quiet R q
  refine ⟨fun k e' he' => ?_, fun k e1' k' e2' h1 h2 hne => ?_⟩
  · obtain ⟨e, he, hb⟩ := back k e' he'
    exact (H'.1 k e he).bare hb
  · obtain ⟨e1, he1, hb1⟩ := back k e1' h1
    obtain ⟨e2, he2, hb2⟩ := back k' e2' h2
    exact softApart_bare hb1 hb2 (H.2 k e1 k' e2 he1 he2 hne)

variable {S : Type} [HoonSet S]

/-- **The soft clause at the end of the run** (what `SoftDoneSt` still needs, the `soft` clause of the
run's post): after `runLCS2` from `gen0`, the soft map has the soft clause (`SoftMapOK`). -/
def SoftEndSt (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) : Prop :=
  ∀ nex g1, runLCS2 (S := S) (Map := Map) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, g1) →
    SoftMapOK g1.g g1.soft

/-- **`SoftDoneSt` from the soft clause at the end of the run** (aim 4): the clause through
`needOrdAllocRegs` (quiet) and `+coerce-lazy` (`SoftMapOK.coerce`), the list of `tapS` (entries of the
map, each key once: `softList_of_map`), the induction on it (`rg_softDoneL`). -/
theorem softDoneSt_of_end {env : CallEnv} {snd : Nomm → NeedOrd → Bool}
    {tapS : Map SoftCall → List (Nat × SoftCall)} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    (hT : ∀ m x, x ∈ tapS m → HoonMap.get m x.1 = some x.2) (hN : ∀ m, ((tapS m).map Prod.fst).Nodup)
    (hS : SoftEndSt (S := S) (Map := Map) env snd nm) :
    SoftDoneSt (S := S) (Map := Map) env snd tapS nm ord less := by
  intro nex g1 nedFinal g2 u g3 g3' h1 h2 h3 h4 R3
  have P := runOK_runLCS2 env snd nm Option.none _ _ _ _ _ h1 rg_gen0
    ⟨trivial, (fun _ _ e => by cases e), (fun x hx => False.elim hx)⟩
  have q2 := (kdl_qm_needOrd ord).q _ _ _ h2
  obtain ⟨R2, -⟩ := rg_quiet (T := fun _ => True) P.rg q2
  have H2 : SoftMapOK (⟨g2, g1.soft⟩ : GenSf Map).g (⟨g2, g1.soft⟩ : GenSf Map).soft := (hS nex g1 h1).quiet P.rg q2
  obtain ⟨hE, hP⟩ := softList_of_map hT (hN _) (SoftMapOK.coerce h3 R2 H2)
  unfold softDone at h4
  rw [if_neg (by rw [R3.drop]; exact Bool.false_ne_true)] at h4
  obtain ⟨⟨u', g'⟩, e, rfl⟩ := Option.map_eq_some_iff.mp h4
  exact rg_softDoneL _ R3 hE hP e

/-- **The keys of `+tap:by` on a treap are listed once** (`TreapMap.tap_pairwise`). -/
theorem tap_keys_nodup {ν : Type} (m : Compiler.TreapMap Hoon.mugF ν) :
    ((Compiler.TreapMap.tap m).map Prod.fst).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact (Compiler.TreapMap.tap_pairwise m).imp fun h => h.1

/-- **`SoftDoneSt` on treaps** (`+tap:by` as `tapS`) from the soft clause at the end of the run. -/
theorem softDoneSt_treap {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {ord : NeedOrd} {less : Cape}
    (hS : SoftEndSt (S := S) (Map := Compiler.TreapMap Hoon.mugF) env snd nm) :
    SoftDoneSt (S := S) (Map := Compiler.TreapMap Hoon.mugF) env snd Compiler.TreapMap.tap nm ord less :=
  softDoneSt_of_end (fun m x hx => (Compiler.TreapMap.mem_tap m x.1 x.2).1 hx) (fun m => tap_keys_nodup m) hS

#check @BoM
#check @bom_softTry
#check @bom_softFlagLoop
#check @qm_reN
#check @qm_softCutM
#check @qm_softCutsM
#check @BSt.oldPar
#check @bex_start
#check @BSt.emirB
#check @alloc_len
#check @bst_softTry
#check @bst_softFlagLoop
#check @bst_softFlag
#check @bom_softFlag
#check @hopOf_eq
#check @blobAt_eq
#check @quiet_back
#check @emit_get
#check @BSt.bexRep
#check @bst_tryFold
#check @SoftLab
#check @SoftEnt
#check @rg_softEmit
#print axioms rg_softEmit
#check @SoftEnt.keep
#check @SoftApart
#check @rg_softDoneL
#check @SoftMapOK
#check @softList_of_map
#check @SoftEndSt
#check @softDoneSt_of_end
#check @sameAt_quiet
#check @softBare
#check @SoftEnt.bare
#check @softApart_bare
#check @SoftMapOK.quiet
#check @SoftAs
#check @keptI_softAs
#check @SoftMapOK.coerce
#check @tap_keys_nodup
#check @softDoneSt_treap
#print axioms softDoneSt_treap
#print axioms rg_softDoneL
#print axioms softDoneSt_of_end

end Raw
end SkaModel
end Formalization
