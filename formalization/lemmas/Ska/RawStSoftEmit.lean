import lemmas.Ska.RawStSoftDone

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

end Raw
end SkaModel
end Formalization
