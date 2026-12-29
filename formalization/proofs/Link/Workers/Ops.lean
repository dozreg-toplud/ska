import proofs.Link.Workers.Regs

namespace Formalization.Link.Workers.Trim
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Worker SkaModel.Opt

attribute [local irreducible] optimizeContext layer2
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable def opsFrame (s l m ks out x e seen ops acc : Noun) :=
  C opsBody (C acc (C ops (C e (edgeFrame s l m ks seen out x))))

theorem pole_link (s m ks out x e seen ops acc dest : Noun) (l : Live) (p : Pole) :
    nock (C dest (C p.toNoun (opsFrame s (FinMap.toNoun FinMap.setNoun l) m ks out x e seen ops acc)))
      poleExpr = some (trimPole (masks l) p).toNoun := by
  cases p <;> simp [poleExpr,opsFrame,edgeFrame,walkFrame,actGate,nock_exec,act_link,
    Pole.toNoun,trimPole,Tag.imm,Tag.mov,Tag.con,Tag.hed,Tag.tal,Tag.inc,Tag.lob,Tag.cel,Tag.equ,
    Tag.hmp,Tag.hme,Tag.hcp,Tag.hce,Tag.hdp,Tag.hde,Tag.hsp,Tag.hse,
    Tag.cal,Tag.caf,Tag.cam,Tag.csl,Tag.csf,Tag.csm,Tag.spy,Tag.nok] <;> rfl

theorem gas (u : SetN) (xs : List Nat) :
    nock (C in.gas.battery (C (listNoun A xs) (C in.battery (C (FinMap.setNoun u) layer2))))
      in.gas.battery = some (FinMap.setNoun (xs.foldl Treap.ins u)) :=
  nock_of_minkR (gasRegs_link libP u xs (A 0) [])

noncomputable def opsRun (s m ks out x e : Noun) (l : Live) (u : SetN) (ops acc : List Pole) :=
  nock (opsFrame s (FinMap.toNoun FinMap.setNoun l) m ks out x e (FinMap.setNoun u)
    (listNoun Pole.toNoun ops) (listNoun Pole.toNoun acc)) opsBody

theorem drop_step (s m ks out x e : Noun) (l : Live) (u : SetN) (p : Pole) (ops acc : List Pole)
    {r : Nat} (hp : safeAssign p = some r) (hd : mask u r = false) :
    opsRun s m ks out x e l u (p :: ops) acc = opsRun s m ks out x e l u ops acc := by
  unfold opsRun
  conv => lhs; arg 2; unfold opsBody
  have hs := safe_link p
  rw [hp] at hs
  simp [opsFrame,edgeFrame,walkFrame,actGate,context,nock_exec,listNoun,
    rctx_at,safe_at,safe_gate,hs,unitNoun,optimizeContext_layer2,in.arm_at,in.has.arm_at,has,hd,flag]


theorem keep_step (s m ks out x e : Noun) (l : Live) (u : SetN) (p : Pole) (ops acc : List Pole)
    (hp : ∀ r, safeAssign p = some r → mask u r = true) :
    opsRun s m ks out x e l u (p :: ops) acc =
      opsRun s m ks out x e l ((poleRegs (trimPole (masks l) p)).foldl Treap.ins u)
        ops (trimPole (masks l) p :: acc) := by
  unfold opsRun
  conv => lhs; arg 2; unfold opsBody
  have hs := safe_link p
  have he := pole_link s m ks out x e (FinMap.setNoun u) (listNoun Pole.toNoun (p :: ops))
    (listNoun Pole.toNoun acc) (unitNoun A (safeAssign p)) l p
  simp only [opsFrame,edgeFrame,walkFrame,actGate,context,listNoun] at he
  cases hd : safeAssign p with
  | none =>
    rw [hd] at hs he
    simp [unitNoun] at hs he
    simp [opsFrame,edgeFrame,walkFrame,actGate,context,nock_exec,listNoun,
      rctx_at,safe_at,safe_gate,hs,he,optimizeContext_layer2,in.arm_at,in.gas.arm_at,
      gas_in_arm,regs_at,regs_gate,pole_regs,gas]
  | some r =>
    have hu := hp r hd
    rw [hd] at hs he
    simp [unitNoun] at hs he
    simp [opsFrame,edgeFrame,walkFrame,actGate,context,nock_exec,listNoun,
      rctx_at,safe_at,safe_gate,hs,he,optimizeContext_layer2,in.arm_at,in.has.arm_at,
      has,hu,flag,in.gas.arm_at,gas_in_arm,regs_at,regs_gate,pole_regs,gas]

theorem ops_link (s m ks out x e : Noun) (l : Live) {u : SetN} {seen : List Nat}
    (h : mask u = observed seen) (ops acc : List Pole) :
    let r := body (masks l) ops acc seen
    ∃ u', mask u' = observed r.2 ∧ opsRun s m ks out x e l u ops acc =
      some (C (listNoun Pole.toNoun r.1) (FinMap.setNoun u')) := by
  induction ops generalizing acc seen u with
  | nil =>
    exact ⟨u,h,by simp [body,opsRun,opsFrame,edgeFrame,walkFrame,opsBody,listNoun,nock_exec]⟩
  | cons p ops ih =>
    dsimp only
    rw [body]
    split
    · next hd =>
      cases hp : safeAssign p with
      | none => simp [hp] at hd
      | some r =>
        simp [hp] at hd
        rw [drop_step _ _ _ _ _ _ _ _ _ _ _ hp (by rw [h]; exact hd)]
        exact ih h acc
    · next hk =>
      have hp : ∀ r, safeAssign p = some r → mask u r = true := by
        intro r hr
        rw [h]
        simpa [hr] using hk
      rw [keep_step _ _ _ _ _ _ _ _ _ _ _ hp]
      exact ih (gas_mask h _) _

end Formalization.Link.Workers.Trim
