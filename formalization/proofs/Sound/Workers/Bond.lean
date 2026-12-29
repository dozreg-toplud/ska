import proofs.Sound.Workers.Walk

/-! A batch of pure instructions at a soft bond. Inputs are free and
destinations are pending at this bond. Rebuilding a whole input uses
temporary destinations as well as the final move. -/
namespace Formalization.SkaModel.RunSpec
open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {need : Bell → Option NeedOrd} {s s' : GenSf TM} {P Q : Nat → Nat → Prop}
    {o : Nat} {e : SoftCall} {ops : List Pole}

theorem PreR.bond_ne (hR : PreR need s P) (he : HoonMap.get s.soft o = some e)
    (o2 : Nat) (e2 : SoftCall) (h2 : HoonMap.get s.soft o2 = some e2) :
    e2.plain ≠ o ∧ e2.last ≠ o ∧ ∀ ep body, e2.kin = 2 → e2.aux = some (ep,body) → ep ≠ o := by
  refine ⟨fun hpl => ?_, fun hla => ?_, fun ep body hk haux hep => ?_⟩
  · -- `plain` of a call is not the block of the bond
    by_cases h2o : o2 = o
    · subst h2o; exact ownL_plain_ne (hR.nodup o2 e2 h2) hpl
    · exact hR.disj o2 e2 o e h2 he h2o e2.plain (by simp [ownL]) (by rw [hpl]; simp [ownL])
  · -- `last` of a call is not the block of the bond
    by_cases h2o : o2 = o
    · subst h2o; have := (hR.ok.dom.shape o2 e2 h2).pos.2.1; omega
    · exact hR.disj o2 e2 o e h2 he h2o e2.last (by simp [ownL]) (by rw [hla]; simp [ownL])
  · -- the epilogue of a deferred `%mean` is not the block of the bond
    by_cases h2o : o2 = o
    · subst h2o
      obtain ⟨ep', body', K⟩ := (hR.call o2 e2 h2).k2 hk
      rw [K.aux] at haux; cases haux
      exact K.epiN.2.2.2 hep
    · exact hR.disj o2 e2 o e h2 he h2o ep
        (List.mem_append.2 (Or.inr (mem_epiOf.2 ⟨hk, body, haux⟩))) (by rw [hep]; simp [ownL])

theorem bond_ops (hw : WI need s P) (hr : RI s P) (he : HoonMap.get s.soft o = some e)
    (h : liftS (addOps o ops) s = some ((),s')) (sub : ∀ i r, Q i r → P i r)
    (pure : ∀ p ∈ ops, pureOp p = true)
    (regs : ∀ p ∈ ops, ∀ y ∈ Opt.poleRegs p, FreeAll s P y ∨ (P o y ∧ ¬ Q o y))
    (dst : ∀ p ∈ ops, ∀ y, Opt.aliasDst p = some y → P o y ∧ ¬ Q o y) :
    WI need s' Q ∧ WExt s P s' Q ∧ RI s' Q ∧ s'.soft = s.soft := by
  obtain ⟨bO,hb,rfl⟩ := addOps_fronted hw.pre.ok.nodrop h
  have C := hw.pre.call o e he
  have un : ∀ y, P o y → unproxy s.g.cond y = y := fun y hy => unproxy_fix (C.nprox y (.inr hy))
  have d : ∀ y ∈ (ops.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst, P o y ∧ ¬ Q o y := by
    intro y hy
    obtain ⟨z,hz,hz'⟩ := List.mem_filterMap.mp hy
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
    rw [aliasDst_renPole] at hz'
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hz'
    rw [un _ (dst p hp a ha).1]
    exact dst p hp a ha
  have safe : ∀ e', HoonMap.get s.soft o = some e' → ∀ p ∈ ops, ∀ y ∈ Opt.poleRegs p,
      ¬ NdP Q o e' y ∧ ∀ q ∈ e'.req, y ∉ flattenNeed q.2.1 := by
    intro c hc p hp y hy
    rw [he] at hc
    cases hc
    have hn : ¬ NdP Q o e y := by
      rcases regs p hp y hy with hf|⟨yp,yq⟩
      · intro h
        have h' := NdP.mono sub h
        have hu := (hf.2 o e he).1
        rw [unproxy_fix (C.nprox _ h')] at hu
        exact hu h'
      · rintro (⟨q,hq,hq'⟩|hq)
        · exact C.pdisj _ yp q hq hq'
        · exact yq hq
    exact ⟨hn,fun q hq hyq => hn (.inl ⟨q,hq,hyq⟩)⟩
  have pre : PreR need (fronted s o bO ops) Q := by
    refine preR_ops hw.pre hb (fun p hp y hy =>
      (regs p hp y hy).elim (·.1) (fun hy => hw.plt _ _ hy.1)) sub (fun _ _ => ⟨pure,d⟩)
      (fun _ => hw.pre.bond_ne he) ?_
    intro x c hc hne hk hreach b hbx p hp y hy
    rw [poleRegs_renPole] at hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
    rcases regs p hp a ha with hf|⟨ha',_⟩
    · exact ⟨unproxy_lt hw.pre.ok hf.1,(hf.2 x c hc).1,(hf.2 x c hc).2 b hbx⟩
    · rw [un _ ha']
      obtain ⟨_,A⟩ := (hw.pre.call x c hc).aft hk
      exact (A.hooks b hbx o e hreach he).2.2.2 _ (.inr ha')
  refine ⟨⟨pre,triesAll_ops hw.tries hb (fun c hc p hp y hy => (safe c hc p hp y hy).2),
    fun i y h => hw.plt _ _ (sub i y h)⟩,?_,front_gen hr hb sub safe,rfl⟩
  refine WExt.ofCalls rfl (Nat.le_refl _) (Nat.le_refl _) rfl (fun _ h => h)
    (fun i c hc => ⟨c,hc,rfl,rfl,rfl,rfl,rfl,fun y _ hf => ⟨fun h => hf.1 (NdP.mono sub h),?_⟩⟩)
    (fun _ _ h => fronted_fin hb _ h)
  intro b hbx
  change HoonMap.get (fronted s o bO ops).g.blocks i = some b at hbx
  rw [fronted_blk] at hbx
  split at hbx
  · rename_i hi
    cases hbx
    change unproxy s.g.cond y ∉ ((ops ++ bO.body).map _).filterMap Opt.aliasDst
    rw [List.map_append,List.filterMap_append]
    intro h
    rcases List.mem_append.mp h with h|h
    · exact hf.1 (.inr (hi.symm ▸ (d _ h).1))
    · exact hf.2 bO (hi.symm ▸ hb) h
  · exact hf.2 b hbx

end Formalization.SkaModel.RunSpec
