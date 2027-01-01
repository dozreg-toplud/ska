import proofs.Sound.Run.RunZero

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-!
# (RUN) for `+done-next` of a function that returns its product in parts

At the goal `%done` with a shape `mine` that has a pair, `+simple-next` is `+done-next`: it makes one new register
for each part of the shape (`+rets-need`), emits the block `[~ ~ %dox regs mine]`, and hands back the need of the
parts at those registers.  `DoneNextLaw` is the law of this step: it is the law of `[%0 1]` toward `%done`, as
`zero_flat` (`RunZero.lean`) is for the shape `~`.  A case of `+run` that begins with `+simple-next` has its law
toward `%done` from this one and its law toward `[%next ..]`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {ans : CallAns}
variable {gul : Noun}

/-- **The law of `+done-next`**: at a shape `mine` with a pair, `+simple-next` at `%done` is the law of `[%0 1]`
toward `%done`. -/
def DoneNextLaw (ans : CallAns) (gul : Noun) (G : GenSf TM → Lazy LS → Prop) (pre : GenSf TM → Prop) (env : CallEnv)
    (code : Bell → Option Nomm) (mine : Rets) : Prop :=
  mine ≠ Rets.one →
    RunLawDoneA ans gul G pre (fun g _ => liftS (simpleNextM mine g)) env code (Nomm.n0 1) mine

/-! ## 1. The need of the parts -/

/-- The need that `+rets-need` makes from the register counter `r`: one register for each part, in order. -/
def partsNeed : Rets → Nat → Need
  | Rets.one, r => Need.this r
  | Rets.pair p q, r => Need.pair (partsNeed p r) (partsNeed q (r + p.size))

theorem retsNeed_eq : ∀ (ret : Rets) (g : Gen TM),
    retsNeed ret g = some (partsNeed ret g.re, { g with re := g.re + ret.size })
  | Rets.one, _ => rfl
  | Rets.pair p q, g => by
    have h1 := retsNeed_eq p g
    have h2 := retsNeed_eq q { g with re := g.re + p.size }
    show ((retsNeed p g).bind fun x => (retsNeed q x.2).bind fun y => some (Need.pair x.1 y.1, y.2)) = _
    rw [h1]
    simp only [Option.bind_some]
    rw [h2]
    simp only [Option.bind_some, partsNeed, Rets.size, Nat.add_assoc]

theorem partsNeed_regs : ∀ (ret : Rets) (r : Nat), flattenNeed (partsNeed ret r) = List.range' r ret.size
  | Rets.one, _ => rfl
  | Rets.pair p q, r => by
    simp only [partsNeed, flattenNeed, partsNeed_regs p, partsNeed_regs q, Rets.size]
    rw [List.range'_append_1]

theorem partsNeed_mem {ret : Rets} {r x : Nat} (h : x ∈ flattenNeed (partsNeed ret r)) : r ≤ x ∧ x < r + ret.size := by
  rw [partsNeed_regs, List.mem_range'_1] at h; exact h

theorem partsNeed_ne : ∀ (ret : Rets) (r : Nat), partsNeed ret r ≠ Need.none
  | Rets.one, _ => fun h => by cases h
  | Rets.pair _ _, _ => fun h => by cases h

theorem partsNeed_norm : ∀ (ret : Rets) (r : Nat), NoPNN (partsNeed ret r)
  | Rets.one, _ => trivial
  | Rets.pair p q, r => ⟨fun h => partsNeed_ne p r h.1, partsNeed_norm p r, partsNeed_norm q _⟩

theorem partsNeed_normB : ∀ (ret : Rets) (r : Nat), NoBNN (partsNeed ret r)
  | Rets.one, _ => trivial
  | Rets.pair p q, r => ⟨partsNeed_normB p r, partsNeed_normB q _⟩

theorem partsNeed_lax : ∀ (ret : Rets) (r : Nat), laxIn false (partsNeed ret r) = true
  | Rets.one, _ => rfl
  | Rets.pair p q, r => by simp [partsNeed, laxIn, partsNeed_lax p, partsNeed_lax q]

theorem rets_size_pos : ∀ ret : Rets, 0 < ret.size
  | Rets.one => Nat.one_pos
  | Rets.pair p _ => Nat.lt_of_lt_of_le (rets_size_pos p) (Nat.le_add_right _ _)

/-! ## 2. The parts of a noun, through the registers and back -/

/-- **The parts of a noun, boxed by the same shape, are the noun.** -/
theorem boxGo_parts : ∀ (ret : Rets) (v : Noun) (vs rest : List Noun), ret.parts v = some vs →
    ret.boxGo (vs ++ rest) = some (v, rest)
  | Rets.one, v, vs, rest, h => by
    simp only [Rets.parts, Option.some.injEq] at h; subst h; rfl
  | Rets.pair p q, Noun.atom _, vs, rest, h => by simp [Rets.parts] at h
  | Rets.pair p q, Noun.cell a b, vs, rest, h => by
    simp only [Rets.parts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨va, ha, vb, hb, rfl⟩ := h
    simp only [Rets.boxGo, List.append_assoc]
    rw [boxGo_parts p a va _ ha]
    simp only [Option.bind_some]
    rw [boxGo_parts q b vb _ hb]
    rfl

theorem box_parts {ret : Rets} {v : Noun} {vs : List Noun} (h : ret.parts v = some vs) : ret.box vs = some v := by
  unfold Rets.box
  have := boxGo_parts ret v vs [] h
  rw [List.append_nil] at this
  rw [this]; rfl

/-- **The request of the parts of a noun**: it cannot be honoured when the noun lacks a pair of the shape; else the
registers of the parts receive them, in order, and no other register changes. -/
theorem fillNeed_parts (f : Form) : ∀ (ret : Rets) (r : Nat) (v : Noun) (m : Regs),
    (ret.parts v = none ∧ fillNeed f (partsNeed ret r) v m = none) ∨
      ∃ vs m', ret.parts v = some vs ∧ fillNeed f (partsNeed ret r) v m = some m' ∧
        (∀ k, k < r ∨ r + ret.size ≤ k → HoonMap.get m' k = HoonMap.get m k) ∧
        (flattenNeed (partsNeed ret r)).map (fun k => HoonMap.get m' k) = vs.map (fun x => some (some x))
  | Rets.one, r, v, m => Or.inr ⟨[v], HoonMap.put m r (some v), rfl, by cases v <;> rfl, fun k hk => by
      rw [HoonMap.get_put, ite_eq_right (by simp only [Rets.size] at hk; omega)],
      by simp [partsNeed, flattenNeed, HoonMap.get_put]⟩
  | Rets.pair p q, r, Noun.atom _, m => Or.inl ⟨rfl, rfl⟩
  | Rets.pair p q, r, Noun.cell a b, m => by
    simp only [Rets.parts, partsNeed, fillNeed]
    rcases fillNeed_parts f p r a m with ⟨h1, h2⟩ | ⟨va, m1, h1, h2, h3, h4⟩
    · exact Or.inl ⟨by rw [h1]; rfl, by rw [h2]; rfl⟩
    · rw [h1, h2]
      simp only [Option.bind_some]
      rcases fillNeed_parts f q (r + p.size) b m1 with ⟨g1, g2⟩ | ⟨vb, m2, g1, g2, g3, g4⟩
      · exact Or.inl ⟨by rw [g1]; rfl, g2⟩
      · refine Or.inr ⟨va ++ vb, m2, by rw [g1]; rfl, g2, fun k hk => ?_, ?_⟩
        · simp only [Rets.size] at hk
          rw [g3 k (by omega), h3 k (by omega)]
        · simp only [flattenNeed, List.map_append, g4]
          congr 1
          rw [← h4]
          exact List.map_congr_left fun k hk => g3 k (Or.inl (partsNeed_mem hk).2)

theorem mapM_read_of_get : ∀ (l : List Nat) (vs : List Noun) (m : Regs),
    l.map (fun k => HoonMap.get m k) = vs.map (fun x => some (some x)) → l.mapM (read · m) = some vs
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | k :: l, v :: vs, m, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have h1 : read k m = some v := by simp [read, h.1]
    simp [List.mapM_cons, h1, mapM_read_of_get l vs m h.2]

/-! ## 3. The state and what `+done-next` leaves in it -/

/-- The state after `+re` was asked `n` times. -/
def reMore (s : GenSf TM) (n : Nat) : GenSf TM := ⟨{ s.g with re := s.g.re + n }, s.soft, s.sofp⟩

theorem StOK_reMore {s : GenSf TM} (h : StOK s) (n : Nat) : StOK (reMore s n) :=
  have hle : s.g.re ≤ s.g.re + n := Nat.le_add_right _ _
  ⟨h.nodrop, h.lab, h.acyc, fun o b hb x hx => Nat.lt_of_lt_of_le (h.defs o b hb x hx) hle,
    fun k e hk => ⟨Nat.lt_of_lt_of_le (h.cond k e hk).1 hle, Nat.lt_of_lt_of_le (h.cond k e hk).2 hle⟩,
    fun o b hb x hx => Nat.lt_of_lt_of_le (h.uses o b hb x hx) hle, h.sofp, h.tagl,
    h.dom.same (Nat.le_refl _) rfl rfl rfl rfl h.soft.regs (fun _ _ hx => hx),
    h.soft.mono rfl rfl (Nat.le_refl _) hle (fun _ h => h) (fun _ _ h => h), h.zero⟩

/-- `+done-next` at a shape with a pair: one register for each part, the block of the return, the need of the parts. -/
theorem doneNext_eq {sa s1 : GenSf TM} {nex : NextL LS} (hok : StOK sa) {a b : Rets}
    (h : liftS (simpleNextM (Rets.pair a b) CGoalL.done) sa = some (nex, s1)) :
    s1 = emitS (reMore sa (Rets.pair a b).size)
        ⟨[], [], Termin.dox (flattenNeed (partsNeed (Rets.pair a b) sa.g.re)) (Rets.pair a b)⟩ ∧
      nex = ⟨ofSure ⟨partsNeed (Rets.pair a b) sa.g.re, HoonSet.empty⟩, jmp0 sa.g.bo⟩ := by
  simp only [simpleNextM, doneNext] at h
  rw [liftS_bind] at h
  obtain ⟨ned, s2, hr, h⟩ := bind_some h
  have hr' : some (partsNeed (Rets.pair a b) sa.g.re, reMore sa (Rets.pair a b).size) = some (ned, s2) := by
    rw [← hr]
    show _ = (retsNeed (Rets.pair a b) sa.g).map _
    rw [retsNeed_eq]; rfl
  cases hr'
  have hne : flattenNeed (partsNeed (Rets.pair a b) sa.g.re) ≠ [] := by
    rw [partsNeed_regs]
    intro e
    have h1 := congrArg List.length e
    have h2 := rets_size_pos (Rets.pair a b)
    simp only [List.length_range', List.length_nil] at h1
    omega
  rw [ite_eq_right hne, liftS_bind] at h
  obtain ⟨o, s3, ho, h⟩ := bind_some h
  rw [emit_eq (reMore sa (Rets.pair a b).size) _ hok.nodrop] at ho
  cases ho
  simp only [liftS, pure, StateT.pure, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

/-- What `+done-next` leaves (`zero_flat_post` for the registers of the parts). -/
theorem doneNext_post {sa : GenSf TM} (hok : StOK sa) (ret : Rets) (region : List Nat) :
    Post sa (emitS (reMore sa ret.size) ⟨[], [], Termin.dox (flattenNeed (partsNeed ret sa.g.re)) ret⟩) CGoalL.done
      region ⟨ofSure ⟨partsNeed ret sa.g.re, HoonSet.empty⟩, jmp0 sa.g.bo⟩ := by
  have hle : sa.g.re ≤ sa.g.re + ret.size := Nat.le_add_right _ _
  have hokN := StOK_reMore hok ret.size
  have hU : ∀ x ∈ Opt.finRegs (Termin.dox (flattenNeed (partsNeed ret sa.g.re)) ret), sa.g.re ≤ x ∧
      x < sa.g.re + ret.size := fun x hx => partsNeed_mem (by simpa [Opt.finRegs] using hx)
  have hT : ∀ t ∈ finTargets (Termin.dox (flattenNeed (partsNeed ret sa.g.re)) ret), t < sa.g.bo := by
    simp [finTargets]
  generalize hfin : Termin.dox (flattenNeed (partsNeed ret sa.g.re)) ret = fin at hU hT ⊢
  have hNew : NewOK sa ⟨[], [], fin⟩ := by subst hfin; exact newOK_nojmp List.nodup_nil rfl
  have hT0 : finTargets fin = [] := by subst hfin; simp [finTargets]
  have hJ0 : Opt.getJmps fin = [] := by subst hfin; simp [Opt.getJmps]
  refine ⟨StOK_emit hokN _ hT (by simp [Opt.blockDefs]) (fun x hx => (hU x (by simpa using hx)).2)
      (fun t ht => by rw [hT0] at ht; cases ht),
    Nat.le_succ _, hle, ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, Or.inl (Nat.le_refl _),
    ⟨renBlob (unproxy sa.g.cond) ⟨[], [], fin⟩, (by rw [get_unpM_emitS]; exact ite_eq_left rfl), rfl⟩,
    fun q hq => (by cases hq), ?_, ?_, ?_, fun _ _ h => Or.inl h, fun _ _ => rfl,
    fun q hq => (by cases hq), (fun _ _ hb => by obtain ⟨q, hq, _⟩ := hb; cases hq),
    laxOK_iff.2 ⟨partsNeed_lax _ _, fun e he => by cases he⟩, ⟨partsNeed_norm _ _, fun q hq => by cases hq⟩,
    ⟨partsNeed_normB _ _, fun e he => by cases he⟩, keysOK_ofSure _,
    fun q hq => (by cases hq), fun _ => hok.soft_none (Nat.le_refl _),
    fun h => absurd h (Nat.lt_irrefl _),
    Jmps.emitOf (sa := sa) (s := reMore sa ret.size) rfl rfl (Nat.le_refl _) _
      (fun t ht => by rw [hT0] at ht; cases ht),
    Defs.emitOf (sa := sa) (s := reMore sa ret.size) hok rfl rfl rfl _ (by simp [Opt.blockDefs]),
    fun x hx => by
      rw [lazyRegs_ofSure] at hx
      exact NoDef.emitOf (sa := sa) (s := reMore sa ret.size) hok (partsNeed_mem hx).1 rfl rfl rfl _
        (by simp [Opt.blockDefs]),
    fun h => (h.same (s' := reMore sa ret.size) rfl rfl).emit _ (fun hm => absurd (hT _ hm) (Nat.lt_irrefl _)),
    OwnP.ofAll hok (OwnAll.sameF rfl (BFr.of_lt hok (fun o ho => by
      rw [get_unpM_emitS, ite_eq_right (show o ≠ (reMore sa ret.size).g.bo from Nat.ne_of_lt ho)]; rfl)))
      (fun h => absurd h (Nat.lt_irrefl _)) (fun q hq => by cases hq),
    fun _ => EJ.emitOf (sa := sa) (s := reMore sa ret.size) hokN rfl rfl _
      (fun t ht => by rw [hT0] at ht; cases ht),
    fun hs => BornP.same hs (by rfl) _,
    fun hH => by
      obtain ⟨a1, a2, a3⟩ := hH.emitRe hok hokN rfl (fun _ => rfl) rfl hle
        (⟨[], [], fin⟩ : Blob) (fun x hx => Or.inl (hU x (by simpa using hx)).1)
      exact ⟨FamG.ofSureFree a1 (fun x hx => a3.noFam (NoFam.of_ge hok (partsNeed_mem hx).1)), a2⟩,
    Names.emitRe hok hokN rfl (fun _ => rfl) rfl (Nat.le_refl _) _
      (fun x hx => Or.inl (hU x (by simpa using hx)).1), fun hs => ChainN.ofSame hs rfl,
    fun hS => (BlkShape.same (s' := reMore sa ret.size) hS rfl).emitS hokN.toLab
      (NewOK.emitS (s := reMore sa ret.size) hNew hT _) (fun t ht => by rw [hT0] at ht; cases ht),
    by cel_keep, by par_keep, by cel_new,
    fun _ _ _ => Total.VwF.finBlock (s1 := sa) (s0 := reMore sa ret.size) rfl rfl rfl rfl rfl hokN hT
      (fun j hj => by rw [hJ0] at hj; cases hj)
      (fun x hx => by
        have hx' : x ∈ flattenNeed (partsNeed ret sa.g.re) := by subst hfin; simpa [Opt.finRegs] using hx
        show unproxy sa.g.cond x ∈ flattenNeed (partsNeed ret sa.g.re)
        rw [unproxy_ge hok (partsNeed_mem hx').1]; exact hx')
      (fun t ht => by rw [hT0] at ht; cases ht)⟩
  · intro o ho
    rw [get_unpM_emitS]
    show (if o = sa.g.bo then _ else _) = _
    rw [ite_eq_right (Nat.ne_of_lt ho)]; rfl
  · intro r hr
    rw [lazyRegs_ofSure] at hr
    exact partsNeed_mem hr
  · rw [lazyRegs_ofSure]
    show (flattenNeed (partsNeed ret sa.g.re)).Nodup
    rw [partsNeed_regs]
    exact List.nodup_range'
  · intro r hr
    rw [lazyRegs_ofSure] at hr
    exact cond_none_of_ge hok (partsNeed_mem hr).1

/-! ## 4. The law -/

/-- The parts are still in their registers behind the requests of the riders, whose registers are old. -/
theorem parts_fills {s : GenSf TM} {rs : List Rider} (hN : NeedsOK s (rs.map (·.1))) (ret : Rets) (o : Nat)
    {m m2 : Regs} (h : fills m (ridersS o rs) = some m2) :
    (flattenNeed (partsNeed ret s.g.re)).map (fun k => HoonMap.get m2 k) =
      (flattenNeed (partsNeed ret s.g.re)).map (fun k => HoonMap.get m k) :=
  List.map_congr_left fun k hk => fills_get _ _ _ h k (fun q hq hin => by
    simp only [ridersS, List.mem_map] at hq
    obtain ⟨rd, hrd, rfl⟩ := hq
    have h1 := hN.sure_lt rd hrd _ hin
    have h2 := (partsNeed_mem hk).1
    omega)

/-- **The law of `+done-next`**, for every shape with a pair. -/
theorem doneNext_law {G : GenSf TM → Lazy LS → Prop} (hG0 : ∀ s sur, G s (ofSure sur)) {pre : GenSf TM → Prop}
    (hpre : PreOK pre) (env : CallEnv) (code : Bell → Option Nomm) (mine : Rets) :
    DoneNextLaw ans gul G pre env code mine := by
  intro hm region sa sb nex h hps hok _
  cases mine with
  | one => exact absurd rfl hm
  | pair a b =>
    obtain ⟨rfl, rfl⟩ := doneNext_eq hok h
    refine ⟨hpre.same (s := sa) rfl hps, doneNext_post hok (Rets.pair a b) region, ?_, hG0 _ _⟩
    generalize hret : Rets.pair a b = ret
    have hb : HoonMap.get (unpM (emitS (reMore sa ret.size)
        ⟨[], [], Termin.dox (flattenNeed (partsNeed ret sa.g.re)) ret⟩).g) sa.g.bo =
        some ⟨[], [], Termin.dox (flattenNeed (partsNeed ret sa.g.re)) ret⟩ := by
      rw [get_unpM_emitS]
      show (if sa.g.bo = sa.g.bo then some (⟨[], [], Termin.dox
        ((flattenNeed (partsNeed ret sa.g.re)).map (unproxy sa.g.cond)) ret⟩ : Blob) else _) = _
      rw [ite_eq_left rfl]
      have e : (flattenNeed (partsNeed ret sa.g.re)).map (unproxy sa.g.cond) = flattenNeed (partsNeed ret sa.g.re) := by
        conv => rhs; rw [← List.map_id (flattenNeed (partsNeed ret sa.g.re))]
        exact List.map_congr_left fun x hx => unproxy_ge hok (partsNeed_mem hx).1
      rw [e]
    intro σ w subj rs fuel f hW hN _ hDR _ _ _ hS
    refine ⟨f, ?_⟩
    cases fuel with
    | zero => simp [nommA] at hS
    | succ n =>
      show RunSpec.blur (RunS (gul := gul) w _ ⟨[], sa.g.bo⟩
          (about subj sa.g.bo (ofSure ⟨partsNeed ret sa.g.re, HoonSet.empty⟩) f ++ riders sa.g.bo rs)) =
        RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n0 1) with
          | some (Tone.zero v) => doneK w ret v
          | x => x)
      rw [RunS_block w _ _ _ hb (hok.soft_none (Nat.le_refl _)), blockStep_nopar _ _ _ rfl,
        nommA_zero_some ans gul n w.trace subj subj 1 (slot?_one subj)]
      have e' : ((about subj sa.g.bo (ofSure ⟨partsNeed ret sa.g.re, HoonSet.empty⟩) f ++ riders sa.g.bo rs) ++
          w.frames).filter (·.o == sa.g.bo) =
            ⟨sa.g.bo, ⟨partsNeed ret sa.g.re, HoonSet.empty⟩, subj, f⟩ :: ridersS sa.g.bo rs :=
        new_block_reqsS hok w subj _ f rs hW hN
      rw [e']
      have hfr : ∀ m : Regs, fillReq m ⟨sa.g.bo, ⟨partsNeed ret sa.g.re, HoonSet.empty⟩, subj, f⟩ =
          fillNeed f (partsNeed ret sa.g.re) subj m := by
        intro m
        have h : (HoonSet.toList (HoonSet.empty : LS)).all (fun a => (slot? a subj).isSome) = true := by
          rw [List.all_eq_true]; intro a ha; exact absurd ha (HoonSet.mem_empty a)
        exact ite_eq_left h
      have hdk : doneK w ret subj = if (ret.parts subj).isSome then some (Tone.zero subj) else crash w := by
        rw [← hret]; rfl
      simp only [hdk]
      rcases fillNeed_parts f ret sa.g.re subj w.store with ⟨h1, h2⟩ | ⟨vs, m', h1, h2, _, h4⟩
      · rw [blockRest_fail _ _ _ _ _ _ _ (by rw [fills_cons, hfr, h2]; rfl), h1]
        rfl
      · have hfs := fills_ridersS_isSome sa.g.bo rs m' (hDR rfl)
        cases hf : fills m' (ridersS sa.g.bo rs) with
        | none => rw [hf] at hfs; cases hfs
        | some m2 =>
          rw [blockRest_fin _ _ _ _ _ _ _ m2 (by rw [fills_cons, hfr, h2]; exact hf), h1]
          have hr := mapM_read_of_get _ vs m2 ((parts_fills hN ret _ hf).trans h4)
          simp only [finStep]
          rw [hr]
          simp only [Option.bind_some]
          rw [box_parts h1]
          rfl

end Formalization.SkaModel.RunSpec
