import proofs.Sound.Workers.RebuildWrites
import proofs.Sound.Workers.WorkerGateSem

namespace Formalization.SkaModel.RunSpec
open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy Worker


variable {libS : Lib} [LibAt libS]
set_option maxHeartbeats 1200000

def WD (t : Need) (s s' : GenSf TM) (x : Nat) : Prop :=
  x ∈ flattenNeed t ∨ (s.g.re ≤ x ∧ x < s'.g.re)

structure WorkerLoopC (cal : List Nat) (sur : NeedOrd) (kk : Sock) (P : Regs → Prop) (Src : Nat → Prop) (tgt : Need)
    (v : Noun) (nd pr : Nat) (sp : SoftPart) (c : SoftCall) (s s' : GenSf TM) (K : List Pole)
    (KB : List (Nat × Noun)) (R : List Rec) : Prop where
  prep : Prep (fun y => if y = sp.o then K else []) s.g s'.g
  sofp : s'.sofp = s.sofp
  soft : ∀ y, HoonMap.get s'.soft y = if y = sp.o then some { c with req := R ++ c.req } else HoonMap.get s.soft y
  kb : ∀ q ∈ KB, WD tgt s s' q.1
  kreg : ∀ p ∈ K, ∀ r ∈ Opt.poleRegs p, WD tgt s s' r ∨ Src r
  ksem : ∀ m, P m → Writes K m (wr KB m)
  recs : ∀ z ∈ R, Src z.1 ∧ ∀ r ∈ flattenNeed z.2.1, r ∈ flattenNeed tgt
  cut : ∀ (u : Nat → Nat) (m : Regs), (∀ r, Src r → u r = r) → P m →
    ∃ AR, R.reverse.mapM (takeRec u m) = some AR ∧ (∀ t ∈ AR, ∀ r ∈ flattenNeed t.ned, r ∈ flattenNeed tgt) ∧
      CutRel cal KB (softCut sur kk tgt v nd pr) (cutAll sur kk AR)

namespace WorkerLoopC
variable {cal : List Nat} {sur : NeedOrd} {kk : Sock} {P : Regs → Prop} {Src : Nat → Prop}
    {tgt : Need} {v : Noun} {nd pr : Nat} {sp : SoftPart} {c : SoftCall} {s s' : GenSf TM}
    {K : List Pole} {KB : List (Nat × Noun)} {R : List Rec}

theorem of_loop (h : LoopC cal sur kk P Src tgt v nd pr sp c s s' K KB R) :
    WorkerLoopC cal sur kk P Src tgt v nd pr sp c s s' K KB R :=
  ⟨h.prep,h.sofp,h.soft,fun z hz => .inl (h.kb z hz),
    fun p hp r hr => (h.kreg p hp r hr).imp Or.inl id,fun m hm => Writes.of_lopS (h.ksem m hm),
    h.recs,h.cut⟩

theorem rebuild {p q : Need} {l x d : Nat}
    (h : rebuildS l sp.o (some sp) x p q (.this d) s = some ((),s'))
    (hd : s.g.drop = false) (hc : HoonMap.get s.soft sp.o = some c)
    (H : Complete (needToOrd (.pair p q))) (hf : fits (.pair p q) v = true)
    (hh : ∀ m, P m → Holds (.pair p q) v m)
    (hs : ∀ i ∈ flattenNeed (.pair p q), Src i) (hlt : ∀ i, Src i → i < s.g.re)
    (hcal : ∀ i ∈ cal, i < s.g.re) :
    ∃ K KB R, WorkerLoopC cal sur kk P Src (.this d) v nd pr sp c s s' K KB R := by
  obtain ⟨G,ops,r,hg,ha⟩ := rebuild_parts H hd h
  obtain ⟨g',ha',rfl⟩ := liftS_some ha
  have hreg : ∀ i ∈ flattenNeed (.pair p q), i < s.g.re := fun i hi => hlt _ (hs _ hi)
  obtain ⟨⟨n,hG⟩,le,lt,hr,hregs,_⟩ := softCons_sem _ _ _ _ _ _ _ _ hg hreg
  obtain ⟨_,_,L,hL,hW⟩ := rebuild_writes H hg hreg hf
  have hpre : Prep (fun _ => []) s.g G := by rw [hG] at le ⊢; exact Prep.re _ _ le
  have hdG : G.drop = false := by rw [hG]; exact hd
  have hpost := prep_addOps _ _ _ _ hdG ha'
  have hout : ∀ i, i < G.re → (i ∈ flattenNeed (.pair p q) ∨ s.g.re ≤ i) →
      WD (.this d) s ⟨g',s.soft,s.sofp⟩ i ∨ Src i :=
    fun i hi e => e.elim (fun z => .inr (hs i z))
      (fun z => .inl (.inr ⟨z,Nat.lt_of_lt_of_le hi hpost.re_le⟩))
  refine ⟨ops ++ [.mov r d], L ++ [(d,v)], [], (hpre.trans hpost).congr (fun i => ?_),
    rfl,fun y => ?_,fun z hz => ?_,fun p hp i hi => ?_,fun m hm => ?_,fun z hz => (by cases hz),
    fun u m _ _ => ⟨[],rfl,fun t ht => (by cases ht),⟨rfl,fun m y hy => ?_,fun t ht => (by cases ht)⟩⟩⟩
  · by_cases hx : i = sp.o <;> simp [hx]
  · by_cases hx : y = sp.o
    · subst hx; rw [ite_eq_left rfl,hc]; rfl
    · rw [ite_eq_right hx]
  · rcases List.mem_append.mp hz with hz|hz
    · exact .inr ⟨(hL z hz).1,Nat.lt_of_lt_of_le (hL z hz).2 hpost.re_le⟩
    · rw [List.mem_singleton.mp hz]; exact .inl (by simp [flattenNeed])
  · rcases List.mem_append.mp hp with hp|hp
    · exact hout i (hregs _ hp i hi).1 (hregs _ hp i hi).2
    · rw [List.mem_singleton.mp hp] at hi
      simp only [Opt.poleRegs,List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl
      · exact hout _ lt hr
      · exact .inl (.inl (by simp [flattenNeed]))
  · obtain ⟨w,rd⟩ := hW m (hh m hm)
    rw [wr_append]
    apply w.append
    apply Writes.of_lopS
    simp only [lopS,rd]; rfl
  · rw [wr_append]
    have e : HoonMap.get (wr L (fillOwnC cal [] m)) y = HoonMap.get m y :=
      (wr_loc L).out _ y (by rintro ⟨z,hz,rfl⟩; exact Nat.not_lt_of_ge (hL z hz).1 (hcal _ hy))
    show HoonMap.get (HoonMap.put (wr L (fillOwnC cal [] m)) d (some v)) y =
      HoonMap.get (if cal.contains d then HoonMap.put m d (some v) else m) y
    by_cases he : y = d
    · subst he
      rw [ite_eq_left (List.contains_iff_mem.2 hy),HoonMap.get_put,HoonMap.get_put]; simp
    · rw [HoonMap.get_put,ite_eq_right he,e]
      split
      · rw [HoonMap.get_put,ite_eq_right he]
      · rfl

theorem pair {p q : Need} {a b : Noun} {s₁ : GenSf TM}
    {J : List Pole} {JB : List (Nat × Noun)} {T : List Rec}
    (h₁ : WorkerLoopC cal sur kk P Src p a (descend (nd,pr) 0).1 (descend (nd,pr) 0).2 sp c s s₁ K KB R)
    (h₂ : WorkerLoopC cal sur kk P Src q b (descend (nd,pr) 1).1 (descend (nd,pr) 1).2 sp
      { c with req := R ++ c.req } s₁ s' J JB T)
    (hlt : ∀ i ∈ flattenNeed (.pair p q), i < s.g.re)
    (hdj : ∀ i ∈ flattenNeed p, i ∉ flattenNeed q)
    (hPw : ∀ m d w, P m → WD (.pair p q) s s' d → P (HoonMap.put m d (some w))) :
    WorkerLoopC cal sur kk P Src (.pair p q) (.cell a b) nd pr sp c s s' (J ++ K) (JB ++ KB) (T ++ R) := by
  have hle := h₁.prep.re_le
  have hle' := h₂.prep.re_le
  have hp : ∀ r ∈ flattenNeed p, r ∈ flattenNeed (.pair p q) := fun r h => List.mem_append.mpr (.inl h)
  have hq : ∀ r ∈ flattenNeed q, r ∈ flattenNeed (.pair p q) := fun r h => List.mem_append.mpr (.inr h)
  have l : ∀ i, WD p s s₁ i → WD (.pair p q) s s' i :=
    fun i h => h.imp (hp i) (fun e => ⟨e.1,Nat.lt_of_lt_of_le e.2 hle'⟩)
  have r : ∀ i, WD q s₁ s' i → WD (.pair p q) s s' i :=
    fun i h => h.imp (hq i) (fun e => ⟨Nat.le_trans hle e.1,e.2⟩)
  have dis : ∀ i, WD p s s₁ i → ¬ WD q s₁ s' i := by
    rintro i (h|h) (e|e)
    · exact hdj i h e
    · have := hlt i (hp i h); omega
    · have := hlt i (hq i e); omega
    · omega
  refine ⟨(h₁.prep.trans h₂.prep).congr (fun y => ?_),by rw [h₂.sofp,h₁.sofp],fun y => ?_,
      fun z hz => ?_,fun p' h' i hi => ?_,fun m hm => ?_,fun z hz => ?_,fun u m hu hm => ?_⟩
  · by_cases h : y = sp.o <;> simp [h]
  · rw [h₂.soft,h₁.soft]
    by_cases h : y = sp.o
    · rw [ite_eq_left h,ite_eq_left h,softCall_req_req]
    · rw [ite_eq_right h,ite_eq_right h,ite_eq_right h]
  · exact (List.mem_append.mp hz).elim (fun h => r _ (h₂.kb z h)) (fun h => l _ (h₁.kb z h))
  · exact (List.mem_append.mp h').elim (fun h => (h₂.kreg _ h _ hi).imp (r i) id)
      (fun h => (h₁.kreg _ h _ hi).imp (l i) id)
  · rw [wr_append]
    exact (h₂.ksem m hm).append (h₁.ksem _ (wr_keeps hPw JB m (fun z h => r _ (h₂.kb z h)) hm))
  · rcases List.mem_append.mp hz with hz|hz
    · exact ⟨(h₂.recs z hz).1,fun i h => hq i ((h₂.recs z hz).2 i h)⟩
    · exact ⟨(h₁.recs z hz).1,fun i h => hp i ((h₁.recs z hz).2 i h)⟩
  · obtain ⟨A₁,e₁,r₁,c₁⟩ := h₁.cut u m hu hm
    obtain ⟨A₂,e₂,r₂,c₂⟩ := h₂.cut u m hu hm
    refine ⟨A₁ ++ A₂,?_,fun t ht i hi => ?_,?_⟩
    · rw [List.reverse_append,mapM_append_opt,e₁,e₂]; rfl
    · exact (List.mem_append.mp ht).elim (fun h => hp _ (r₁ _ h i hi)) (fun h => hq _ (r₂ _ h i hi))
    · have H := CutRel.comb (Dp := fun _ => False) (pre := []) c₁ c₂ dis
        (fun _ h => h.elim) (fun _ h => h.elim) h₁.kb h₂.kb (fun _ h => by cases h)
        (fun _ hc _ h => Or.inl (softCut_own_in _ hc _ h)) (fun _ hc _ h => Or.inl (softCut_own_in _ hc _ h))
        (fun c hc z hz => Or.inl (cutAll_own_in r₁ c hc z hz))
        (fun c hc z hz => Or.inl (cutAll_own_in r₂ c hc z hz))
        (fun c hc t ht i hi => Or.inl ((softCut_regs sur kk p _ _ _ c hc).2 t ht i hi))
        (fun c hc t ht i hi => Or.inl ((softCut_regs sur kk q _ _ _ c hc).2 t ht i hi))
        (fun _ _ _ _ h => h.elim)
      obtain ⟨e0,e1⟩ := descend_halves (nd,pr)
      rw [List.append_nil,e0,e1] at H
      rw [cutAll_append]
      exact H

end WorkerLoopC

theorem workerLoop_soft (cal : List Nat) (sur : NeedOrd) (kk : Sock) {P : Regs → Prop} {Src : Nat → Prop}
    {l : Nat} {sp : SoftPart} (hPw : ∀ m d w, P m → ¬ Src d → P (HoonMap.put m d (some w))) :
    ∀ (nd : Need) (x : Nat) (tgt : Need) (v : Noun) (ndn pr : Nat) (s s' : GenSf TM) (c : SoftCall),
    workerLoopS l sp.o (some sp) x nd tgt s = some ((), s') → s.g.drop = false →
    HoonMap.get s.sofp l = some sp → HoonMap.get s.soft sp.o = some c → 1 ≤ x →
    (softRel sp.node sp.pre x = some (ndn, pr) ∨ (sp.node ≠ 0 ∧ sp.pre = 0)) →
    Complete (needToOrd nd) → Tree (needToOrd tgt) → noLax tgt = true → (flattenNeed tgt).Nodup →
    (∀ i ∈ flattenNeed tgt, i < s.g.re ∧ ¬ Src i) → (∀ i ∈ cal, i < s.g.re) → (∀ i, Src i → i < s.g.re) →
    fits nd v = true → (∀ m, P m → Holds nd v m) → (∀ r ∈ flattenNeed nd, Src r) →
    ∃ K KB R, WorkerLoopC cal sur kk P Src tgt v ndn pr sp c s s' K KB R
  | .none, _, _, _, _, _, _, _, _, _, _, _, _, _, _, H, _, _, _, _, _, _, _, _, _ => by cases H
  | .lax _ _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, H, _, _, _, _, _, _, _, _, _ => by cases H
  | .both _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, H, _, _, _, _, _, _, _, _, _ => by cases H
  | .this r, x, tgt, v, ndn, pr, s, s', c, h, hd, hp, hc, hx, hpl, _, _, hl, _, _, _, _, _, hH, hS => by
    simp only [workerLoopS,sureLoopS] at h
    exact ⟨_, _, _, .of_loop (loopC_ask cal sur kk h hd hp hc hpl hl (hS r (by simp [flattenNeed]))
      (fun m hm => read_of_get (hH m hm)))⟩
  | .pair p q, x, tgt, v, ndn, pr, s, s', c, h, hd, hp, hc, hx, hpl, H, HT, hl, hnd, ht, hcal, hlt, hf, hH, hS => by
    cases tgt with
    | none =>
      simp only [workerLoopS] at h
      obtain ⟨_, rfl⟩ := pureS_some h
      exact ⟨_, _, _, .of_loop (loopC_nil cal sur kk P Src _ ndn pr sp c _ hc)⟩
    | this d =>
      simp only [workerLoopS] at h
      exact WorkerLoopC.rebuild h hd hc H hf hH hS hlt hcal
    | both | lax => cases HT
    | pair tp tq =>
      cases v with
      | atom => cases hf
      | cell a b =>
      cases H with
      | pair H₁ H₂ =>
      cases HT with
      | pair T₁ T₂ =>
      simp only [workerLoopS] at h
      obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
      have e2 : xDown (some sp) x 2 = 2 * x + 0 := pegF_two x hx
      have e3 : xDown (some sp) x 3 = 2 * x + 1 := pegF_three x hx
      rw [e2] at h1
      rw [e3] at h2
      have hnd' : (flattenNeed tp ++ flattenNeed tq).Nodup := hnd
      obtain ⟨nd1, nh1, hdj⟩ := List.nodup_append.1 hnd'
      have hl' : noLax tp = true ∧ noLax tq = true := by simpa [noLax] using hl
      have hf' : fits p a = true ∧ fits q b = true := by simpa [fits] using hf
      obtain ⟨K1, KB1, R1, L1⟩ := workerLoop_soft cal sur kk hPw p (2 * x + 0) tp a
        (descend (ndn, pr) 0).1 (descend (ndn, pr) 0).2 s s1 c h1 hd hp hc (by omega)
        (place_step hx hpl (by omega)) H₁ T₁ hl'.1 nd1
        (fun i hi => ht i (List.mem_append.mpr (.inl hi))) hcal hlt hf'.1 (fun m hm => (hH m hm).1)
        (fun r hr => hS r (by simp [flattenNeed, hr]))
      have hd1 : s1.g.drop = false := by rw [L1.prep.rest]; exact hd
      have hc1 : HoonMap.get s1.soft sp.o = some { c with req := R1 ++ c.req } := by rw [L1.soft, ite_eq_left rfl]
      have le := L1.prep.re_le
      obtain ⟨K2, KB2, R2, L2⟩ := workerLoop_soft cal sur kk hPw q (2 * x + 1) tq b
        (descend (ndn, pr) 1).1 (descend (ndn, pr) 1).2 s1 s' _ h2 hd1 (by rw [L1.sofp]; exact hp) hc1 (by omega)
        (place_step hx hpl (by omega)) H₂ T₂ hl'.2 nh1
        (fun i hi => (ht i (List.mem_append.mpr (.inr hi))).imp (fun e => Nat.lt_of_lt_of_le e le) id)
        (fun i hi => Nat.lt_of_lt_of_le (hcal i hi) le) (fun i hi => Nat.lt_of_lt_of_le (hlt i hi) le)
        hf'.2 (fun m hm => (hH m hm).2) (fun r hr => hS r (by simp [flattenNeed, hr]))
      refine ⟨_,_,_,L1.pair L2 (fun i hi => (ht i hi).1) (fun i hi e => hdj i hi i e rfl)
        (fun m i w hm hi => hPw m i w hm ?_)⟩
      exact hi.elim (fun e => (ht i e).2) (fun e h' => Nat.not_lt_of_ge e.1 (hlt i h'))

end Formalization.SkaModel.RunSpec
