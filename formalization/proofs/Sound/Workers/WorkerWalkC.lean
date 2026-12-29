import proofs.Sound.Workers.WorkerSoft

namespace Formalization.SkaModel.RunSpec
open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy Worker

variable {libS : Lib} [LibAt libS]
set_option maxHeartbeats 1500000

def WorkerEntC (s : GenSf TM) (o : Nat) (su : Sure LS) := EntC s o su ∧ TreeAt s.sofp o su

theorem WorkerEntC.next {N o : Nat} {s s' : GenSf TM} {su : Sure LS} {P Src L K KB R}
    (h : WorkerEntC s o su) (w : WkC N P Src s s' L K KB R) : WorkerEntC s' o su :=
  ⟨h.1.next w,by rw [w.sofp]; exact h.2⟩

theorem worker_entryC {N : Nat} {nedF : Need} {less : Cape} {d subj : Noun} {o : Nat} {su : Sure LS}
    {s s' : GenSf TM} (hcn : capeNorm less = true) (hfc : FitsCape less d subj) (hfit : fits nedF subj = true) (H : Complete (needToOrd nedF))
    (h : workerSureS nedF o su less s = some ((), s'))
    (hJ : CoJ N nedF s.g) (hw : WalkPre N s.g [⟨o, su, subj, whole⟩]) (hE : WorkerEntC s o su) :
    ∃ fe K KB R, WkC N (fun a => Holds nedF subj a) (fun x => x ∈ flattenNeed nedF) s s'
      [⟨o, su, subj, fe⟩] K KB R := by
  have hmem : ∀ x ∈ flattenNeed su.ned, x ∈ regsOf [(⟨o, su, subj, whole⟩ : Req)] := fun x hx =>
    mem_regsOf.2 ⟨_, List.mem_singleton.2 rfl, hx⟩
  rcases hE.1 with ⟨hp, hs, hlf⟩ | ⟨sp, c, hp, hc, hnl⟩
  · exact worker_regular hcn hfc H h hJ hw hp hs hlf
  · have hPw : ∀ (m : Regs) (x : Nat) (w : Noun), Holds nedF subj m → x ∉ flattenNeed nedF →
        Holds nedF subj (HoonMap.put m x (some w)) := fun m x w hm hx =>
      Holds.congr nedF subj m _ (fun y hy => by
        rw [HoonMap.get_put, ite_eq_right (fun e => hx (by rw [← e]; exact hy))]) hm
    have hlt : ∀ x ∈ flattenNeed su.ned, x < N := fun x hx => hw.lt x (hmem x hx)
    obtain ⟨K, KB, R, hG⟩ := workerGate_soft (List.range N) c.sur c.b.less (P := fun a => Holds nedF subj a)
      H (hE.2 sp hp) h hw.drop hp hc hcn hfc hfit (fun m hm => hm) hnl
      (by have := hw.nodup; simpa [regsOf] using this)
      (fun x hx => Nat.lt_of_lt_of_le (hlt x hx) hw.re)
      (fun r hr => Nat.lt_of_lt_of_le (List.mem_range.1 hr) hw.re)
      (fun x hx => ⟨(hJ x hx).2.1, fun h' => by have := hlt x h'; have := (hJ x hx).1; omega⟩) hPw
    refine ⟨whole, _, _, _, WkC.of_gate hG hp hc hnl (fun r hr => ?_) (fun m x w hm hx => hPw m x w hm ?_)⟩
    · rcases hr with (hr | hr) | hr
      · exact hw.nc r (hmem r hr)
      · cases hk : HoonMap.get s.g.cond r with
        | none => rfl
        | some e => have := hw.ck r e hk; omega
      · exact (hJ r hr).2.2
    · intro hn
      have h1 := (hJ x hn).1
      have h2 := (hJ x hn).2.1
      rcases hx with hx | hx
      · have := hlt x hx; omega
      · omega

/-- **The `roll` of `+coerce-lazy` over the entries.** -/
theorem worker_entsC {N : Nat} {nedF : Need} {less : Cape} {d subj : Noun} (hcn : capeNorm less = true)
    (hfc : FitsCape less d subj) (hfit : fits nedF subj = true) (H : Complete (needToOrd nedF)) : ∀ (es : List (LazyEnt LS)) (s s' : GenSf TM),
    walkEntsS (fun o su => workerSureS nedF o su less) es s = some ((), s') → CoJ N nedF s.g →
    WalkPre N s.g (es.map fun e => ⟨e.o, e.sure, subj, whole⟩) → (∀ e ∈ es, WorkerEntC s e.o e.sure) →
    ∃ L' K KB R, Reform (fun _ => True) (es.map fun e => ⟨e.o, e.sure, subj, whole⟩) L' ∧
      WkC N (fun a => Holds nedF subj a) (fun x => x ∈ flattenNeed nedF) s s' L' K KB R
  | [], s, s', h, _, _, _ => by
    obtain ⟨_, rfl⟩ := pureS_some h
    exact ⟨[], _, _, _, trivial, WkC.zero _ _ _ _⟩
  | e :: rest, s, s', h, hJ, hw, hE => by
    simp only [walkEntsS] at h
    obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
    have hw' : WalkPre N s.g ([(⟨e.o, e.sure, subj, whole⟩ : Req)] ++
        rest.map fun e => ⟨e.o, e.sure, subj, whole⟩) := hw
    obtain ⟨fe, K1, KB1, R1, w1⟩ := worker_entryC hcn hfc hfit H h1 hJ hw'.left (hE e (List.mem_cons_self ..))
    have hw1 : WalkPre N s.g ([(⟨e.o, e.sure, subj, fe⟩ : Req)] ++
        rest.map fun e => ⟨e.o, e.sure, subj, whole⟩) := hw'.congr rfl
    obtain ⟨L2, K2, KB2, R2, hR2, w2⟩ := worker_entsC hcn hfc hfit H rest s1 s' h2 (hJ.nextC w1) (hw1.nextC w1)
      (fun e' he' => (hE e' (List.mem_cons_of_mem _ he')).next w1)
    have hw2 : WalkPre N s.g ([(⟨e.o, e.sure, subj, fe⟩ : Req)] ++ L2) := hw1.congr (by
      rw [regsOf_append, regsOf_append, hR2.regsOf])
    exact ⟨_, _, _, _,
      Reform.cons (q := ⟨e.o, e.sure, subj, whole⟩) (q' := ⟨e.o, e.sure, subj, fe⟩) ⟨rfl, rfl, rfl, trivial⟩ hR2,
      w1.append w2 hw2.apart
        (fun q hq r hr => Nat.lt_of_lt_of_le (hw2.lt r (mem_regsOf_left (mem_regsOf.2 ⟨q, hq, hr⟩))) hw2.re)
        (fun q hq r hr => Nat.lt_of_lt_of_le (hw2.lt r (mem_regsOf_right (mem_regsOf.2 ⟨q, hq, hr⟩))) hw2.re)⟩

/-- **`+coerce-lazy` whole**: the sure part at the block of the `next`, then the entries. -/
theorem worker_walkC {N : Nat} {nedF : Need} {less : Cape} {d subj : Noun} (hcn : capeNorm less = true)
    (hfc : FitsCape less d subj) (hfit : fits nedF subj = true) (H : Complete (needToOrd nedF)) {o : Nat} {laz : Lazy LS} {s s' : GenSf TM}
    (h : workerLazyS nedF less o laz s = some ((), s')) (hJ : CoJ N nedF s.g)
    (hw : WalkPre N s.g (about subj o laz whole)) (h0 : WorkerEntC s o laz.sure)
    (hE : ∀ e ∈ laz.ents, WorkerEntC s e.o e.sure) :
    ∃ L' K KB R, Reform (fun _ => True) (about subj o laz whole) L' ∧
      WkC N (fun a => Holds nedF subj a) (fun x => x ∈ flattenNeed nedF) s s' L' K KB R := by
  unfold workerLazyS at h
  obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
  have hw' : WalkPre N s.g ([(⟨o, laz.sure, subj, whole⟩ : Req)] ++
      laz.ents.map fun e => ⟨e.o, e.sure, subj, whole⟩) := hw
  obtain ⟨fe, K1, KB1, R1, w1⟩ := worker_entryC hcn hfc hfit H h1 hJ hw'.left h0
  have hw1 : WalkPre N s.g ([(⟨o, laz.sure, subj, fe⟩ : Req)] ++
      laz.ents.map fun e => ⟨e.o, e.sure, subj, whole⟩) := hw'.congr rfl
  obtain ⟨L2, K2, KB2, R2, hR2, w2⟩ := worker_entsC hcn hfc hfit H laz.ents s1 s' h2 (hJ.nextC w1) (hw1.nextC w1)
    (fun e' he' => (hE e' he').next w1)
  have hw2 : WalkPre N s.g ([(⟨o, laz.sure, subj, fe⟩ : Req)] ++ L2) := hw1.congr (by
    rw [regsOf_append, regsOf_append, hR2.regsOf])
  exact ⟨_, _, _, _,
    Reform.cons (q := ⟨o, laz.sure, subj, whole⟩) (q' := ⟨o, laz.sure, subj, fe⟩) ⟨rfl, rfl, rfl, trivial⟩ hR2,
    w1.append w2 hw2.apart
      (fun q hq r hr => Nat.lt_of_lt_of_le (hw2.lt r (mem_regsOf_left (mem_regsOf.2 ⟨q, hq, hr⟩))) hw2.re)
      (fun q hq r hr => Nat.lt_of_lt_of_le (hw2.lt r (mem_regsOf_right (mem_regsOf.2 ⟨q, hq, hr⟩))) hw2.re)⟩

end Formalization.SkaModel.RunSpec
