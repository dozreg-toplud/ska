import proofs.Sound.Compile.FinCoBlock
import proofs.Sound.Compile.FinTries
import proofs.Sound.Run.RunCoSoft

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (COERCE) at a compile with an entry of the need at a soft label

`+coerce-lazy` at an entry at a soft label does not retire the label: it records requests at
the call of the label (`+soft-ask`), each read from a register of `ned-final`, and puts MOVES in front of the
block of the bond of the call, each from a register of `ned-final` into a register of the need of the entry.
The run of the state after it, from the store of the parts of the subject by `ned-final` and with no request,
is the run of the state before it under the requests of the need.

* Section 1, `LoopC`, `coerceLoop_soft`: what `sure-loop` leaves at a soft label, by its recursion: the moves
  write the nouns `KB`, and the cut of the recorded nouns is the cut of the subject's part against the need of
  the entry, up to `KB` (`CutRel` of `proofs/Sound/Run/RunMedeSoft.lean`; the loop of the gate of `+mede` is the
  pattern).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. `sure-loop` at a soft label -/

/-- Writes into registers of `D` keep a property that each such write keeps. -/
theorem wr_keeps {P : Regs → Prop} {D : Nat → Prop}
    (hPw : ∀ m d w, P m → D d → P (HoonMap.put m d (some w))) :
    ∀ (KB : List (Nat × Noun)) (m : Regs), (∀ q ∈ KB, D q.1) → P m → P (wr KB m)
  | [], _, _, h => h
  | q :: KB, m, hq, h => by
    show P (wr KB (HoonMap.put m q.1 (some q.2)))
    exact wr_keeps hPw KB _ (fun q' hq' => hq q' (List.mem_cons_of_mem _ hq'))
      (hPw m q.1 q.2 h (hq q (List.mem_cons_self ..)))

/-- **What `sure-loop` of `+coerce-sure` leaves at a soft label**, from the state `s` to `s'`, for the part `v`
of the subject against the part `tgt` of the need of the entry, at the place `(nd, pr)`: the ops `K` (moves) in
front of the block of the bond, which on a store of `P` write the nouns `KB` into registers of `tgt`; the
records `R` at the call, each read from a register of `Src` (the registers of `ned-final`); and the cut
relation: the cut of `v` against `tgt` at the place is that of the recorded nouns, up to `KB`. -/
structure LoopC (cal : List Nat) (sur : NeedOrd) (kk : Sock) (P : Regs → Prop) (Src : Nat → Prop) (tgt : Need)
    (v : Noun) (nd pr : Nat) (sp : SoftPart) (c : SoftCall) (s s' : GenSf TM) (K : List Pole)
    (KB : List (Nat × Noun)) (R : List Rec) : Prop where
  prep : Prep (fun y => if y = sp.o then K else []) s.g s'.g
  re : s'.g.re = s.g.re
  sofp : s'.sofp = s.sofp
  soft : ∀ y, HoonMap.get s'.soft y = if y = sp.o then some { c with req := R ++ c.req } else HoonMap.get s.soft y
  kb : ∀ q ∈ KB, q.1 ∈ flattenNeed tgt
  kreg : ∀ p ∈ K, ∀ r ∈ Opt.poleRegs p, r ∈ flattenNeed tgt ∨ Src r
  ksem : ∀ m, P m → lopS K m = some (wr KB m)
  recs : ∀ z ∈ R, Src z.1 ∧ ∀ r ∈ flattenNeed z.2.1, r ∈ flattenNeed tgt
  cut : ∀ (u : Nat → Nat) (m : Regs), (∀ r, Src r → u r = r) → P m →
    ∃ AR, R.reverse.mapM (takeRec u m) = some AR ∧ (∀ t ∈ AR, ∀ r ∈ flattenNeed t.ned, r ∈ flattenNeed tgt) ∧
      CutRel cal KB (softCut sur kk tgt v nd pr) (cutAll sur kk AR)
  /-- the ops are moves: no call and no `%rtl` -/
  plain : PlainOps K

theorem loopC_nil (cal : List Nat) (sur : NeedOrd) (kk : Sock) (P : Regs → Prop) (Src : Nat → Prop) (v : Noun)
    (nd pr : Nat) (sp : SoftPart) (c : SoftCall) (s : GenSf TM) (hc : HoonMap.get s.soft sp.o = some c) :
    LoopC cal sur kk P Src Need.none v nd pr sp c s s [] [] [] := by
  refine ⟨(Prep.refl s.g).congr (fun y => ?_), rfl, rfl, fun y => ?_, fun q hq => (by cases hq),
    fun p hp => (by cases hp), fun m _ => rfl, fun z hz => (by cases hz),
    fun u m _ _ => ⟨[], rfl, fun t ht => (by cases ht), ⟨rfl, fun m y _ => rfl, fun _ _ _ _ q hq => (by cases hq)⟩⟩, PlainOps.nil⟩
  · by_cases h1 : y = sp.o <;> simp [h1]
  · by_cases h1 : y = sp.o
    · subst h1; rw [ite_eq_left rfl, hc]; simp
    · rw [ite_eq_right h1]

/-- An ask: one record, read from a register that holds the part. -/
theorem loopC_ask (cal : List Nat) (sur : NeedOrd) (kk : Sock) {P : Regs → Prop} {Src : Nat → Prop}
    {l r x nd pr : Nat} {tgt : Need} {v : Noun} {s s' : GenSf TM} {sp : SoftPart} {c : SoftCall}
    (h : softAsk l r tgt x s = some ((), s')) (hd : s.g.drop = false)
    (hp : HoonMap.get s.sofp l = some sp) (hc : HoonMap.get s.soft sp.o = some c)
    (hpl : softRel sp.node sp.pre x = some (nd, pr) ∨ (sp.node ≠ 0 ∧ sp.pre = 0)) (hl : noLax tgt = true)
    (hsrc : Src r) (hv : ∀ m, P m → read r m = some v) :
    LoopC cal sur kk P Src tgt v nd pr sp c s s' [] [] [(r, tgt, nd, pr)] := by
  obtain ⟨p0, nd', pr', c0, hp0, hrel, hc0, rfl⟩ := softAsk_some h hd
  rw [hp] at hp0
  cases hp0
  rw [hc] at hc0
  cases hc0
  have e : nd' = nd ∧ pr' = pr := by
    rcases hpl with hpl | ⟨hn, hp0⟩
    · rw [hpl] at hrel; cases hrel; exact ⟨rfl, rfl⟩
    · rw [hp0, softRel_pre0 hn] at hrel; cases hrel
  obtain ⟨rfl, rfl⟩ := e
  refine ⟨(Prep.refl s.g).congr (fun y => ?_), rfl, rfl, fun y => ?_, fun q hq => (by cases hq),
    fun p hp => (by cases hp), fun m _ => rfl, fun z hz => ?_, fun u m hu hm => ?_, PlainOps.nil⟩
  · by_cases h1 : y = sp.o <;> simp [h1]
  · show HoonMap.get (HoonMap.put s.soft sp.o _) y = _
    rw [HoonMap.get_put]; rfl
  · simp only [List.mem_singleton] at hz; subst hz
    exact ⟨hsrc, fun r hr => hr⟩
  · refine ⟨_, takeRec_one (hu r hsrc) (hv m hm) hl, fun t ht r hr' => ?_, ?_⟩
    · simp only [List.mem_singleton] at ht; subst ht; exact hr'
    · rw [cutAll_rec_one]; exact CutRel.nil cal _

/-- A move of the whole part into the register of a `%this`. -/
theorem loopC_mov (cal : List Nat) (sur : NeedOrd) (kk : Sock) {P : Regs → Prop} {Src : Nat → Prop} {r d : Nat}
    {v : Noun} {nd pr : Nat} {sp : SoftPart} {c : SoftCall} {s s' : GenSf TM}
    (hc : HoonMap.get s.soft sp.o = some c)
    (h : liftS (addOps sp.o [Pole.mov r d]) s = some ((), s')) (hd : s.g.drop = false)
    (hsrc : Src r) (hv : ∀ m, P m → read r m = some v) :
    LoopC cal sur kk P Src (Need.this d) v nd pr sp c s s' [Pole.mov r d] [(d, v)] [] := by
  obtain ⟨g', h', rfl⟩ := liftS_some h
  refine ⟨(prep_addOps _ _ _ _ hd h').congr (fun y => ?_), addOps_re h', rfl, fun y => ?_, fun q hq => ?_,
    fun p hp x hx => ?_, fun m hm => ?_, fun z hz => (by cases hz), fun u m _ _ => ⟨[], rfl,
    fun t ht => (by cases ht), ⟨rfl, fun m y hy => ?_, fun t ht => (by cases ht)⟩⟩,
    PlainOps.cons rfl PlainOps.nil⟩
  · by_cases h1 : y = sp.o <;> simp [h1]
  · by_cases h1 : y = sp.o
    · subst h1; rw [ite_eq_left rfl, hc]; simp
    · rw [ite_eq_right h1]
  · simp only [List.mem_singleton] at hq; subst hq; simp [flattenNeed]
  · simp only [List.mem_singleton] at hp; subst hp
    simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact Or.inr hsrc
    · exact Or.inl (by simp [flattenNeed])
  · show (read r m).bind (fun w => lopS [] (HoonMap.put m d (some w))) = _
    rw [hv m hm]; rfl
  · show HoonMap.get (HoonMap.put (fillOwnC cal [] m) d (some v)) y =
      HoonMap.get (if cal.contains d then HoonMap.put m d (some v) else m) y
    by_cases hy' : y = d
    · subst hy'
      have : cal.contains y = true := List.contains_iff_mem.2 hy
      rw [ite_eq_left this]; rfl
    · rw [HoonMap.get_put, ite_eq_right hy']
      split
      · rw [HoonMap.get_put, ite_eq_right hy']; rfl
      · rfl

/-- **Two loops one after the other** (the halves of a cell), after ops `Kp` in front of the block of the bond
that write the nouns `pre`: what they leave together. -/
theorem loopC_seq {cal : List Nat} {sur : NeedOrd} {kk : Sock} {P : Regs → Prop} {Src : Nat → Prop}
    {p q tgt : Need} {a b v : Noun} {nd pr nd1 pr1 nd2 pr2 : Nat} {sp : SoftPart} {c : SoftCall}
    {s0 s s1 s2 : GenSf TM} {Kp K1 K2 : List Pole} {pre KB1 KB2 : List (Nat × Noun)} {R1 R2 : List Rec}
    (hPw : ∀ m d w, P m → d ∈ flattenNeed tgt → P (HoonMap.put m d (some w)))
    (h0 : Prep (fun y => if y = sp.o then Kp else []) s0.g s.g) (h0re : s.g.re = s0.g.re)
    (h0s : s.soft = s0.soft) (h0p : s.sofp = s0.sofp)
    (hKp : ∀ m, P m → lopS Kp m = some (wr pre m)) (hKpl : PlainOps Kp)
    (hKpr : ∀ p' ∈ Kp, ∀ r ∈ Opt.poleRegs p', r ∈ flattenNeed tgt ∨ Src r)
    (L1 : LoopC cal sur kk P Src p a nd1 pr1 sp c s s1 K1 KB1 R1)
    (L2 : LoopC cal sur kk P Src q b nd2 pr2 sp { c with req := R1 ++ c.req } s1 s2 K2 KB2 R2)
    (hpq : ∀ r ∈ flattenNeed p, r ∈ flattenNeed tgt) (hqq : ∀ r ∈ flattenNeed q, r ∈ flattenNeed tgt)
    (hpp : ∀ x ∈ pre, x.1 ∈ flattenNeed tgt)
    (hcut : ∀ AR1 AR2, (∀ t ∈ AR1, ∀ r ∈ flattenNeed t.ned, r ∈ flattenNeed p) →
      (∀ t ∈ AR2, ∀ r ∈ flattenNeed t.ned, r ∈ flattenNeed q) →
      CutRel cal KB1 (softCut sur kk p a nd1 pr1) (cutAll sur kk AR1) →
      CutRel cal KB2 (softCut sur kk q b nd2 pr2) (cutAll sur kk AR2) →
      CutRel cal (KB2 ++ KB1 ++ pre) (softCut sur kk tgt v nd pr) (cutAll sur kk (AR1 ++ AR2))) :
    LoopC cal sur kk P Src tgt v nd pr sp c s0 s2 (K2 ++ K1 ++ Kp) (KB2 ++ KB1 ++ pre) (R2 ++ R1) := by
  refine ⟨((h0.trans L1.prep).trans L2.prep).congr (fun y => ?_), by rw [L2.re, L1.re, h0re],
    by rw [L2.sofp, L1.sofp, h0p], fun y => ?_, fun x hx => ?_, fun p' hp' r hr => ?_, fun m hm => ?_,
    fun z hz => ?_, fun u m hu hm => ?_, (L2.plain.append L1.plain).append hKpl⟩
  · by_cases h1 : y = sp.o <;> simp [h1]
  · rw [L2.soft, L1.soft]
    by_cases h1 : y = sp.o
    · rw [ite_eq_left h1, ite_eq_left h1, softCall_req_req]
    · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h1, h0s]
  · rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · exact hqq _ (L2.kb x hx)
      · exact hpq _ (L1.kb x hx)
    · exact hpp x hx
  · rcases List.mem_append.1 hp' with hp' | hp'
    · rcases List.mem_append.1 hp' with hp' | hp'
      · exact (L2.kreg p' hp' r hr).imp (hqq r) id
      · exact (L1.kreg p' hp' r hr).imp (hpq r) id
    · exact hKpr p' hp' r hr
  · have hm2 : P (wr KB2 m) := wr_keeps hPw KB2 m (fun x hx => hqq _ (L2.kb x hx)) hm
    have hm1 : P (wr KB1 (wr KB2 m)) := wr_keeps hPw KB1 _ (fun x hx => hpq _ (L1.kb x hx)) hm2
    rw [lopS_append, lopS_append, L2.ksem m hm]
    simp only [Option.bind_some]
    rw [L1.ksem _ hm2]
    simp only [Option.bind_some]
    rw [hKp _ hm1, wr_append, wr_append]
  · rcases List.mem_append.1 hz with hz | hz
    · exact ⟨(L2.recs z hz).1, fun r hr' => hqq _ ((L2.recs z hz).2 r hr')⟩
    · exact ⟨(L1.recs z hz).1, fun r hr' => hpq _ ((L1.recs z hz).2 r hr')⟩
  · obtain ⟨AR1, e1, r1, c1⟩ := L1.cut u m hu hm
    obtain ⟨AR2, e2, r2, c2⟩ := L2.cut u m hu hm
    refine ⟨AR1 ++ AR2, ?_, fun t ht r hr => ?_, hcut AR1 AR2 r1 r2 c1 c2⟩
    · rw [List.reverse_append, mapM_append_opt, e1, e2]; rfl
    · rcases List.mem_append.1 ht with ht | ht
      · exact hpq _ (r1 t ht r hr)
      · exact hqq _ (r2 t ht r hr)

/-- **`sure-loop` of `+coerce-sure` at a soft label**: what it leaves (`LoopC`), for a part
`nd` of `ned-final` that the part `v` of the subject fits and whose registers hold the parts of `v` on the
stores of `P`, from the place `(ndn, pr)` of the axis `x` of the subject. -/
theorem coerceLoop_soft (cal : List Nat) (sur : NeedOrd) (kk : Sock) {P : Regs → Prop} {Src : Nat → Prop}
    {l : Nat} {sp : SoftPart} :
    ∀ (nd : Need) (up : Option (Nat × Nat × Nat)) (x : Nat) (tgt : Need) (v : Noun) (ndn pr : Nat)
      (s s' : GenSf TM) (c : SoftCall),
    sureLoopS l sp.o (some sp) up x nd tgt s = some ((), s') → s.g.drop = false →
    HoonMap.get s.sofp l = some sp → HoonMap.get s.soft sp.o = some c → 1 ≤ x →
    (softRel sp.node sp.pre x = some (ndn, pr) ∨ (sp.node ≠ 0 ∧ sp.pre = 0)) →
    (up = Option.none ∨ usesUp nd tgt = false) → noLax tgt = true → (flattenNeed tgt).Nodup →
    (∀ m d w, P m → d ∈ flattenNeed tgt → P (HoonMap.put m d (some w))) →
    fits nd v = true → (∀ m, P m → Holds nd v m) → (∀ r ∈ flattenNeed nd, Src r) →
    ∃ K KB R, LoopC cal sur kk P Src tgt v ndn pr sp c s s' K KB R
  | Need.none, up, x, tgt, v, ndn, pr, s, s', c, h, hd, hp, hc, hx, hpl, hu, hl, hnd, hPw, hfit, hH, hS => by
    simp only [sureLoopS] at h
    obtain ⟨rfl, rfl, _⟩ := none_T h (hu.imp (fun e => e) usesUp_none)
    exact ⟨_, _, _, loopC_nil cal sur kk P Src v ndn pr sp c _ hc⟩
  | Need.lax _ _ _ _, up, x, tgt, v, ndn, pr, s, s', c, h, hd, hp, hc, hx, hpl, hu, hl, hnd, hPw, hfit, hH, hS => by
    simp only [sureLoopS] at h
    exact (crashS_ne h).elim
  | Need.this r, up, x, tgt, v, ndn, pr, s, s', c, h, hd, hp, hc, hx, hpl, hu, hl, hnd, hPw, hfit, hH, hS => by
    simp only [sureLoopS] at h
    exact ⟨_, _, _, loopC_ask cal sur kk h hd hp hc hpl hl (hS r (by simp [flattenNeed]))
      (fun m hm => read_of_get (hH m hm))⟩
  | Need.pair p q, up, x, tgt, Noun.atom n, ndn, pr, s, s', c, h, hd, hp, hc, hx, hpl, hu, hl, hnd, hPw, hfit,
      hH, hS => by simp [fits] at hfit
  | Need.both r p q, up, x, tgt, Noun.atom n, ndn, pr, s, s', c, h, hd, hp, hc, hx, hpl, hu, hl, hnd, hPw, hfit,
      hH, hS => by simp [fits] at hfit
  | Need.pair p q, up, x, tgt, Noun.cell a b, ndn, pr, s, s', c, h, hd, hp, hc, hx, hpl, hu, hl, hnd, hPw, hfit,
      hH, hS => by
    cases tgt with
    | none =>
      simp only [sureLoopS] at h
      obtain ⟨_, rfl⟩ := pureS_some h
      exact ⟨_, _, _, loopC_nil cal sur kk P Src _ ndn pr sp c _ hc⟩
    | this d =>
      simp only [sureLoopS] at h
      have := (none_T h (hu.imp (fun e => e) (fun e => by simp [usesUp] at e))).1
      cases this
    | both d th tt =>
      simp only [sureLoopS] at h
      have := (none_T h (hu.imp (fun e => e) (fun e => by simp [usesUp] at e))).1
      cases this
    | lax g r th tt => simp [noLax] at hl
    | pair tp tq =>
      simp only [sureLoopS] at h
      obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
      have e2 : xDown (some sp) x 2 = 2 * x + 0 := pegF_two x hx
      have e3 : xDown (some sp) x 3 = 2 * x + 1 := pegF_three x hx
      rw [e2] at h1
      rw [e3] at h2
      have hnd' : (flattenNeed tp ++ flattenNeed tq).Nodup := hnd
      obtain ⟨nd1, nh1, hdj⟩ := List.nodup_append.1 hnd'
      have hl' : noLax tp = true ∧ noLax tq = true := by simpa [noLax] using hl
      have hf' : fits p a = true ∧ fits q b = true := by simpa [fits] using hfit
      have huu : up = Option.none ∨ (usesUp p tp = false ∧ usesUp q tq = false) :=
        hu.imp (fun e => e) (fun e => by simpa [usesUp] using e)
      obtain ⟨K1, KB1, R1, L1⟩ := coerceLoop_soft cal sur kk p (upDownS up 2) (2 * x + 0) tp a
        (descend (ndn, pr) 0).1 (descend (ndn, pr) 0).2 s s1 c h1 hd hp hc (by omega)
        (place_step hx hpl (by omega)) (huu.imp (fun e => by rw [e]; rfl) (fun e => e.1)) hl'.1 nd1
        (fun m d w hm hd' => hPw m d w hm (List.mem_append.2 (Or.inl hd'))) hf'.1 (fun m hm => (hH m hm).1)
        (fun r hr => hS r (by simp [flattenNeed, hr]))
      have hd1 : s1.g.drop = false := by have := congrArg Gen.drop L1.prep.rest; rw [this]; exact hd
      have hc1 : HoonMap.get s1.soft sp.o = some { c with req := R1 ++ c.req } := by rw [L1.soft, ite_eq_left rfl]
      obtain ⟨K2, KB2, R2, L2⟩ := coerceLoop_soft cal sur kk q (upDownS up 3) (2 * x + 1) tq b
        (descend (ndn, pr) 1).1 (descend (ndn, pr) 1).2 s1 s' _ h2 hd1 (by rw [L1.sofp]; exact hp) hc1 (by omega)
        (place_step hx hpl (by omega)) (huu.imp (fun e => by rw [e]; rfl) (fun e => e.2)) hl'.2 nh1
        (fun m d w hm hd' => hPw m d w hm (List.mem_append.2 (Or.inr hd'))) hf'.2 (fun m hm => (hH m hm).2)
        (fun r hr => hS r (by simp [flattenNeed, hr]))
      refine ⟨K2 ++ K1 ++ [], KB2 ++ KB1 ++ [], R2 ++ R1, loopC_seq hPw ((Prep.refl s.g).congr (fun y => ?_)) rfl
        rfl rfl (fun m _ => rfl) PlainOps.nil (fun p' hp' => (by cases hp')) L1 L2
        (fun r hr => List.mem_append.2 (Or.inl hr)) (fun r hr => List.mem_append.2 (Or.inr hr))
        (fun x hx => by cases hx) (fun AR1 AR2 r1 r2 c1 c2 => ?_)⟩
      · by_cases h1 : y = sp.o <;> simp [h1]
      · refine cutRel_cell (np := (ndn, pr)) (pre := []) _ ?_ (fun r h1 h2 => hdj r h1 r h2 rfl) (fun _ => False)
          (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => by cases h) (fun _ _ _ _ h => h.elim)
          L1.kb L2.kb r1 r2 c1 c2
        obtain ⟨e0, e1⟩ := descend_halves (ndn, pr)
        rw [e0, e1]
        rfl
  | Need.both r p q, up, x, tgt, Noun.cell a b, ndn, pr, s, s', c, h, hd, hp, hc, hx, hpl, hu, hl, hnd, hPw,
      hfit, hH, hS => by
    have hsr : Src r := hS r (by simp [flattenNeed])
    have hvr : ∀ m, P m → read r m = some (Noun.cell a b) := fun m hm => read_of_get (hH m hm).1
    have hf' : fits p a = true ∧ fits q b = true := by simpa [fits] using hfit
    have e2 : xDown (some sp) x 2 = 2 * x + 0 := pegF_two x hx
    have e3 : xDown (some sp) x 3 = 2 * x + 1 := pegF_three x hx
    cases tgt with
    | none =>
      simp only [sureLoopS] at h
      obtain ⟨_, rfl⟩ := pureS_some h
      exact ⟨_, _, _, loopC_nil cal sur kk P Src _ ndn pr sp c _ hc⟩
    | lax g d th tt => simp [noLax] at hl
    | this d =>
      simp only [sureLoopS] at h
      by_cases hrd : r = d
      · rw [ite_eq_left hrd] at h; exact (crashS_ne h).elim
      · rw [ite_eq_right hrd] at h
        exact ⟨_, _, _, loopC_mov cal sur kk hc h hd hsr hvr⟩
    | pair tp tq =>
      simp only [sureLoopS] at h
      by_cases haw : askWhole (some sp) p q tp tq = true
      · rw [ite_eq_left haw] at h
        exact ⟨_, _, _, loopC_ask cal sur kk h hd hp hc hpl hl hsr hvr⟩
      rw [ite_eq_right haw] at h
      obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
      rw [e2] at h1
      rw [e3] at h2
      have haw' : usesUp p tp = false ∧ usesUp q tq = false := by simpa [askWhole] using haw
      have hnd' : (flattenNeed tp ++ flattenNeed tq).Nodup := hnd
      obtain ⟨nd1, nh1, hdj⟩ := List.nodup_append.1 hnd'
      have hl' : noLax tp = true ∧ noLax tq = true := by simpa [noLax] using hl
      obtain ⟨K1, KB1, R1, L1⟩ := coerceLoop_soft cal sur kk p (some (r, 2, x)) (2 * x + 0) tp a
        (descend (ndn, pr) 0).1 (descend (ndn, pr) 0).2 s s1 c h1 hd hp hc (by omega)
        (place_step hx hpl (by omega)) (Or.inr haw'.1) hl'.1 nd1
        (fun m d w hm hd' => hPw m d w hm (List.mem_append.2 (Or.inl hd'))) hf'.1 (fun m hm => (hH m hm).2.1)
        (fun y hy => hS y (by simp [flattenNeed, hy]))
      have hd1 : s1.g.drop = false := by have := congrArg Gen.drop L1.prep.rest; rw [this]; exact hd
      have hc1 : HoonMap.get s1.soft sp.o = some { c with req := R1 ++ c.req } := by rw [L1.soft, ite_eq_left rfl]
      obtain ⟨K2, KB2, R2, L2⟩ := coerceLoop_soft cal sur kk q (some (r, 3, x)) (2 * x + 1) tq b
        (descend (ndn, pr) 1).1 (descend (ndn, pr) 1).2 s1 s' _ h2 hd1 (by rw [L1.sofp]; exact hp) hc1 (by omega)
        (place_step hx hpl (by omega)) (Or.inr haw'.2) hl'.2 nh1
        (fun m d w hm hd' => hPw m d w hm (List.mem_append.2 (Or.inr hd'))) hf'.2 (fun m hm => (hH m hm).2.2)
        (fun y hy => hS y (by simp [flattenNeed, hy]))
      refine ⟨K2 ++ K1 ++ [], KB2 ++ KB1 ++ [], R2 ++ R1, loopC_seq hPw ((Prep.refl s.g).congr (fun y => ?_)) rfl
        rfl rfl (fun m _ => rfl) PlainOps.nil (fun p' hp' => (by cases hp')) L1 L2
        (fun r hr => List.mem_append.2 (Or.inl hr)) (fun r hr => List.mem_append.2 (Or.inr hr))
        (fun x hx => by cases hx) (fun AR1 AR2 r1 r2 c1 c2 => ?_)⟩
      · by_cases h1 : y = sp.o <;> simp [h1]
      · refine cutRel_cell (np := (ndn, pr)) (pre := []) _ ?_ (fun r h1 h2 => hdj r h1 r h2 rfl) (fun _ => False)
          (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => by cases h) (fun _ _ _ _ h => h.elim)
          L1.kb L2.kb r1 r2 c1 c2
        obtain ⟨e0, e1⟩ := descend_halves (ndn, pr)
        rw [e0, e1]
        rfl
    | both d th tt =>
      simp only [sureLoopS] at h
      by_cases hrd : r = d
      · rw [ite_eq_left hrd] at h; exact (crashS_ne h).elim
      rw [ite_eq_right hrd] at h
      by_cases haw : askWhole (some sp) p q th tt = true
      · rw [ite_eq_left haw] at h
        exact ⟨_, _, _, loopC_ask cal sur kk h hd hp hc hpl hl hsr hvr⟩
      rw [ite_eq_right haw] at h
      obtain ⟨u0, s0, h0, h⟩ := bindS_some h
      obtain ⟨g0, h0', rfl⟩ := liftS_some h0
      have hp0 := prep_addOps _ _ _ _ hd h0'
      obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
      rw [e2] at h1
      rw [e3] at h2
      have haw' : usesUp p th = false ∧ usesUp q tt = false := by simpa [askWhole] using haw
      have hnd0 : (d :: (flattenNeed th ++ flattenNeed tt)).Nodup := hnd
      obtain ⟨hdn, hnd'⟩ := List.nodup_cons.1 hnd0
      obtain ⟨nd1, nh1, hdj⟩ := List.nodup_append.1 hnd'
      have hl' : noLax th = true ∧ noLax tt = true := by simpa [noLax] using hl
      have hd0 : g0.drop = false := by have := congrArg Gen.drop hp0.rest; rw [this]; exact hd
      obtain ⟨K1, KB1, R1, L1⟩ := coerceLoop_soft cal sur kk p (some (r, 2, x)) (2 * x + 0) th a
        (descend (ndn, pr) 0).1 (descend (ndn, pr) 0).2 ⟨g0, s.soft, s.sofp⟩ s1 c h1 hd0 hp hc (by omega)
        (place_step hx hpl (by omega)) (Or.inr haw'.1) hl'.1 nd1
        (fun m d' w hm hd' => hPw m d' w hm (List.mem_cons_of_mem _ (List.mem_append.2 (Or.inl hd')))) hf'.1
        (fun m hm => (hH m hm).2.1) (fun y hy => hS y (by simp [flattenNeed, hy]))
      have hd1 : s1.g.drop = false := by have := congrArg Gen.drop L1.prep.rest; rw [this]; exact hd0
      have hc1 : HoonMap.get s1.soft sp.o = some { c with req := R1 ++ c.req } := by rw [L1.soft, ite_eq_left rfl]
      obtain ⟨K2, KB2, R2, L2⟩ := coerceLoop_soft cal sur kk q (some (r, 3, x)) (2 * x + 1) tt b
        (descend (ndn, pr) 1).1 (descend (ndn, pr) 1).2 s1 s' _ h2 hd1 (by rw [L1.sofp]; exact hp) hc1 (by omega)
        (place_step hx hpl (by omega)) (Or.inr haw'.2) hl'.2 nh1
        (fun m d' w hm hd' => hPw m d' w hm (List.mem_cons_of_mem _ (List.mem_append.2 (Or.inr hd')))) hf'.2
        (fun m hm => (hH m hm).2.2) (fun y hy => hS y (by simp [flattenNeed, hy]))
      refine ⟨K2 ++ K1 ++ [Pole.mov r d], KB2 ++ KB1 ++ [(d, Noun.cell a b)], R2 ++ R1,
        loopC_seq (s0 := s) (s := ⟨g0, s.soft, s.sofp⟩) hPw (hp0.congr (fun y => ?_)) (addOps_re h0') rfl rfl
        (fun m hm => ?_) (PlainOps.cons rfl PlainOps.nil) (fun p' hp' y hy => ?_) L1 L2
        (fun y hy => List.mem_cons_of_mem _ (List.mem_append.2 (Or.inl hy)))
        (fun y hy => List.mem_cons_of_mem _ (List.mem_append.2 (Or.inr hy)))
        (fun y hy => by simp only [List.mem_singleton] at hy; subst hy; exact List.mem_cons_self ..)
        (fun AR1 AR2 r1 r2 c1 c2 => ?_)⟩
      · by_cases h1 : y = sp.o <;> simp [h1]
      · show (read r m).bind (fun w => lopS [] (HoonMap.put m d (some w))) = _
        rw [hvr m hm]; rfl
      · simp only [List.mem_singleton] at hp'; subst hp'
        simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact Or.inr hsr
        · exact Or.inl (List.mem_cons_self ..)
      · refine cutRel_cell (np := (ndn, pr)) (pre := [(d, Noun.cell a b)]) _ ?_ (fun r h1 h2 => hdj r h1 r h2 rfl)
          (· = d)
          (fun y hy hy' => hdn (by rw [← hy]; exact List.mem_append.2 (Or.inl hy')))
          (fun y hy hy' => hdn (by rw [← hy]; exact List.mem_append.2 (Or.inr hy')))
          (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; rfl) (fun m m' y hy hyr => ?_)
          L1.kb L2.kb r1 r2 c1 c2
        · obtain ⟨e0, e1⟩ := descend_halves (ndn, pr)
          rw [e0, e1]
          rfl
        · subst hyr
          have : cal.contains y = true := List.contains_iff_mem.2 hy
          show HoonMap.get (HoonMap.put m y (some (Noun.cell a b))) y =
            HoonMap.get (if cal.contains y then HoonMap.put m' y (some (Noun.cell a b)) else m') y
          rw [ite_eq_left this, HoonMap.get_put, HoonMap.get_put, ite_eq_left rfl, ite_eq_left rfl]

/-! ## 2. The gate at an entry at a soft label -/

theorem slot_atom_none {a : Nat} (ha : 2 ≤ a) (n : Nat) : slot? a (Noun.atom n) = none := by
  rw [slot_capmas ha]
  rcases cap_cases a ha with e | e
  · rw [e, zslot_two]; rfl
  · rw [e, zslot_three]; rfl

/-- Against a cell, `+cons-need` of two needs is cut as their pair. -/
theorem softCut_consNeed (sur : NeedOrd) (k : Sock) (p q : Need) (a b : Noun) (nd pr : Nat) :
    softCut sur k (consNeed p q) (Noun.cell a b) nd pr = softCut sur k (Need.pair p q) (Noun.cell a b) nd pr := by
  unfold consNeed
  split
  · rename_i h; rw [h.1, h.2]; rfl
  · rfl

/-- **One look of `+lax-open` on a need with no `%lax` keeps the cut of a noun that has the look**: the need is
rebuilt by `+cons-need` along the look, and the noun is a cell wherever the look goes through. -/
theorem laxOpenPath_cut (sur : NeedOrd) (k : Sock) (ned tgt : Need) (axe : Nat) (lop : List Pole)
    (hn : noLax tgt = true) :
    ∀ (v : Noun) (nd pr : Nat), (slot? axe v).isSome = true →
      softCut sur k (laxOpenPath ned tgt axe lop).1 v nd pr = softCut sur k tgt v nd pr := by
  fun_induction laxOpenPath ned tgt axe lop with
  | case1 => intro v nd pr _; rfl
  | case2 => simp [noLax] at hn
  | case3 => simp [noLax] at hn
  | case4 => intro v nd pr _; rfl
  | case5 p q tp tq axe lop h1 h2 kl ih =>
    intro v nd pr hs
    simp only [noLax, Bool.and_eq_true] at hn
    have ha : 2 ≤ axe := by omega
    cases v with
    | atom n => rw [slot_atom_none ha] at hs; cases hs
    | cell a b =>
      rw [slot_cell_cap ha, ite_eq_left h2] at hs
      show softCut sur k (consNeed kl.1 tq) (Noun.cell a b) nd pr = _
      rw [softCut_consNeed]
      simp only [softCut]
      rw [ih hn.1 a _ _ hs]
  | case6 p q tp tq axe lop h1 h2 kl ih =>
    intro v nd pr hs
    simp only [noLax, Bool.and_eq_true] at hn
    have ha : 2 ≤ axe := by omega
    cases v with
    | atom n => rw [slot_atom_none ha] at hs; cases hs
    | cell a b =>
      rw [slot_cell_cap ha, ite_eq_right h2] at hs
      show softCut sur k (consNeed tp kl.1) (Noun.cell a b) nd pr = _
      rw [softCut_consNeed]
      simp only [softCut]
      rw [ih hn.2 b _ _ hs]
  | case7 => intro v nd pr _; rfl

theorem laxOpenFold_cut (sur : NeedOrd) (k : Sock) (ned : Need) (v : Noun) (nd pr : Nat) :
    ∀ (lok : List Nat) (acc : Need × List Pole), noLax acc.1 = true → (∀ a ∈ lok, (slot? a v).isSome = true) →
    softCut sur k (lok.foldl (fun acc axe => laxOpenPath ned acc.1 axe acc.2) acc).1 v nd pr =
      softCut sur k acc.1 v nd pr
  | [], _, _, _ => rfl
  | a :: l, acc, h, hs => by
    rw [List.foldl_cons]
    obtain ⟨h1, _⟩ := laxOpenPath_noLax ned acc.1 a acc.2 h
    rw [laxOpenFold_cut sur k ned v nd pr l _ h1 (fun x hx => hs x (List.mem_cons_of_mem _ hx))]
    exact laxOpenPath_cut sur k ned acc.1 a acc.2 h v nd pr (hs a (List.mem_cons_self ..))

/-- **`+lax-open` of a need with no `%lax` keeps the cut** of a noun that has every look. -/
theorem laxOpen_cut (sur : NeedOrd) (k : Sock) (ned tgt : Need) (lok : List Nat) (v : Noun) (nd pr : Nat)
    (hn : noLax tgt = true) (hs : ∀ a ∈ lok, (slot? a v).isSome = true) :
    softCut sur k (laxOpen ned tgt lok).1 v nd pr = softCut sur k tgt v nd pr :=
  laxOpenFold_cut sur k ned v nd pr lok (tgt, []) hn hs

/-- **What the gate of `+coerce-lazy` leaves at an entry at a soft label**: as `LoopC`, for the noun of the
request at the label (`T`, with the looks of the entry) and registers of `D`. -/
structure GateC (cal : List Nat) (sur : NeedOrd) (kk : Sock) (P : Regs → Prop) (Src : Nat → Prop) (T : Taken)
    (sp : SoftPart) (c : SoftCall) (s s' : GenSf TM) (K : List Pole) (KB : List (Nat × Noun)) (R : List Rec)
    (D : Nat → Prop) : Prop where
  prep : Prep (fun y => if y = sp.o then K else []) s.g s'.g
  sofp : s'.sofp = s.sofp
  soft : ∀ y, HoonMap.get s'.soft y = if y = sp.o then some { c with req := R ++ c.req } else HoonMap.get s.soft y
  kb : ∀ q ∈ KB, D q.1
  kreg : ∀ p ∈ K, ∀ r ∈ Opt.poleRegs p, D r ∨ Src r
  ksem : ∀ m, P m → lopS K m = some (wr KB m)
  recs : ∀ z ∈ R, Src z.1 ∧ ∀ r ∈ flattenNeed z.2.1, D r
  cut : ∀ (u : Nat → Nat) (m : Regs), (∀ r, Src r → u r = r) → P m →
    ∃ AR, R.reverse.mapM (takeRec u m) = some AR ∧ (∀ t ∈ AR, ∀ r ∈ flattenNeed t.ned, D r) ∧
      CutRel cal KB (cutOne sur kk T) (cutAll sur kk AR)
  /-- the ops are moves: no call and no `%rtl` -/
  plain : PlainOps K

/-- **The end of `+coerce-sure` at a soft label**: the conses go in front of the head block of the call of the
label, and the need handed back is the one given, with no cons. -/
theorem coerceKon_soft {sp : SoftPart} {top bot : Need} {kon : List Pole} {s s' : GenSf TM} {r : Need × List Pole}
    {c : SoftCall} (h : coerceKon (some sp) top bot kon s = some (r, s')) (hd : s.g.drop = false)
    (hc : HoonMap.get s.soft sp.o = some c) :
    r = (top, []) ∧ Prep (at1 c.head kon) s.g s'.g ∧ s'.soft = s.soft ∧ s'.sofp = s.sofp ∧ s'.g.re = s.g.re := by
  unfold coerceKon at h
  obtain ⟨s0, s1, h0, h⟩ := bindS_some h
  have e0 : some (s, s) = some (s0, s1) := h0
  cases e0
  by_cases hk : kon.isEmpty = true
  · rw [ite_eq_left (by rw [hk]; rfl)] at h
    have e := pureS_some h
    have ek : kon = [] := List.isEmpty_iff.1 hk
    rw [ek, e.2]
    exact ⟨e.1, (Prep.refl s.g).congr (fun y => (at1_nil c.head y).symm), rfl, rfl, rfl⟩
  · rw [ite_eq_right (by rw [hd, Bool.or_false]; exact hk)] at h
    obtain ⟨hdv, s2, h1, h⟩ := bindS_some h
    have h1' : (HoonMap.get s.soft sp.o).map (fun c => (c.head, s)) = some (hdv, s2) := h1
    rw [hc] at h1'
    cases h1'
    obtain ⟨u, s3, h2, h⟩ := bindS_some h
    have e := pureS_some h
    obtain ⟨g', h2', e3⟩ := liftS_some h2
    rw [e.2, e3]
    exact ⟨e.1, prep_addOps _ _ _ _ hd h2', rfl, rfl, addOps_re h2'⟩

/-- **The gate of `+coerce-lazy` at an entry at a soft label** (`+coerce-sure`), for a subject
that a sock with a normalized cape fits and that `ned-final` fits.  `+whole-pre` conses (`kon`, from the state
`ga` to `gb`) what the need of the entry wants whole and `ned-final` has in parts alone, and the loop runs on
the need `bot` with the consed registers: `GateC` for the request of the entry about the subject, on stores
where the registers of `bot` hold its parts, the records and the moves reading registers of `bot`.  The conses
go in front of the head block of the call of the label.  The looks that `+coerce-sure` drops cannot fail
(`coerceLok_looks`), `+lax-open` keeps the cut (`laxOpen_cut`), the registers that `+sure-require-look` makes
for the looks keep it (`lookFold_cut`), and `sure-loop` leaves the rest (`coerceLoop_soft`). -/
theorem coerceGate_soft (cal : List Nat) (sur0 : NeedOrd) (kk : Sock) {nedF : Need} {less : Cape} {d subj : Noun}
    {o : Nat} {su : Sure LS} {s s' : GenSf TM} {sp : SoftPart} {c : SoftCall} {r : Need × List Pole}
    (h : coerceLazyS nedF o su less s = some (r, s'))
    (hd : s.g.drop = false) (hp : HoonMap.get s.sofp o = some sp) (hc : HoonMap.get s.soft sp.o = some c)
    (hcn : capeNorm less = true) (hfc : FitsCape less d subj) (hfit : fits nedF subj = true)
    (hnl : noLax su.ned = true) (hnd : (flattenNeed su.ned).Nodup) (hlt : ∀ x ∈ flattenNeed su.ned, x < s.g.re)
    (hcal : ∀ r ∈ cal, r < s.g.re)
    (hnF : ∀ x ∈ flattenNeed nedF, x < s.g.re ∧ x ∉ flattenNeed su.ned) :
    ∃ (bot : Need) (kon : List Pole) (ga gb : Gen TM) (s4 : GenSf TM) (K : List Pole) (KB : List (Nat × Noun))
      (R : List Rec),
      r = (nedF, []) ∧ KonSem ga gb nedF bot kon ∧ s.g.re ≤ ga.re ∧ gb.re = s4.g.re ∧
      GateC cal sur0 kk (fun m => Holds nedF subj m ∧ Holds bot subj m) (· ∈ flattenNeed bot)
        ⟨subj, su.ned, HoonSet.toList su.lok, sp.node, sp.pre⟩ sp c s s4 K KB R
        (fun x => x ∈ flattenNeed su.ned ∨ (s.g.re ≤ x ∧ x < ga.re)) ∧
      Prep (at1 c.head kon) s4.g s'.g ∧ s'.soft = s4.soft ∧ s'.sofp = s4.sofp ∧ s'.g.re = s4.g.re := by
  obtain ⟨lok, opn, pre, tgt, lop, g1, s2, bot, kon, g3, s4, hsane, hlok, hop, hsrl, hsoftc, hadd, hwp, hloop,
    hkon⟩ := coerceLazyS_parts h
  simp only [hp] at hadd hloop hkon
  have hl := hsoftc (by rw [hp]; rfl)
  obtain ⟨hpre0, hlop0⟩ := List.append_eq_nil_iff.1 hl
  subst hpre0
  subst hlop0
  rw [List.nil_append] at hadd
  have hsb : (flattenNeed opn).Sublist (flattenNeed su.ned) := by
    have := laxOpen_sub nedF su.ned (looks lok)
    rw [hop] at this; exact this
  have hnlo : noLax opn = true := by
    have := (laxOpen_noLax nedF su.ned (looks lok) hnl).1
    rw [hop] at this; exact this
  obtain ⟨hg, hre, hndT, hregT, _⟩ :=
    sureRequireLook_sem ⟨opn, lok⟩ s.g g1 tgt [] hsrl (hnd.sublist hsb) (fun x hx => hlt x (hsb.subset hx))
  have hnlT := (sureRequireLook_noLax hsrl hnlo).1
  have hlk := softSane_look hp (hsane sp hp)
  have hkeep : ∀ a ∈ looks lok, LookOK sp.node sp.pre a := fun a ha => by
    have hm := (lokFold_mem less nedF (looks su.lok) HoonSet.empty lok
      (by rw [← coerceLok_eq]; exact hlok)).1 a ((mem_looks a lok).1 ha)
    rcases hm with hm | hm
    · rw [toList_empty] at hm; cases hm
    · exact softLook_ok hlk a ((mem_looks a su.lok).1 hm)
  -- the cut of the request of the entry is the cut against the need that the loop is given
  have hlooks := coerceLok_looks hlok d subj hcn hfc hfit
  have hcut3 := (lookFold_cut cal sur0 kk (looks lok) opn [] s.g g1 tgt
    (by rw [← sureRequireLook_eq (⟨opn, lok⟩ : Sure LS)]; exact hsrl) hcal subj sp.node sp.pre hkeep).1
  rw [all_looks] at hcut3
  have hcutA : CutR cal (cutOne sur0 kk ⟨subj, su.ned, HoonSet.toList su.lok, sp.node, sp.pre⟩)
      (softCut sur0 kk tgt subj sp.node sp.pre) := by
    show CutR cal (if (HoonSet.toList su.lok).all (fun a => (slot? a subj).isSome) then
      softCut sur0 kk su.ned subj sp.node sp.pre else Option.none) _
    rw [hlooks]
    by_cases hall : (HoonSet.toList lok).all (fun a => (slot? a subj).isSome) = true
    · rw [ite_eq_left hall] at hcut3 ⊢
      have e := laxOpen_cut sur0 kk nedF su.ned (looks lok) subj sp.node sp.pre hnl (fun a ha =>
        List.all_eq_true.1 hall a ((mem_looks a lok).1 ha))
      rw [hop] at e
      rw [← e]; exact hcut3
    · rw [ite_eq_right hall] at hcut3 ⊢; exact hcut3
  -- no op in front of the block of the bond
  obtain ⟨g4, h4', e2⟩ := liftS_some hadd
  rw [e2] at hwp hloop
  have hd1 : g1.drop = false := by rw [hg]; exact hd
  have hp4 := prep_addOps _ _ _ _ hd1 h4'
  have hd4 : g4.drop = false := by have := congrArg Gen.drop hp4.rest; rw [this]; exact hd1
  have hre4 : g4.re = g1.re := addOps_re h4'
  -- the conses of `+whole-pre`
  have hlt4 : ∀ x ∈ flattenNeed nedF, x < g4.re := fun x hx => by have := (hnF x hx).1; omega
  obtain ⟨ops, ek, KS⟩ := wholePre_sem nedF tgt [] g4 g3 bot kon hwp hlt4
  rw [List.nil_append] at ek
  subst ek
  obtain ⟨n3, hn3⟩ := KS.gen
  have hre3 := KS.re_le
  have hd3 : g3.drop = false := by rw [hn3]; exact hd4
  have pK : Prep (fun _ => []) g4 g3 := by
    have h3 : g4.re ≤ n3 := by rw [hn3] at hre3; exact hre3
    rw [hn3]; exact Prep.re g4 n3 h3
  -- the place at the axis 1
  obtain ⟨np, hnp, hcutnp⟩ : ∃ np : Nat × Nat,
      (softRel sp.node sp.pre 1 = some np ∨ (sp.node ≠ 0 ∧ sp.pre = 0)) ∧
      softCut sur0 kk tgt subj np.1 np.2 = softCut sur0 kk tgt subj sp.node sp.pre := by
    by_cases hn : sp.node = 0
    · refine ⟨(0, 1), Or.inl (by unfold softRel; rw [ite_eq_left hn]), ?_⟩
      rw [hn, softCut_zero sur0 kk tgt subj sp.pre]
    · by_cases h0 : sp.pre = 0
      · exact ⟨(sp.node, sp.pre), Or.inr ⟨hn, h0⟩, rfl⟩
      · refine ⟨(sp.node, sp.pre), Or.inl ?_, rfl⟩
        unfold softRel; rw [ite_eq_right hn, gep_one (by omega)]; rfl
  have hnotF : ∀ x ∈ flattenNeed tgt, x ∉ flattenNeed nedF := fun x hx hF => by
    rcases hregT x hx with h' | h'
    · exact (hnF x hF).2 (hsb.subset h')
    · have := (hnF x hF).1; omega
  have hnotB : ∀ x ∈ flattenNeed tgt, x ∉ flattenNeed bot := fun x hx hB => by
    rcases KS.regsB x hB with h' | h'
    · exact hnotF x hx h'
    · rcases hregT x hx with h2 | h2
      · have := hlt x (hsb.subset h2); omega
      · omega
  obtain ⟨K, KB, R, L⟩ := coerceLoop_soft cal sur0 kk (P := fun m => Holds nedF subj m ∧ Holds bot subj m)
    (Src := (· ∈ flattenNeed bot)) bot Option.none 1
    tgt subj np.1 np.2 ⟨g3, s.soft, s.sofp⟩ s4 c hloop hd3 hp hc (Nat.le_refl _) hnp (Or.inl rfl) hnlT hndT
    (fun m x w hm hx => ⟨hm.1.put (hnotF x hx) _, hm.2.put (hnotB x hx) _⟩) (KS.fit subj hfit)
    (fun m hm => hm.2) (fun r hr => hr)
  have hd4' : s4.g.drop = false := by have := congrArg Gen.drop L.prep.rest; rw [this]; exact hd3
  have hc4 : HoonMap.get s4.soft sp.o = some { c with req := R ++ c.req } := by rw [L.soft, ite_eq_left rfl]
  obtain ⟨hr, hpk, hso, hsp, hre'⟩ := coerceKon_soft hkon hd4' hc4
  have hD : ∀ x ∈ flattenNeed tgt, x ∈ flattenNeed su.ned ∨ (s.g.re ≤ x ∧ x < g4.re) := by
    intro x hx
    rcases hregT x hx with h' | h'
    · exact Or.inl (hsb.subset h')
    · exact Or.inr ⟨h'.1, by omega⟩
  refine ⟨bot, kon, g4, g3, s4, K, KB, R, hr, KS, by omega, L.re.symm, ?_, hpk, hso, hsp, hre'⟩
  refine ⟨?_, L.sofp, L.soft, fun q hq => hD _ (L.kb q hq),
    fun p' hp' r hr => (L.kreg p' hp' r hr).imp (hD r) id,
    L.ksem, fun z hz => ⟨(L.recs z hz).1, fun r hr => hD _ ((L.recs z hz).2 r hr)⟩, fun u m hu hm => ?_,
    L.plain⟩
  · have p1 : Prep (fun _ => []) s.g g1 := by rw [hg]; exact Prep.re s.g _ hre
    exact (((p1.trans hp4).trans pK).trans L.prep).congr (fun y => by by_cases h1 : y = sp.o <;> simp [h1])
  · obtain ⟨AR, e, r, cr⟩ := L.cut u m hu hm
    refine ⟨AR, e, fun t ht x hx => hD _ (r t ht x hx), ?_⟩
    rw [hcutnp] at cr
    exact CutRel.of_cutR hcutA cr

end Formalization.SkaModel.RunSpec
