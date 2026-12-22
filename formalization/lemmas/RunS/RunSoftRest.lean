import lemmas.RunS.RunSoftLeaves
import lemmas.RunS.RunFamDef

/-! # The rest of `S1Pre` at the state that `+run` hands back (track RN1, thirty-first run, Fable 5.2, 2026-12-20)

The finish track's `S1Rest need s nex` (`lemmas/Fin/FinAdapt.lean`) holds the five facts that its `S1Pre` takes
beside `PreStS`: `pre` (`PreR` at the pending registers `PendP`), `tries` (`TriesAll`), `free` (the register
half of `EntOK.free`), `epi` (the kind 2 half of `NoPE`), `before` (the `Before` half of `StartOK.dom`).  This
file proves them at the state `s1` that `+run` toward `%done` hands back, in the forms of `S1Rest`, as far as
the clauses of the law of `+run` give them.

* `free` (PROVED, no new clause): `preStS_free`, `run_free`.  A register of the sure need or of the need of an
  entry at a block is written by nothing of the state ((ONCE), `Post.once`): so it is in the need of no recorded
  request and no op of the block of a bond defines it; it is no proxy (`Post.ncond`); and it is pending at no
  call, because the registers of the need are named once (`Post.nodup`).  The conclusion holds of EVERY open
  call, whether or not it reaches the block. -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- A register of the sure need or of the need of an entry is a register of the lazy need. -/
theorem mem_lazyRegs_of {l : Lazy LS} {o x : Nat} {sur : Sure LS}
    (hm : (x, sur) ∈ ((o, l.sure) :: l.ents.map fun e => (e.o, e.sure))) {d : Nat}
    (hd : d ∈ flattenNeed sur.ned) : d ∈ lazyRegs l := by
  have h2 : about (A 0) 0 l whole =
      (⟨0, l.sure, A 0, whole⟩ : Req) :: l.ents.map fun e => (⟨e.o, e.sure, A 0, whole⟩ : Req) := rfl
  show d ∈ (about (A 0) 0 l whole).flatMap fun q => flattenNeed q.sur.ned
  rw [h2]
  rcases List.mem_cons.1 hm with e | hm
  · cases e
    exact List.mem_flatMap.2 ⟨_, List.mem_cons_self, hd⟩
  · obtain ⟨e, he, e2⟩ := List.mem_map.1 hm
    cases e2
    exact List.mem_flatMap.2 ⟨_, List.mem_cons_of_mem _ (List.mem_map.2 ⟨e, he, rfl⟩), hd⟩

/-- Two different members of a list that is pairwise in a symmetric relation are related. -/
theorem pairwise_sym_mem {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) :
    ∀ {l : List α}, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b
  | [], _, _, ha, _, _, _ => by cases ha
  | x :: l, h, a, ha, b, hb, hne => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    rcases List.mem_cons.1 ha with ea | ha'
    · rcases List.mem_cons.1 hb with eb | hb'
      · exact absurd (ea.trans eb.symm) hne
      · rw [ea]; exact h1 b hb'
    · rcases List.mem_cons.1 hb with eb | hb'
      · rw [eb]; exact hs _ _ (h1 a ha')
      · exact pairwise_sym_mem hs h2 a ha' b hb' hne

/-- **The register half of `EntOK.free`** (`S1Rest.free` of the finish track, for every open call): a register
of the sure need at `then.nex`, or of the need of an entry at a block, read through the proxies, is no recorded
and no pending need register of an open call, and no op of the block of its bond defines it. -/
theorem preStS_free {s : GenSf TM} {nex : NextL LS} (R : PreStS s nex) (hO : Once s nex.laz) :
    ∀ x sur, (x, sur) ∈ ((nex.th.there, nex.laz.sure) :: nex.laz.ents.map fun e => (e.o, e.sure)) →
      HoonMap.get s.sofp x = none → ∀ d ∈ flattenNeed sur.ned, ∀ o2 e2, HoonMap.get s.soft o2 = some e2 →
        ¬ NdP (PendP s nex.laz) o2 e2 (unproxy s.g.cond d) ∧ ∀ bO2, HoonMap.get s.g.blocks o2 = some bO2 →
          unproxy s.g.cond d ∉ (bO2.body.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst := by
  intro x sur hm hx d hd o2 e2 h2
  have hmem : d ∈ lazyRegs nex.laz := mem_lazyRegs_of hm hd
  have hN : NoDef s d := hO d hmem
  have hu : unproxy s.g.cond d = d := by unfold unproxy; rw [R.ncond d hmem]
  rw [hu]
  refine ⟨fun hn => ?_, fun bO2 hb hin => ?_⟩
  · rcases hn with ⟨q, hq, hdq⟩ | ⟨e, he, p, hp, _, hde⟩
    · exact hN.req o2 e2 h2 q hq hdq
    · have hne : (x, sur) ≠ (e.o, e.sure) := fun h => by
        have h1 : x = e.o := congrArg Prod.fst h
        rw [h1, hp] at hx; cases hx
      have hsym : ∀ a b : Nat × Sure LS, (∀ r ∈ flattenNeed a.2.ned, r ∉ flattenNeed b.2.ned) →
          ∀ r ∈ flattenNeed b.2.ned, r ∉ flattenNeed a.2.ned := fun a b h r hr hr' => h r hr' hr
      exact pairwise_sym_mem hsym R.apart _ hm _
        (List.mem_cons_of_mem _ (List.mem_map.2 ⟨e, he, rfl⟩)) hne d hd hde
  · have h3 : ∀ l : List Pole, (l.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst =
        (l.filterMap Opt.aliasDst).map (unproxy s.g.cond) := by
      intro l
      induction l with
      | nil => rfl
      | cons p l ih =>
        have hp : Opt.aliasDst (renPole (unproxy s.g.cond) p) = (Opt.aliasDst p).map (unproxy s.g.cond) := by
          cases p <;> rfl
        simp only [List.map_cons, List.filterMap_cons, hp]
        cases Opt.aliasDst p <;> simp [ih]
    rw [h3] at hin
    obtain ⟨d', hd', e⟩ := List.mem_map.1 hin
    exact hN.blk_raw hb d' (List.mem_append_right _ (List.mem_append_right _ hd')) e

/-- `S1Rest.free` at the state that `+run` toward `%done` hands back, from `StOK s0` and the run of a nomm of
`Cls`. -/
theorem run_free (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK env snd code) (hsr : SureRead env code) {sf : Bool}
    (hcl : Cls env snd code false sf none nm) (s0 s1 : GenSf TM) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd none nm CGoalL.done region s0 = some (nex, s1))
    (hok : StOK s0) (hpre : StatPre s0 CGoalL.done region) :
    ∀ x sur, (x, sur) ∈ ((nex.th.there, nex.laz.sure) :: nex.laz.ents.map fun e => (e.o, e.sure)) →
      HoonMap.get s1.sofp x = none → ∀ d ∈ flattenNeed sur.ned, ∀ o2 e2, HoonMap.get s1.soft o2 = some e2 →
        ¬ NdP (PendP s1 nex.laz) o2 e2 (unproxy s1.g.cond d) ∧ ∀ bO2, HoonMap.get s1.g.blocks o2 = some bO2 →
          unproxy s1.g.cond d ∉ (bO2.body.map (renPole (unproxy s1.g.cond))).filterMap Opt.aliasDst :=
  preStS_free (run_preStS env snd code nm hc hen hsr hcl s0 s1 region nex h hok hpre)
    (run_done_post env snd code nm hc hen hsr hcl s0 s1 region nex h hok hpre).1.once

/-- **No epilogue at what `+run` hands back** (the kind 2 half of `NoPE`; since 2026-12-21, run 34, from the
third clause of (OWN)): `then.nex` and the label of every entry of the need handed back are the epilogue of no
open deferred `%mean`.  Executed before: harness H53 / H70, rows `sNexTOwn`, `sNexEOwn` (their `ownB53` reads
the epilogue), 0 false. -/
theorem run_epi (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK env snd code) (hsr : SureRead env code) {sf : Bool}
    (hcl : Cls env snd code false sf none nm) (s0 s1 : GenSf TM) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd none nm CGoalL.done region s0 = some (nex, s1))
    (hok : StOK s0) (hpre : StatPre s0 CGoalL.done region) :
    ∀ x sur, (x, sur) ∈ ((nex.th.there, nex.laz.sure) :: nex.laz.ents.map fun e => (e.o, e.sure)) →
      ∀ o2 e2, HoonMap.get s1.soft o2 = some e2 → ∀ ep body, e2.kin = 2 → e2.aux = some (ep, body) → ep ≠ x := by
  obtain ⟨hP, _⟩ := run_done_post env snd code nm hc hen hsr hcl s0 s1 region nex h hok hpre
  have hnew : s0.g.bo ≤ nex.th.there := hP.th_new.resolve_right (fun h => h)
  intro x sur hx o2 e2 he2 ep body hk ha
  rcases List.mem_cons.1 hx with hx | hx
  · cases hx
    exact Ne.symm ((hP.own.th hnew o2 e2 he2).2.2 ep body hk ha)
  · obtain ⟨e, he, hx⟩ := List.mem_map.1 hx
    cases hx
    exact Ne.symm ((hP.own.g.ent _ (List.mem_map.2 ⟨e, he, rfl⟩) o2 e2 he2).2.2 ep body hk ha)

/-- **(EPI-DOM) at what `+run` hands back** (the `Before` half of `StartOK.dom`; since 2026-12-21, run 34, from
the clause `born` of the law): from a state with no open call, `then.nex` is behind no epilogue of an open
deferred `%mean`, that is, every way from `then.nex` to the epilogue passes the block of the bond.  Executed
before in shadows: harness H71, rows `sEpiFrBorn`, `sEpiFrOld`, `sEpiFrRec`, 0 false. -/
theorem run_before (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK env snd code) (hsr : SureRead env code) {sf : Bool}
    (hcl : Cls env snd code false sf none nm) (s0 s1 : GenSf TM) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd none nm CGoalL.done region s0 = some (nex, s1))
    (hok : StOK s0) (hpre : StatPre s0 CGoalL.done region) (h0 : ∀ x, HoonMap.get s0.soft x = none) :
    ∀ x e, HoonMap.get s1.soft x = some e → e.kin = 2 → ∀ epil body, e.aux = some (epil, body) →
      ¬ Before s1 x epil nex.th.there := by
  obtain ⟨hP, _⟩ := run_done_post env snd code nm hc hen hsr hcl s0 s1 region nex h hok hpre
  intro x e he hk epil body ha
  rcases Nat.lt_or_ge x s0.g.bo with hx | hx
  · rw [hP.soft_old x hx, h0 x] at he; cases he
  · exact (hP.born hok.softTop x e epil body he hk ha hx).1

/-! ## 2. `PreR` from (HOME)

The clauses of `CallP` that read the registers of the needs (`nprox`, `src`, `nedNP`, `bond`, `AftP.live`,
`AftP.hooks`, `K2P.epi`) all say one thing of a register `x` that the call writes or will write (a register of
the need of a recorded request, a pending register, a destination of an op of the block of the bond): `x` is
named only AT HOME of the call.  `Home s o e x` is that, as one structure; `callP_of` gives `CallP` from it, the
facts of the record that read no request (`CallS`), and three facts of the writes (the recorded needs name no
register twice; no recorded register is a destination of the bond; a pending register is recorded nowhere, is
no destination of the bond, and is pending at one call).  `AftApart` is a theorem here (`aftN_of`, from the
ranks of `StOK.acyc` and (SHAPE)).  Executed: harness H55 / H56, rows `sPendUseBE`, `sReqUseBE`, `sD*`, `sq*`. -/

/-- **The facts of one open call that read no request**: the clauses of `CallP`, `K0P`, `K2P` that are about
the record and the jumps alone. -/
structure CallS (need : Bell → Option NeedOrd) (s : GenSf TM) (o : Nat) (e : SoftCall) : Prop where
  kin : e.kin ≤ 2
  env : e.kin ≠ 2 → need e.b = some (needToOrd e.ned)
  lastPred : ∀ x b, HoonMap.get (unpM s.g) x = some b → ∀ j ∈ Opt.getJmps b.fin, j.there = e.last → x = o
  outL : ∀ o' e', HoonMap.get s.soft o' = some e' → e'.kin ≠ 1 → e'.out ≠ e.last
  pure : ∀ bO, HoonMap.get s.g.blocks o = some bO → ∀ p ∈ bO.body, pureOp p = true
  proNP : e.kin = 0 → HoonMap.get s.g.cond e.pro = none
  k2 : e.kin = 2 → ∃ epil body, e.aux = some (epil, body) ∧
    (∃ pla, HoonMap.get s.g.blocks e.plain = some pla ∧ pla.fin = Termin.hop (jmp0 e.out)) ∧
    (∃ epi, HoonMap.get s.g.blocks epil = some epi ∧
      ∃ pre p, epi.body = pre ++ [p] ∧ ((∃ a v ff, p = Pole.hme a v ff) ∨ ∃ n ff, p = Pole.hce n ff)) ∧
    (epil ≠ e.head ∧ epil ≠ e.last ∧ epil ≠ e.plain ∧ epil ≠ o) ∧ HoonMap.get s.soft epil = none ∧
    (∀ x b, HoonMap.get (unpM s.g) x = some b → ∀ j ∈ Opt.getJmps b.fin, j.there = e.plain → x = e.last) ∧
    (∀ o' e', HoonMap.get s.soft o' = some e' → e'.kin ≠ 1 → e'.out ≠ e.plain)

/-- A block reached has a rank not above the rank of the block it is reached from. -/
theorem reach_rank {s : GenSf TM} {rank : Nat → Nat}
    (hr1 : ∀ o b, HoonMap.get s.g.blocks o = some b → ∀ t ∈ finTargets b.fin, rank t < rank o)
    (hr2 : ∀ o e, HoonMap.get s.soft o = some e → e.kin ≠ 1 → rank e.out < rank o) {a x : Nat}
    (h : Reach s a x) : rank x ≤ rank a := by
  induction h with
  | refl => exact Nat.le_refl _
  | @jmp x b j _ hb hj ih =>
    rw [get_unpM] at hb
    cases hg : HoonMap.get s.g.blocks x with
    | none => rw [hg] at hb; cases hb
    | some b0 =>
      rw [hg] at hb
      simp only [Option.map_some, Option.some.injEq] at hb
      have ht : j.there ∈ finTargets b0.fin := by
        rw [← finTargets_renFin (unproxy s.g.cond) b0.fin, finTargets_getJmps]
        have hf : (renBlob (unproxy s.g.cond) b0).fin = renFin (unproxy s.g.cond) b0.fin := rfl
        rw [← hf, hb]
        exact List.mem_map.2 ⟨j, hj, rfl⟩
      have := hr1 x b0 hg _ ht
      omega
  | @soft x c _ hc hk ih =>
    have := hr2 x c hc hk
    omega

/-- **`AftApart` is a theorem**: a block reached from `out` of an open call that is no tail call is not its
head, its `last`, its `plain` or the block of its bond, when `plain` hops to `out`. -/
theorem aftN_of {s : GenSf TM} (ok : StOK s) {o : Nat} {e : SoftCall} (he : HoonMap.get s.soft o = some e)
    (hk : e.kin ≠ 1)
    (hpl : ∃ pla, HoonMap.get s.g.blocks e.plain = some pla ∧ pla.fin = Termin.hop (jmp0 e.out)) :
    ∀ x, Reach s e.out x → x ≠ e.head ∧ x ≠ e.last ∧ x ≠ e.plain ∧ x ≠ o := by
  obtain ⟨rank, hr1, hr2⟩ := ok.acyc
  obtain ⟨pla, hp, hpf⟩ := hpl
  obtain ⟨b1, g1, _, f1⟩ := (ok.dom.shape o e he).head
  obtain ⟨b2, g2, _, f2⟩ := (ok.dom.shape o e he).bond
  obtain ⟨b3, g3, _, f3⟩ := (ok.dom.shape o e he).last
  have r1 : rank e.out < rank e.plain := hr1 _ pla hp _ (by rw [hpf]; simp [finTargets, jmp0])
  have r2 : rank e.plain < rank e.last := hr1 _ b3 g3 _ (by rw [f3]; simp [finTargets, jmp0])
  have r3 : rank e.last < rank o := hr1 _ b2 g2 _ (by rw [f2]; simp [finTargets, jmp0])
  have r4 : rank o < rank e.head := hr1 _ b1 g1 _ (by rw [f1]; simp [finTargets, jmp0])
  intro x hx
  have h5 := reach_rank hr1 hr2 hx
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro e'; rw [e'] at h5; omega)

/-- The registers that a block of the open code names are below `re-gen`. -/
theorem unp_regs_lt {s : GenSf TM} (ok : StOK s) {x : Nat} {b : Blob}
    (hb : HoonMap.get (unpM s.g) x = some b) :
    ∀ r ∈ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin, r < s.g.re := by
  rw [get_unpM] at hb
  cases hg : HoonMap.get s.g.blocks x with
  | none => rw [hg] at hb; cases hb
  | some b0 =>
    rw [hg] at hb
    simp only [Option.map_some, Option.some.injEq] at hb
    subst hb
    intro r hr
    have hU := ok.uses x b0 hg
    rcases List.mem_append.1 hr with h | h
    · obtain ⟨p, hp, hrp⟩ := List.mem_flatMap.1 h
      obtain ⟨p0, hp0, e0⟩ := List.mem_map.1 (show p ∈ b0.body.map (renPole (unproxy s.g.cond)) from hp)
      rw [← e0, poleRegs_renPole] at hrp
      obtain ⟨r0, hr0, e1⟩ := List.mem_map.1 hrp
      rw [← e1]
      exact unproxy_lt' ok (hU r0 (List.mem_append_left _ (List.mem_flatMap.2 ⟨p0, hp0, hr0⟩)))
    · have h' : r ∈ Opt.finRegs (renFin (unproxy s.g.cond) b0.fin) := h
      rw [finRegs_renFin] at h'
      obtain ⟨r0, hr0, e1⟩ := List.mem_map.1 h'
      rw [← e1]
      exact unproxy_lt' ok (hU r0 (List.mem_append_right _ hr0))

/-- **`CallP` of one open call from (HOME)** of the registers it writes or will write. -/
theorem callP_of {need : Bell → Option NeedOrd} {s : GenSf TM} {P : Nat → Nat → Prop} {o : Nat} {e : SoftCall}
    (ok : StOK s) (he : HoonMap.get s.soft o = some e) (S : CallS need s o e)
    (hH : ∀ x, NdP P o e x → Home s o e x)
    (hA : ∀ bO, HoonMap.get s.g.blocks o = some bO →
      ∀ x ∈ (bO.body.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst, Home s o e x)
    (hnd : (e.req.reverse.flatMap fun q => flattenNeed q.2.1).Nodup)
    (hRD : ∀ q ∈ e.req, ∀ r ∈ flattenNeed q.2.1, ∀ bO, HoonMap.get s.g.blocks o = some bO →
      r ∉ (bO.body.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst)
    (hPR : ∀ y r, P y r → ∀ q ∈ e.req, r ∉ flattenNeed q.2.1)
    (hPD : ∀ y r, P y r → ∀ bO, HoonMap.get s.g.blocks o = some bO →
      r ∉ (bO.body.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst)
    (hplt : ∀ y r, P y r → r < s.g.re) (hPP : ∀ y r, P y r → P o r → y = o) : CallP need s P o e := by
  have hreq := ok.soft.req
  have hF : ∀ bO, HoonMap.get s.g.blocks o = some bO → ∀ x, x < s.g.re →
      (∀ z, Home s o e z → z = x → False) →
      FailP s P o e (bO.body.map (renPole (unproxy s.g.cond))) x :=
    fun bO hb x hx hz => ⟨hx, fun hn => hz x (hH x hn) rfl, fun hm => hz x (hA bO hb x hm) rfl⟩
  have hNlt : ∀ y e', HoonMap.get s.soft y = some e' → ∀ r, NdP P y e' r → r < s.g.re := by
    intro y e' hy r hr
    rcases hr with ⟨q, hq, hrq⟩ | hr
    · exact (hreq y e' hy q hq).2 r hrq
    · exact hplt y r hr
  have hAft : ∀ skip : Nat → Prop,
      (∀ x, e.kin = 2 → (∃ body, e.aux = some (x, body)) → skip x) → e.kin ≠ 1 →
      (∃ pla, HoonMap.get s.g.blocks e.plain = some pla ∧ pla.fin = Termin.hop (jmp0 e.out)) →
      AftP s P o e skip := by
    intro skip hs2 hk hpl
    have hN := aftN_of ok he hk hpl
    refine ⟨hN, fun bO hb x b hR hsk hx => ?_, fun bO hb x e' hR he' => ?_⟩
    · have hnh : ¬ HomeB o e x := by
        rintro (h | h | ⟨h1, h2⟩)
        · exact (hN x hR).2.2.2 h
        · exact (hN x hR).2.2.1 h
        · exact hsk (hs2 x h1 h2)
      have hlt := unp_regs_lt ok hx
      refine ⟨fun p hp r hr => ?_, fun r hr => ?_⟩
      · have hm : r ∈ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin :=
          List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, hr⟩)
        exact hF bO hb r (hlt r hm) (fun z hz ez => by subst ez; exact hz.blk x b hx hnh hm)
      · have hm : r ∈ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin := List.mem_append_right _ hr
        exact hF bO hb r (hlt r hm) (fun z hz ez => by subst ez; exact hz.blk x b hx hnh hm)
    · have hxo : x ≠ o := (hN x hR).2.2.2
      refine ⟨fun q hq => ?_, fun r hr => ?_, fun hk0 => ?_, fun r hr => ?_⟩
      · exact hF bO hb _ (unproxy_lt' ok (hreq x e' he' q hq).1)
          (fun z hz ez => hz.src x e' he' q hq ez.symm)
      · exact hF bO hb r ((ok.soft.regs x e' he').1 r hr)
          (fun z hz ez => by subst ez; exact hz.ned x e' he' hxo hr)
      · exact hF bO hb _ ((ok.soft.regs x e' he').2 hk0) (fun z hz ez => hz.pro x e' he' hk0 ez.symm)
      · refine ⟨hNlt x e' he' r hr, fun hn => ?_, fun hm => ?_⟩
        · rcases hr with ⟨q, hq, hrq⟩ | hr
          · exact (hH r hn).oth x e' he' hxo q hq hrq
          · rcases hn with ⟨q, hq, hrq⟩ | hn
            · exact hPR x r hr q hq hrq
            · exact hxo (hPP x r hr hn)
        · rcases hr with ⟨q, hq, hrq⟩ | hr
          · exact (hA bO hb r hm).oth x e' he' hxo q hq hrq
          · exact hPD x r hr bO hb hm
  refine ⟨fun r hr => (hH r hr).nprox, fun q hq hn => (hH _ hn).src o e he q hq rfl, hnd,
    fun r hr q hq => hPR o r hr q hq, fun r hr => hplt o r hr, S.kin, S.env, S.lastPred, S.outL,
    fun k c hk hn => (hH _ hn).ndef k c hk rfl,
    fun bO hb => ⟨S.pure bO hb, fun r hr => ?_, fun q hq hm => ?_⟩, fun hk0 => ?_, fun hk2 => ?_⟩
  · rcases hr with ⟨q, hq, hrq⟩ | hr
    · exact hRD q hq r hrq bO hb
    · exact hPD o r hr bO hb
  · exact (hA bO hb _ hm).src o e he q hq rfl
  · have hpl := ok.plain0 he hk0
    exact ⟨hpl, S.proNP hk0, ok.dom.plainNB o e he,
      hAft (fun _ => False) (fun x h1 _ => by omega) (by omega) ⟨_, hpl, rfl⟩⟩
  · obtain ⟨epil, body, ha, hpl, hepi, hepiN, hepiNB, hpp, hop⟩ := S.k2 hk2
    refine ⟨epil, body, ha, hpl, ?_, hepiN, hepiNB, ok.dom.plainNB o e he, hpp, hop,
      hAft (fun x => x = epil) (fun x _ hx => ?_) (by omega) hpl⟩
    · obtain ⟨epi, hg, hsh⟩ := hepi
      refine ⟨epi, hg, hsh, fun bO hb y hy => ?_⟩
      have hu : HoonMap.get (unpM s.g) epil = some (renBlob (unproxy s.g.cond) epi) := by
        rw [get_unpM, hg]; rfl
      have hlt : y < s.g.re := by
        rcases List.mem_append.1 hy with h | h
        · obtain ⟨p, hp, hyp⟩ := List.mem_flatMap.1 h
          exact unp_regs_lt ok hu y
            (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, List.dropLast_subset _ hp, hyp⟩))
        · exact unp_regs_lt ok hu y (List.mem_append_right _ h)
      exact hF bO hb y hlt (fun z hz ez => by subst ez; exact hz.epi epil body _ hk2 ha hu hy)
    · obtain ⟨b', hb'⟩ := hx
      rw [ha] at hb'
      exact (congrArg Prod.fst (Option.some.inj hb')).symm

/-- **`PreR` from (HOME)**: the pre-record invariant of a state of `StOK` whose open calls have the facts
`CallS`, whose written and pending registers are named only at home, and whose labels are apart. -/
theorem preR_of {need : Bell → Option NeedOrd} {s : GenSf TM} {P : Nat → Nat → Prop} (ok : StOK s)
    (hS : ∀ o e, HoonMap.get s.soft o = some e → CallS need s o e)
    (hH : ∀ o e, HoonMap.get s.soft o = some e → ∀ x, NdP P o e x → Home s o e x)
    (hA : ∀ o e, HoonMap.get s.soft o = some e → ∀ bO, HoonMap.get s.g.blocks o = some bO →
      ∀ x ∈ (bO.body.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst, Home s o e x)
    (hnd : ∀ o e, HoonMap.get s.soft o = some e → (e.req.reverse.flatMap fun q => flattenNeed q.2.1).Nodup)
    (hRD : ∀ o e, HoonMap.get s.soft o = some e → ∀ q ∈ e.req, ∀ r ∈ flattenNeed q.2.1, ∀ bO,
      HoonMap.get s.g.blocks o = some bO →
        r ∉ (bO.body.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst)
    (hPR : ∀ y r, P y r → ∀ o e, HoonMap.get s.soft o = some e → ∀ q ∈ e.req, r ∉ flattenNeed q.2.1)
    (hPD : ∀ y r, P y r → ∀ o bO, HoonMap.get s.g.blocks o = some bO →
      r ∉ (bO.body.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst)
    (hplt : ∀ y r, P y r → r < s.g.re) (hPP : ∀ y y' r, P y r → P y' r → y = y')
    (hn : ∀ o e, HoonMap.get s.soft o = some e → (ownL o e).Nodup)
    (hd : ∀ o e o' e', HoonMap.get s.soft o = some e → HoonMap.get s.soft o' = some e' → o ≠ o' →
      ∀ x ∈ ownL o e, x ∉ ownL o' e')
    (hl : ∀ o e, HoonMap.get s.soft o = some e → ∀ x ∈ ownL o e, x < s.g.bo) : PreR need s P :=
  ⟨ok, fun o e he => callP_of ok he (hS o e he) (hH o e he) (hA o e he) (hnd o e he) (hRD o e he)
    (fun y r hr => hPR y r hr o e he) (fun y r hr bO hb => hPD y r hr o bO hb) hplt
    (fun y r h1 h2 => hPP y o r h1 h2), hn, hd, hl⟩

/-! ## 3. The facts of the pending registers that `preR_of` takes (since 2026-12-21, run 34)

Four of the hypotheses of `preR_of` read the pending registers alone (`hPR`, `hPD`, `hplt`, `hPP`).  At the
state that `+run` hands back they are theorems: a pending register is a register of the need handed back, so
(ONCE) says that no block writes it and no request records it, the static part says that it is below `re-gen`
and that the needs of two entries are apart. -/

/-- **The four facts of the pending registers** from the static part `PreStS` and (ONCE) of the need handed
back: a pending register is in the need of no recorded request, is a destination of no op of a block, is below
`re-gen`, and is pending at one call. -/
theorem preStS_pend {s : GenSf TM} {nex : NextL LS} (R : PreStS s nex) (hO : Once s nex.laz) :
    (∀ y r, PendP s nex.laz y r → ∀ o e, HoonMap.get s.soft o = some e → ∀ q ∈ e.req, r ∉ flattenNeed q.2.1) ∧
    (∀ y r, PendP s nex.laz y r → ∀ o bO, HoonMap.get s.g.blocks o = some bO →
      r ∉ (bO.body.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst) ∧
    (∀ y r, PendP s nex.laz y r → r < s.g.re) ∧
    (∀ y y' r, PendP s nex.laz y r → PendP s nex.laz y' r → y = y') := by
  have hm : ∀ e ∈ nex.laz.ents,
      (e.o, e.sure) ∈ ((nex.th.there, nex.laz.sure) :: nex.laz.ents.map fun e => (e.o, e.sure)) :=
    fun e he => List.mem_cons_of_mem _ (List.mem_map.2 ⟨e, he, rfl⟩)
  have hmem : ∀ y r, PendP s nex.laz y r → r ∈ lazyRegs nex.laz := fun y r ⟨e, he, _, _, _, hr⟩ =>
    mem_lazyRegs_of (hm e he) hr
  refine ⟨fun y r hP o e h2 q hq hrq => (hO r (hmem y r hP)).req o e h2 q hq hrq,
    fun y r hP o bO hb hin => ?_, fun y r hP => R.regs r (hmem y r hP), fun y y' r hP hP' => ?_⟩
  · have hN : NoDef s r := hO r (hmem y r hP)
    have h3 : ∀ l : List Pole, (l.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst =
        (l.filterMap Opt.aliasDst).map (unproxy s.g.cond) := by
      intro l
      induction l with
      | nil => rfl
      | cons p l ih =>
        have hp : Opt.aliasDst (renPole (unproxy s.g.cond) p) = (Opt.aliasDst p).map (unproxy s.g.cond) := by
          cases p <;> rfl
        simp only [List.map_cons, List.filterMap_cons, hp]
        cases Opt.aliasDst p <;> simp [ih]
    rw [h3] at hin
    obtain ⟨d', hd', e⟩ := List.mem_map.1 hin
    exact hN.blk_raw hb d' (List.mem_append_right _ (List.mem_append_right _ hd')) e
  · obtain ⟨e, he, p, hp, hpo, hr⟩ := hP
    obtain ⟨e', he', p', hp', hpo', hr'⟩ := hP'
    by_cases hne : ((e.o, e.sure) : Nat × Sure LS) = (e'.o, e'.sure)
    · have h1 : e.o = e'.o := congrArg Prod.fst hne
      rw [h1, hp'] at hp
      cases hp
      rw [← hpo, ← hpo']
    · have hsym : ∀ a b : Nat × Sure LS, (∀ r ∈ flattenNeed a.2.ned, r ∉ flattenNeed b.2.ned) →
          ∀ r ∈ flattenNeed b.2.ned, r ∉ flattenNeed a.2.ned := fun a b h r hr hr' => h r hr' hr
      exact absurd hr' (pairwise_sym_mem hsym R.apart _ (hm e he) _ (hm e' he') hne r hr)

/-- The four facts of the pending registers at the state that `+run` toward `%done` hands back, from `StOK s0`
and the run of a nomm of `Cls`: the hypotheses `hPR`, `hPD`, `hplt`, `hPP` of `preR_of`. -/
theorem run_pend (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK env snd code) (hsr : SureRead env code) {sf : Bool}
    (hcl : Cls env snd code false sf none nm) (s0 s1 : GenSf TM) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd none nm CGoalL.done region s0 = some (nex, s1))
    (hok : StOK s0) (hpre : StatPre s0 CGoalL.done region) :
    (∀ y r, PendP s1 nex.laz y r → ∀ o e, HoonMap.get s1.soft o = some e → ∀ q ∈ e.req,
      r ∉ flattenNeed q.2.1) ∧
    (∀ y r, PendP s1 nex.laz y r → ∀ o bO, HoonMap.get s1.g.blocks o = some bO →
      r ∉ (bO.body.map (renPole (unproxy s1.g.cond))).filterMap Opt.aliasDst) ∧
    (∀ y r, PendP s1 nex.laz y r → r < s1.g.re) ∧
    (∀ y y' r, PendP s1 nex.laz y r → PendP s1 nex.laz y' r → y = y') :=
  preStS_pend (run_preStS env snd code nm hc hen hsr hcl s0 s1 region nex h hok hpre)
    (run_done_post env snd code nm hc hen hsr hcl s0 s1 region nex h hok hpre).1.once

/-- **The labels of an open call are below `bo-gen`** (the hypothesis `hl` of `preR_of`): the head, the block
of the bond, `last`, `plain` and the epilogue of a deferred `%mean`, from (SHAPE) and (EPI-LT) of `StOK`. -/
theorem StOK.ownL_lt {s : GenSf TM} (hok : StOK s) {o : Nat} {e : SoftCall} (he : HoonMap.get s.soft o = some e) :
    ∀ x ∈ ownL o e, x < s.g.bo := by
  intro x hx
  rcases List.mem_append.1 hx with h | h
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact hok.head_lt he
    · exact hok.key_lt he
    · exact hok.last_lt he
    · exact hok.plain_lt he
  · obtain ⟨hk, body, ha⟩ := mem_epiOf.1 h
    exact hok.soft.epi o e he hk x body ha

/-- **The four blocks of an open call are four** (the part of the hypothesis `hn` of `preR_of` that reads no
epilogue): the head hops to the block of the bond, that to `last`, that to `plain` ((SHAPE)), and a hop goes down
in the ranks of `StOK.acyc`. -/
theorem StOK.own4_nodup {s : GenSf TM} (hok : StOK s) {o : Nat} {e : SoftCall} (he : HoonMap.get s.soft o = some e) :
    [e.head, o, e.last, e.plain].Nodup := by
  obtain ⟨rank, hr, _⟩ := hok.acyc
  have S := hok.dom.shape o e he
  obtain ⟨b1, g1, _, f1⟩ := S.head
  obtain ⟨b2, g2, _, f2⟩ := S.bond
  obtain ⟨b3, g3, _, f3⟩ := S.last
  have r1 : rank o < rank e.head := hr _ b1 g1 o (by rw [f1]; simp [finTargets, jmp0])
  have r2 : rank e.last < rank o := hr _ b2 g2 e.last (by rw [f2]; simp [finTargets, jmp0])
  have r3 : rank e.plain < rank e.last := hr _ b3 g3 e.plain (by rw [f3]; simp [finTargets, jmp0])
  have ne : ∀ {a b : Nat}, rank a < rank b → a ≠ b := fun h e' => by rw [e'] at h; exact Nat.lt_irrefl _ h
  simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or, List.nodup_nil, and_true,
    not_false_eq_true]
  exact ⟨⟨(ne r1).symm, (ne (Nat.lt_trans r2 r1)).symm, (ne (Nat.lt_trans r3 (Nat.lt_trans r2 r1))).symm⟩,
    ⟨(ne r2).symm, (ne (Nat.lt_trans r3 r2)).symm⟩, (ne r3).symm⟩

/-! ## 4. The labels of the open calls (since 2026-12-21, run 35)

The hypotheses `hn` and `hd` of `preR_of` and the label facts of `CallS.k2`, from the clauses of the state that
run 35 added: `CallShape.pos` (the four blocks of a call are born in a row), `CallShape.aux2` (the epilogue of a
deferred `%mean` is below `plain`) and `SoftDom.apart` (no label belongs to two open calls).  Executed: harness
H74, rows `sPos`, `sK2Aux`, `sOwnLNodup`, `sOwnLApart`. -/

theorem mem_ownL {o : Nat} {e : SoftCall} {x : Nat} : x ∈ ownL o e ↔ OwnLab o e x := by
  unfold ownL OwnLab
  rw [List.mem_append, mem_epiOf]
  simp only [List.mem_cons, List.mem_nil_iff, or_false, or_assoc]

theorem epiOf_nodup (e : SoftCall) : (epiOf e).Nodup := by
  unfold epiOf
  cases e.aux with
  | none => simp
  | some a => by_cases hk : e.kin = 2 <;> simp [hk]

/-- **The labels of an open call are apart** (the hypothesis `hn` of `preR_of`, whole): the epilogue of a deferred
`%mean` is below `plain`, which is below `last`, the block of the bond and the head. -/
theorem StOK.ownL_nodup {s : GenSf TM} (hok : StOK s) {o : Nat} {e : SoftCall}
    (he : HoonMap.get s.soft o = some e) : (ownL o e).Nodup := by
  unfold ownL
  refine List.nodup_append.2 ⟨hok.own4_nodup he, epiOf_nodup e, fun a ha b hb hab => ?_⟩
  obtain ⟨hk, body, hax⟩ := mem_epiOf.1 hb
  obtain ⟨ep, body', h', hlt⟩ := (hok.dom.shape o e he).aux2 hk
  rw [hax] at h'
  cases h'
  have hp := (hok.dom.shape o e he).pos
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
  omega

/-- **No label belongs to two open calls** (the hypothesis `hd` of `preR_of`). -/
theorem StOK.ownL_apart {s : GenSf TM} (hok : StOK s) {o o' : Nat} {e e' : SoftCall}
    (he : HoonMap.get s.soft o = some e) (he' : HoonMap.get s.soft o' = some e') (hne : o ≠ o') :
    ∀ x ∈ ownL o e, x ∉ ownL o' e' :=
  fun x hx hx' => hok.dom.apart o e o' e' he he' hne x (mem_ownL.1 hx) (mem_ownL.1 hx')

/-- **The label facts of the epilogue** of an open deferred `%mean` (clauses of `CallS.k2`): it is none of the
four blocks of its call and no block of a bond. -/
theorem StOK.epi_labels {s : GenSf TM} (hok : StOK s) {o : Nat} {e : SoftCall}
    (he : HoonMap.get s.soft o = some e) (hk : e.kin = 2) {epil : Nat} {body : Noun}
    (ha : e.aux = some (epil, body)) :
    (epil ≠ e.head ∧ epil ≠ e.last ∧ epil ≠ e.plain ∧ epil ≠ o) ∧ HoonMap.get s.soft epil = none := by
  obtain ⟨ep, body', h', hlt⟩ := (hok.dom.shape o e he).aux2 hk
  rw [ha] at h'
  cases h'
  have hp := (hok.dom.shape o e he).pos
  refine ⟨⟨by omega, by omega, by omega, by omega⟩, ?_⟩
  cases hs : HoonMap.get s.soft epil with
  | none => rfl
  | some c' =>
    exact absurd (Or.inr (Or.inl rfl))
      (hok.dom.apart o e epil c' he hs (by omega) epil (Or.inr (Or.inr (Or.inr (Or.inr ⟨hk, body, ha⟩)))))

/-! ## 5. (HOME) from the families (since 2026-12-21, run 35)

The hypotheses `hH` and `hA` of `preR_of` from (FAM-HOME) of the state and (PEND-FAM) of the need handed back
(`RunFamDef.lean`); with `hn`, `hd`, `hl` of sections 3 and 4, `preR_of_fam` takes the clauses that no theorem
gives yet. -/

/-- **(HOME) of the registers that an open call writes or will write**, from (FAM-HOME) and (PEND-FAM): a
register of the need of a recorded request, a pending register and a destination of an op of the block of the
bond are in the family of the call. -/
theorem home_of_fam {s : GenSf TM} {laz : Lazy LS} (hF : FamHome s) (hP : PendFam s laz) :
    (∀ o e, HoonMap.get s.soft o = some e → ∀ x, NdP (PendP s laz) o e x → Home s o e x) ∧
    (∀ o e, HoonMap.get s.soft o = some e → ∀ bO, HoonMap.get s.g.blocks o = some bO →
      ∀ x ∈ (bO.body.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst, Home s o e x) := by
  refine ⟨fun o e he x hx => ?_, fun o e he bO hb x hx => ?_⟩
  · rcases hx with hq | ⟨en, hen, p, hp, hpo, hr⟩
    · exact hF o e he x (Or.inr (Or.inl hq))
    · obtain ⟨c, hc, hf⟩ := hP en hen p hp x hr
      subst hpo
      rw [he] at hc; cases hc
      exact hF _ e he x hf
  · refine hF o e he x (Or.inr (Or.inr ⟨renBlob (unproxy s.g.cond) bO, by rw [get_unpM, hb]; rfl, ?_⟩))
    obtain ⟨p, hp, hd⟩ := List.mem_filterMap.1 hx
    exact List.mem_flatMap.2 ⟨p, hp, mem_famOp_dst hd⟩

/-- **`PreR` from the families**: `preR_of` with `hH`, `hA` from (FAM-HOME) and (PEND-FAM), and `hn`, `hd`,
`hl` from `StOK`. -/
theorem preR_of_fam {need : Bell → Option NeedOrd} {s : GenSf TM} {laz : Lazy LS} (ok : StOK s)
    (hF : FamHome s) (hP : PendFam s laz)
    (hS : ∀ o e, HoonMap.get s.soft o = some e → CallS need s o e)
    (hnd : ∀ o e, HoonMap.get s.soft o = some e → (e.req.reverse.flatMap fun q => flattenNeed q.2.1).Nodup)
    (hRD : ∀ o e, HoonMap.get s.soft o = some e → ∀ q ∈ e.req, ∀ r ∈ flattenNeed q.2.1, ∀ bO,
      HoonMap.get s.g.blocks o = some bO →
        r ∉ (bO.body.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst)
    (hPR : ∀ y r, PendP s laz y r → ∀ o e, HoonMap.get s.soft o = some e → ∀ q ∈ e.req, r ∉ flattenNeed q.2.1)
    (hPD : ∀ y r, PendP s laz y r → ∀ o bO, HoonMap.get s.g.blocks o = some bO →
      r ∉ (bO.body.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst)
    (hplt : ∀ y r, PendP s laz y r → r < s.g.re) (hPP : ∀ y y' r, PendP s laz y r → PendP s laz y' r → y = y') :
    PreR need s (PendP s laz) :=
  preR_of ok hS (home_of_fam hF hP).1 (home_of_fam hF hP).2 hnd hRD hPR hPD hplt hPP
    (fun _ _ he => ok.ownL_nodup he) (fun _ _ _ _ he he' hne => ok.ownL_apart he he' hne)
    (fun _ _ he => ok.ownL_lt he)

/-- **`CallS` of one open call from `StOK`** and the clauses that no theorem gives yet (run 35): the kind, the
product, `aux`, the hop of `plain` of a deferred `%mean` and the label facts of its epilogue are clauses of
(SHAPE) and (OWN-APART), and so is `pure` (the clause `bpure`, proved at every step).  What is left: `env`, the
two facts of `last` (`lastPred`, `outL`), and of a deferred `%mean` the shape of the epilogue block and the two
facts of `plain`. -/
theorem callS_of {need : Bell → Option NeedOrd} {s : GenSf TM} (ok : StOK s) {o : Nat} {e : SoftCall}
    (he : HoonMap.get s.soft o = some e)
    (henv : e.kin ≠ 2 → need e.b = some (needToOrd e.ned))
    (hlast : ∀ x b, HoonMap.get (unpM s.g) x = some b → ∀ j ∈ Opt.getJmps b.fin, j.there = e.last → x = o)
    (houtL : ∀ o' e', HoonMap.get s.soft o' = some e' → e'.kin ≠ 1 → e'.out ≠ e.last)
    (hepi : e.kin = 2 → ∀ epil body, e.aux = some (epil, body) →
      ∃ epi, HoonMap.get s.g.blocks epil = some epi ∧
        ∃ pre p, epi.body = pre ++ [p] ∧ ((∃ a v ff, p = Pole.hme a v ff) ∨ ∃ n ff, p = Pole.hce n ff))
    (hplainPred : e.kin = 2 → ∀ x b, HoonMap.get (unpM s.g) x = some b → ∀ j ∈ Opt.getJmps b.fin,
      j.there = e.plain → x = e.last)
    (houtP : e.kin = 2 → ∀ o' e', HoonMap.get s.soft o' = some e' → e'.kin ≠ 1 → e'.out ≠ e.plain) :
    CallS need s o e := by
  have S := ok.dom.shape o e he
  refine ⟨S.kin, henv, hlast, houtL, S.bpure, S.pronp, fun hk => ?_⟩
  obtain ⟨ep, body, ha, _⟩ := S.aux2 hk
  obtain ⟨b, g, f⟩ := S.plain2 hk
  exact ⟨ep, body, ha, ⟨b, g, f⟩, hepi hk ep body ha, (ok.epi_labels he hk ha).1, (ok.epi_labels he hk ha).2,
    hplainPred hk, houtP hk⟩

/-- **What is left of `S1Rest.pre`** at the state that `+run` toward `%done` hands back (run 35): `CallS` of
every open call (`callS_of`: seven clauses of it) and the two write facts of the records (`hnd`, `hRD`).
(FAM-HOME) and (PEND-FAM) of the state handed back are the field `fam` of the post since the thirty-ninth run
(no premise but (FAM-HOME) of the start state, which `FamHome.ofNone` gives where no soft call is open).  The
facts of the pending registers are `run_pend`; the labels are `StOK`. -/
theorem run_preR_of (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK env snd code) (hsr : SureRead env code) {sf : Bool}
    (hcl : Cls env snd code false sf none nm) (s0 s1 : GenSf TM) (region : List Nat) (nex : NextL LS)
    (h : runModel false env snd none nm CGoalL.done region s0 = some (nex, s1))
    (hok : StOK s0) (hpre : StatPre s0 CGoalL.done region)
    (hF0 : FamHome s0)
    (hS : ∀ o e, HoonMap.get s1.soft o = some e → CallS env.need s1 o e)
    (hnd : ∀ o e, HoonMap.get s1.soft o = some e → (e.req.reverse.flatMap fun q => flattenNeed q.2.1).Nodup)
    (hRD : ∀ o e, HoonMap.get s1.soft o = some e → ∀ q ∈ e.req, ∀ r ∈ flattenNeed q.2.1, ∀ bO,
      HoonMap.get s1.g.blocks o = some bO →
        r ∉ (bO.body.map (renPole (unproxy s1.g.cond))).filterMap Opt.aliasDst) :
    PreR env.need s1 (PendP s1 nex.laz) := by
  obtain ⟨a1, a2, a3, a4⟩ := run_pend env snd code nm hc hen hsr hcl s0 s1 region nex h hok hpre
  have P := (run_done_post env snd code nm hc hen hsr hcl s0 s1 region nex h hok hpre).1
  obtain ⟨⟨hF, _, hP⟩, _⟩ := P.fam hF0
  exact preR_of_fam P.ok hF hP hS hnd hRD a1 a2 a3 a4

end Formalization.SkaModel.RunSpec
