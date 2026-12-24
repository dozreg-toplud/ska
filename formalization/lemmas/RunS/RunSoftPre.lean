import lemmas.RunS.RunSoftFront

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The pre-record invariant `PreR`: `AllOK` over the recorded AND the pending requests

(Track RN1, thirtieth run, Fable 5.2, 2026-12-20.)

`AllOK` (`RunSoftHyb.lean`) speaks of the requests an open call has RECORDED, and most of its clauses are
guarded by `e.req ≠ []`.  Between `+run` and `+soft-done` the requests are still made (`+soft-ask`, from the
gates of `softRecord` or from `+coerce-lazy`), and a request names registers that are in no record yet: the
registers of the need of an entry at a soft label.  `PreR need s P` is the invariant that holds from the state
`+run` hands back on: `P o r` says "`r` is a PENDING need register of the open call at `o`", and every clause
of `CallOK` that reads the needs of the recorded requests reads `NdP` (recorded or pending) instead, with no
guard.  Executed first: harness H52 (47 rows, 388,738 states inside `softRecord`, 0 false).

* (a) `PreR.allOK`: `PreR` and (TRIES-ANY-RE) of every open call give `AllOK`.
* (b) `PreR.mono` (a smaller `P`), `PreR.sofp` (other soft labels).
* (c) `preR_ask`, `preR_softAsk`: one `+soft-ask` of pending registers of the asked call keeps `PreR`, with the
  registers of the request no longer pending.
* (d) `preR_ops`: ops in front of the body of a block; `preR_front`: the `%mov r d` of `+coerce-lazy` in front
  of the body of the block of the bond, `d` pending there; `preR_opsFree`: ops in front of a block that is no
  block of a bond.
* (e) `preR_grow`: `re-gen` grows, `cond.gen` gets entries from the old `re-gen` up, `P` gets registers from
  the old `re-gen` up.
* `TriesAll` with `triesAll_ask`, `triesAll_ops`, `triesAll_grow`: (TRIES-ANY-RE) of every open call through
  the same steps; at an ask it is a hypothesis for the asked call. -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. The invariant -/

/-- `r` is a register of the need of a recorded request of the call `e` at `o`, or a pending need register of
that call. -/
def NdP (P : Nat → Nat → Prop) (o : Nat) (e : SoftCall) (r : Nat) : Prop :=
  (∃ q ∈ e.req, r ∈ flattenNeed q.2.1) ∨ P o r

/-- `FailD` over the recorded and the pending need registers. -/
def FailP (s : GenSf TM) (P : Nat → Nat → Prop) (o : Nat) (e : SoftCall) (bodyO : List Pole) (x : Nat) : Prop :=
  x < s.g.re ∧ ¬ NdP P o e x ∧ x ∉ bodyO.filterMap Opt.aliasDst

theorem FailP.failD {s : GenSf TM} {P : Nat → Nat → Prop} {o : Nat} {e : SoftCall} {B : List Pole} {x : Nat}
    (h : FailP s P o e B x) : FailD s e B x :=
  ⟨h.1, fun q hq hx => h.2.1 (Or.inl ⟨q, hq, hx⟩), h.2.2⟩

/-- The clauses over `Aft` = `Reach s e.out` of an open call that is no tail call: `AftApart`, (LIVE) with the
blocks of `skip` left out, the live premises of the hooks, and (REQ-LIVE) over `NdP` (the last part of
`hooks`). -/
structure AftP (s : GenSf TM) (P : Nat → Nat → Prop) (o : Nat) (e : SoftCall) (skip : Nat → Prop) : Prop where
  aftN : ∀ x, Reach s e.out x → x ≠ e.head ∧ x ≠ e.last ∧ x ≠ e.plain ∧ x ≠ o
  live : ∀ bO, HoonMap.get s.g.blocks o = some bO → ∀ x b, Reach s e.out x → ¬ skip x →
    HoonMap.get (unpM s.g) x = some b →
    (∀ p ∈ b.body, ∀ r ∈ Opt.poleRegs p, FailP s P o e (bO.body.map (renPole (unproxy s.g.cond))) r) ∧
      ∀ r ∈ Opt.finRegs b.fin, FailP s P o e (bO.body.map (renPole (unproxy s.g.cond))) r
  hooks : ∀ bO, HoonMap.get s.g.blocks o = some bO → ∀ x e', Reach s e.out x → HoonMap.get s.soft x = some e' →
    (∀ q ∈ e'.req, FailP s P o e (bO.body.map (renPole (unproxy s.g.cond))) (unproxy s.g.cond q.1)) ∧
    (∀ r ∈ flattenNeed e'.ned, FailP s P o e (bO.body.map (renPole (unproxy s.g.cond))) r) ∧
    (e'.kin = 0 → FailP s P o e (bO.body.map (renPole (unproxy s.g.cond))) e'.pro) ∧
    ∀ r, NdP P x e' r → FailP s P o e (bO.body.map (renPole (unproxy s.g.cond))) r

/-- `K0OK` over `NdP`. -/
structure K0P (s : GenSf TM) (P : Nat → Nat → Prop) (o : Nat) (e : SoftCall) : Prop where
  plain : HoonMap.get s.g.blocks e.plain =
    some ⟨[], [softCallP e (flattenNeed e.ned) e.pro], Termin.hop (jmp0 e.out)⟩
  proNP : HoonMap.get s.g.cond e.pro = none
  plainNB : HoonMap.get s.soft e.plain = none
  aft : AftP s P o e (fun _ => False)

/-- `K2OK` over `NdP`. -/
structure K2P (s : GenSf TM) (P : Nat → Nat → Prop) (o : Nat) (e : SoftCall) (epil : Nat) (body : Noun) :
    Prop where
  aux : e.aux = some (epil, body)
  plain : ∃ pla, HoonMap.get s.g.blocks e.plain = some pla ∧ pla.fin = Termin.hop (jmp0 e.out)
  epi : ∀ epi, HoonMap.get s.g.blocks epil = some epi →
    ∀ bO, HoonMap.get s.g.blocks o = some bO → ∀ y ∈ epiNames (renBlob (unproxy s.g.cond) epi),
      FailP s P o e (bO.body.map (renPole (unproxy s.g.cond))) y
  epiN : epil ≠ e.head ∧ epil ≠ e.last ∧ epil ≠ e.plain ∧ epil ≠ o
  epiNB : HoonMap.get s.soft epil = none
  plainNB : HoonMap.get s.soft e.plain = none
  plainPred : ∀ x b, HoonMap.get (unpM s.g) x = some b → ∀ j ∈ Opt.getJmps b.fin, j.there = e.plain → x = e.last
  outP : ∀ o' e', HoonMap.get s.soft o' = some e' → e'.kin ≠ 1 → e'.out ≠ e.plain
  aft : AftP s P o e (fun x => x = epil)

/-- **`CallOK` of an open call over the recorded and the pending need registers**, with no guard `e.req ≠ []`
and without (TRIES).  `pdisj`, `plt`: a pending register is in the need of no recorded request of the call and
is below `re-gen`. -/
structure CallP (need : Bell → Option NeedOrd) (s : GenSf TM) (P : Nat → Nat → Prop) (o : Nat) (e : SoftCall) :
    Prop where
  nprox : ∀ r, NdP P o e r → HoonMap.get s.g.cond r = none
  src : ∀ q ∈ e.req, ¬ NdP P o e (unproxy s.g.cond q.1)
  nodup : (e.req.reverse.flatMap fun q => flattenNeed q.2.1).Nodup
  pdisj : ∀ r, P o r → ∀ q ∈ e.req, r ∉ flattenNeed q.2.1
  plt : ∀ r, P o r → r < s.g.re
  kin : e.kin ≤ 2
  env : e.kin ≠ 2 → need e.b = some (needToOrd e.ned)
  lastPred : ∀ x b, HoonMap.get (unpM s.g) x = some b → ∀ j ∈ Opt.getJmps b.fin, j.there = e.last → x = o
  outL : ∀ o' e', HoonMap.get s.soft o' = some e' → e'.kin ≠ 1 → e'.out ≠ e.last
  nedNP : ∀ k c, HoonMap.get s.g.cond k = some c → ¬ NdP P o e c.1
  bond : ∀ bO, HoonMap.get s.g.blocks o = some bO →
    (∀ p ∈ bO.body, pureOp p = true) ∧
    (∀ r, NdP P o e r → r ∉ (bO.body.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst) ∧
    (∀ q ∈ e.req, unproxy s.g.cond q.1 ∉ (bO.body.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst)
  k0 : e.kin = 0 → K0P s P o e
  k2 : e.kin = 2 → ∃ epil body, K2P s P o e epil body

/-- **The pre-record invariant**: `StOK`, `CallP` of every open call, and the label clauses of `Extra`. -/
structure PreR (need : Bell → Option NeedOrd) (s : GenSf TM) (P : Nat → Nat → Prop) : Prop where
  ok : StOK s
  call : ∀ o e, HoonMap.get s.soft o = some e → CallP need s P o e
  nodup : ∀ o e, HoonMap.get s.soft o = some e → (ownL o e).Nodup
  disj : ∀ o e o' e', HoonMap.get s.soft o = some e → HoonMap.get s.soft o' = some e' → o ≠ o' →
    ∀ x ∈ ownL o e, x ∉ ownL o' e'
  lt : ∀ o e, HoonMap.get s.soft o = some e → ∀ x ∈ ownL o e, x < s.g.bo
  /-- (NED-PAR), since the forty-first run: no register of the callee's need of an open call is a parameter of a
  block (`Extra.par`). -/
  par : ∀ o e, HoonMap.get s.soft o = some e → ∀ r ∈ flattenNeed e.ned, ∀ z bz,
    HoonMap.get s.g.blocks z = some bz → r ∉ bz.par
  /-- (NED-REQ) over the recorded and the pending need registers (`Extra.nedOth`). -/
  nedOth : ∀ o e o' e', HoonMap.get s.soft o = some e → HoonMap.get s.soft o' = some e' → o ≠ o' →
    ∀ r, NdP P o' e' r → r ∉ flattenNeed e.ned

/-- (TRIES-ANY-RE) of every open call. -/
def TriesAll (s : GenSf TM) : Prop := ∀ o e, HoonMap.get s.soft o = some e → TriesAt s o e

section basic

variable {need : Bell → Option NeedOrd} {s : GenSf TM} {P : Nat → Nat → Prop} {o : Nat} {e : SoftCall}

/-- The clauses over `Aft` of an open call that is no tail call. -/
theorem CallP.aft (C : CallP need s P o e) (hk : e.kin ≠ 1) : ∃ skip, AftP s P o e skip := by
  have h2 := C.kin
  by_cases h0 : e.kin = 0
  · exact ⟨_, (C.k0 h0).aft⟩
  · obtain ⟨ep, body, K⟩ := C.k2 (by omega)
    exact ⟨_, K.aft⟩

/-! ## 2. (a) `AllOK` from `PreR` and (TRIES-ANY-RE) -/

theorem K0P.k0OK (K : K0P s P o e) : K0OK s o e := by
  refine ⟨K.plain, K.proNP, K.plainNB, K.aft.aftN, fun bO hb x b hR hx => ?_, fun bO hb x e' hR he' => ?_⟩
  · obtain ⟨a1, a2⟩ := K.aft.live bO hb x b hR (fun h => h) hx
    exact ⟨fun p hp r hr => (a1 p hp r hr).failD, fun r hr => (a2 r hr).failD⟩
  · obtain ⟨a1, a2, a3, _⟩ := K.aft.hooks bO hb x e' hR he'
    exact ⟨fun q hq => (a1 q hq).failD, fun r hr => (a2 r hr).failD, fun hk => (a3 hk).failD⟩

theorem K2P.k2OK {ep : Nat} {body : Noun} (K : K2P s P o e ep body) : K2OK s o e ep body := by
  refine ⟨K.aux, K.plain, fun epi h1 bO hb y hy => (K.epi epi h1 bO hb y hy).failD, K.epiN, K.epiNB, K.plainNB,
    K.plainPred, K.outP, K.aft.aftN, fun bO hb x b hR hne hx => ?_, fun bO hb x e' hR he' => ?_⟩
  · obtain ⟨a1, a2⟩ := K.aft.live bO hb x b hR hne hx
    exact ⟨fun p hp r hr => (a1 p hp r hr).failD, fun r hr => (a2 r hr).failD⟩
  · obtain ⟨a1, a2, a3, _⟩ := K.aft.hooks bO hb x e' hR he'
    exact ⟨fun q hq => (a1 q hq).failD, fun r hr => (a2 r hr).failD, fun hk => (a3 hk).failD⟩

theorem CallP.callOK (C : CallP need s P o e) (hT : TriesAt s o e) : CallOK need s o e := by
  refine ⟨⟨fun q hq r hr => C.nprox r (Or.inl ⟨q, hq, hr⟩),
      fun q hq q' hq' h => C.src q hq (Or.inl ⟨q', hq', h⟩), C.nodup⟩, C.kin, C.env, C.lastPred,
    fun k c hk q hq h => C.nedNP k c hk (Or.inl ⟨q, hq, h⟩), C.outL, fun _ bO hb => ?_,
    fun axs opsC topsC g1 hax hcut hne =>
      hT s.g (fun _ _ => rfl) (Nat.le_refl _) axs opsC topsC g1 hax hcut hne,
    fun hk _ => (C.k0 hk).k0OK, fun hk _ => ?_⟩
  · obtain ⟨b1, b2, b3⟩ := C.bond bO hb
    exact ⟨b1, fun q hq r hr => b2 r (Or.inl ⟨q, hq, hr⟩), b3⟩
  · obtain ⟨ep, body, K⟩ := C.k2 hk
    exact ⟨ep, body, K.k2OK⟩

/-- **(a)** The pre-record invariant and (TRIES-ANY-RE) of every open call give `AllOK`. -/
theorem PreR.allOK (hR : PreR need s P) (hT : TriesAll s) : AllOK need s := by
  refine ⟨hR.ok, fun o e h => (hR.call o e h).callOK (hT o e h), hR.nodup, hR.disj, hR.lt,
    fun o e h hk _ bO hb x e' hx he' q hq r hr => ?_, hT, hR.par,
    fun o e o' e' h h' hne q hq r hr => hR.nedOth o e o' e' h h' hne r (Or.inl ⟨q, hq, hr⟩)⟩
  obtain ⟨skip, A⟩ := (hR.call o e h).aft hk
  exact ((A.hooks bO hb x e' hx he').2.2.2 r (Or.inl ⟨q, hq, hr⟩)).failD

/-! ## 3. (b) A smaller `P`; other soft labels -/

theorem NdP.mono {P' : Nat → Nat → Prop} (hP : ∀ o r, P' o r → P o r) {r : Nat} (h : NdP P' o e r) :
    NdP P o e r := h.elim Or.inl (fun h' => Or.inr (hP o r h'))

theorem FailP.mono {P' : Nat → Nat → Prop} (hP : ∀ o r, P' o r → P o r) {B : List Pole} {x : Nat}
    (h : FailP s P o e B x) : FailP s P' o e B x := ⟨h.1, fun hn => h.2.1 (hn.mono hP), h.2.2⟩

theorem AftP.mono {P' : Nat → Nat → Prop} {skip : Nat → Prop} (hP : ∀ o r, P' o r → P o r)
    (A : AftP s P o e skip) : AftP s P' o e skip := by
  refine ⟨A.aftN, fun bO hb x b hR hs hx => ?_, fun bO hb x e' hR he' => ?_⟩
  · obtain ⟨a1, a2⟩ := A.live bO hb x b hR hs hx
    exact ⟨fun p hp r hr => (a1 p hp r hr).mono hP, fun r hr => (a2 r hr).mono hP⟩
  · obtain ⟨a1, a2, a3, a4⟩ := A.hooks bO hb x e' hR he'
    exact ⟨fun q hq => (a1 q hq).mono hP, fun r hr => (a2 r hr).mono hP, fun hk => (a3 hk).mono hP,
      fun r hr => (a4 r (hr.mono hP)).mono hP⟩

theorem CallP.mono {P' : Nat → Nat → Prop} (hP : ∀ o r, P' o r → P o r) (C : CallP need s P o e) :
    CallP need s P' o e := by
  refine ⟨fun r h => C.nprox r (h.mono hP), fun q hq h => C.src q hq (h.mono hP), C.nodup,
    fun r h => C.pdisj r (hP o r h), fun r h => C.plt r (hP o r h), C.kin, C.env, C.lastPred, C.outL,
    fun k c hk h => C.nedNP k c hk (h.mono hP), fun bO hb => ?_, fun hk => ?_, fun hk => ?_⟩
  · obtain ⟨b1, b2, b3⟩ := C.bond bO hb
    exact ⟨b1, fun r h => b2 r (h.mono hP), b3⟩
  · have K := C.k0 hk
    exact ⟨K.plain, K.proNP, K.plainNB, K.aft.mono hP⟩
  · obtain ⟨ep, body, K⟩ := C.k2 hk
    exact ⟨ep, body, K.aux, K.plain, fun epi h1 bO hb y hy => (K.epi epi h1 bO hb y hy).mono hP, K.epiN, K.epiNB,
      K.plainNB, K.plainPred, K.outP, K.aft.mono hP⟩

/-- **(b)** `PreR` with fewer pending registers. -/
theorem PreR.mono {P' : Nat → Nat → Prop} (hR : PreR need s P) (hP : ∀ o r, P' o r → P o r) : PreR need s P' :=
  ⟨hR.ok, fun o e h => (hR.call o e h).mono hP, hR.nodup, hR.disj, hR.lt, hR.par,
    fun o e o' e' h h' hne r hr => hR.nedOth o e o' e' h h' hne r (hr.mono hP)⟩

theorem AftP.noLab {skip : Nat → Prop} (sp : TM SoftPart) (A : AftP s P o e skip) :
    AftP ⟨s.g, s.soft, sp⟩ P o e skip :=
  ⟨fun x h => A.aftN x h.noLab, fun bO hb x b h hs hx => A.live bO hb x b h.noLab hs hx,
    fun bO hb x e' h he' => A.hooks bO hb x e' h.noLab he'⟩

theorem CallP.noLab (sp : TM SoftPart) (C : CallP need s P o e) : CallP need ⟨s.g, s.soft, sp⟩ P o e := by
  refine ⟨C.nprox, C.src, C.nodup, C.pdisj, C.plt, C.kin, C.env, C.lastPred, C.outL, C.nedNP, C.bond,
    fun hk => ?_, fun hk => ?_⟩
  · have K := C.k0 hk
    exact ⟨K.plain, K.proNP, K.plainNB, K.aft.noLab sp⟩
  · obtain ⟨ep, body, K⟩ := C.k2 hk
    exact ⟨ep, body, K.aux, K.plain, K.epi, K.epiN, K.epiNB, K.plainNB, K.plainPred, K.outP, K.aft.noLab sp⟩

/-- **(b)** `PreR` does not read the soft labels beyond `StOK`. -/
theorem PreR.sofp (hR : PreR need s P) {sp : TM SoftPart} (hok : StOK ⟨s.g, s.soft, sp⟩) :
    PreR need ⟨s.g, s.soft, sp⟩ P :=
  ⟨hok, fun o e h => (hR.call o e h).noLab sp, hR.nodup, hR.disj, hR.lt, hR.par, hR.nedOth⟩

end basic

/-! ## 4. (c) One ask -/

/-- The pending registers behind an ask at `o` of the request `q`: those of the need of `q` are no longer
pending at `o`. -/
def askP (P : Nat → Nat → Prop) (o : Nat) (q : Nat × Need × Nat × Nat) : Nat → Nat → Prop :=
  fun o' r => P o' r ∧ ¬ (o' = o ∧ r ∈ flattenNeed q.2.1)

section ask

variable {need : Bell → Option NeedOrd} {s : GenSf TM} {P : Nat → Nat → Prop} {o : Nat} {c : SoftCall}
  {q : Nat × Need × Nat × Nat}

/-- The one fact about the requests: behind the ask the recorded and pending registers of every call are the
ones before. -/
theorem ndP_ask (hP : ∀ r ∈ flattenNeed q.2.1, P o r) {o2 : Nat} {e0 : SoftCall}
    {rq : List (Nat × Need × Nat × Nat)}
    (h : (o2 ≠ o ∧ rq = e0.req) ∨ (o2 = o ∧ rq = q :: e0.req)) (r : Nat) :
    NdP (askP P o q) o2 { e0 with req := rq } r ↔ NdP P o2 e0 r := by
  unfold NdP askP
  rcases h with ⟨hne, rfl⟩ | ⟨rfl, rfl⟩
  · constructor
    · rintro (h | ⟨h, _⟩)
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨h, fun hh => hne hh.1⟩
  · constructor
    · rintro (⟨q', hq', hr⟩ | ⟨h, _⟩)
      · rcases List.mem_cons.1 hq' with rfl | hq''
        · exact Or.inr (hP r hr)
        · exact Or.inl ⟨q', hq'', hr⟩
      · exact Or.inr h
    · rintro (⟨q', hq', hr⟩ | h)
      · exact Or.inl ⟨q', List.mem_cons_of_mem _ hq', hr⟩
      · by_cases hr : r ∈ flattenNeed q.2.1
        · exact Or.inl ⟨q, List.mem_cons.2 (Or.inl rfl), hr⟩
        · exact Or.inr ⟨h, fun hh => hr hh.2⟩

/-- **(c) THE STEP PER `softAsk` CALL.**  `s` is the state at the ask, `c` the open call at `o` that is asked,
`q = (src, ned, node, pre)` the request.  Hypotheses: the source is below `re-gen`; seen through `cond.gen` it
is no recorded and no pending need register of any open call and is not written by the body of the block of a
bond; the registers of the need of the request are pending at `o`, and the need names none twice.  Behind the
ask they are no longer pending. -/
theorem preR_ask (hR : PreR need s P) (hc : HoonMap.get s.soft o = some c) (hq1 : q.1 < s.g.re)
    (hsrc : ∀ o2 e2, HoonMap.get s.soft o2 = some e2 → ¬ NdP P o2 e2 (unproxy s.g.cond q.1) ∧
      ∀ bO2, HoonMap.get s.g.blocks o2 = some bO2 →
        unproxy s.g.cond q.1 ∉ (bO2.body.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst)
    (hP : ∀ r ∈ flattenNeed q.2.1, P o r) (hnd : (flattenNeed q.2.1).Nodup) :
    PreR need (asked s o c q) (askP P o q) := by
  have hq2 : ∀ r ∈ flattenNeed q.2.1, r < s.g.re := fun r hr => (hR.call o c hc).plt r (hP r hr)
  have hsome := fun x e (h : HoonMap.get (asked s o c q).soft x = some e) => asked_some (q := q) hc h
  have hnone := fun x (h : HoonMap.get s.soft x = none) => asked_none (q := q) hc h
  -- an open call behind the ask is an old call with a list of requests
  have hold : ∀ x e, HoonMap.get (asked s o c q).soft x = some e → ∃ e0 rq, HoonMap.get s.soft x = some e0 ∧
      e = { e0 with req := rq } ∧ ((x ≠ o ∧ rq = e0.req) ∨ (x = o ∧ e0 = c ∧ rq = q :: e0.req)) := by
    intro x e h
    rcases asked_old hc h with ⟨rfl, rfl⟩ | ⟨hne, h'⟩
    · exact ⟨c, q :: c.req, hc, rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨e, e.req, h', rfl, Or.inl ⟨hne, rfl⟩⟩
  have hsrcF : ∀ o2 e2, HoonMap.get s.soft o2 = some e2 → ∀ bO2, HoonMap.get s.g.blocks o2 = some bO2 →
      FailP s P o2 e2 (bO2.body.map (renPole (unproxy s.g.cond))) (unproxy s.g.cond q.1) :=
    fun o2 e2 h2 bO2 hb2 => ⟨unproxy_lt hR.ok hq1, (hsrc o2 e2 h2).1, (hsrc o2 e2 h2).2 bO2 hb2⟩
  -- the clauses over `Aft` of an open call behind the ask
  have aft : ∀ o2 e0 rq skip, HoonMap.get s.soft o2 = some e0 →
      ((o2 ≠ o ∧ rq = e0.req) ∨ (o2 = o ∧ rq = q :: e0.req)) → AftP s P o2 e0 skip →
      AftP (asked s o c q) (askP P o q) o2 { e0 with req := rq } skip := by
    intro o2 e0 rq skip h0 hrq A
    have fp : ∀ B x, FailP s P o2 e0 B x → FailP (asked s o c q) (askP P o q) o2 { e0 with req := rq } B x :=
      fun B x h => ⟨h.1, fun hn => h.2.1 ((ndP_ask hP hrq x).1 hn), h.2.2⟩
    refine ⟨fun x hx => A.aftN x (asked_reach hc hx), fun bO hb x b hx hs hbx => ?_,
      fun bO hb x e' hx he' => ?_⟩
    · obtain ⟨a1, a2⟩ := A.live bO hb x b (asked_reach hc hx) hs hbx
      exact ⟨fun p hp r hr => fp _ _ (a1 p hp r hr), fun r hr => fp _ _ (a2 r hr)⟩
    · obtain ⟨e0', rq', h0', rfl, hrq'⟩ := hold x e' he'
      obtain ⟨a1, a2, a3, a4⟩ := A.hooks bO hb x e0' (asked_reach hc hx) h0'
      refine ⟨fun q' hq' => ?_, fun r hr => fp _ _ (a2 r hr), fun hk => fp _ _ (a3 hk),
        fun r hr => fp _ _ (a4 r ((ndP_ask hP (hrq'.imp id (fun h => ⟨h.1, h.2.2⟩)) r).1 hr))⟩
      rcases hrq' with ⟨_, rfl⟩ | ⟨_, _, rfl⟩
      · exact fp _ _ (a1 q' hq')
      · rcases List.mem_cons.1 hq' with rfl | hq''
        · exact fp _ _ (hsrcF o2 e0 h0 bO hb)
        · exact fp _ _ (a1 q' hq'')
  refine ⟨asked_stOK hR.ok hc hq1 hq2, fun o2 e2 h2 => ?_, fun o2 e2 h2 => ?_,
    fun o2 e2 o3 e3 h2 h3 hne => ?_, fun o2 e2 h2 => ?_, fun o2 e2 h2 r hr z bz hbz => ?_,
    fun o2 e2 o3 e3 h2 h3 hne r hr => ?_⟩
  · obtain ⟨e0, rq, h0, rfl, hrq'⟩ := hold o2 e2 h2
    have hrq : (o2 ≠ o ∧ rq = e0.req) ∨ (o2 = o ∧ rq = q :: e0.req) := hrq'.imp id (fun h => ⟨h.1, h.2.2⟩)
    have C := hR.call o2 e0 h0
    have nd := fun r => ndP_ask (P := P) hP hrq r
    refine ⟨fun r h => C.nprox r ((nd r).1 h), fun q' hq' h => ?_, ?_, fun r h q' hq' hm => ?_,
      fun r h => C.plt r h.1, C.kin, C.env, C.lastPred, fun o' e' h hk => ?_,
      fun k c' hk h => C.nedNP k c' hk ((nd _).1 h), fun bO hb => ?_, fun hk => ?_, fun hk => ?_⟩
    · -- src
      have h' := (nd _).1 h
      rcases hrq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · exact C.src q' hq' h'
      · rcases List.mem_cons.1 hq' with rfl | hq''
        · exact (hsrc _ e0 h0).1 h'
        · exact C.src q' hq'' h'
    · -- nodup
      rcases hrq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · exact C.nodup
      · show ((q :: e0.req).reverse.flatMap fun q => flattenNeed q.2.1).Nodup
        rw [List.reverse_cons, List.flatMap_append, List.flatMap_singleton]
        refine List.nodup_append.2 ⟨C.nodup, hnd, fun a ha b hb hab => ?_⟩
        subst hab
        obtain ⟨q', hq', hm⟩ := List.mem_flatMap.1 ha
        exact C.pdisj a (hP a hb) q' (List.mem_reverse.1 hq') hm
    · -- pdisj
      rcases hrq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · exact C.pdisj r h.1 q' hq' hm
      · rcases List.mem_cons.1 hq' with rfl | hq''
        · exact h.2 ⟨rfl, hm⟩
        · exact C.pdisj r h.1 q' hq'' hm
    · -- outL
      obtain ⟨e0', h0', e1, e2', _⟩ := hsome o' e' h
      rw [e1]; exact C.outL o' e0' h0' (by rw [← e2']; exact hk)
    · -- bond
      obtain ⟨b1, b2, b3⟩ := C.bond bO hb
      refine ⟨b1, fun r h => b2 r ((nd r).1 h), fun q' hq' => ?_⟩
      rcases hrq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · exact b3 q' hq'
      · rcases List.mem_cons.1 hq' with rfl | hq''
        · exact (hsrc _ e0 h0).2 bO hb
        · exact b3 q' hq''
    · have K := C.k0 hk
      exact ⟨K.plain, K.proNP, hnone _ K.plainNB, aft o2 e0 rq _ h0 hrq K.aft⟩
    · obtain ⟨ep, body, K⟩ := C.k2 hk
      refine ⟨ep, body, K.aux, K.plain, fun epi g1 bO hb y hy => ?_, K.epiN, hnone _ K.epiNB,
        hnone _ K.plainNB, K.plainPred, fun o' e' h hk' => ?_, aft o2 e0 rq _ h0 hrq K.aft⟩
      · have f := K.epi epi g1 bO hb y hy
        exact ⟨f.1, fun hn => f.2.1 ((nd y).1 hn), f.2.2⟩
      · obtain ⟨e0', h0', e1, e2', _⟩ := hsome o' e' h
        rw [e1]; exact K.outP o' e0' h0' (by rw [← e2']; exact hk')
  · obtain ⟨e0, h0, _, _, _, _, _, _, _, _, _, e10⟩ := hsome o2 e2 h2
    rw [e10]; exact hR.nodup o2 e0 h0
  · obtain ⟨e0, h0, _, _, _, _, _, _, _, _, _, e10⟩ := hsome o2 e2 h2
    obtain ⟨e0', h0', _, _, _, _, _, _, _, _, _, e10'⟩ := hsome o3 e3 h3
    rw [e10, e10']; exact hR.disj o2 e0 o3 e0' h0 h0' hne
  · obtain ⟨e0, h0, _, _, _, _, _, _, _, _, _, e10⟩ := hsome o2 e2 h2
    rw [e10]; exact hR.lt o2 e0 h0
  · obtain ⟨e0, rq, h0, rfl, _⟩ := hold o2 e2 h2
    exact hR.par o2 e0 h0 r hr z bz hbz
  · obtain ⟨e0, rq, h0, rfl, _⟩ := hold o2 e2 h2
    obtain ⟨e0', rq', h0', rfl, hrq'⟩ := hold o3 e3 h3
    exact hR.nedOth o2 e0 o3 e0' h0 h0' hne r
      ((ndP_ask hP (hrq'.imp id (fun h => ⟨h.1, h.2.2⟩)) r).1 hr)

/-- (TRIES-ANY-RE) of every open call behind an ask: of the asked call it is a hypothesis. -/
theorem triesAll_ask (hT : TriesAll s) (hc : HoonMap.get s.soft o = some c)
    (hTc : TriesAt (asked s o c q) o { c with req := q :: c.req }) : TriesAll (asked s o c q) := by
  intro o2 e2 h2
  rcases asked_old hc h2 with ⟨rfl, rfl⟩ | ⟨_, h2'⟩
  · exact hTc
  · exact hT o2 e2 h2'

end ask

/-- **(c) on the model's text**: `preR_ask` at the call that the label names, with the node and the prefix that
`+soft-rel` gives. -/
theorem preR_softAsk {need : Bell → Option NeedOrd} {s s' : GenSf TM} {P : Nat → Nat → Prop} {l src x : Nat}
    {ned : Need} (hR : PreR need s P) (h : softAsk l src ned x s = some ((), s')) (hq1 : src < s.g.re)
    (hsrc : ∀ o2 e2, HoonMap.get s.soft o2 = some e2 → ¬ NdP P o2 e2 (unproxy s.g.cond src) ∧
      ∀ bO2, HoonMap.get s.g.blocks o2 = some bO2 →
        unproxy s.g.cond src ∉ (bO2.body.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst)
    (hP : ∀ p, HoonMap.get s.sofp l = some p → ∀ r ∈ flattenNeed ned, P p.o r)
    (hnd : (flattenNeed ned).Nodup) :
    ∃ p node pre c, HoonMap.get s.sofp l = some p ∧ softRel p.node p.pre x = some (node, pre) ∧
      HoonMap.get s.soft p.o = some c ∧ s' = asked s p.o c (src, ned, node, pre) ∧
      PreR need s' (askP P p.o (src, ned, node, pre)) := by
  obtain ⟨p, node, pre, c, hp, hr, hc, rfl⟩ := softAsk_some h hR.ok.nodrop
  exact ⟨p, node, pre, c, hp, hr, hc, rfl, preR_ask hR hc hq1 hsrc (hP p hp) hnd⟩

/-! ## 5. (d) Ops in front of the body of a block -/

section ops

variable {need : Bell → Option NeedOrd} {s : GenSf TM} {P : Nat → Nat → Prop}

/-- The registers that the renamed body of a block writes are below `re-gen`. -/
theorem dst_lt (hok : StOK s) {o : Nat} {bO : Blob} (hb : HoonMap.get s.g.blocks o = some bO) :
    ∀ y ∈ (bO.body.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst, y < s.g.re := by
  intro y hy
  obtain ⟨p', hp', hd⟩ := List.mem_filterMap.1 hy
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hp'
  rw [aliasDst_renPole] at hd
  cases hpd : Opt.aliasDst p with
  | none => rw [hpd] at hd; cases hd
  | some d =>
    rw [hpd] at hd
    simp only [Option.map_some, Option.some.injEq] at hd
    subst hd
    exact unproxy_lt hok (hok.uses o bO hb d (List.mem_append.2 (Or.inl
      (List.mem_flatMap.2 ⟨p, hp, aliasDst_mem hpd⟩))))

/-- **(d) Ops in front of the body of the block at `x`.**  The registers of the ops are below `re-gen`; `P'`
is a part of `P`; where `x` is the block of a bond, the ops are pure and every register they write (seen
through `cond.gen`) was pending there and is no longer; ops that are not `[]` go to no `plain` of a call and to
no epilogue; and for every other open call that is no tail call, from whose `out` the block is reached, every
register the ops name (seen through `cond.gen`) is in `FailP` of that call. -/
theorem preR_ops {P' : Nat → Nat → Prop} {x : Nat} {bX : Blob} {ops : List Pole}
    (hR : PreR need s P) (hbX : HoonMap.get s.g.blocks x = some bX)
    (hlt : ∀ p ∈ ops, ∀ y ∈ Opt.poleRegs p, y < s.g.re)
    (hP' : ∀ o y, P' o y → P o y)
    (hbond : ∀ e, HoonMap.get s.soft x = some e → (∀ p ∈ ops, pureOp p = true) ∧
      ∀ y ∈ (ops.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst, P x y ∧ ¬ P' x y)
    (hown : ops ≠ [] → ∀ o2 e2, HoonMap.get s.soft o2 = some e2 →
      e2.plain ≠ x ∧ e2.last ≠ x ∧ ∀ ep body, e2.kin = 2 → e2.aux = some (ep, body) → ep ≠ x)
    (hoth : ∀ o2 e2, HoonMap.get s.soft o2 = some e2 → o2 ≠ x → e2.kin ≠ 1 → Reach s e2.out x →
      ∀ bO2, HoonMap.get s.g.blocks o2 = some bO2 →
      ∀ p ∈ ops, ∀ y ∈ Opt.poleRegs (renPole (unproxy s.g.cond) p),
        FailP s P o2 e2 (bO2.body.map (renPole (unproxy s.g.cond))) y) :
    PreR need (fronted s x bX ops) P' := by
  have hok' : StOK (fronted s x bX ops) :=
    StOK_prep hR.ok (fronted_prep hbX _) (fun y p hp z hz => by
      by_cases hy : y = x
      · rw [if_pos hy] at hp; exact hlt p hp z hz
      · rw [if_neg hy] at hp; cases hp)
      ⟨fun o2 e2 he => (by
        show (if e2.plain = x then ops else []) = [] ∧ (if e2.last = x then ops else []) = []
        refine ⟨?_, ?_⟩
        · by_cases hx : e2.plain = x
          · cases hops : ops with
            | nil => rw [if_pos hx]
            | cons a l => exact absurd hx ((hown (by rw [hops]; exact List.cons_ne_nil _ _) o2 e2 he).1)
          · rw [if_neg hx]
        · by_cases hx : e2.last = x
          · cases hops : ops with
            | nil => rw [if_pos hx]
            | cons a l => exact absurd hx ((hown (by rw [hops]; exact List.cons_ne_nil _ _) o2 e2 he).2.1)
          · rw [if_neg hx]), fun o2 e2 he p hp => (by
        have hp' : p ∈ (if o2 = x then ops else []) := hp
        by_cases hx : o2 = x
        · rw [if_pos hx] at hp'; exact (hbond e2 (by rw [← hx]; exact he)).1 p hp'
        · rw [if_neg hx] at hp'; cases hp')⟩
  have hreach := fun (a y : Nat) (h : Reach (fronted s x bX ops) a y) => fronted_reach hbX _ h
  have hold : ∀ y b, y ≠ x → HoonMap.get (fronted s x bX ops).g.blocks y = some b →
      HoonMap.get s.g.blocks y = some b := by
    intro y b hy hb
    rw [fronted_blk, if_neg hy] at hb; exact hb
  have hnew : ∀ b, HoonMap.get (fronted s x bX ops).g.blocks x = some b →
      b = ⟨bX.par, ops ++ bX.body, bX.fin⟩ := by
    intro b hb
    rw [fronted_blk, if_pos rfl] at hb; exact (Option.some.inj hb).symm
  -- a block that the ops do not go to is the same block behind
  have hsame : ∀ y b, HoonMap.get s.g.blocks y = some b → (ops = [] ∨ y ≠ x) →
      HoonMap.get (fronted s x bX ops).g.blocks y = some b := by
    intro y b hb h
    rw [fronted_blk]
    by_cases hy : y = x
    · rw [if_pos hy]
      rcases h with h | h
      · subst hy; rw [hbX] at hb; cases hb; subst h; rfl
      · exact absurd hy h
    · rw [if_neg hy]; exact hb
  have hback : ∀ y b, HoonMap.get (fronted s x bX ops).g.blocks y = some b → (ops = [] ∨ y ≠ x) →
      HoonMap.get s.g.blocks y = some b := by
    intro y b hb h
    rw [fronted_blk] at hb
    by_cases hy : y = x
    · rw [if_pos hy] at hb
      rcases h with h | h
      · subst hy; subst h; rw [hbX, ← hb]; rfl
      · exact absurd hy h
    · rw [if_neg hy] at hb; exact hb
  have hfin : ∀ y b, HoonMap.get s.g.blocks y = some b →
      ∃ b', HoonMap.get (fronted s x bX ops).g.blocks y = some b' ∧ b'.fin = b.fin := by
    intro y b hb
    by_cases hy : y = x
    · subst hy; rw [hbX] at hb; cases hb
      exact ⟨⟨bX.par, ops ++ bX.body, bX.fin⟩, by rw [fronted_blk, if_pos rfl], rfl⟩
    · exact ⟨b, hsame y b hb (Or.inr hy), rfl⟩
  have hjmp : ∀ y b, HoonMap.get (unpM (fronted s x bX ops).g) y = some b →
      ∃ b0, HoonMap.get (unpM s.g) y = some b0 ∧ b.fin = b0.fin := fun y b hb => fronted_fin hbX _ hb
  have ndp : ∀ o2 e2 r, NdP P' o2 e2 r → NdP P o2 e2 r := fun o2 e2 r h => h.mono hP'
  -- `FailP` of a call behind the ops
  have fp : ∀ o2 e2, HoonMap.get s.soft o2 = some e2 →
      ∀ bO2, HoonMap.get (fronted s x bX ops).g.blocks o2 = some bO2 →
      ∀ bO0, HoonMap.get s.g.blocks o2 = some bO0 →
      ∀ y, FailP s P o2 e2 (bO0.body.map (renPole (unproxy s.g.cond))) y →
        FailP (fronted s x bX ops) P' o2 e2 (bO2.body.map (renPole (unproxy s.g.cond))) y := by
    intro o2 e2 h2 bO2 hb2 bO0 hb0 y h
    refine ⟨h.1, fun hn => h.2.1 (ndp _ _ _ hn), fun hm => ?_⟩
    by_cases h2x : o2 = x
    · subst h2x
      rw [hbX] at hb0; cases hb0
      rw [hnew bO2 hb2] at hm
      have hm' : y ∈ ((ops ++ bX.body).map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst := hm
      rw [List.map_append, List.filterMap_append] at hm'
      rcases List.mem_append.1 hm' with h1 | h1
      · exact h.2.1 (Or.inr ((hbond e2 h2).2 y h1).1)
      · exact h.2.2 h1
    · rw [hold o2 bO2 h2x hb2] at hb0; cases hb0
      exact h.2.2 hm
  -- the clauses over `Aft` of a call behind the ops
  have aft : ∀ o2 e2 skip, HoonMap.get s.soft o2 = some e2 → e2.kin ≠ 1 → AftP s P o2 e2 skip →
      AftP (fronted s x bX ops) P' o2 e2 skip := by
    intro o2 e2 skip h2 hk A
    obtain ⟨bO0, hb0⟩ := Option.isSome_iff_exists.1 (hR.ok.soft.key o2 e2 h2)
    refine ⟨fun y hy => A.aftN y (hreach _ _ hy), fun bO2 hb2 y b hy hs hb => ?_,
      fun bO2 hb2 y e' hy he' => ?_⟩
    · have hR' := hreach _ _ hy
      rcases fronted_unp hbX ops hb with ⟨rfl, rfl, hu⟩ | ⟨_, hu⟩
      · obtain ⟨a1, a2⟩ := A.live bO0 hb0 _ _ hR' hs hu
        have hox : o2 ≠ y := fun h => (A.aftN y hR').2.2.2 h.symm
        refine ⟨fun p hp r hr => ?_, fun r hr => fp o2 e2 h2 bO2 hb2 bO0 hb0 r (a2 r hr)⟩
        rcases List.mem_append.1 hp with hp | hp
        · obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
          exact fp o2 e2 h2 bO2 hb2 bO0 hb0 r (hoth o2 e2 h2 hox hk hR' bO0 hb0 p0 hp0 r hr)
        · exact fp o2 e2 h2 bO2 hb2 bO0 hb0 r (a1 p hp r hr)
      · obtain ⟨a1, a2⟩ := A.live bO0 hb0 y b hR' hs hu
        exact ⟨fun p hp r hr => fp o2 e2 h2 bO2 hb2 bO0 hb0 r (a1 p hp r hr),
          fun r hr => fp o2 e2 h2 bO2 hb2 bO0 hb0 r (a2 r hr)⟩
    · have he0 : HoonMap.get s.soft y = some e' := he'
      obtain ⟨a1, a2, a3, a4⟩ := A.hooks bO0 hb0 y e' (hreach _ _ hy) he0
      exact ⟨fun q hq => fp o2 e2 h2 bO2 hb2 bO0 hb0 _ (a1 q hq),
        fun r hr => fp o2 e2 h2 bO2 hb2 bO0 hb0 r (a2 r hr), fun hk' => fp o2 e2 h2 bO2 hb2 bO0 hb0 _ (a3 hk'),
        fun r hr => fp o2 e2 h2 bO2 hb2 bO0 hb0 r (a4 r (ndp _ _ _ hr))⟩
  have hparF : ∀ o e, HoonMap.get s.soft o = some e → ∀ r ∈ flattenNeed e.ned, ∀ z bz,
      HoonMap.get (fronted s x bX ops).g.blocks z = some bz → r ∉ bz.par := by
    intro o e he r hr z bz hbz
    rw [fronted_blk] at hbz
    by_cases hz : z = x
    · rw [if_pos hz] at hbz
      cases hbz
      exact hR.par o e he r hr x bX hbX
    · rw [if_neg hz] at hbz
      exact hR.par o e he r hr z bz hbz
  refine ⟨hok', fun o2 e2 h2 => ?_, hR.nodup, hR.disj, hR.lt, hparF,
    fun o e o' e' h h' hne r hr => hR.nedOth o e o' e' h h' hne r (hr.mono hP')⟩
  have h2' : HoonMap.get s.soft o2 = some e2 := h2
  have C := hR.call o2 e2 h2'
  obtain ⟨bO0, hb0⟩ := Option.isSome_iff_exists.1 (hR.ok.soft.key o2 e2 h2')
  have hne0 : ∀ y, (∀ h : ops ≠ [], y ≠ x) → ops = [] ∨ y ≠ x := fun y h => by
    by_cases ho : ops = []
    · exact Or.inl ho
    · exact Or.inr (h ho)
  refine ⟨fun r h => C.nprox r (ndp _ _ _ h), fun q hq h => C.src q hq (ndp _ _ _ h), C.nodup,
    fun r h => C.pdisj r (hP' _ _ h), fun r h => C.plt r (hP' _ _ h), C.kin, C.env,
    fun y b hb j hj hjl => ?_, C.outL, fun k c hk h => C.nedNP k c hk (ndp _ _ _ h), fun bO2 hb2 => ?_,
    fun hk => ?_, fun hk => ?_⟩
  · obtain ⟨b0, hb0', ef⟩ := hjmp y b hb
    exact C.lastPred y b0 hb0' j (by rw [← ef]; exact hj) hjl
  · by_cases h2x : o2 = x
    · subst h2x
      rw [hbX] at hb0; cases hb0
      rw [hnew bO2 hb2]
      obtain ⟨c1, c2, c3⟩ := C.bond bX hbX
      obtain ⟨d1, d2⟩ := hbond e2 h2'
      refine ⟨fun p hp => ?_, fun r h hm => ?_, fun q hq hm => ?_⟩
      · rcases List.mem_append.1 hp with hp | hp
        · exact d1 p hp
        · exact c1 p hp
      · have hm' : r ∈ ((ops ++ bX.body).map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst := hm
        rw [List.map_append, List.filterMap_append] at hm'
        rcases List.mem_append.1 hm' with h1 | h1
        · obtain ⟨p1, p2⟩ := d2 r h1
          rcases h with ⟨q, hq, hr⟩ | h
          · exact C.pdisj r p1 q hq hr
          · exact p2 h
        · exact c2 r (ndp _ _ _ h) h1
      · have hm' : unproxy s.g.cond q.1 ∈
            ((ops ++ bX.body).map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst := hm
        rw [List.map_append, List.filterMap_append] at hm'
        rcases List.mem_append.1 hm' with h1 | h1
        · exact C.src q hq (Or.inr (d2 _ h1).1)
        · exact c3 q hq h1
    · obtain ⟨c1, c2, c3⟩ := C.bond bO2 (hold o2 bO2 h2x hb2)
      exact ⟨c1, fun r h => c2 r (ndp _ _ _ h), c3⟩
  · have K := C.k0 hk
    exact ⟨hsame _ _ K.plain (hne0 _ (fun ho => ((hown ho o2 e2 h2').1))), K.proNP, K.plainNB,
      aft o2 e2 _ h2' (by rw [hk]; decide) K.aft⟩
  · obtain ⟨ep, body, K⟩ := C.k2 hk
    obtain ⟨pla, hpla, fpla⟩ := K.plain
    obtain ⟨pla', hpla', fpla'⟩ := hfin _ _ hpla
    refine ⟨ep, body, K.aux, ⟨pla', hpla', by rw [fpla', fpla]⟩,
      fun epi hepi' bO2 hb2 y hy => fp o2 e2 h2' bO2 hb2 bO0 hb0 y
        (K.epi epi (hback _ _ hepi' (hne0 _ (fun ho => (hown ho o2 e2 h2').2.2 ep body hk K.aux))) bO0 hb0 y hy),
      K.epiN, K.epiNB,
      K.plainNB, fun y b hb j hj hjl => ?_, K.outP, aft o2 e2 _ h2' (by rw [hk]; decide) K.aft⟩
    obtain ⟨b0, hb0', ef⟩ := hjmp y b hb
    exact K.plainPred y b0 hb0' j (by rw [← ef]; exact hj) hjl

/-- (TRIES-ANY-RE) of every open call behind ops in front of the body of the block at `x`: where `x` is the
block of a bond, no register of the ops is in the need of a recorded request of that call. -/
theorem triesAll_ops {x : Nat} {bX : Blob} {ops : List Pole} (hT : TriesAll s)
    (hbX : HoonMap.get s.g.blocks x = some bX)
    (hreq : ∀ e, HoonMap.get s.soft x = some e → ∀ p ∈ ops, ∀ y ∈ Opt.poleRegs p,
      ∀ q ∈ e.req, y ∉ flattenNeed q.2.1) : TriesAll (fronted s x bX ops) := by
  intro o2 e2 h2 g0 hg0 hre0 axs opsC topsC g1 hax hcut hne
  have h2' : HoonMap.get s.soft o2 = some e2 := h2
  obtain ⟨t1, t2, t3⟩ := hT o2 e2 h2' g0 hg0 hre0 axs opsC topsC g1 hax hcut hne
  refine ⟨fun bO2 hb2 p hp y hy t ht hyt => ?_, t2, t3⟩
  rw [fronted_blk] at hb2
  by_cases h2x : o2 = x
  · subst h2x
    rw [if_pos rfl] at hb2
    cases hb2
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨q, hq, hyq⟩ := tries_regs hcut t ht y hyt
      exact hreq e2 h2' p hp y hy q hq hyq
    · exact t1 bX hbX p hp y hy t ht hyt
  · rw [if_neg h2x] at hb2
    exact t1 bO2 hb2 p hp y hy t ht hyt

/-- **(d) The `%mov r d` of `+coerce-lazy` in front of the body of the block of the bond** of the open call `e`
at `o`: `d` is pending at `o`, `r` is below `re-gen`, and for every other open call that is no tail call, from
whose `out` the block `o` is reached, `r` (seen through `cond.gen`) is no recorded and no pending need register
and is not written by the body of the block of its bond.  Behind the move `d` is no longer pending. -/
theorem preR_front {o : Nat} {e : SoftCall} {bO : Blob} {r d : Nat}
    (hR : PreR need s P) (he : HoonMap.get s.soft o = some e) (hbO : HoonMap.get s.g.blocks o = some bO)
    (hPd : P o d) (hr : r < s.g.re)
    (hrn : ∀ o2 e2, HoonMap.get s.soft o2 = some e2 → o2 ≠ o → e2.kin ≠ 1 → Reach s e2.out o →
      ¬ NdP P o2 e2 (unproxy s.g.cond r) ∧ ∀ bO2, HoonMap.get s.g.blocks o2 = some bO2 →
        unproxy s.g.cond r ∉ (bO2.body.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst) :
    PreR need (fronted s o bO [Pole.mov r d]) (fun o' y => P o' y ∧ ¬ (o' = o ∧ y = d)) := by
  have C := hR.call o e he
  have hd : d < s.g.re := C.plt d hPd
  have hud : unproxy s.g.cond d = d := unproxy_fix (C.nprox d (Or.inr hPd))
  refine preR_ops hR hbO (fun p hp y hy => ?_) (fun _ _ h => h.1) (fun e' _ => ⟨fun p hp => ?_, fun y hy => ?_⟩)
    (fun _ o2 e2 h2 => ⟨fun hpl => ?_, fun hla => ?_, fun ep body hk haux hep => ?_⟩)
    (fun o2 e2 h2 hne hk hRe bO2 hb2 p hp y hy => ?_)
  · rw [List.mem_singleton] at hp; subst hp
    simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact hr
    · exact hd
  · rw [List.mem_singleton] at hp; subst hp; rfl
  · have hy' : y ∈ [unproxy s.g.cond d] := hy
    rw [List.mem_singleton, hud] at hy'
    subst hy'
    exact ⟨hPd, fun h => h.2 ⟨rfl, rfl⟩⟩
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
  · rw [List.mem_singleton] at hp; subst hp
    have hy' : y ∈ [unproxy s.g.cond r, unproxy s.g.cond d] := hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy'
    obtain ⟨hn1, hn2⟩ := hrn o2 e2 h2 hne hk hRe
    rcases hy' with rfl | rfl
    · exact ⟨unproxy_lt hR.ok hr, hn1, hn2 bO2 hb2⟩
    · rw [hud]
      obtain ⟨skip, A⟩ := (hR.call o2 e2 h2).aft hk
      exact (A.hooks bO2 hb2 o e hRe he).2.2.2 d (Or.inr hPd)

/-- **(d) Ops in front of the body of a block that is no block of a bond.** -/
theorem preR_opsFree {x : Nat} {bX : Blob} {ops : List Pole}
    (hR : PreR need s P) (hbX : HoonMap.get s.g.blocks x = some bX)
    (hlt : ∀ p ∈ ops, ∀ y ∈ Opt.poleRegs p, y < s.g.re)
    (hnb : HoonMap.get s.soft x = none)
    (hown : ops ≠ [] → ∀ o2 e2, HoonMap.get s.soft o2 = some e2 →
      e2.plain ≠ x ∧ e2.last ≠ x ∧ ∀ ep body, e2.kin = 2 → e2.aux = some (ep, body) → ep ≠ x)
    (hoth : ∀ o2 e2, HoonMap.get s.soft o2 = some e2 → o2 ≠ x → e2.kin ≠ 1 → Reach s e2.out x →
      ∀ bO2, HoonMap.get s.g.blocks o2 = some bO2 →
      ∀ p ∈ ops, ∀ y ∈ Opt.poleRegs (renPole (unproxy s.g.cond) p),
        FailP s P o2 e2 (bO2.body.map (renPole (unproxy s.g.cond))) y) :
    PreR need (fronted s x bX ops) P :=
  preR_ops hR hbX hlt (fun _ _ h => h) (fun e he => by rw [hnb] at he; cases he) hown hoth

end ops

/-! ## 6. (e) `re-gen` and `cond.gen` grow -/

section grow

variable {need : Bell → Option NeedOrd}

/-- **(e) `re-gen` grows, `cond.gen` gets entries from the old `re-gen` up, `P` gets registers from the old
`re-gen` up.**  `s'` has the blocks, the tags, `bo-gen`, the mode, the open calls and the soft labels of `s`;
`cond.gen` is the same below the old `re-gen`, and a new entry has its key and its `def` from the old `re-gen`
up, below the new one; a register that is pending in `P'` and was not in `P` is from the old `re-gen` up, below
the new one, no key and no `def` of the new `cond.gen`, and pending at one call only. -/
theorem preR_grow {s s' : GenSf TM} {P P' : Nat → Nat → Prop} (hR : PreR need s P)
    (hsoft : s'.soft = s.soft) (hsofp : s'.sofp = s.sofp) (hbl : s'.g.blocks = s.g.blocks)
    (htag : s'.g.tags = s.g.tags) (hbo : s'.g.bo = s.g.bo) (hdrop : s'.g.drop = s.g.drop)
    (hre : s.g.re ≤ s'.g.re)
    (hcold : ∀ k, k < s.g.re → HoonMap.get s'.g.cond k = HoonMap.get s.g.cond k)
    (hcnew : ∀ k c, HoonMap.get s'.g.cond k = some c → s.g.re ≤ k →
      k < s'.g.re ∧ s.g.re ≤ c.1 ∧ c.1 < s'.g.re)
    (hP : ∀ o r, P' o r → P o r ∨ (s.g.re ≤ r ∧ r < s'.g.re ∧ HoonMap.get s'.g.cond r = none ∧
      (∀ k c, HoonMap.get s'.g.cond k = some c → c.1 ≠ r) ∧ ∀ o2, P' o2 r → o2 = o)) :
    PreR need s' P' := by
  obtain ⟨⟨re', bo', id', drop', blocks', tags', cond'⟩, soft', sofp'⟩ := s'
  dsimp only at hsoft hsofp hbl htag hbo hdrop hre hcold hcnew hP
  subst hsoft hsofp hbl htag hbo hdrop
  have hok := hR.ok
  have huu : ∀ x, x < s.g.re → unproxy cond' x = unproxy s.g.cond x := fun x hx => unproxy_congr (hcold x hx)
  have hrb : ∀ y b, HoonMap.get s.g.blocks y = some b →
      renBlob (unproxy cond') b = renBlob (unproxy s.g.cond) b := fun y b hb =>
    renBlob_cond hcold b (fun z hz => hok.defs y b hb z (by simp [hz])) (hok.uses y b hb)
  have hbody : ∀ y b, HoonMap.get s.g.blocks y = some b →
      b.body.map (renPole (unproxy cond')) = b.body.map (renPole (unproxy s.g.cond)) :=
    fun y b hb => congrArg Blob.body (hrb y b hb)
  have hunp : ∀ y, HoonMap.get (unpM (⟨re', s.g.bo, id', s.g.drop, s.g.blocks, s.g.tags, cond'⟩ : Gen TM)) y =
      HoonMap.get (unpM s.g) y := by
    intro y
    rw [get_unpM, get_unpM]
    dsimp only
    cases hg : HoonMap.get s.g.blocks y with
    | none => rfl
    | some b =>
      simp only [Option.map_some]
      rw [hrb y b hg]
  have hreach : ∀ a x, Reach ⟨⟨re', s.g.bo, id', s.g.drop, s.g.blocks, s.g.tags, cond'⟩, s.soft, s.sofp⟩ a x →
      Reach s a x := fun a x h =>
    Reach.frame (s := s) (s' := ⟨⟨re', s.g.bo, id', s.g.drop, s.g.blocks, s.g.tags, cond'⟩, s.soft, s.sofp⟩)
      (fun x b' hb' => ⟨b', by rw [← hunp]; exact hb', rfl⟩)
      (fun x c' hc' => ⟨c', hc', rfl, rfl⟩) h
  -- a recorded or pending register behind is one before, or a new pending register
  have nd : ∀ o e r, NdP P' o e r → NdP P o e r ∨ (s.g.re ≤ r ∧ r < re' ∧ HoonMap.get cond' r = none ∧
      (∀ k c, HoonMap.get cond' k = some c → c.1 ≠ r) ∧ ∀ o2, P' o2 r → o2 = o) := fun o e r h =>
    h.elim (fun h => Or.inl (Or.inl h)) (fun h => (hP o r h).elim (fun h => Or.inl (Or.inr h)) Or.inr)
  have ndlt : ∀ o e r, HoonMap.get s.soft o = some e → NdP P o e r → r < s.g.re := by
    intro o e r he h
    rcases h with ⟨q, hq, hr⟩ | h
    · exact (hok.soft.req o e he q hq).2 r hr
    · exact (hR.call o e he).plt r h
  have fp : ∀ o e bO, HoonMap.get s.g.blocks o = some bO → ∀ y,
      FailP s P o e (bO.body.map (renPole (unproxy s.g.cond))) y →
      FailP ⟨⟨re', s.g.bo, id', s.g.drop, s.g.blocks, s.g.tags, cond'⟩, s.soft, s.sofp⟩ P' o e
        (bO.body.map (renPole (unproxy cond'))) y := by
    intro o e bO hb y h
    rw [hbody o bO hb]
    exact ⟨Nat.lt_of_lt_of_le h.1 hre, fun hn => (nd o e y hn).elim h.2.1
      (fun hnew => absurd h.1 (Nat.not_lt.2 hnew.1)), h.2.2⟩
  have aft : ∀ o e skip, HoonMap.get s.soft o = some e → AftP s P o e skip →
      AftP ⟨⟨re', s.g.bo, id', s.g.drop, s.g.blocks, s.g.tags, cond'⟩, s.soft, s.sofp⟩ P' o e skip := by
    intro o e skip he A
    refine ⟨fun x hx => A.aftN x (hreach _ _ hx), fun bO hb x b hx hs hbx => ?_,
      fun bO hb x e' hx he' => ?_⟩
    · rw [hunp] at hbx
      obtain ⟨a1, a2⟩ := A.live bO hb x b (hreach _ _ hx) hs hbx
      exact ⟨fun p hp r hr => fp o e bO hb r (a1 p hp r hr), fun r hr => fp o e bO hb r (a2 r hr)⟩
    · obtain ⟨a1, a2, a3, a4⟩ := A.hooks bO hb x e' (hreach _ _ hx) he'
      refine ⟨fun q hq => ?_, fun r hr => fp o e bO hb r (a2 r hr), fun hk => fp o e bO hb _ (a3 hk),
        fun r hr => ?_⟩
      · have h := fp o e bO hb _ (a1 q hq)
        rw [← huu q.1 (hok.soft.req x e' he' q hq).1] at h
        exact h
      · rcases nd x e' r hr with h | ⟨h1, h2, _, _, h5⟩
        · exact fp o e bO hb r (a4 r h)
        · refine ⟨h2, fun hn => ?_, fun hm => ?_⟩
          · rcases hn with ⟨q, hq, hrq⟩ | hn
            · exact absurd ((hok.soft.req o e he q hq).2 r hrq) (Nat.not_lt.2 h1)
            · exact (A.aftN x (hreach _ _ hx)).2.2.2 (h5 o hn).symm
          · have hm' : r ∈ (bO.body.map (renPole (unproxy cond'))).filterMap Opt.aliasDst := hm
            rw [hbody o bO hb] at hm'
            exact absurd (dst_lt hok hb r hm') (Nat.not_lt.2 h1)
  have hnO : ∀ o e o' e', HoonMap.get s.soft o = some e → HoonMap.get s.soft o' = some e' → o ≠ o' →
      ∀ r, NdP P' o' e' r → r ∉ flattenNeed e.ned := by
    intro o e o' e' h h' hne r hr hmem
    rcases hr with hr | hr
    · exact hR.nedOth o e o' e' h h' hne r (Or.inl hr) hmem
    · rcases hP o' r hr with h1 | ⟨h1, _⟩
      · exact hR.nedOth o e o' e' h h' hne r (Or.inr h1) hmem
      · exact absurd ((hok.soft.regs o e h).1 r hmem) (Nat.not_lt.2 h1)
  refine ⟨?_, fun o e he => ?_, hR.nodup, hR.disj, hR.lt, hR.par, hnO⟩
  · have D := hok.dom
    have I := hok.soft
    refine ⟨hok.nodrop, hok.lab, hok.acyc, fun o b hb x hx => Nat.lt_of_lt_of_le (hok.defs o b hb x hx) hre,
      fun k c hk => ?_, fun o b hb x hx => Nat.lt_of_lt_of_le (hok.uses o b hb x hx) hre, hok.sofp, hok.tagl,
      ⟨D.pred, D.out, D.lab, D.tag, D.hlt, D.nodes, fun o c hc => ?_, D.plainNB, D.apart⟩,
      ⟨I.key, I.out, fun o e he => ⟨fun r hr => Nat.lt_of_lt_of_le ((I.regs o e he).1 r hr) hre,
          fun hk => Nat.lt_of_lt_of_le ((I.regs o e he).2 hk) hre⟩,
        fun o e he x hx => ⟨Nat.lt_of_lt_of_le (I.req o e he x hx).1 hre,
          fun r hr => Nat.lt_of_lt_of_le ((I.req o e he x hx).2 r hr) hre⟩, I.lab, I.epi⟩, hok.zero⟩
    · have hk' : HoonMap.get cond' k = some c := hk
      by_cases hkr : k < s.g.re
      · have h := hok.cond k c (by rw [← hcold k hkr]; exact hk')
        exact ⟨Nat.lt_of_lt_of_le h.1 hre, Nat.lt_of_lt_of_le h.2 hre⟩
      · have h := hcnew k c hk' (Nat.le_of_not_lt hkr)
        exact ⟨h.1, h.2.2⟩
    · have S := D.shape o c hc
      exact ⟨S.head, S.bond, S.last, S.htag, S.ltag, S.nodup,
        fun r hr => (hcold r ((I.regs o c hc).1 r hr)).trans (S.nprox r hr), S.nolax, S.bell, S.plain0,
        S.kin, S.pos, S.aux2, fun hk => (hcold _ ((I.regs o c hc).2 hk)).trans (S.pronp hk), S.plain2, S.ptag, S.bpure,
        S.plain1, S.plain2x, S.lastE, S.nolax2, S.epi, S.etag⟩
  · have he' : HoonMap.get s.soft o = some e := he
    have C := hR.call o e he'
    refine ⟨fun r h => ?_, fun q hq h => ?_, C.nodup, fun r h q hq hm => ?_, fun r h => ?_, C.kin, C.env,
      fun x b hb j hj hjl => C.lastPred x b (by rw [← hunp]; exact hb) j hj hjl, C.outL, fun k c hk h => ?_,
      fun bO hb => ?_, fun hk => ?_, fun hk => ?_⟩
    · rcases nd o e r h with h1 | h1
      · exact (hcold r (ndlt o e r he' h1)).trans (C.nprox r h1)
      · exact h1.2.2.1
    · have hq1 := (hok.soft.req o e he' q hq).1
      have h' : NdP P' o e (unproxy cond' q.1) := h
      rw [huu q.1 hq1] at h'
      rcases nd o e _ h' with h1 | h1
      · exact C.src q hq h1
      · exact absurd (unproxy_lt hok hq1) (Nat.not_lt.2 h1.1)
    · rcases hP o r h with h1 | h1
      · exact C.pdisj r h1 q hq hm
      · exact absurd ((hok.soft.req o e he' q hq).2 r hm) (Nat.not_lt.2 h1.1)
    · rcases hP o r h with h1 | h1
      · exact Nat.lt_of_lt_of_le (C.plt r h1) hre
      · exact h1.2.1
    · have hk' : HoonMap.get cond' k = some c := hk
      rcases nd o e c.1 h with h1 | h1
      · by_cases hkr : k < s.g.re
        · exact C.nedNP k c (by rw [← hcold k hkr]; exact hk') h1
        · exact absurd (ndlt o e c.1 he' h1) (Nat.not_lt.2 (hcnew k c hk' (Nat.le_of_not_lt hkr)).2.1)
      · exact h1.2.2.2.1 k c hk' rfl
    · have hb' : HoonMap.get s.g.blocks o = some bO := hb
      obtain ⟨b1, b2, b3⟩ := C.bond bO hb'
      show _ ∧ (∀ r, NdP P' o e r → r ∉ (bO.body.map (renPole (unproxy cond'))).filterMap Opt.aliasDst) ∧
        (∀ q ∈ e.req, unproxy cond' q.1 ∉ (bO.body.map (renPole (unproxy cond'))).filterMap Opt.aliasDst)
      rw [hbody o bO hb']
      refine ⟨b1, fun r h hm => ?_, fun q hq => ?_⟩
      · rcases nd o e r h with h1 | h1
        · exact b2 r h1 hm
        · exact absurd (dst_lt hok hb' r hm) (Nat.not_lt.2 h1.1)
      · rw [huu q.1 (hok.soft.req o e he' q hq).1]; exact b3 q hq
    · have K := C.k0 hk
      exact ⟨K.plain, (hcold e.pro ((hok.soft.regs o e he').2 hk)).trans K.proNP, K.plainNB,
        aft o e _ he' K.aft⟩
    · obtain ⟨ep, body, K⟩ := C.k2 hk
      refine ⟨ep, body, K.aux, K.plain, fun epi g1 bO hb y hy => ?_, K.epiN, K.epiNB, K.plainNB,
        fun x b hb j hj hjl => K.plainPred x b (by rw [← hunp]; exact hb) j hj hjl, K.outP,
        aft o e _ he' K.aft⟩
      have hy' : y ∈ epiNames (renBlob (unproxy cond') epi) := hy
      rw [hrb ep epi g1] at hy'
      exact fp o e bO hb y (K.epi epi g1 bO hb y hy')

/-- (TRIES-ANY-RE) of every open call behind a growth of `re-gen` and `cond.gen`. -/
theorem triesAll_grow {s s' : GenSf TM} (hT : TriesAll s) (hsoft : s'.soft = s.soft)
    (hbl : s'.g.blocks = s.g.blocks) (hre : s.g.re ≤ s'.g.re)
    (hcold : ∀ k, k < s.g.re → HoonMap.get s'.g.cond k = HoonMap.get s.g.cond k) : TriesAll s' := by
  intro o e he g0 hg0 hre0 axs opsC topsC g1 hax hcut hne
  rw [hsoft] at he
  obtain ⟨t1, t2, t3⟩ := hT o e he g0 (fun k hk => (hg0 k (Nat.lt_of_lt_of_le hk hre)).trans (hcold k hk))
    (Nat.le_trans hre hre0) axs opsC topsC g1 hax hcut hne
  exact ⟨fun bO hb => t1 bO (by rw [← hbl]; exact hb), t2, t3⟩

end grow

end Formalization.SkaModel.RunSpec
