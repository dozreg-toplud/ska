import lemmas.Bwd.BwdRet
import lemmas.Fin.FinEnvPure

/-! # (BWD), part five: (PURE-T), a bell whose flag `pure` is `&` RETURNS (track BWD, run one, 2026-12-22)

The compiled code emits no call of a callee whose flag `pure` is `&` when the goal needs nothing of the product
(`+run`, Hoon 3984 to 3994; `drop_core`, `RunS/RunDirect.lean`), and `+hinted` (8205) lets such a call be moved.
The forward laws take of the flag the PARTIAL promise `PureOK`: "whenever the reference of the callee returns, it
returns a product" (`efGo_pure`, `sccLoop_sound`, `Fin/FinEnvPure.lean`, over the flag model
`lemmas/Ska/PokeFlags.lean`).  The converse (BWD) needs the TOTAL promise: the reference of the callee RETURNS,
on every subject that fits its bell.  This file proves it of the same flag model, by the same induction:

* `efGo_term`: where the trap `nomm-loop` of `+eval-finalized` answers `pure` on a normal sock, the reference
  returns a product on every subject that fits the sock.  Why it is true: the flag is `&` only for a cons, a
  literal, a fetch and an edit that the sock knows to be there (`+have`), `%3`, `%5`, `%7`, a dynamic hint of the
  free set, `%mean`, and a direct call of a callee whose flag is ALREADY `&`; never for `%4`, `%6`, `%12`, an
  indirect call, a static hint.  So a pure nomm has no branch, and its calls go to bells that are pure by the
  induction on the SCC loop.
* `sccLoop_soundT`: the SCC loop keeps "every `&` of the flag table returns" (`FlagSoundT`).  As in the partial
  form there is NO fixed point: the members of an SCC start at `[| |]`, so a bell that calls into its own SCC
  before its callee is finalized is never pure, and a pure bell cannot be on a cycle of calls.
* `pureTabT_of_flags`: (PURE-T) of a table whose flags are those of the loop (`PureTabT`, the total twin of
  `PureTab`), from `CodeOK` and (CAPE-NORM), the premises of `pureTab_of_flags`.

The intermediate products fit their socks by the partial form (`efGo_pure`), which is used as it is. -/

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.PokeF

/-- **A bell returns a product on every subject that fits it** (eventually in the fuel). -/
def PureBellT (code : Bell → Option Nomm) (b : Bell) : Prop :=
  ∀ nb, code b = some nb → ∀ x, SkaModel.Fits b.less x → ∀ t,
    ∃ v, SkaModel.Ev (fun m => nommF libT (A 0) code m t x nb) (Tone.zero v)

/-- Every `&` of the flags `pure` of a flag table returns. -/
def FlagSoundT (code : Bell → Option Nomm) (ft : FlagTab) : Prop :=
  ∀ b tot, ft b = some (true, tot) → PureBellT code b

/-- The total promise gives the partial one. -/
theorem PureBellT.toPure {code : Bell → Option Nomm} {b : Bell} (h : PureBellT code b) : PureBell code b := by
  intro nb hnb x hx m t r hr
  obtain ⟨v, hv⟩ := h nb hnb x hx t
  obtain ⟨m', hm'⟩ := hv.exists
  exact ⟨v, nommF_det code (A 0) hr hm'⟩

theorem FlagSoundT.toSound {code : Bell → Option Nomm} {ft : FlagTab} (h : FlagSoundT code ft) :
    FlagSound code ft := fun b tot hb => (h b tot hb).toPure

theorem ev_tbind_z {F : Nat → Option Tone} {K : Noun → Nat → Option Tone} {a : Noun} {r : Tone}
    (hF : SkaModel.Ev F (Tone.zero a)) (hK : SkaModel.Ev (K a) r) : SkaModel.Ev (fun m => tbind (F m) (fun p => K p m)) r := by
  obtain ⟨m1, h1⟩ := hF
  obtain ⟨m2, h2⟩ := hK
  exact ⟨max m1 m2, fun m hm => by show tbind (F m) _ = _; rw [h1 m (by omega)]; exact h2 m (by omega)⟩

/-- **The trap `nomm-loop` is right about `pure`, the total form**: where it answers `&` on a normal sock, the
reference returns a product on every subject that fits the sock. -/
theorem efGo_term {code : Bell → Option Nomm} (hc : CodeOK libT code) {ft : FlagTab} (hft : FlagSoundT code ft) :
    ∀ (nm : Nomm) (sub s : Sock) (tot : Bool), efGo ft sub nm = some (s, true, tot) → sockNorm sub = true →
      ∀ x, SkaModel.Fits sub x → Ann code nm x → ∀ t,
        ∃ v, SkaModel.Ev (fun m => nommF libT (A 0) code m t x nm) (Tone.zero v) := by
  have hS : FlagSound code ft := hft.toSound
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro sub s tot h hn x hx ha t
    simp only [efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Bool.and_eq_true] at h
    obtain ⟨⟨sp, pp, tp⟩, hp, ⟨sq, pq, tq⟩, hq, rfl, ⟨e1, e2⟩, -⟩ := h
    have e1' : pp = true := e1
    have e2' : pq = true := e2
    subst e1' e2'
    obtain ⟨hap, haq⟩ := ha.cons
    obtain ⟨a, ea⟩ := ihp sub sp tp hp hn x hx hap t
    obtain ⟨b, eb⟩ := ihq sub sq tq hq hn x hx haq t
    refine ⟨C a b, Ev.succ ?_⟩
    show SkaModel.Ev (fun m => nommStep libT (A 0) code (nommF libT (A 0) code m) (minkF libT (A 0) m) t x _) _
    simp only [nommStep]
    exact ev_tbind_z ea (ev_tbind_z eb (Ev.const _))
  | n0 ax =>
    intro sub s tot h hn x hx _ t
    simp only [efGo] at h
    by_cases h0 : ax = 0
    · rw [if_pos h0] at h; simp at h
    · rw [if_neg h0] at h
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨s', hp, g, hh, rfl, rfl, -⟩ := h
      have hh' : haveAx sub ax = true := by
        unfold haveO at hh
        rw [if_neg h0] at hh
        simpa using hh
      obtain ⟨v, hv⟩ := haveAx_slot ax sub x (by omega) hh' hn hx
      refine ⟨v, Ev.succ ?_⟩
      show SkaModel.Ev (fun m => nommStep libT (A 0) code (nommF libT (A 0) code m) (minkF libT (A 0) m) t x _) _
      simp only [nommStep, hv]
      exact Ev.const _
  | n1 k =>
    intro sub s tot h hn x hx _ t
    refine ⟨k, Ev.succ ?_⟩
    show SkaModel.Ev (fun m => nommStep libT (A 0) code (nommF libT (A 0) code m) (minkF libT (A 0) m) t x _) _
    simp only [nommStep]
    exact Ev.const _
  | n2 p q info ihp ihq =>
    intro sub s tot h hn x hx ha t
    cases info with
    | none =>
      exfalso
      simp only [efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨pu, h1, to, -, -, e, -⟩ := h
      subst e
      have := (andS_true (andS_true h1).2).2
      cases this
    | some i =>
      obtain ⟨bl, key⟩ := i
      simp only [efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨pu, h1, to, -, rfl, e, -⟩ := h
      subst e
      obtain ⟨hA, hB⟩ := andS_true h1
      obtain ⟨hB, hI⟩ := andS_true hB
      obtain ⟨⟨sp, pp, tp⟩, hp, hpp⟩ := Option.map_eq_some_iff.1 hA
      obtain ⟨⟨sq, pq, tq⟩, hq, hpq⟩ := Option.map_eq_some_iff.1 hB
      obtain ⟨⟨ib, it⟩, hfb, hib⟩ := Option.map_eq_some_iff.1 hI
      have e1 : pp = true := hpp
      have e2 : pq = true := hpq
      have e3 : ib = true := hib
      subst e1 e2 e3
      obtain ⟨hap, haq, nb, hnb, hfit⟩ := ha.direct hc
      obtain ⟨a, ea⟩ := ihp sub sp tp hp hn x hx hap t
      obtain ⟨g, eg⟩ := ihq sub sq tq hq hn x hx haq t
      obtain ⟨ma, hma⟩ := ea.exists
      have hfa : SkaModel.Fits bl.less a := hfit ma t a hma
      obtain ⟨v, ev⟩ := hft bl it hfb nb hnb a hfa t
      refine ⟨v, Ev.succ ?_⟩
      show SkaModel.Ev (fun m => nommStep libT (A 0) code (nommF libT (A 0) code m) (minkF libT (A 0) m) t x _) _
      simp only [nommStep, hnb, Option.bind_some]
      exact ev_tbind_z ea (ev_tbind_z eg ev)
  | n3 p ih =>
    intro sub s tot h hn x hx ha t
    simp only [efGo, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨sp, pp, tp⟩, hp, rfl, hpp, -⟩ := h
    have e1 : pp = true := hpp
    subst e1
    obtain ⟨a, ea⟩ := ih sub sp tp hp hn x hx ha.three t
    refine ⟨wut a, Ev.succ ?_⟩
    show SkaModel.Ev (fun m => nommStep libT (A 0) code (nommF libT (A 0) code m) (minkF libT (A 0) m) t x _) _
    simp only [nommStep]
    exact ev_tbind_z ea (Ev.const _)
  | n4 p _ =>
    intro sub s tot h _
    simp [efGo] at h
  | n5 p q ihp ihq =>
    intro sub s tot h hn x hx ha t
    simp only [efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨pu, h1, to, -, rfl, e, -⟩ := h
    subst e
    obtain ⟨hA, hB⟩ := andS_true h1
    obtain ⟨⟨sp, pp, tp⟩, hp, hpp⟩ := Option.map_eq_some_iff.1 hA
    obtain ⟨⟨sq, pq, tq⟩, hq, hpq⟩ := Option.map_eq_some_iff.1 hB
    have e1 : pp = true := hpp
    have e2 : pq = true := hpq
    subst e1 e2
    obtain ⟨hap, haq⟩ := ha.five
    obtain ⟨a, ea⟩ := ihp sub sp tp hp hn x hx hap t
    obtain ⟨b, eb⟩ := ihq sub sq tq hq hn x hx haq t
    refine ⟨eqCode a b, Ev.succ ?_⟩
    show SkaModel.Ev (fun m => nommStep libT (A 0) code (nommF libT (A 0) code m) (minkF libT (A 0) m) t x _) _
    simp only [nommStep]
    exact ev_tbind_z ea (ev_tbind_z eb (Ev.const _))
  | n6 p q r _ _ _ =>
    intro sub s tot h _
    simp only [efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨_, _, _, _, _, hf, _⟩ := h
    cases hf
  | n7 p q ihp ihq =>
    intro sub s tot h hn x hx ha t
    simp only [efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Bool.and_eq_true] at h
    obtain ⟨⟨sp, pp, tp⟩, hp, ⟨sq, pq, tq⟩, hq, rfl, ⟨e1, e2⟩, -⟩ := h
    have e1' : pp = true := e1
    have e2' : pq = true := e2
    subst e1' e2'
    obtain ⟨hap, haq⟩ := ha.seven hc
    obtain ⟨np, fp⟩ := efGo_pure hc hS p sub sp tp hp hn
    obtain ⟨a, ea⟩ := ihp sub sp tp hp hn x hx hap t
    obtain ⟨ma, hma⟩ := ea.exists
    obtain ⟨a', e', fa⟩ := fp x hx hap ma t _ hma
    cases e'
    obtain ⟨b, eb⟩ := ihq sp sq tq hq np a fa (haq ma t a hma) t
    refine ⟨b, Ev.succ ?_⟩
    show SkaModel.Ev (fun m => nommStep libT (A 0) code (nommF libT (A 0) code m) (minkF libT (A 0) m) t x _) _
    simp only [nommStep]
    exact ev_tbind_z ea eb
  | n10 ax v q ihv ihq =>
    intro sub s tot h hn x hx ha t
    simp only [efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Bool.and_eq_true] at h
    obtain ⟨⟨sd, pd, td⟩, hd, ⟨sr, pr, tr⟩, hrq, got, hgot, s', hdarn, rfl, ⟨⟨e1, e2⟩, e3⟩, -⟩ := h
    have e1' : pr = true := e1
    have e2' : pd = true := e2
    subst e1' e2' e3
    have ha0 : ax ≠ 0 := by
      intro e
      rw [e] at hgot
      simp [haveO] at hgot
    have hh : haveAx sr ax = true := by
      unfold haveO at hgot
      rw [if_neg ha0] at hgot
      simpa using hgot
    obtain ⟨hav, haq⟩ := ha.ten
    obtain ⟨nr, fr⟩ := efGo_pure hc hS q sub sr tr hrq hn
    obtain ⟨tt, ett⟩ := ihq sub sr tr hrq hn x hx haq t
    obtain ⟨xx, exx⟩ := ihv sub sd td hd hn x hx hav t
    obtain ⟨mt, hmt⟩ := ett.exists
    obtain ⟨tt', e', ft'⟩ := fr x hx haq mt t _ hmt
    cases e'
    obtain ⟨e, he⟩ := haveAx_edit ax sr tt xx (by omega) hh nr ft'
    refine ⟨e, Ev.succ ?_⟩
    show SkaModel.Ev (fun m => nommStep libT (A 0) code (nommF libT (A 0) code m) (minkF libT (A 0) m) t x _) _
    simp only [nommStep, if_neg ha0]
    exact ev_tbind_z ett (ev_tbind_z exx (Ev.of_eq (by rw [he])))
  | n11s tag q body _ =>
    intro sub s tot h _
    simp only [efGo, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨_, _, _, hf, _⟩ := h
    cases hf
  | n11d tag hh q body ihh ihq =>
    intro sub s tot h hn x hx ha t
    simp only [efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Bool.and_eq_true] at h
    obtain ⟨⟨s1, p1, t1⟩, ht, ⟨sf, pf, tf⟩, hf, rfl, ⟨⟨-, e1⟩, e2⟩, -⟩ := h
    have e1' : p1 = true := e1
    have e2' : pf = true := e2
    subst e1' e2'
    obtain ⟨hah, haq⟩ := ha.hintD
    obtain ⟨c, ec⟩ := ihh sub s1 t1 ht hn x hx hah t
    obtain ⟨p', ep⟩ := ihq sub sf tf hf hn x hx haq (if stopTag tag then (tag, c) :: t else t)
    refine ⟨p', Ev.succ ?_⟩
    show SkaModel.Ev (fun m => nommStep libT (A 0) code (nommF libT (A 0) code m) (minkF libT (A 0) m) t x _) _
    simp only [nommStep]
    exact ev_tbind_z ec (ev_tbind_z ep (Ev.const _))
  | n12 p q _ _ =>
    intro sub s tot h _
    simp [efGo] at h
  | mean p b q body k ihp ihq =>
    intro sub s tot h hn x hx ha t
    simp only [efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Bool.and_eq_true] at h
    obtain ⟨⟨s1, p1, t1⟩, ht, ⟨sf, pf, tf⟩, hf, rfl, ⟨e1, e2⟩, -⟩ := h
    have e1' : p1 = true := e1
    have e2' : pf = true := e2
    subst e1' e2'
    obtain ⟨hah, haq⟩ := ha.mean
    obtain ⟨c, ec⟩ := ihp sub s1 t1 ht hn x hx hah t
    obtain ⟨p', ep⟩ := ihq sub sf tf hf hn x hx haq ((Tag.mean, c) :: t)
    refine ⟨p', Ev.succ ?_⟩
    show SkaModel.Ev (fun m => nommStep libT (A 0) code (nommF libT (A 0) code m) (minkF libT (A 0) m) t x _) _
    simp only [nommStep]
    exact ev_tbind_z ec (ev_tbind_z ep (Ev.const _))

/-! ## `+eval-finalized` and the SCC loop -/

/-- **`+eval-finalized` is right about `pure`, the total form**, on a flag table whose `&` return. -/
theorem evalFin_term {code : Bell → Option Nomm} (hc : CodeOK libT code)
    (hn : ∀ b nb, code b = some nb → sockNorm b.less = true) {ft : FlagTab} (hft : FlagSoundT code ft)
    {b : Bell} {tot : Bool} (h : evalFin code ft b = some (true, tot)) : PureBellT code b := by
  intro nb hnb x hx t
  simp only [evalFin, hnb, Option.bind_some, Option.map_eq_some_iff] at h
  obtain ⟨⟨s, pu, to⟩, he, e⟩ := h
  have e' : pu = true ∧ to = tot := by simpa using e
  obtain ⟨rfl, rfl⟩ := e'
  exact efGo_term hc hft nb b.less s to he (hn b nb hnb) x hx ⟨SkaModel.Fits b.less, b.fol, hc b nb hnb, hx⟩ t

theorem sccFold_soundT {code : Bell → Option Nomm} (hc : CodeOK libT code)
    (hn : ∀ b nb, code b = some nb → sockNorm b.less = true) :
    ∀ (l : List Bell) (f ft' : FlagTab), FlagSoundT code f → l.foldl (sccF code) (some f) = some ft' →
      FlagSoundT code ft'
  | [], f, ft', hf, h => by
    cases h
    exact hf
  | b :: l, f, ft', hf, h => by
    rw [List.foldl_cons] at h
    cases he : evalFin code f b with
    | none =>
      have e : sccF code (some f) b = none := by simp [sccF, he]
      rw [e, sccF_none] at h
      cases h
    | some pt =>
      have e : sccF code (some f) b = some (fun c => if c = b then some pt else f c) := by simp [sccF, he]
      rw [e] at h
      refine sccFold_soundT hc hn l _ ft' ?_ h
      intro c tot hct
      have hct : (if c = b then some pt else f c) = some (true, tot) := hct
      by_cases hcb : c = b
      · subst hcb
        rw [if_pos rfl] at hct
        cases hct
        exact evalFin_term hc hn hf he
      · rw [if_neg hcb] at hct
        exact hf c tot hct

/-- **One SCC of the loop keeps "every `&` returns".**  The members start at `[| |]`, which claims nothing. -/
theorem sccStep_soundT {code : Bell → Option Nomm} (hc : CodeOK libT code)
    (hn : ∀ b nb, code b = some nb → sockNorm b.less = true) {ft ft' : FlagTab} {scc : List Bell}
    (hf : FlagSoundT code ft) (h : sccStep code ft scc = some ft') : FlagSoundT code ft' := by
  refine sccFold_soundT hc hn scc (fun c => if c ∈ scc then some (false, false) else ft c) ft' ?_ h
  intro c tot hct
  have hct : (if c ∈ scc then some (false, false) else ft c) = some (true, tot) := hct
  by_cases hm : c ∈ scc
  · rw [if_pos hm] at hct
    cases hct
  · rw [if_neg hm] at hct
    exact hf c tot hct

/-- **The SCC loop of `+ska-poke` keeps "every `&` of the flag table returns".** -/
theorem sccLoop_soundT {code : Bell → Option Nomm} (hc : CodeOK libT code)
    (hn : ∀ b nb, code b = some nb → sockNorm b.less = true) :
    ∀ (l : List (List Bell)) (ft ft' : FlagTab), FlagSoundT code ft → sccLoop code ft l = some ft' →
      FlagSoundT code ft'
  | [], ft, ft', hf, h => by
    cases h
    exact hf
  | s :: l, ft, ft', hf, h => by
    simp only [sccLoop, Option.bind_eq_some_iff] at h
    obtain ⟨ft1, h1, h2⟩ := h
    exact sccLoop_soundT hc hn l ft1 ft' (sccStep_soundT hc hn hf h1) h2

theorem flagSoundT_empty (code : Bell → Option Nomm) : FlagSoundT code (fun _ => none) :=
  fun _ _ h => by cases h

/-! ## (PURE-T) of a table -/

/-- **(PURE-T), the total twin of `PureOK`** (`RunS/RunDirect.lean`): a callee whose flag `pure` is set RETURNS
a product, on every subject that fits its bell and from every trace. -/
def PureOKT (env : CallEnv) (code : Bell → Option Nomm) : Prop :=
  ∀ b nb, (env.pure b = true ∨ env.cod b = some true) → code b = some nb → ∀ x, SkaModel.Fits b.less x →
    ∀ t, ∃ m v, nommF libT (A 0) code m t x nb = some (Tone.zero v)

/-- (PURE-T) of a table: `PureOKT` of the driver's environment. -/
def PureTabT (T : Tab) : Prop := PureOKT (envOf T [] [] [] ⟨[], []⟩) T.code

/-- The total promise gives the partial one. -/
theorem PureOKT.toPureOK {env : CallEnv} {code : Bell → Option Nomm} (h : PureOKT env code) : PureOK env code := by
  intro b nb hb hnb x hx m t r hr
  obtain ⟨m', v, hv⟩ := h b nb hb hnb x hx t
  exact ⟨v, nommF_det code (A 0) hr hv⟩

/-- **(PURE-T) of a table whose flags `pure` are those of the SCC loop**: from `CodeOK` and (CAPE-NORM), the
premises of `pureTab_of_flags`. -/
theorem pureTabT_of_flags {T : Tab} (hc : CodeOK libT T.code)
    (hn : ∀ b nb, T.code b = some nb → sockNorm b.less = true) {ft0 ft : FlagTab} {l : List (List Bell)}
    (h0 : FlagSoundT T.code ft0) (hl : sccLoop T.code ft0 l = some ft)
    (hf : ∀ b, T.flag b = (ft b).map (·.1)) : PureTabT T := by
  have hs := sccLoop_soundT hc hn l ft0 ft h0 hl
  intro b nb hb hnb x hx t
  have hfb : T.flag b = some true := by
    rcases hb with hb | hb
    · have hb' : (T.flag b).getD false = true := hb
      cases hfl : T.flag b with
      | none => rw [hfl] at hb'; cases hb'
      | some v => rw [hfl] at hb'; cases hb'; rfl
    · exact hb
  rw [hf b] at hfb
  obtain ⟨⟨pu, tot⟩, hft, e⟩ := Option.map_eq_some_iff.1 hfb
  have e' : pu = true := e
  subst e'
  obtain ⟨v, ev⟩ := hs b tot hft nb hnb x hx t
  obtain ⟨m, hm⟩ := ev.exists
  exact ⟨m, v, hm⟩

end Drv
end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec.Drv in
#print axioms efGo_term
open Formalization.SkaModel.RunSpec.Drv in
#print axioms sccLoop_soundT
open Formalization.SkaModel.RunSpec.Drv in
#print axioms pureTabT_of_flags
