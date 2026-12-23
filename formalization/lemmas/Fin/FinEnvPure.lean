import lemmas.Fin.FinEnvRead
import lemmas.Ska.PokeFlags
import lemmas.Ska.SockFacts

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (PURE): the flag `pure` of the SCC loop of `+ska-poke` is right (track FIN, run nine, 2026-12-20)

`PureOK env code` (`RunS/RunDirect.lean`), the field `pure` of `EnvOK`, says of the driver's environment: a bell
whose flag `pure` is `&` returns, on every subject that fits it, whenever its run ends.  It reads `T.flag` and
`T.code` only.  The flags are written by the SCC loop at the end of `+ska-poke` (Hoon 1878 to 1910), each by
`+eval-finalized` (1942 to 2040) on the flags written so far; the model is `lemmas/Ska/PokeFlags.lean`
(`PokeF.sccLoop`, `efGo`, `haveAx`), tied to the Hoon by execution (report, section 56: the flags of 83 bells, 0
different).

What is proved here:

* `efGo_pure`: where the trap `nomm-loop` of `+eval-finalized` answers `pure` on the sock `sub`, the nomm returns
  on every subject that fits `sub`, and its product fits the sock that the trap gives.  Induction on the nomm; the
  subject of a callee fits its bell by the annotation of the direct call (`CodeOK`).
* `sccLoop_sound`: the SCC loop keeps "every `&` of the flag table is right" (`FlagSound`).  There is NO fixed
  point in it: a member of an SCC reads the flags written so far, and the members of the SCC start at `[| |]`.
* `pureTab_of_flags`: (PURE) of a table whose flags are those of the loop, from `CodeOK` and (CAPE-NORM).
* `envOK_of_run_flags`, `rdHyp_of_flags`: `envOK_of_run` and `RdHyp` without the hypothesis (PURE).

**Where the FIXED `+have` is used** (Hoon 2028 to 2039, fixed on 2026-12-17: `?:  |(?=(%| cape.sock)
?=(@ data.sock))  |`): `haveAx_slot` and `haveAx_edit`, at `Nomm.n0` (a fetch that is answered `&` finds its axis
in every subject that fits) and at `Nomm.n10` (the same of the edit).  With the old `+have` a fetch one step below
a KNOWN ATOM was answered `&`, and `haveAx_slot` is false there: the row of the report with the old `+have` is
131 false of 912, with the fixed one 0 of 781.

**(CAPE-NORM) is used too**: at a sock whose cape holds `[| |]` over a cell of data, `+have` answers `&` one step
below and `Fits` lets an atom through.  So the socks that the trap computes are shown normal on the way
(`knit_norm`, `pullLoop_norm`, `darn_norm`), from (CAPE-NORM) of the bell. -/

namespace Formalization.SkaModel.RunSpec
variable {gul : Noun}

namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.PokeF

/-! ## 1. Normal socks -/

theorem isNo_of_norm : ∀ {c : Cape}, capeNorm c = true → c.isNo = true → c = Cape.no
  | Cape.no, _, _ => rfl
  | Cape.yes, _, h => by simp [Cape.isNo] at h
  | Cape.cell h t, hn, hi => by
    simp only [capeNorm, Bool.and_eq_true, Bool.not_eq_true'] at hn
    have : (Cape.cell h t).isNo = (h.isNo && t.isNo) := rfl
    rw [this] at hi
    rw [hi] at hn
    exact absurd hn.1.1 (by simp)

theorem sockNorm_dunno : sockNorm Sock.dunno = true := rfl

theorem knit_norm {one two : Sock} (h1 : sockNorm one = true) (h2 : sockNorm two = true) :
    sockNorm (So.knit one two) = true := by
  cases one with
  | void => rfl
  | mk l d1 =>
    cases two with
    | void => rfl
    | mk r d2 =>
      simp only [So.knit]
      by_cases hc : Ca.con l r = Cape.no
      · rw [if_pos hc]; rfl
      · rw [if_neg hc]
        unfold Ca.con at hc ⊢
        by_cases hlr : l = Cape.no ∧ r = Cape.no
        · rw [if_pos hlr] at hc; exact absurd rfl hc
        · rw [if_neg hlr]
          have hl : capeNorm l = true := h1
          have hr : capeNorm r = true := h2
          simp only [sockNorm, capeNorm, hl, hr, Bool.and_true, Bool.not_eq_true', Bool.and_eq_false_iff]
          by_cases hli : l.isNo = true
          · right
            cases hri : r.isNo with
            | false => rfl
            | true => exact absurd ⟨isNo_of_norm hl hli, isNo_of_norm hr hri⟩ hlr
          · left; simpa using hli

theorem hed_norm {k : Sock} (h : sockNorm k = true) : sockNorm (So.hed k) = true := by
  rcases k with _ | ⟨c, d⟩
  · rfl
  · rcases c with _ | _ | ⟨ch, ct⟩ <;> rcases d with _ | ⟨dh, dt⟩ <;>
      simp_all [So.hed, Sock.dunno, sockNorm, capeNorm]

theorem tel_norm {k : Sock} (h : sockNorm k = true) : sockNorm (So.tel k) = true := by
  rcases k with _ | ⟨c, d⟩
  · rfl
  · rcases c with _ | _ | ⟨ch, ct⟩ <;> rcases d with _ | ⟨dh, dt⟩ <;>
      simp_all [So.tel, Sock.dunno, sockNorm, capeNorm]

theorem pullLoop_norm : ∀ (axe : Nat) (c : Cape) (d : Noun), capeNorm c = true →
    sockNorm (So.pullLoop c d axe) = true := by
  intro axe
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
    intro c d hc
    rw [So.pullLoop.eq_def]
    by_cases h1 : axe ≤ 1
    · rw [if_pos h1]; exact hc
    · rw [if_neg h1]
      have hm := mas_lt axe (by omega)
      by_cases hno : c = Cape.no
      · rw [if_pos hno]; rfl
      · rw [if_neg hno]
        cases d with
        | atom _ => rfl
        | cell dh dt =>
          cases c with
          | no => exact absurd rfl hno
          | yes =>
            simp only []
            split <;> exact ih _ hm _ _ rfl
          | cell ch ct =>
            simp only [capeNorm, Bool.and_eq_true] at hc
            simp only []
            split
            · exact ih _ hm _ _ hc.1.2
            · exact ih _ hm _ _ hc.2

theorem pull_norm {s s' : Sock} {axe : Nat} (hn : sockNorm s = true) (hp : So.pull s axe = some s') :
    sockNorm s' = true := by
  unfold So.pull at hp
  split at hp
  · cases hp
  · cases s with
    | void => cases hp; rfl
    | mk c d => cases hp; exact pullLoop_norm axe c d hn

theorem darnUp_norm : ∀ (acc : List (Nat × Sock)) (two : Sock), sockNorm two = true →
    (∀ p ∈ acc, sockNorm p.2 = true) → sockNorm (So.darnUp two acc) = true
  | [], _, h, _ => h
  | (k, s) :: acc, two, h, ha => by
    rw [darnUp_eq]
    have hs : sockNorm s = true := ha (k, s) (List.mem_cons_self ..)
    have hr : ∀ p ∈ acc, sockNorm p.2 = true := fun p hp => ha p (List.mem_cons_of_mem _ hp)
    split
    · exact darnUp_norm acc _ (knit_norm h hs) hr
    · exact darnUp_norm acc _ (knit_norm hs h) hr

theorem darnDown_norm : ∀ (axe : Nat) (one two : Sock) (acc : List (Nat × Sock)) (s : Sock),
    sockNorm one = true → sockNorm two = true → (∀ p ∈ acc, sockNorm p.2 = true) →
    So.darnDown one axe two acc = some s → sockNorm s = true := by
  intro axe
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
    intro one two acc s h1 h2 ha hd
    rw [So.darnDown] at hd
    by_cases hstop : axe = 1 ∨ (one.isNo ∧ two.isNo)
    · rw [if_pos hstop] at hd
      cases hd
      exact darnUp_norm acc two h2 ha
    · rw [if_neg hstop] at hd
      by_cases h0 : axe = 0
      · rw [if_pos h0] at hd; cases hd
      · rw [if_neg h0] at hd
        have hm := mas_lt axe (by omega)
        by_cases hc : cap axe = 2
        · rw [if_pos hc] at hd
          refine ih _ hm _ _ _ _ (hed_norm h1) h2 ?_ hd
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact tel_norm h1
          · exact ha p hp
        · rw [if_neg hc] at hd
          refine ih _ hm _ _ _ _ (tel_norm h1) h2 ?_ hd
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact hed_norm h1
          · exact ha p hp

theorem darn_norm {one two s : Sock} {axe : Nat} (h1 : sockNorm one = true) (h2 : sockNorm two = true)
    (hd : So.darn one axe two = some s) : sockNorm s = true := by
  unfold So.darn at hd
  split at hd
  · cases hd; exact h2
  · split at hd
    · cases hd; rfl
    · split at hd
      · cases hd; rfl
      · exact darnDown_norm axe one two [] s h1 h2 (fun _ h => by cases h) hd

/-! ## 2. The fixed `+have` -/

/-- A subject that fits a normal sock which knows something over a cell of data is a cell. -/
theorem fits_cell_data {c : Cape} {dh dt x : Noun} (hn : capeNorm c = true) (hc : c ≠ Cape.no)
    (hf : FitsCape c (C dh dt) x) : ∃ xa xb, x = C xa xb := by
  cases c with
  | no => exact absurd rfl hc
  | yes => exact ⟨dh, dt, hf⟩
  | cell ch ct =>
    rcases hf with h | ⟨_, _, nh, nt, _, rfl, _, _⟩
    · simp only [capeNorm, Bool.and_eq_true, Bool.not_eq_true'] at hn
      rw [h] at hn
      exact absurd hn.1.1 (by simp)
    · exact ⟨nh, nt, rfl⟩

/-- **The fixed `+have` is right at a fetch**: where it answers `&` on a normal sock, the axis is in every
subject that fits.  (False of the old `+have` at a known atom.) -/
theorem haveAx_slot : ∀ (axe : Nat) (s : Sock) (x : Noun), 1 ≤ axe → haveAx s axe = true → sockNorm s = true →
    SkaModel.Fits s x → ∃ v, slot? axe x = some v := by
  intro axe
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
    intro s x h1 hh hn hf
    by_cases ha : axe = 1
    · subst ha; exact ⟨x, slot?_one x⟩
    · have h2 : 2 ≤ axe := by omega
      rw [haveAx.eq_def] at hh
      rw [if_neg (by omega)] at hh
      cases s with
      | void => exact hf.elim
      | mk c d =>
        cases d with
        | atom _ => cases c <;> simp at hh
        | cell dh dt =>
          have hc : c ≠ Cape.no := by
            rintro rfl
            simp at hh
          obtain ⟨xa, xb, rfl⟩ := fits_cell_data hn hc hf
          rw [slot?_cap h2]
          show ∃ v, slot? (mas axe) (if cap axe = 2 then xa else xb) = some v
          have hm := mas_lt axe h2
          have hp := mas_pos axe h2
          have hh' : (if cap axe = 2 then haveAx (So.hed (Sock.mk c (C dh dt))) (mas axe)
              else haveAx (So.tel (Sock.mk c (C dh dt))) (mas axe)) = true := by
            cases c with
            | no => exact absurd rfl hc
            | yes => exact hh
            | cell _ _ => exact hh
          by_cases hcap : cap axe = 2
          · rw [if_pos hcap] at hh' ⊢
            exact ih _ hm _ xa hp hh' (fits_hed hn hf).1 (fits_hed hn hf).2
          · rw [if_neg hcap] at hh' ⊢
            exact ih _ hm _ xb hp hh' (fits_tel hn hf).1 (fits_tel hn hf).2

/-- **The fixed `+have` is right at an edit.** -/
theorem haveAx_edit : ∀ (axe : Nat) (s : Sock) (t x : Noun), 1 ≤ axe → haveAx s axe = true →
    sockNorm s = true → SkaModel.Fits s t → ∃ r, edit? axe x t = some r := by
  intro axe
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
    intro s t x h1 hh hn hf
    by_cases ha : axe = 1
    · subst ha; exact ⟨x, edit?_one x t⟩
    · have h2 : 2 ≤ axe := by omega
      rw [haveAx.eq_def] at hh
      rw [if_neg (by omega)] at hh
      cases s with
      | void => exact hf.elim
      | mk c d =>
        cases d with
        | atom _ => cases c <;> simp at hh
        | cell dh dt =>
          have hc : c ≠ Cape.no := by
            rintro rfl
            simp at hh
          obtain ⟨ta, tb, rfl⟩ := fits_cell_data hn hc hf
          rw [edit?_cap h2]
          have hm := mas_lt axe h2
          have hp := mas_pos axe h2
          have hh' : (if cap axe = 2 then haveAx (So.hed (Sock.mk c (C dh dt))) (mas axe)
              else haveAx (So.tel (Sock.mk c (C dh dt))) (mas axe)) = true := by
            cases c with
            | no => exact absurd rfl hc
            | yes => exact hh
            | cell _ _ => exact hh
          by_cases hcap : cap axe = 2
          · rw [if_pos hcap] at hh'
            obtain ⟨r, hr⟩ := ih _ hm _ ta x hp hh' (fits_hed hn hf).1 (fits_hed hn hf).2
            exact ⟨C r tb, by simp [hcap, hr]⟩
          · rw [if_neg hcap] at hh'
            obtain ⟨r, hr⟩ := ih _ hm _ tb x hp hh' (fits_tel hn hf).1 (fits_tel hn hf).2
            exact ⟨C ta r, by simp [hcap, hr]⟩

/-! ## 3. The annotation of the parts of a nomm -/

/-- The annotation part of `Fits` (`Run/LawRun.lean`): the nomm is annotated on a set of subjects that holds
`x`. -/
def Ann (code : Bell → Option Nomm) (nm : Nomm) (x : Noun) : Prop :=
  ∃ (P : Noun → Prop) (f : Noun), Annot libT code P f nm ∧ P x

theorem Ann.cons {code : Bell → Option Nomm} {p q : Nomm} {x : Noun} (h : Ann code (Nomm.cons p q) x) :
    Ann code p x ∧ Ann code q x := by
  obtain ⟨P, f, hA, hx⟩ := h
  obtain ⟨⟨b, hb⟩, ⟨c, hc⟩⟩ := annot_cons (p := p) (q := q) hA rfl
  exact ⟨⟨P, b, hb, hx⟩, ⟨P, c, hc, hx⟩⟩

theorem Ann.three {code : Bell → Option Nomm} {p : Nomm} {x : Noun} (h : Ann code (Nomm.n3 p) x) :
    Ann code p x := by
  obtain ⟨P, f, hA, hx⟩ := h
  obtain ⟨b, hb⟩ := annot_three (p := p) hA rfl
  exact ⟨P, b, hb, hx⟩

theorem Ann.five {code : Bell → Option Nomm} {p q : Nomm} {x : Noun} (h : Ann code (Nomm.n5 p q) x) :
    Ann code p x ∧ Ann code q x := by
  obtain ⟨P, f, hA, hx⟩ := h
  obtain ⟨⟨b, hb⟩, ⟨c, hc⟩⟩ := annot_five (p := p) (q := q) hA rfl
  exact ⟨⟨P, b, hb, hx⟩, ⟨P, c, hc, hx⟩⟩

theorem Ann.ten {code : Bell → Option Nomm} {a : Nat} {v q : Nomm} {x : Noun} (h : Ann code (Nomm.n10 a v q) x) :
    Ann code v x ∧ Ann code q x := by
  obtain ⟨P, f, hA, hx⟩ := h
  obtain ⟨⟨b, hb⟩, ⟨c, hc⟩⟩ := annot_ten (a := a) (v := v) (q := q) hA rfl
  exact ⟨⟨P, b, hb, hx⟩, ⟨P, c, hc, hx⟩⟩

theorem Ann.hintD {code : Bell → Option Nomm} {tag : Nat} {hh q : Nomm} {body x : Noun}
    (h : Ann code (Nomm.n11d tag hh q body) x) : Ann code hh x ∧ Ann code q x := by
  obtain ⟨P, f, hA, hx⟩ := h
  obtain ⟨⟨b, hb⟩, ⟨c, hc⟩⟩ := annot_hintD (tag := tag) (hh := hh) (q := q) (body := body) hA rfl
  exact ⟨⟨P, b, hb, hx⟩, ⟨P, c, hc, hx⟩⟩

theorem Ann.mean {code : Bell → Option Nomm} {p q : Nomm} {b : Bell} {body : Noun} {k : Option Noun} {x : Noun}
    (h : Ann code (Nomm.mean p b q body k) x) : Ann code p x ∧ Ann code q x := by
  obtain ⟨P, f, hA, hx⟩ := h
  obtain ⟨g, hg⟩ := annot_mean (p := p) (q := q) (b := b) (body := body) (k := k) hA rfl
  exact Ann.hintD ⟨P, g, hg, hx⟩

theorem Ann.seven {code : Bell → Option Nomm} (hc : CodeOK libT code) {p q : Nomm} {x : Noun}
    (h : Ann code (Nomm.n7 p q) x) :
    Ann code p x ∧ ∀ m t v, nommF libT gul code m t x p = some (Tone.zero v) → Ann code q v := by
  obtain ⟨P, f, hA, hx⟩ := h
  obtain ⟨⟨g, hg⟩, Q, g', hq, hQ⟩ := annot_seven hc hA p q rfl
  exact ⟨⟨P, g, hg, hx⟩, fun m t v hv => ⟨Q, g', hq, hQ x gul m t v hx hv⟩⟩

theorem Ann.direct {code : Bell → Option Nomm} (hc : CodeOK libT code) {p q : Nomm} {bl : Bell} {k : Option Noun}
    {x : Noun} (h : Ann code (Nomm.n2 p q (some (bl, k))) x) :
    Ann code p x ∧ Ann code q x ∧ ∃ nb, code bl = some nb ∧
      ∀ m t vp, nommF libT gul code m t x p = some (Tone.zero vp) → SkaModel.Fits bl.less vp := by
  obtain ⟨P, f, hA, hx⟩ := h
  obtain ⟨b, c, nb, hAp, hAq, hnb, hfit⟩ := annot_direct (p := p) (q := q) (bl := bl) (k := k) hA rfl
  refine ⟨⟨P, b, hAp, hx⟩, ⟨P, c, hAq, hx⟩, nb, hnb, fun m t vp hv => ?_⟩
  obtain ⟨y, gul, hy, hm⟩ := img_nomm hc hAp hx hv
  exact hfit y gul vp hy hm

/-! ## 4. The trap `nomm-loop` of `+eval-finalized` -/

/-- A bell returns on every subject that fits it, whenever its run ends. -/
def PureBell (code : Bell → Option Nomm) (b : Bell) (gul : Noun := A 0) : Prop :=
  ∀ nb, code b = some nb → ∀ x, SkaModel.Fits b.less x → ∀ m t r,
    nommF libT gul code m t x nb = some r → ∃ v, r = Tone.zero v

/-- Every `&` of the flags `pure` of a flag table is right. -/
def FlagSound (code : Bell → Option Nomm) (ft : FlagTab) (gul : Noun := A 0) : Prop :=
  ∀ b tot, ft b = some (true, tot) → PureBell (gul := gul) code b

theorem tbind_pure {o : Option Tone} {k : Noun → Option Tone} {r : Tone} {Q : Noun → Prop}
    (h : tbind o k = some r) (hz : ∀ w, o = some w → ∃ a, w = Tone.zero a ∧ Q a) :
    ∃ a, o = some (Tone.zero a) ∧ Q a ∧ k a = some r := by
  cases o with
  | none => simp [tbind] at h
  | some w =>
    obtain ⟨a, rfl, hq⟩ := hz w rfl
    exact ⟨a, rfl, hq, h⟩

theorem andS_true {a b : Option Bool} (h : andS a b = some true) : a = some true ∧ b = some true := by
  cases a with
  | none => simp [andS] at h
  | some x => cases x <;> simp_all [andS]

theorem nommF_succ (code : Bell → Option Nomm) (n : Nat) (t : Trace) (x : Noun) (nm : Nomm) :
    nommF libT gul code (n + 1) t x nm =
      nommStep libT gul code (nommF libT gul code n) (minkF libT gul n) t x nm := rfl

/-- **The trap `nomm-loop` is right about `pure`**: where it answers `&` on a normal sock, the nomm returns on
every subject that fits the sock, whenever its run ends, and the product fits the sock of the trap, which is
normal. -/
theorem efGo_pure {code : Bell → Option Nomm} (hc : CodeOK libT code) {ft : FlagTab} (hft : FlagSound (gul := gul) code ft) :
    ∀ (nm : Nomm) (sub s : Sock) (tot : Bool), efGo ft sub nm = some (s, true, tot) → sockNorm sub = true →
      sockNorm s = true ∧ ∀ x, SkaModel.Fits sub x → Ann code nm x → ∀ m t r,
        nommF libT gul code m t x nm = some r → ∃ v, r = Tone.zero v ∧ SkaModel.Fits s v := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro sub s tot h hn
    simp only [efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Bool.and_eq_true] at h
    obtain ⟨⟨sp, pp, tp⟩, hp, ⟨sq, pq, tq⟩, hq, rfl, ⟨e1, e2⟩, -⟩ := h
    have e1' : pp = true := e1
    have e2' : pq = true := e2
    subst e1' e2'
    obtain ⟨np, fp⟩ := ihp sub sp tp hp hn
    obtain ⟨nq, fq⟩ := ihq sub sq tq hq hn
    refine ⟨knit_norm np nq, ?_⟩
    intro x hx ha m t r hr
    obtain ⟨hap, haq⟩ := ha.cons
    cases m with
    | zero => cases hr
    | succ n =>
      rw [nommF_succ] at hr
      simp only [nommStep] at hr
      obtain ⟨a, -, fa, hr⟩ := tbind_pure hr (fun w hw => fp x hx hap n t w hw)
      obtain ⟨b, -, fb, hr⟩ := tbind_pure hr (fun w hw => fq x hx haq n t w hw)
      cases hr
      exact ⟨_, rfl, knit_fits fa fb⟩
  | n0 ax =>
    intro sub s tot h hn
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
      refine ⟨pull_norm hn hp, ?_⟩
      intro x hx _ m t r hr
      cases m with
      | zero => cases hr
      | succ n =>
        rw [nommF_succ] at hr
        simp only [nommStep] at hr
        obtain ⟨v, hv⟩ := haveAx_slot ax sub x (by omega) hh' hn hx
        rw [hv] at hr
        cases hr
        exact ⟨v, rfl, pull_fits hx hv hp⟩
  | n1 k =>
    intro sub s tot h hn
    simp only [efGo, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    refine ⟨rfl, ?_⟩
    intro x _ _ m t r hr
    cases m with
    | zero => cases hr
    | succ n =>
      rw [nommF_succ] at hr
      simp only [nommStep] at hr
      cases hr
      exact ⟨k, rfl, rfl⟩
  | n2 p q info ihp ihq =>
    intro sub s tot h hn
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
      obtain ⟨-, fp⟩ := ihp sub sp tp hp hn
      obtain ⟨-, fq⟩ := ihq sub sq tq hq hn
      refine ⟨sockNorm_dunno, ?_⟩
      intro x hx ha m t r hr
      obtain ⟨hap, haq, nb, hnb, hfit⟩ := ha.direct hc
      cases m with
      | zero => cases hr
      | succ n =>
        rw [nommF_succ] at hr
        simp only [nommStep] at hr
        obtain ⟨a, hpa, -, hr⟩ := tbind_pure hr (fun w hw => fp x hx hap n t w hw)
        obtain ⟨g, -, -, hr⟩ := tbind_pure hr (fun w hw => fq x hx haq n t w hw)
        rw [hnb] at hr
        have hr' : nommF libT gul code n t a nb = some r := hr
        obtain ⟨v, rfl⟩ := hft bl it hfb nb hnb a (hfit n t a hpa) n t r hr'
        exact ⟨v, rfl, fits_dunno v⟩
  | n3 p ih =>
    intro sub s tot h hn
    simp only [efGo, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨sp, pp, tp⟩, hp, rfl, hpp, -⟩ := h
    have e1 : pp = true := hpp
    subst e1
    obtain ⟨-, fp⟩ := ih sub sp tp hp hn
    refine ⟨sockNorm_dunno, ?_⟩
    intro x hx ha m t r hr
    have hap := ha.three
    cases m with
    | zero => cases hr
    | succ n =>
      rw [nommF_succ] at hr
      simp only [nommStep] at hr
      obtain ⟨a, -, -, hr⟩ := tbind_pure hr (fun w hw => fp x hx hap n t w hw)
      cases hr
      exact ⟨_, rfl, fits_dunno _⟩
  | n4 p _ =>
    intro sub s tot h _
    simp [efGo] at h
  | n5 p q ihp ihq =>
    intro sub s tot h hn
    simp only [efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨pu, h1, to, -, rfl, e, -⟩ := h
    subst e
    obtain ⟨hA, hB⟩ := andS_true h1
    obtain ⟨⟨sp, pp, tp⟩, hp, hpp⟩ := Option.map_eq_some_iff.1 hA
    obtain ⟨⟨sq, pq, tq⟩, hq, hpq⟩ := Option.map_eq_some_iff.1 hB
    have e1 : pp = true := hpp
    have e2 : pq = true := hpq
    subst e1 e2
    obtain ⟨-, fp⟩ := ihp sub sp tp hp hn
    obtain ⟨-, fq⟩ := ihq sub sq tq hq hn
    refine ⟨sockNorm_dunno, ?_⟩
    intro x hx ha m t r hr
    obtain ⟨hap, haq⟩ := ha.five
    cases m with
    | zero => cases hr
    | succ n =>
      rw [nommF_succ] at hr
      simp only [nommStep] at hr
      obtain ⟨a, -, -, hr⟩ := tbind_pure hr (fun w hw => fp x hx hap n t w hw)
      obtain ⟨b, -, -, hr⟩ := tbind_pure hr (fun w hw => fq x hx haq n t w hw)
      cases hr
      exact ⟨_, rfl, fits_dunno _⟩
  | n6 p q r _ _ _ =>
    intro sub s tot h _
    simp only [efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨_, _, _, _, _, hf, _⟩ := h
    cases hf
  | n7 p q ihp ihq =>
    intro sub s tot h hn
    simp only [efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Bool.and_eq_true] at h
    obtain ⟨⟨sp, pp, tp⟩, hp, ⟨sq, pq, tq⟩, hq, rfl, ⟨e1, e2⟩, -⟩ := h
    have e1' : pp = true := e1
    have e2' : pq = true := e2
    subst e1' e2'
    obtain ⟨np, fp⟩ := ihp sub sp tp hp hn
    obtain ⟨nq, fq⟩ := ihq sp sq tq hq np
    refine ⟨nq, ?_⟩
    intro x hx ha m t r hr
    obtain ⟨hap, haq⟩ := ha.seven hc
    cases m with
    | zero => cases hr
    | succ n =>
      rw [nommF_succ] at hr
      simp only [nommStep] at hr
      obtain ⟨a, hpa, fa, hr⟩ := tbind_pure hr (fun w hw => fp x hx hap n t w hw)
      exact fq a fa (haq n t a hpa) n t r hr
  | n10 ax v q ihv ihq =>
    intro sub s tot h hn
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
    obtain ⟨nd, fd⟩ := ihv sub sd td hd hn
    obtain ⟨nr, fr⟩ := ihq sub sr tr hrq hn
    refine ⟨darn_norm nr nd hdarn, ?_⟩
    intro x hx ha m t r hr
    obtain ⟨hav, haq⟩ := ha.ten
    cases m with
    | zero => cases hr
    | succ n =>
      rw [nommF_succ] at hr
      simp only [nommStep] at hr
      rw [if_neg ha0] at hr
      obtain ⟨tt, -, ft', hr⟩ := tbind_pure hr (fun w hw => fr x hx haq n t w hw)
      obtain ⟨xx, -, fx, hr⟩ := tbind_pure hr (fun w hw => fd x hx hav n t w hw)
      obtain ⟨e, he⟩ := haveAx_edit ax sr tt xx (by omega) hh nr ft'
      simp only [he, Option.some.injEq] at hr
      subst hr
      exact ⟨e, rfl, darn_fits ft' fx he hdarn⟩
  | n11s tag q body _ =>
    intro sub s tot h _
    simp only [efGo, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨_, _, _, hf, _⟩ := h
    cases hf
  | n11d tag hh q body ihh ihq =>
    intro sub s tot h hn
    simp only [efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Bool.and_eq_true] at h
    obtain ⟨⟨st, pt, tt⟩, ht, ⟨sf, pf, tf⟩, hf, rfl, ⟨⟨-, e1⟩, e2⟩, -⟩ := h
    have e1' : pt = true := e1
    have e2' : pf = true := e2
    subst e1' e2'
    obtain ⟨-, ft1⟩ := ihh sub st tt ht hn
    obtain ⟨nf, ff⟩ := ihq sub sf tf hf hn
    refine ⟨nf, ?_⟩
    intro x hx ha m t r hr
    obtain ⟨hah, haq⟩ := ha.hintD
    cases m with
    | zero => cases hr
    | succ n =>
      rw [nommF_succ] at hr
      simp only [nommStep] at hr
      obtain ⟨c, -, -, hr⟩ := tbind_pure hr (fun w hw => ft1 x hx hah n t w hw)
      obtain ⟨p', -, fp', hr⟩ := tbind_pure hr (fun w hw => ff x hx haq n _ w hw)
      cases hr
      exact ⟨p', rfl, fp'⟩
  | n12 p q _ _ =>
    intro sub s tot h _
    simp [efGo] at h
  | mean p b q body k ihp ihq =>
    intro sub s tot h hn
    simp only [efGo, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Bool.and_eq_true] at h
    obtain ⟨⟨st, pt, tt⟩, ht, ⟨sf, pf, tf⟩, hf, rfl, ⟨e1, e2⟩, -⟩ := h
    have e1' : pt = true := e1
    have e2' : pf = true := e2
    subst e1' e2'
    obtain ⟨-, ft1⟩ := ihp sub st tt ht hn
    obtain ⟨nf, ff⟩ := ihq sub sf tf hf hn
    refine ⟨nf, ?_⟩
    intro x hx ha m t r hr
    obtain ⟨hah, haq⟩ := ha.mean
    cases m with
    | zero => cases hr
    | succ n =>
      rw [nommF_succ] at hr
      simp only [nommStep] at hr
      obtain ⟨c, -, -, hr⟩ := tbind_pure hr (fun w hw => ft1 x hx hah n t w hw)
      obtain ⟨p', -, fp', hr⟩ := tbind_pure hr (fun w hw => ff x hx haq n _ w hw)
      cases hr
      exact ⟨p', rfl, fp'⟩

/-! ## 5. `+eval-finalized` and the SCC loop -/

/-- **`+eval-finalized` is right about `pure`** on a sound flag table. -/
theorem evalFin_pure {code : Bell → Option Nomm} (hc : CodeOK libT code)
    (hn : ∀ b nb, code b = some nb → sockNorm b.less = true) {ft : FlagTab} (hft : FlagSound (gul := gul) code ft)
    {b : Bell} {tot : Bool} (h : evalFin code ft b = some (true, tot)) : PureBell (gul := gul) code b := by
  intro nb hnb x hx m t r hr
  simp only [evalFin, hnb, Option.bind_some, Option.map_eq_some_iff] at h
  obtain ⟨⟨s, pu, to⟩, he, e⟩ := h
  have e' : pu = true ∧ to = tot := by simpa using e
  obtain ⟨rfl, rfl⟩ := e'
  obtain ⟨-, f⟩ := efGo_pure (gul := gul) hc hft nb b.less s to he (hn b nb hnb)
  obtain ⟨v, rfl, -⟩ := f x hx ⟨SkaModel.Fits b.less, b.fol, hc b nb hnb, hx⟩ m t r hr
  exact ⟨v, rfl⟩

/-- The step of the fold of `sccStep`. -/
def sccF (code : Bell → Option Nomm) (acc : Option FlagTab) (b : Bell) : Option FlagTab :=
  acc.bind fun f => (evalFin code f b).map fun pt => fun c => if c = b then some pt else f c

theorem sccF_none (code : Bell → Option Nomm) : ∀ l : List Bell, l.foldl (sccF code) none = none
  | [] => rfl
  | _ :: l => sccF_none code l

theorem sccFold_sound {code : Bell → Option Nomm} (hc : CodeOK libT code)
    (hn : ∀ b nb, code b = some nb → sockNorm b.less = true) :
    ∀ (l : List Bell) (f ft' : FlagTab), FlagSound (gul := gul) code f → l.foldl (sccF code) (some f) = some ft' →
      FlagSound (gul := gul) code ft'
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
      refine sccFold_sound hc hn l _ ft' ?_ h
      intro c tot hct
      have hct : (if c = b then some pt else f c) = some (true, tot) := hct
      by_cases hcb : c = b
      · subst hcb
        rw [if_pos rfl] at hct
        cases hct
        exact evalFin_pure (gul := gul) hc hn hf he
      · rw [if_neg hcb] at hct
        exact hf c tot hct

/-- **One SCC of the loop keeps the flag table sound.** No fixed point is taken: the members start at `[| |]`,
which claims nothing. -/
theorem sccStep_sound {code : Bell → Option Nomm} (hc : CodeOK libT code)
    (hn : ∀ b nb, code b = some nb → sockNorm b.less = true) {ft ft' : FlagTab} {scc : List Bell}
    (hf : FlagSound (gul := gul) code ft) (h : sccStep code ft scc = some ft') : FlagSound (gul := gul) code ft' := by
  refine sccFold_sound hc hn scc (fun c => if c ∈ scc then some (false, false) else ft c) ft' ?_ h
  intro c tot hct
  have hct : (if c ∈ scc then some (false, false) else ft c) = some (true, tot) := hct
  by_cases hm : c ∈ scc
  · rw [if_pos hm] at hct
    cases hct
  · rw [if_neg hm] at hct
    exact hf c tot hct

/-- **The SCC loop of `+ska-poke` keeps the flag table sound.** -/
theorem sccLoop_sound {code : Bell → Option Nomm} (hc : CodeOK libT code)
    (hn : ∀ b nb, code b = some nb → sockNorm b.less = true) :
    ∀ (l : List (List Bell)) (ft ft' : FlagTab), FlagSound (gul := gul) code ft → sccLoop code ft l = some ft' →
      FlagSound (gul := gul) code ft'
  | [], ft, ft', hf, h => by
    cases h
    exact hf
  | s :: l, ft, ft', hf, h => by
    simp only [sccLoop, Option.bind_eq_some_iff] at h
    obtain ⟨ft1, h1, h2⟩ := h
    exact sccLoop_sound hc hn l ft1 ft' (sccStep_sound hc hn hf h1) h2

theorem flagSound_empty (code : Bell → Option Nomm) : FlagSound (gul := gul) code (fun _ => none) :=
  fun _ _ h => by cases h

/-! ## 6. (PURE) of a table -/

/-- **(PURE) of a table whose flags `pure` are those of the SCC loop**: from `CodeOK` and (CAPE-NORM). -/
theorem pureTab_of_flags {T : Tab} (hc : CodeOK libT T.code)
    (hn : ∀ b nb, T.code b = some nb → sockNorm b.less = true) {ft0 ft : FlagTab} {l : List (List Bell)}
    (h0 : FlagSound (gul := gul) T.code ft0) (hl : sccLoop T.code ft0 l = some ft)
    (hf : ∀ b, T.flag b = (ft b).map (·.1)) : PureTab (gul := gul) T := by
  have hs := sccLoop_sound (gul := gul) hc hn l ft0 ft h0 hl
  intro b nb hb hnb x hx m t r hr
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
  exact hs b tot hft nb hnb x hx m t r hr

/-- What the induction takes of the table, with (PURE) proved. -/
theorem rdHyp_of_flags {T : Tab} (hT : HotOK T) (hc : CodeOK libT T.code)
    (hn : ∀ b nb, T.code b = some nb → sockNorm b.less = true) {ft : FlagTab} {l : List (List Bell)}
    (hl : sccLoop T.code (fun _ => none) l = some ft) (hf : ∀ b, T.flag b = (ft b).map (·.1))
    (hd : SureOfDone (gul := gul) T) (hs : SureOfSweep (gul := gul) T) : RdHyp (gul := gul) T :=
  ⟨hT, hn, pureTab_of_flags hc hn (flagSound_empty T.code) hl hf, hd, hs⟩

/-- **`envOK_of_run` without the hypothesis (PURE)**: `EnvOK` at a compile of a run of the driver on a table whose
flags are those of the SCC loop, from `HotOK`, `CodeOK`, (CAPE-NORM) and (SURE-READ) of that compile. -/
theorem envOK_of_run_flags {T : Tab} {fuel : Nat} {l : List (List Bell × List Bell)} {c : Cache} {log : List Ev}
    (hT : HotOK T) (hc : CodeOK libT T.code) (hn : ∀ b nb, T.code b = some nb → sockNorm b.less = true)
    {ft : FlagTab} {sccs : List (List Bell)} (hl : sccLoop T.code (fun _ => none) sccs = some ft)
    (hf : ∀ b, T.flag b = (ft b).map (·.1))
    (h : compileAll T fuel l ⟨[], []⟩ [] = some (c, log)) {e : Ev} (he : e ∈ log)
    (hsr : SureRead (gul := gul) (e.env T) T.code) : EnvOK (gul := gul) (e.env T) (sndOf T.code) T.code :=
  envOK_of_run (gul := gul) hT h he
    (pureOK_envOf (pureTab_of_flags hc hn (flagSound_empty T.code) hl hf) e.scc e.ml e.top e.c) hsr

/-- **(ENV) at every compile of a run of the driver, with (PURE) proved**: what is left of the hypotheses is
`HotOK`, `CodeOK`, (CAPE-NORM) and (SURE-OF) of one compile. -/
theorem env_of_run_flags {T : Tab} (hT : HotOK T) (hc : CodeOK libT T.code)
    (hn : ∀ b nb, T.code b = some nb → sockNorm b.less = true) {ft : FlagTab} {sccs : List (List Bell)}
    (hl : sccLoop T.code (fun _ => none) sccs = some ft) (hf : ∀ b, T.flag b = (ft b).map (·.1))
    (hd : SureOfDone (gul := gul) T) (hs : SureOfSweep (gul := gul) T) {fuel : Nat} {l : List (List Bell × List Bell)} {c : Cache}
    {log : List Ev} (ht : Total.TabOK T) (hsame : ∀ so ∈ l, ∀ b ∈ so.1, b ∈ so.2)
    (hmb : ∀ so, so ∈ l → Total.Members T so.2) (hord : Total.ListOrder T l (fun _ => False))
    (h : compileAll T fuel l ⟨[], []⟩ [] = some (c, log)) :
    ∀ e ∈ log, EnvOK (gul := gul) (e.env T) (sndOf T.code) T.code ∧ SureRead (gul := gul) (e.env T) T.code :=
  env_of_run (gul := gul) (rdHyp_of_flags hT hc hn hl hf hd hs) ht hsame hmb hord h

end Drv
end Formalization.SkaModel.RunSpec
