import proofs.Link.Interpreter.MookTon
import proofs.Link.Hoon.Layer2
import proofs.Link.Hoon.ListsSort
import proofs.generated.Pill.Cuts

/-!
# `+scow %ud` of the pill's `hoon.hoon` returns a tape

`+scow` is `|=(mol=dime ~(rend co %$ mol))`.  For the aura `%ud` the arm
`rend` of the door `co` (`s13/co/rend`, through its trap `rendTrap`) runs
`((ox-co [10 3] |=(a=@ ~(d ne a))) q.p.lot)` and welds `"0"` for zero.
`+ox-co` (`s13/co/^0/ox-co`) is two nested `+em-co` loops
(`s13/co/^0/em-co`): one over the groups in base `(pow 10 3)`, and in each
group one over the digits in base 10, zero-padded to 3 but for the top group.

* `em_loop`: the trap of `+em-co` is `emLoop`, for any `par` gate modelled by
  `f` and any base `2 ≤ bas`: an equation of options, crashes included.
* `ox_gate`, `oxPar_gate`, `oxDug_gate`: `+ox-co` builds that loop with the
  outer `par` `oxF`; its inner `par` is `digF` of the `dug` gate.
* `pow_gate`: `+pow` computes `a ^ b`.
* `rend_ud`, `scow_ud`: `+scow %ud` is `scowUd`, from `emLoop`.
* `emLoop_tape`, `scowUd_tape`: the loops keep the accumulator a tape, so
  `+scow %ud` returns a tape on every atom (`scow_ud_tape`).

The lemmas hold in any core `l4` with the layers `l3 l2 l1` below it and the
arms they read there (`ScowIn`); `layer4` is one (`scowIn_layer4`).
-/

namespace Formalization
namespace Hoon

open Nock Pill SkaModel Compiler

/-! ## The layers -/

/-- `l3`, `l2`, `l1` are the layers below `l4`. -/
abbrev Layers (l4 l3 l2 l1 : Noun) : Prop :=
  slot? 3 l4 = some l3 ∧ slot? 3 l3 = some l2 ∧ slot? 3 l2 = some l1

theorem Layers.l2 {l4 l3 l2 l1 : Noun} (h : Layers l4 l3 l2 l1) : slot? 7 l4 = some l2 := by
  simpa using slot_tail_of h.1 h.2.1

theorem Layers.l1 {l4 l3 l2 l1 : Noun} (h : Layers l4 l3 l2 l1) : slot? 15 l4 = some l1 := by
  simpa using slot_tail_of (slot_tail_of h.1 h.2.1) h.2.2

/-! ## `+pow` -/

@[nock_exec] theorem pow_arm (c : Noun) :
    nock c powGateArm = some (C powBat (C (C (A 0) (A 0)) c)) := by
  nock_open powGateArm; simp only [nock_exec]

theorem pow_half (a b : Nat) : a ^ (b / 2) * a ^ (b / 2) * a ^ (b % 2) = a ^ b := by
  rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega

/-- The trap of `+pow` on a positive exponent. -/
theorem pow_loop (l2 l1 : Noun) (h21 : slot? 3 l2 = some l1) (hdis : DisIn l2) (hdiv : DivIn l1)
    (hmul : MulIn l1) (a : Nat) :
    ∀ b, 0 < b → nock (C powTrap (C powBat (C (C (A a) (A b)) l2))) powTrap = some (A (a ^ b)) := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro hb
    by_cases h1 : b = 1
    · subst h1
      nock_open powTrap
      simp [nock_exec]
    · have hrec := ih (b / 2) (by omega) (by omega)
      nock_open powTrap
      simp [nock_exec, nock_ite, h1, h21, hdis.1, hdiv.1, hmul.1, div_arm, mul_arm, dis_arm,
        div_gate l1 hdiv.2 _ _ (by decide : 0 < 2), hrec, mul_gate l1 hmul.2, dis_gate l2 hdis.2,
        eqCode_atom]
      rw [← pow_half a b]
      rcases Nat.mod_two_eq_zero_or_one b with h | h <;> simp [h]

/-- Slamming the `+pow` gate. -/
theorem pow_gate (l2 l1 : Noun) (h21 : slot? 3 l2 = some l1) (hdis : DisIn l2) (hdiv : DivIn l1)
    (hmul : MulIn l1) (a b : Nat) :
    nock (C powBat (C (C (A a) (A b)) l2)) powBat = some (A (a ^ b)) := by
  nock_open powBat
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [nock_exec]
  · have hne : ¬ b = 0 := by omega
    simp [nock_exec, hne, pow_loop l2 l1 h21 hdis hdiv hmul a b hb]

/-! ## `+em-co` -/

/-- The loop of `+em-co` in base `bas`, its `par` gate modelled by `f`
(`f top digit rep`, `top` the loobean of `=(0 dar)`): an option, `none`
where the Nock crashes.  For `bas < 2` it is `none` past the first step
(`em_loop` is stated for `2 ≤ bas` only). -/
def emLoop (bas : Nat) (f : Noun → Nat → Noun → Option Noun) (hol min : Nat) (rep : Noun) :
    Option Noun :=
  if hol = 0 ∧ min = 0 then some rep
  else if h : 2 ≤ bas then
    (f (eqCode (A 0) (A (hol / bas))) (hol % bas) rep).bind
      fun rep' => emLoop bas f (hol / bas) (min - 1) rep'
  else none
termination_by hol + min
decreasing_by
  rcases Nat.eq_zero_or_pos hol with h0 | h0
  · subst h0; simp at *; omega
  · have := Nat.div_lt_self h0 (by omega : 1 < bas); omega

/-- The core of `+em-co` with its sample `[[bas min] par]`, in the core of
`+em-co`, `+ox-co` with `rep` and the context `l4`. -/
abbrev emCore (bas min : Nat) (par rep l4 : Noun) : Noun :=
  C emCoBat (C (C (C (A bas) (A min)) par) (C coBaseBat (C rep l4)))

/-- The gate of `+em-co` on `[[bas min] par]`: its trap with `hol = 0`. -/
theorem emCo_bat (S cb : Noun) :
    nock (C emCoBat (C S cb)) emCoBat = some (C emCoTrap (C (A 0) (C emCoBat (C S cb)))) := by
  nock_open emCoBat; simp [nock_exec]

/-- The arm `+em-co` builds its gate. -/
theorem emCo_arm (cb : Noun) :
    ∃ S0, nock cb emCoArm = some (C emCoBat (C S0 cb)) := by
  have h : nock cb emCoArm = nock cb emCoArm := rfl
  conv at h => rhs; arg 2; unfold emCoArm
  simp only [nock_exec] at h
  exact ⟨_, h⟩

/-- **The trap of `+em-co` is `emLoop`**, for a `par` gate `[pbat psmp pctx]`
that `f` models, in a base `2 ≤ bas`. -/
theorem em_loop (l4 l1 : Noun) (hl1 : slot? 15 l4 = some l1) (hdvr : DvrIn l1)
    (bas : Nat) (hb : 2 ≤ bas) (pbat psmp pctx : Noun) (f : Noun → Nat → Noun → Option Noun)
    (hf : ∀ t d rep, nock (C pbat (C (C t (C (A d) rep)) pctx)) pbat = f t d rep) :
    ∀ n hol min rep, hol + min < n →
      nock (C emCoTrap (C (A hol) (emCore bas min (C pbat (C psmp pctx)) rep l4))) emCoTrap
        = emLoop bas f hol min rep := by
  have hdec : DecIn l1 := hdvr.2.1.2
  intro n
  induction n with
  | zero => intro _ _ _ h; omega
  | succ n ih =>
    intro hol min rep hn
    rw [emLoop]
    by_cases hz : hol = 0 ∧ min = 0
    · obtain ⟨rfl, rfl⟩ := hz
      nock_open emCoTrap
      simp [nock_exec, emCore]
    · rw [ite_eq_right hz, dite_eq_left hb]
      have hdv := dvr_gate l1 hdvr.2 hol bas (by omega)
      have hlt : hol / bas + (min - 1) < n := by
        rcases Nat.eq_zero_or_pos hol with h0 | h0
        · subst h0; simp at hz ⊢; omega
        · have := Nat.div_lt_self h0 (by omega : 1 < bas); omega
      nock_open emCoTrap
      cases min with
      | zero =>
        have hh : ¬ 0 = hol := by simp at hz; omega
        have hrec := fun rep => ih (hol / bas) 0 rep (by simpa using hlt)
        simp only [emCore] at hrec
        simp [nock_exec, bind_bind_some, emCore, hl1, hdvr.1, dvr_arm, hdv, hf, hh, hrec]
      | succ k =>
        have hrec := fun rep => ih (hol / bas) k rep (by simpa using hlt)
        simp only [emCore] at hrec
        simp [nock_exec, nock_ite, bind_bind_some, emCore, hl1, hdvr.1, hdec, dvr_arm, dec_arm, hdv, hf,
          dec_gate l1 (k + 1) (by omega), hrec]

/-- `emLoop` keeps a tape a tape, when each step of `par` does on a loobean. -/
theorem emLoop_tape (bas : Nat) (f : Noun → Nat → Noun → Option Noun)
    (hf : ∀ t d rep, (t = A 0 ∨ t = A 1) → IsTape rep → ∃ r, f t d rep = some r ∧ IsTape r) :
    ∀ n hol min rep, hol + min < n → 2 ≤ bas → IsTape rep →
      ∃ r, emLoop bas f hol min rep = some r ∧ IsTape r := by
  intro n
  induction n with
  | zero => intro _ _ _ h; omega
  | succ n ih =>
    intro hol min rep hn hb hr
    rw [emLoop]
    by_cases hz : hol = 0 ∧ min = 0
    · exact ⟨rep, by simp [hz], hr⟩
    · rw [ite_eq_right hz, dite_eq_left hb]
      have hlt : hol / bas + (min - 1) < n := by
        rcases Nat.eq_zero_or_pos hol with h0 | h0
        · subst h0; simp at hz ⊢; omega
        · have := Nat.div_lt_self h0 (by omega : 1 < bas); omega
      obtain ⟨r, hr1, hr2⟩ := hf (eqCode (A 0) (A (hol / bas))) (hol % bas) rep
        (by rw [eqCode_atom]; split <;> simp) hr
      rw [hr1]
      exact ih (hol / bas) (min - 1) r hlt hb hr2

/-- `em_loop` with no measure. -/
theorem em_gate (l4 l1 : Noun) (hl1 : slot? 15 l4 = some l1) (hdvr : DvrIn l1)
    (bas : Nat) (hb : 2 ≤ bas) (pbat psmp pctx : Noun) (f : Noun → Nat → Noun → Option Noun)
    (hf : ∀ t d rep, nock (C pbat (C (C t (C (A d) rep)) pctx)) pbat = f t d rep)
    (hol min : Nat) (rep : Noun) :
    nock (C emCoTrap (C (A hol) (C emCoBat (C (C (C (A bas) (A min)) (C pbat (C psmp pctx)))
      (C coBaseBat (C rep l4)))))) emCoTrap = emLoop bas f hol min rep :=
  em_loop l4 l1 hl1 hdvr bas hb pbat psmp pctx f hf (hol + min + 1) hol min rep (by omega)

/-! ## `+ox-co` -/

/-- The gate of `+ox-co` on `[[bas gop] dug]`, in the core of `+em-co`,
`+ox-co` with `rep` and the context `l4`. -/
abbrev oxCore (bas gop : Nat) (dug rep l4 : Noun) : Noun :=
  C oxCoBat (C (C (C (A bas) (A gop)) dug) (C coBaseBat (C rep l4)))

/-- The inner `par` of `+ox-co`, `|=([? b=@ c=tape] [(dug b) c])`, the gate
`dug` modelled by `g`. -/
def digF (g : Nat → Option Noun) : Noun → Nat → Noun → Option Noun :=
  fun _ d c => (g d).bind fun x => some (C x c)

/-- The outer `par` of `+ox-co`: the digits of a group by `+em-co` in base
`bas`, padded to `gop` but for the top group, after a `.` but for the top
group; a crash on a `top` that is not a loobean. -/
def oxF (bas gop : Nat) (g : Nat → Option Noun) : Noun → Nat → Noun → Option Noun
  | Noun.atom 0, seg, res => emLoop bas (digF g) seg 0 res
  | Noun.atom 1, seg, res => (emLoop bas (digF g) seg gop res).bind fun r => some (C (A 46) r)
  | _, _, _ => none

theorem oxCo_arm (cb : Noun) : ∃ S0, nock cb oxCoArm = some (C oxCoBat (C S0 cb)) := by
  have h : nock cb oxCoArm = nock cb oxCoArm := rfl
  conv at h => rhs; arg 2; unfold oxCoArm
  simp only [nock_exec] at h
  exact ⟨_, h⟩

/-- The inner `par` of `+ox-co` is `digF`. -/
theorem oxDug_gate (dbat dsmp dctx : Noun) (g : Nat → Option Noun)
    (hg : ∀ d, nock (C dbat (C (A d) dctx)) dbat = g d) (smp1 : Noun)
    (bas gop : Nat) (rep l4 : Noun) (t : Noun) (d : Nat) (c : Noun) :
    nock (C oxCoDug (C (C t (C (A d) c)) (C oxCoPar (C smp1 (oxCore bas gop (C dbat (C dsmp dctx)) rep l4)))))
      oxCoDug = digF g t d c := by
  nock_open oxCoDug
  simp [nock_exec, hg, digF]

/-- The outer `par` of `+ox-co` is `oxF`. -/
theorem oxPar_gate (l4 l3 l2 l1 : Noun) (hl : Layers l4 l3 l2 l1) (hweld : WeldIn l2)
    (hdvr : DvrIn l1) (bas gop : Nat) (hb : 2 ≤ bas) (dbat dsmp dctx : Noun)
    (g : Nat → Option Noun) (hg : ∀ d, nock (C dbat (C (A d) dctx)) dbat = g d) (rep : Noun)
    (t : Noun) (seg : Nat) (res : Noun) :
    nock (C oxCoPar (C (C t (C (A seg) res)) (oxCore bas gop (C dbat (C dsmp dctx)) rep l4))) oxCoPar
      = oxF bas gop g t seg res := by
  have hl2 := hl.l2
  have hl1 := hl.l1
  obtain ⟨S0, hS0⟩ := emCo_arm (C coBaseBat (C res l4))
  have hq := fun min => em_gate l4 l1 hl1 hdvr bas hb oxCoDug (C (A 0) (C (A 0) (A 0)))
    (C oxCoPar (C (C t (C (A seg) res)) (oxCore bas gop (C dbat (C dsmp dctx)) rep l4))) (digF g)
    (fun t' d c => oxDug_gate dbat dsmp dctx g hg _ bas gop rep l4 t' d c) seg min res
  have hw0 := fun r => weld_gate l2 r []
  have hw1 := fun r => weld_gate l2 r [A 46]
  simp only [listN, appendN] at hw0 hw1
  simp only [oxCore] at hq ⊢
  nock_open oxCoPar
  rcases t with n | ⟨x, y⟩
  · rcases n with _ | _ | n
    · simp [nock_exec, bind_bind_some, hl2, hweld, weld_arm, hS0, emCo_bat, hq, hw0, oxF]
    · simp [nock_exec, bind_bind_some, hl2, hweld, weld_arm, hS0, emCo_bat, hq, hw1, oxF]
    · simp [nock_exec, bind_bind_some, hl2, hweld, weld_arm, pick, oxF]
  · simp [nock_exec, bind_bind_some, hl2, hweld, weld_arm, pick, oxF]

/-- **The gate of `+ox-co`** makes the trap of `+em-co` in base `bas ^ gop`
with the outer `par`. -/
theorem ox_gate (l4 l3 l2 l1 : Noun) (hl : Layers l4 l3 l2 l1)
    (hpow : slot? armtab.«s15/pow».cax l2 = some powGateArm) (hdis : DisIn l2) (hdiv : DivIn l1)
    (hmul : MulIn l1) (bas gop : Nat) (dug rep : Noun) :
    nock (oxCore bas gop dug rep l4) oxCoBat
      = some (C emCoTrap (C (A 0) (C emCoBat (C (C (C (A (bas ^ gop)) (A 0))
          (C oxCoPar (C (C (A 0) (C (A 0) (A 0))) (oxCore bas gop dug rep l4)))) (C coBaseBat (C rep l4)))))) := by
  have hl2 := hl.l2
  simp only [armtab.«s15/pow».cax] at hpow
  obtain ⟨S0, hS0⟩ := emCo_arm (C coBaseBat (C rep l4))
  simp only [oxCore]
  nock_open oxCoBat
  simp [nock_exec, hl2, hpow, hS0, emCo_bat, pow_arm, pow_gate l2 l1 hl.2.2 hdis hdiv hmul]

/-! ## `rend` and `+scow` -/

/-- What `+scow %ud` reads in the core `l4` (layer 4) and the layers below it. -/
structure ScowIn (l4 l3 l2 l1 : Noun) : Prop where
  layers : Layers l4 l3 l2 l1
  co : slot? armtab.«s13/co».cax l4 = some coArm
  ne : slot? armtab.«s13/ne».cax l4 = some neArm
  weld : WeldIn l2
  end_ : EndIn l2
  cut : CutIn l2
  pow : slot? armtab.«s15/pow».cax l2 = some powGateArm
  dis : DisIn l2
  dvr : DvrIn l1
  div : DivIn l1
  mul : MulIn l1
  add : AddIn l1

/-- The door `co` on `lot`, on the core `[rep=~ l4]` of `+em-co`, `+ox-co`. -/
abbrev coDoor (lot l4 : Noun) : Noun :=
  C coDoorBat (C lot (C coDigitBat (C coBaseBat (C (A 0) l4))))

/-- The gate `|=(a=@ ~(d ne a))` of `rend`, built in its trap: the digit
`a` as a character. -/
theorem rendDug_gate {l4 l3 l2 l1 : Noun} (h : ScowIn l4 l3 l2 l1) (yh lot : Noun) (d : Nat) :
    nock (C rendDug (C (A d) (C rendTrap (C yh (coDoor lot l4))))) rendDug = some (A (d + 48)) := by
  have hne := h.ne
  have hl1 := h.layers.l1
  simp only [armtab.«s13/ne».cax] at hne
  nock_open rendDug
  simp [nock_exec, coDoor, hne, neArm, neD, hl1, h.add.1, add_arm, add_gate l1 h.add.2]

/-- What `+scow %ud` makes of `m`: the groups of three digits by `oxF`, `"0"`
for zero. -/
def scowUd (m : Nat) : Option Noun :=
  (emLoop 1000 (oxF 10 3 fun d => some (A (d + 48))) m 0 (A 0)).bind
    fun r => if 0 = m then some (C (A 48) (A 0)) else some r

/-- The trap of `rend` on `[yed hay] = ['u' 'd']`. -/
theorem rendTrap_ud {l4 l3 l2 l1 : Noun} (h : ScowIn l4 l3 l2 l1) (m : Nat) :
    nock (C rendTrap (C (C (A 117) (A 100)) (coDoor (C (A 0) (C (A 0x6475) (A m))) l4))) rendTrap
      = scowUd m := by
  have hl := h.layers
  have hl2 := hl.l2
  have hl1 := hl.l1
  obtain ⟨S0, hS0⟩ := oxCo_arm (C coBaseBat (C (A 0) l4))
  have hox := ox_gate l4 l3 l2 l1 hl h.pow h.dis h.div h.mul 10 3
    (C rendDug (C (A 0) (C rendTrap (C (C (A 117) (A 100)) (coDoor (C (A 0) (C (A 0x6475) (A m))) l4))))) (A 0)
  have hem := em_gate l4 l1 hl1 h.dvr 1000 (by decide) oxCoPar (C (A 0) (C (A 0) (A 0)))
    (oxCore 10 3 (C rendDug (C (A 0) (C rendTrap (C (C (A 117) (A 100))
      (coDoor (C (A 0) (C (A 0x6475) (A m))) l4))))) (A 0) l4)
    (oxF 10 3 fun d => some (A (d + 48)))
    (fun t d rep => oxPar_gate l4 l3 l2 l1 hl h.weld h.dvr 10 3 (by decide) rendDug (A 0) _ _
      (fun d => rendDug_gate h _ _ d) (A 0) t d rep) m 0 (A 0)
  have hw0 := fun r => weld_gate l2 r []
  simp only [listN, appendN] at hw0
  simp only [oxCore, coDoor, Nat.reducePow] at hox hem
  nock_open rendTrap
  simp [nock_exec, bind_bind_some, nock_ite, coDoor, hl2, h.weld, weld_arm, hS0, hox, hem, hw0, scowUd]

/-- **`rend` of `[%$ %ud m]` is `scowUd m`.** -/
theorem rend_ud {l4 l3 l2 l1 : Noun} (h : ScowIn l4 l3 l2 l1) (m : Nat) :
    nock (coDoor (C (A 0) (C (A 0x6475) (A m))) l4) rendArm = scowUd m := by
  have hl2 := h.layers.l2
  have ht := rendTrap_ud h m
  simp only [coDoor] at ht
  nock_open rendArm
  simp [nock_exec, coDoor, hl2, h.end_.1, h.cut.1, end_arm, cut_arm,
    end_gate l2 h.end_ (A 3) 3 1 0x6475 (BiteIs.atom 3), cut_gate l2 ⟨h.cut.2.1, h.cut.2.2⟩ 3 1 1 0x6475,
    ht]

/-- **`+scow %ud` is `scowUd`.** -/
theorem scow_ud {l4 l3 l2 l1 : Noun} (h : ScowIn l4 l3 l2 l1) (m : Nat) :
    nock (C scow.battery (C (C (A 0x6475) (A m)) l4)) scow.battery = scowUd m := by
  have hco := h.co
  have hr := rend_ud h m
  simp only [armtab.«s13/co».cax] at hco
  simp only [coDoor] at hr
  nock_open scow.battery
  simp [nock_exec, hco, coArm, hr]

/-! ## The loops keep a tape -/

theorem digF_tape (g : Nat → Option Noun) (hg : ∀ d, ∃ x, g d = some (A x)) :
    ∀ t d rep, (t = A 0 ∨ t = A 1) → IsTape rep → ∃ r, digF g t d rep = some r ∧ IsTape r := by
  intro t d rep _ hr
  obtain ⟨x, hx⟩ := hg d
  exact ⟨C (A x) rep, by simp [digF, hx], hr⟩

theorem oxF_tape (bas gop : Nat) (hb : 2 ≤ bas) (g : Nat → Option Noun)
    (hg : ∀ d, ∃ x, g d = some (A x)) :
    ∀ t d rep, (t = A 0 ∨ t = A 1) → IsTape rep → ∃ r, oxF bas gop g t d rep = some r ∧ IsTape r := by
  intro t d rep ht hr
  rcases ht with rfl | rfl
  · exact emLoop_tape bas (digF g) (digF_tape g hg) (d + 1) d 0 rep (by omega) hb hr
  · obtain ⟨r, h1, h2⟩ := emLoop_tape bas (digF g) (digF_tape g hg) (d + gop + 1) d gop rep (by omega) hb hr
    exact ⟨C (A 46) r, by simp [oxF, h1], h2⟩

/-- `scowUd` is a tape on every atom. -/
theorem scowUd_tape (m : Nat) : ∃ r, scowUd m = some r ∧ IsTape r := by
  obtain ⟨r, h1, h2⟩ := emLoop_tape 1000 _ (oxF_tape 10 3 (by decide) _ fun d => ⟨d + 48, rfl⟩)
    (m + 1) m 0 (A 0) (by omega) (by decide) rfl
  by_cases hm : 0 = m
  · subst hm
    exact ⟨C (A 48) (A 0), by simp [scowUd, h1], by simp [IsTape]⟩
  · exact ⟨r, by simp [scowUd, h1, hm], h2⟩

/-- A tape is the `tape` of its bytes. -/
theorem tape_of_isTape : ∀ (r : Noun), IsTape r → ∃ l, r = SkaModel.tape l
  | Noun.atom _, h => ⟨[], by simp only [IsTape] at h; subst h; rfl⟩
  | Noun.cell (Noun.atom x) t, h => by
    obtain ⟨l, hl⟩ := tape_of_isTape t h
    exact ⟨x :: l, by subst hl; rfl⟩
  | Noun.cell (Noun.cell _ _) _, h => h.elim

/-! ## Layer 4 -/

theorem co_at : slot? armtab.«s13/co».cax layer4 = some coArm := by kernel_rfl

theorem ne_at : slot? armtab.«s13/ne».cax layer4 = some neArm := by kernel_rfl

theorem pow_at : slot? armtab.«s15/pow».cax layer2 = some powGateArm := by kernel_rfl

/-- Layer 4 of the pill holds what `+scow %ud` reads. -/
theorem scowIn_layer4 : ScowIn layer4 layer3 layer2 layer1 := by
  obtain ⟨ha, _, hm, _, _, _, _, _, _, hdv, hdi, hmd⟩ := arith_layer1
  have hbex : BexIn layer2 := ⟨bex.arm_at, hm⟩
  have hrsh : RshIn layer2 := ⟨rsh.arm_at, hbex, hdi⟩
  have hlsh : LshIn layer2 := ⟨lsh.arm_at, hbex⟩
  have hend : EndIn layer2 := ⟨end.arm_at, hbex, hmd⟩
  exact ⟨⟨layer4_layer3, layer3_layer2, layer2_layer1⟩, co_at, ne_at, weld.arm_at, hend,
    ⟨cut.arm_at, hend, hrsh⟩, pow_at, ⟨dis.arm_at, hrsh, hlsh, hend, ha⟩, hdv, hdi, hm, ha⟩

/-- **`+scow %ud` of layer 4 returns a tape on every atom.** -/
theorem scow_ud_tape (m : Nat) :
    ∃ l, nock (C scow.battery (C (C (A 0x6475) (A m)) layer4)) scow.battery = some (SkaModel.tape l) := by
  obtain ⟨r, hr, ht⟩ := scowUd_tape m
  obtain ⟨l, rfl⟩ := tape_of_isTape _ ht
  exact ⟨l, (scow_ud scowIn_layer4 m).trans hr⟩

end Hoon
end Formalization
