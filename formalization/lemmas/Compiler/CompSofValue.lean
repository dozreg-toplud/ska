import lemmas.Compiler.CompSofCode
import lemmas.Compiler.CompRunHintEx
import lemmas.Compiler.CompRunTNClass
import lemmas.Ska.TabModel

/-!
# The pill's push of `sof` is the model's test (track K22, K21's 5.4)

```hoon
=/  sof=?
  ?&  ?=(~ key)
      !(sound (made p.nomm sup) b-ned)
      ?|  (need-soft b-ned b-sur less.b-callee)
          (hinted p.nomm code.long-ska)
          (hinted q.nomm code.long-ska)
  ==  ==
```

`sof_value` (`CompSofPush.lean`) gives the push's value from the loobeans of the four gates.  Here
that value is tied to the MODEL's test `sofTest (sfSnd CODE) env.cod sure` (`Ska/TabModel.lean`:
`!(snd m nd) && (orB (needSoft ..) (orB (hinted p) (hinted q))).getD false`):

* `sofTest_val`: the model's test is `!(snd m nd) && (t || hp || hq)` where `+need-soft` and
  `+hinted` return in the model.
* **`sof_test`**: the push IS the test (`loob` of it), at any `mono`, any noun at `rin`, where the
  model's `+sound-far` returns (`SfClosed`).  Both values: `&` is what the soft call asks
  (`SofRetS`), `|` what `CallOkTN` asks.
* **`sof_off`**: the push is `|` where the test is `false`, from `+sound-far` RETURNING in the pill
  only (`SoundFarRet`, what `hintCallsM_of_E` hands its step), at any memo key (at a key it is `|`
  with no hypothesis, `sof_key`).  This is the `sof` field of `CallNounMTG .. (A 1) (A 1) rin key`
  at `sur = (env.sure b).toNoun`.
* **`sofRetN_of_test`**, **`sofRetN_of_ana`**: `SofRetN` from the model fact
  `env.sof (made p ms) p q b nb = false`, the equation of `env.sof` with the test at that call,
  `CodeAna` and the code entries.

What the model does NOT say: the test reads a crash of `+sound-far` as `|` (`sfSnd`, `getD false`)
and a crash of `+need-soft` or `+hinted` as `|` of the whole test, where the pill crashes.  So
the model fact alone does not give `|` in the pill; the three static facts that exclude the
crashes do (`SoundFarRet`, `less.b` not `%void`, `CallCode` of `p` and `q`), and each follows from
`CodeAna` on a nomm of the class.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp SkaModel.SccLoop

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ctx : Noun}

/-- **The model's test with its three gates returned**: `!(snd m nd) && (t || hp || hq)`. -/
theorem sofTest_val {snd : Nomm → NeedOrd → Bool} {cod : Bell → Option Bool} {sure : Bell → NeedOrd}
    {m p q : Nomm} {c : Bell} {nd : NeedOrd} {t hp hq : Bool} (ht : needSoft nd (sure c) c.less = some t)
    (ehp : hinted cod p = some hp) (ehq : hinted cod q = some hq) :
    sofTest snd cod sure m p q c nd = (!(snd m nd) && (t || hp || hq)) := by
  simp only [sofTest, ht, ehp, ehq]
  cases t <;> cases hp <;> cases hq <;> simp [orB]

/-- **The pill's push of `sof` is the model's test** (no memo key), at any `mono` and any noun
`RIN` at `rin`, with `b-sur` the model's `sure b`: where the model's `+sound-far` returns on
`(made p sup)` (`SfClosed`), `less.b` is not `%void` (`+need-soft` returns) and the callees of `p`
and `q` have their code entries (`+hinted` returns). -/
theorem sof_test (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod) (env : CallEnv)
    (msup : Option Nomm) (p q : Nomm) (b : Bell) (nb : NeedOrd) (sure : Bell → NeedOrd) (x : GenRest)
    (mono RIN : Noun) (hcp : CallCode cod env p) (hcq : CallCode cod env q)
    (hsf : SfClosed (nommOf cod) 3 (made p msup)) (hk : b.less ≠ Sock.void)
    (g : Gen (TreapMap mugF)) (SV SN PV goalN regionN : Noun) :
    nock (C (sure b).toNoun (C SV (C SN (C nb.toNoun (C RIN (C PV (crSubj mono (crdN p q b) goalN regionN
      (unitNoun Nomm.toNoun msup) (compCore g x ctx)))))))) crDKc6
      = some (loob (sofTest (sfSnd cod) env.cod sure (made p msup) p q b nb)) := by
  obtain ⟨s, hs⟩ := soundFar_some (nommOf cod) 3 _ hsf nb
  obtain ⟨t, ht⟩ := needSoft_some nb (sure b) b.less hk
  obtain ⟨hp, ehp⟩ := hinted_code p hcp
  obtain ⟨hq, ehq⟩ := hinted_code q hcq
  have e : sfSnd cod (made p msup) nb = s := by simp [sfSnd, hs]
  rw [sofTest_val ht ehp ehq, e]
  exact sof_value h7 hcode env msup p q b nb (sure b) x mono RIN hcp hcq
    (sf_gate (nommOf cod) cod (codeNomms_nommOf cod) 3 _ nb s hs) (ns_gate nb (sure b) b.less t ht) ehp ehq
    g SV SN PV goalN regionN

/-- **The pill's push of `sof` is `|` where the model's test is `false`**, at the memo key `key`,
any `mono`, any noun `RIN` at `rin`.  At a key nothing is asked (`sof_key`).  With no key:
`+sound-far` returns in the pill on `(made p sup)` and `b-ned` (`SoundFarRet`), `less.b` is not
`%void`, the callees of `p` and `q` have their code entries, and the test is `false` at `sure`.
(The test `false` with `sfSnd` `true` makes the pill's `+sound-far` `&` by `sf_gate`; with `sfSnd`
`false` it makes `+need-soft` and both `+hinted` `|`, and then the push is `|` whatever
`+sound-far` gives.) -/
theorem sof_off (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod) (env : CallEnv)
    (msup : Option Nomm) (p q : Nomm) (b : Bell) (nb : NeedOrd) (sure : Bell → NeedOrd) (x : GenRest)
    (mono RIN : Noun) {key : Option Noun} (hcp : CallCode cod env p) (hcq : CallCode cod env q)
    (hoff : key = Option.none → SoundFarRet (made p msup) nb cod ∧ b.less ≠ Sock.void ∧
      sofTest (sfSnd cod) env.cod sure (made p msup) p q b nb = false)
    (g : Gen (TreapMap mugF)) (SV SN PV goalN regionN : Noun) :
    nock (C (sure b).toNoun (C SV (C SN (C nb.toNoun (C RIN (C PV (crSubj mono (crdN p q b (unitNoun id key)) goalN
      regionN (unitNoun Nomm.toNoun msup) (compCore g x ctx)))))))) crDKc6 = some (A 1) := by
  cases key with
  | some k => exact sof_key k _ RIN mono nb msup p q b g x SV SN PV goalN regionN
  | none =>
    obtain ⟨⟨s, hs⟩, hk, hm⟩ := hoff rfl
    obtain ⟨t, ht⟩ := needSoft_some nb (sure b) b.less hk
    obtain ⟨hp, ehp⟩ := hinted_code p hcp
    obtain ⟨hq, ehq⟩ := hinted_code q hcq
    rw [sofTest_val ht ehp ehq] at hm
    have hv : (!s && (t || hp || hq)) = false := by
      cases htp : (t || hp || hq) with
      | false => simp
      | true =>
        rw [htp] at hm
        have hsn : sfSnd cod (made p msup) nb = true := by simpa using hm
        cases e : soundFar (nommOf cod) 3 (made p msup) nb with
        | none => simp [sfSnd, e] at hsn
        | some s' =>
          have es' : s' = true := by simpa [sfSnd, e] using hsn
          subst es'
          have hg := sf_gate (nommOf cod) cod (codeNomms_nommOf cod) 3 _ nb true e
          rw [hs] at hg
          have es : s = true := by cases s <;> simp [loob] at hg ⊢
          simp [es]
    have h := sof_value h7 hcode env msup p q b nb (sure b) x mono RIN hcp hcq hs
      (ns_gate nb (sure b) b.less t ht) ehp ehq g SV SN PV goalN regionN
    rw [hv] at h
    exact h

/-- **`SofRetN` from the model's test `false`** (K21's 5.4): the instance of `sof_off` with no
ring and no key. -/
theorem sofRetN_of_test (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) (msup : Option Nomm) (p q : Nomm) (b : Bell) (nb : NeedOrd)
    (hcp : CallCode cod env p) (hcq : CallCode cod env q) (hsf : SoundFarRet (made p msup) nb cod)
    (hk : b.less ≠ Sock.void) (hm : sofTest (sfSnd cod) env.cod env.sure (made p msup) p q b nb = false)
    (x : GenRest) : SofRetN env msup ctx p q b nb x :=
  fun g SV SN PV goalN regionN =>
    sof_off h7 hcode env msup p q b nb env.sure x (A 1) (A 0) (key := Option.none) hcp hcq (fun _ => ⟨hsf, hk, hm⟩)
      g SV SN PV goalN regionN

/-- **`env.sof` is the test at one call**: the model's `sof` on `(made p sup)`, `p`, `q`, the
callee and `b-ned` is `sofTest` with `+sound` of the code table (`sfSnd`), the flags `env.cod` and
the sure needs `env.sure`.  (A `CallEnv` holds `sof` as a function; for the table's environments it
is `sofT_eq`, `Glue/TabOf.lean`, where the bell reaches the call's bells.) -/
def SofIsTest (env : CallEnv) (cod : Noun) (msup : Option Nomm) (p q : Nomm) (b : Bell) (nb : NeedOrd) : Prop :=
  env.sof (made p msup) p q b nb = sofTest (sfSnd cod) env.cod env.sure (made p msup) p q b nb

/-- **The push of `sof` at `mono` `|` from the model fact `env.sof .. = false`, on `CodeAna`**, in
the form `CallNounMTG .. (A 1) (A 1) rin key` asks (any noun at `rin`, the memo key `key`): the
callee has a code entry (`hg`: from `CodePure`, or from `codeOf` by `entry_of_codeOf`), the callees
of `p` and `q` have theirs, `+sound-far` returns (`hintCallsM_of_E` hands its step `hcp`, `hcq`,
`hsf`), and with no key `env.sof` is the test and is `false`. -/
theorem sof_off_ana (h7 : slot? 7 ctx = some compK) {CODE : Noun} (hcode : slot? 52 ctx = some CODE)
    (hana : CodeAna CODE) (env : CallEnv) (msup : Option Nomm) (p q : Nomm) (b : Bell) (nb : NeedOrd)
    (x : GenRest) (RIN : Noun) {key : Option Noun} {V : Noun} (hg : getF mugF b.toNoun CODE = some (C (A 0) V))
    (hcp : CallCode CODE env p) (hcq : CallCode CODE env q) (hsf : SoundFarRet (made p msup) nb CODE)
    (hoff : key = Option.none → SofIsTest env CODE msup p q b nb ∧ env.sof (made p msup) p q b nb = false)
    (g : Gen (TreapMap mugF)) (SV SN PV goalN regionN : Noun) :
    nock (C (env.sure b).toNoun (C SV (C SN (C nb.toNoun (C RIN (C PV (crSubj (A 1) (crdN p q b (unitNoun id key))
      goalN regionN (unitNoun Nomm.toNoun msup) (compCore g x ctx)))))))) crDKc6 = some (A 1) := by
  exact sof_off h7 hcode env msup p q b nb env.sure x (A 1) RIN hcp hcq
    (fun e => ⟨hsf, (sofBell_code hana hg).2, (hoff e).1.symm.trans (hoff e).2⟩) g SV SN PV goalN regionN

/-- **`SofRetN` from the model fact, on `CodeAna`** (no ring, no key): `sof_off_ana` at `rin` `~`. -/
theorem sofRetN_of_ana (h7 : slot? 7 ctx = some compK) {CODE : Noun} (hcode : slot? 52 ctx = some CODE)
    (hana : CodeAna CODE) (env : CallEnv) (msup : Option Nomm) (p q : Nomm) (b : Bell) (nb : NeedOrd)
    {V : Noun} (hg : getF mugF b.toNoun CODE = some (C (A 0) V)) (hcp : CallCode CODE env p)
    (hcq : CallCode CODE env q) (hsf : SoundFarRet (made p msup) nb CODE) (he : SofIsTest env CODE msup p q b nb)
    (hm : env.sof (made p msup) p q b nb = false) (x : GenRest) : SofRetN env msup ctx p q b nb x :=
  fun g SV SN PV goalN regionN =>
    sof_off_ana h7 hcode hana env msup p q b nb x (A 0) (key := Option.none) hg hcp hcq hsf (fun _ => ⟨he, hm⟩)
      g SV SN PV goalN regionN

end Compiler
end Formalization
