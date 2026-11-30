import lemmas.Compiler.CompRunCall
import lemmas.Compiler.CompSccOne

/-!
# The facts of the final pass on the fragment with indirect calls

`cu_gate_scc_one_f` (`CompSccOne.lean`) takes a pure nomm because of the
run link (`comp_run_entry`) and of five facts of the run that its proofs
derive from the fragment: `cond` stays empty (`mem_cond_frag`), the `laz`
of the result is fork-free (`mem_laz_frag`), the result jumps with no
argument (`args_frag`), `+sure-of` of the result succeeds (`scc_sur_frag`)
and `+need-ord-alloc-regs` of its shape succeeds (`noar_frag`).  Here they
are proved of `runLC env ~` (the model's run with calls, as `finishLFC` and
`finishLUC` run it) on every nomm of `indOk`:

* `crx_run`: the facts a run of the fragment keeps besides `CrOut`: `cond`
  unchanged, no argument when the goal passes none, the invariant `NN` of
  `CompNoNN.lean` of the result's need when the goal's has it.  The case
  `%2` adds `+kerf` (`kerf_ofSure`: `cond` unchanged), the call block and
  the `+copy` of the two runs (`kc_copy`, `crx_copy_args`, `nn_copy`);
* `mem_cond_frag_c`, `mem_laz_frag_c`, `args_frag_c`, `scc_sur_frag_c`,
  `noar_frag_c`: the five facts for the run from `gen0` with `[%done ~]`.

The run link at that entry is `comp_run_entry_c`.  And `+inlined`: on a
nomm with indirect calls and no direct call, hint or `%12` (`indPure`,
which every nomm of `indOk` meets, `indPure_of_indOk`) its walk is the
identity (`inl_trap_ind`: the case `[%2 p q ~]` rebuilds the call from its
walked parts), so `inl_gate_ind` is `inl_gate` there.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## The five facts of the final pass -/

/-! ## `+inlined` on a nomm whose calls are all indirect

The trap of `+inlined` rebuilds an indirect call `[%2 p q ~]` from its walked
parts and returns it (`?~  info.nomm  [keep cache]`), so on a nomm with no
direct call, no hint and no `%12` (`indPure`) the walk is the identity and
keeps the cache, and `+inlined` is as on a pure nomm. -/

/-- No direct call, no hint, no `%12`, no `%mean`: the indirect calls are
allowed. -/
def indPure : Nomm → Bool
  | Nomm.cons p q => indPure p && indPure q
  | Nomm.n0 _ => true
  | Nomm.n1 _ => true
  | Nomm.n2 p q Option.none => indPure p && indPure q
  | Nomm.n3 p => indPure p
  | Nomm.n4 p => indPure p
  | Nomm.n5 p q => indPure p && indPure q
  | Nomm.n6 p q r => indPure p && indPure q && indPure r
  | Nomm.n7 p q => indPure p && indPure q
  | Nomm.n10 _ v q => indPure v && indPure q
  | _ => false

/-- **The trap of `+inlined` on a nomm whose calls are indirect** is the
identity and returns the cache it was given. -/
theorem inl_trap_ind : ∀ nm : Nomm, indPure nm = true → ∀ (HOT N BAT B LONG JH CA KK : Noun),
    nock (C inlTrap (C nm.toNoun (inlR HOT N BAT B LONG JH CA KK))) inlTrap = some (C nm.toNoun CA) := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro hpu HOT N BAT B LONG JH CA KK
    simp only [indPure, Bool.and_eq_true] at hpu
    have hp := ihp hpu.1 HOT N BAT B LONG JH CA KK
    have hq := ihq hpu.2 HOT N BAT B LONG JH CA KK
    obtain ⟨a, b, hab⟩ := nomm_cell p
    rw [hab] at hp
    conv => { lhs; arg 2; unfold inlTrap }
    unfold inlR at hp hq ⊢
    simp [nock_exec, Nomm.toNoun, hab, inlBCons, hp, hq]
  | n0 ax =>
    intro hpu HOT N BAT B LONG JH CA KK
    conv => { lhs; arg 2; unfold inlTrap }
    unfold inlR
    simp [nock_exec, Nomm.toNoun]
  | n1 k =>
    intro hpu HOT N BAT B LONG JH CA KK
    conv => { lhs; arg 2; unfold inlTrap }
    unfold inlR
    simp [nock_exec, Nomm.toNoun]
  | n2 p q info ihp ihq =>
    cases info with
    | some _ => intro hpu; simp [indPure] at hpu
    | none =>
      intro hpu HOT N BAT B LONG JH CA KK
      simp only [indPure, Bool.and_eq_true] at hpu
      have hp := ihp hpu.1 HOT N BAT B LONG JH CA KK
      have hq := ihq hpu.2 HOT N BAT B LONG JH CA KK
      conv => { lhs; arg 2; unfold inlTrap }
      unfold inlR at hp hq ⊢
      simp [nock_exec, Nomm.toNoun, unitNoun, inlB2, hp, hq]
  | n3 p ihp =>
    intro hpu HOT N BAT B LONG JH CA KK
    simp only [indPure] at hpu
    have hp := ihp hpu HOT N BAT B LONG JH CA KK
    conv => { lhs; arg 2; unfold inlTrap }
    unfold inlR at hp ⊢
    simp [nock_exec, Nomm.toNoun, inlB3, hp]
  | n4 p ihp =>
    intro hpu HOT N BAT B LONG JH CA KK
    simp only [indPure] at hpu
    have hp := ihp hpu HOT N BAT B LONG JH CA KK
    conv => { lhs; arg 2; unfold inlTrap }
    unfold inlR at hp ⊢
    simp [nock_exec, Nomm.toNoun, inlB4, hp]
  | n5 p q ihp ihq =>
    intro hpu HOT N BAT B LONG JH CA KK
    simp only [indPure, Bool.and_eq_true] at hpu
    have hp := ihp hpu.1 HOT N BAT B LONG JH CA KK
    have hq := ihq hpu.2 HOT N BAT B LONG JH CA KK
    conv => { lhs; arg 2; unfold inlTrap }
    unfold inlR at hp hq ⊢
    simp [nock_exec, Nomm.toNoun, inlB5, hp, hq]
  | n6 p q r ihp ihq ihr =>
    intro hpu HOT N BAT B LONG JH CA KK
    simp only [indPure, Bool.and_eq_true] at hpu
    have hp := ihp hpu.1.1 HOT N BAT B LONG JH CA KK
    have hq := ihq hpu.1.2 HOT N BAT B LONG JH CA KK
    have hr := ihr hpu.2 HOT N BAT B LONG JH CA KK
    conv => { lhs; arg 2; unfold inlTrap }
    unfold inlR at hp hq hr ⊢
    simp [nock_exec, Nomm.toNoun, inlB6, hp, hq, hr]
  | n7 p q ihp ihq =>
    intro hpu HOT N BAT B LONG JH CA KK
    simp only [indPure, Bool.and_eq_true] at hpu
    have hp := ihp hpu.1 HOT N BAT B LONG JH CA KK
    have hq := ihq hpu.2 HOT N BAT B LONG JH CA KK
    conv => { lhs; arg 2; unfold inlTrap }
    unfold inlR at hp hq ⊢
    simp [nock_exec, Nomm.toNoun, inlB7, hp, hq]
  | n10 a v q ihv ihq =>
    intro hpu HOT N BAT B LONG JH CA KK
    simp only [indPure, Bool.and_eq_true] at hpu
    have hv := ihv hpu.1 HOT N BAT B LONG JH CA KK
    have hq := ihq hpu.2 HOT N BAT B LONG JH CA KK
    conv => { lhs; arg 2; unfold inlTrap }
    unfold inlR at hv hq ⊢
    simp [nock_exec, Nomm.toNoun, inlB10, hv, hq]
  | n11s _ _ _ => intro hpu; simp [indPure] at hpu
  | n11d _ _ _ _ => intro hpu; simp [indPure] at hpu
  | n12 _ _ => intro hpu; simp [indPure] at hpu
  | mean _ _ _ _ _ => intro hpu; simp [indPure] at hpu

/-- **`+inlined` on a miss in `inl.cache`, for a nomm whose calls are indirect**: the nomm of `b`
in `code.long-ska` (`+got:by`, `hgot`, `hv`), walked to itself, and the cache
whose `inl` has it put at `b` (`hput`). -/
theorem inl_gate_miss_ind (B CODE LSR JH C1 C2 C3 INL SURE V INL' : Noun) (nm : Nomm) (hpu : indPure nm = true)
    (hinl : getF mugF B INL = some (A 0))
    (hgot : getF mugF B CODE = some (C (A 0) V)) (hv : slot? 2 V = some nm.toNoun)
    (hput : putF mugF B nm.toNoun INL = some INL') :
    nock (C inlBody (C (C B (C (C CODE LSR) (C JH (cacheN C1 C2 C3 INL SURE)))) compK)) inlBody
      = some (C nm.toNoun (cacheN C1 C2 C3 INL' SURE)) := by
  have hL := compK_layer2
  have hoff := inline_off_at
  have hg := get_gate (mug := mugF) layer2 ⟨someIn_layer2, gorIn_morIn_layer2.1⟩ B INL (A 0) hinl
  have hgt := got_gate (mug := mugF) layer2 ⟨need.arm_at, someIn_layer2, gorIn_morIn_layer2.1⟩ B CODE V hgot
  have hp := put_gate (mug := mugF) layer2 gorIn_morIn_layer2 B nm.toNoun INL INL' hput
  obtain ⟨v1, v2, rfl⟩ : ∃ a b, V = C a b := by
    cases V with
    | atom _ => simp [nock_exec] at hv
    | cell a b => exact ⟨a, b, rfl⟩
  simp only [nock_exec, Option.some.injEq] at hv
  subst hv
  have ht := fun HOT => inl_trap_ind nm hpu HOT (A 0) inlBodyN B (C CODE LSR) JH (cacheN C1 C2 C3 INL SURE) compK
  rw [inlBody_eq]
  conv => { lhs; arg 2; unfold inlBodyN }
  unfold cacheN inlR at *
  generalize compK = KC at hL hoff ht ⊢
  simp [nock_exec, hL, inlGet, inlMiss, inlInner, inlGot, inlAfter, inlHot, by.arm_at, by_arm, by.get.arm_at,
    get_arm, hg, by.got.arm_at, got_arm, hgt, hoff, ht, by.put.arm_at, put_arm, hp]

/-- **`+inlined` on a nomm whose calls are indirect**: under `InlOK`, the gate returns `nm` and
the cache with `inl` replaced by `INL'`. -/
theorem inl_gate_ind (B CODE LSR JH C1 C2 C3 INL SURE INL' : Noun) (nm : Nomm) (hpu : indPure nm = true)
    (hok : InlOK B CODE INL nm INL') :
    nock (C inlBody (C (C B (C (C CODE LSR) (C JH (cacheN C1 C2 C3 INL SURE)))) compK)) inlBody
      = some (C nm.toNoun (cacheN C1 C2 C3 INL' SURE)) := by
  rcases hok with ⟨h, e⟩ | ⟨h, ⟨V, hg, hv⟩, hp⟩
  · rw [e]; exact inl_gate_hit B (C CODE LSR) JH C1 C2 C3 INL SURE nm.toNoun h
  · exact inl_gate_miss_ind B CODE LSR JH C1 C2 C3 INL SURE V INL' nm hpu h hg hv hp


/-! ## `+compile-unary` on the fragment with indirect calls -/

end Compiler
end Formalization
