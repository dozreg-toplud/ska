import proofs.Link.Analysis.PiEdit
import proofs.Link.Analysis.Safe
import proofs.generated.Pill.Arm.Patch_prod
import proofs.generated.Pill.Arm.Msg_sock
import proofs.generated.Pill.Arm.Msg_anno
import proofs.Sound.Analysis.CallGraph

/-!
The products of the analysis core `ana`: `+patch-prod`, `+msg-sock` and
`+msg-anno` against `patchProd`, `msgSock` and `msgAnno` of
`proofs/Sound/Analysis/CallGraph.lean`.

```hoon
++  patch-prod
  |=  [pro=[=sock src=spring] new=sock]
  ^-  [=sock src=spring]
  ?:  =(~ src.pro)  pro
  ?:  ?=(%void sock.pro)  pro
  ?@  src.pro  [(pull:so new src.pro) src.pro]
  ~+
  =/  h  $(pro [(hed:so sock.pro) (hed:pi src.pro)])
  =/  t  $(pro [(tel:so sock.pro) (tel:pi src.pro)])
  [(knit-fold:so sock.h sock.t) (cons:pi src.h src.t)]
```

The arms read the library core `lib` at `patch_prod.lib.axis` of their
context `ana`, and through it the cores of `+so` and `+pi`.  `+patch-prod`
conses its two halves with `+knit-fold:so`; `+msg-anno` conses them with
`+knit:so` when neither side has provenance, and with `+knit-fold:so` otherwise
(`joinKnit` of the model).
-/

namespace Formalization
namespace Compiler

open Nock Pill SkaModel

/-! ## What the arms read from the library core -/

/-- The library core builds the core of `+so`, and that core holds `+pull`. -/
abbrev SoPullOf (lib : Noun) : Prop :=
  ∃ f k, slot? so.lib.axis lib = some f ∧ nock lib f = some k ∧
    slot? so.pull.axis k = some so.pull.arm ∧ AxisIn k

/-! ## `+patch-prod` -/

/-- What `+patch-prod` reads from its context: `hed`, `tel`, `knit-fold`,
`pull` of `+so` and `hed`, `tel`, `cons` of `+pi` through the library core. -/
abbrev PatchProdIn (c : Noun) : Prop :=
  ∃ lib, slot? patch_prod.lib.axis c = some lib ∧ SoOf lib ∧ PiOf lib ∧ SoPullOf lib

@[nock_exec] theorem patch_prod_arm (c : Noun) :
    nock c patch_prod.arm
      = some (C patch_prod.battery
          (C (C (C (C (A 1) (A 0)) (A 0)) (C (A 1) (A 0))) c)) := by
  nock_open patch_prod.arm; simp only [nock_exec]

theorem patchProd_zero (s new : Sock) : patchProd s (A 0) new = ⟨s, A 0⟩ := by
  unfold patchProd; simp

theorem patchProd_void (src : Noun) (new : Sock) :
    patchProd Sock.void src new = ⟨Sock.void, src⟩ := by
  unfold patchProd; simp

theorem patchProd_atom {a : Nat} (ha : a ≠ 0) (c : Cape) (d : Noun) (new : Sock) :
    patchProd (Sock.mk c d) (A a) new = ⟨(So.pull new a).getD Sock.void, A a⟩ := by
  unfold patchProd; simp [ha]

theorem patchProd_cell (c : Cape) (d h t : Noun) (new : Sock) :
    patchProd (Sock.mk c d) (C h t) new
      = foldAnno (patchProd (So.hed (Sock.mk c d)) h new)
          (patchProd (So.tel (Sock.mk c d)) t new) := by
  rw [patchProd.eq_def]; simp

theorem so_pull_some {a : Nat} (ha : a ≠ 0) (s : Sock) : ∃ p, So.pull s a = some p := by
  unfold So.pull; cases s <;> simp [ha]

theorem patch_prod_gate (ctx : Noun) (hc : PatchProdIn ctx) (new : Sock) :
    ∀ (src : Noun) (s : Sock),
    nock (C patch_prod.battery (C (C (C s.toNoun src) new.toNoun) ctx)) patch_prod.battery
      = some (patchProd s src new).toNoun := by
  obtain ⟨lib, hlib, hso, hpi, f', k', hf', hk', hpull, hax⟩ := hc
  obtain ⟨f, k, hf, hk, hknit, hshed, hstel, hkf, hkc, hscell, hsdark⟩ := hso
  obtain ⟨g, p, hg, hp, hphed, hptel, hpcons, hpeg⟩ := hpi
  obtain rfl : f = f' := Option.some.inj (hf.symm.trans hf')
  obtain rfl : k = k' := Option.some.inj (hk.symm.trans hk')
  intro src
  induction src with
  | atom a =>
    intro s
    by_cases ha : a = 0
    · subst ha
      rw [patchProd_zero]
      nock_open patch_prod.battery
      simp [nock_exec, anno_mk_toNoun]
    cases s with
    | void =>
      rw [patchProd_void]
      nock_open patch_prod.battery
      simp [nock_exec, anno_mk_toNoun, sock_void_toNoun, Ne.symm ha, Tag.void]
    | mk c d =>
      rw [patchProd_atom ha]
      obtain ⟨q, hq⟩ := so_pull_some ha new
      nock_open patch_prod.battery
      simp [nock_exec, anno_mk_toNoun, sock_mk_toNoun, Ne.symm ha, hlib, hf, hk, hpull,
        so_pull_arm, so_pull_gate k hax, hq, Tag.void]
  | cell h t ihh iht =>
    intro s
    cases s with
    | void =>
      rw [patchProd_void]
      nock_open patch_prod.battery
      simp [nock_exec, anno_mk_toNoun, sock_void_toNoun, Tag.void]
    | mk c d =>
      rw [patchProd_cell]
      have h1 := so_hed_gate k (Sock.mk c d)
      have h2 := so_tel_gate k (Sock.mk c d)
      simp only [sock_mk_toNoun] at h1 h2
      nock_open patch_prod.battery
      simp [nock_exec, anno_mk_toNoun, sock_mk_toNoun, hlib, hf, hk, hg, hp, hshed, hstel, hphed,
        hptel, hkf, hpcons, so_hed_arm, so_tel_arm, so_knit_fold_arm, pi_hed_arm, pi_tel_arm,
        pi_cons_arm, h1, h2, pi_hed_gate p hpeg, pi_tel_gate p hpeg, Pi.hed, Pi.tel, ihh, iht,
        so_knit_fold_gate k hkc, pi_cons_gate, foldAnno, Tag.void]

/-! ## `+msg-sock` -/

/-- What `+msg-sock` reads from its context: `+knit-fold:so` through the
library core. -/
abbrev MsgSockIn (c : Noun) : Prop := ∃ lib, slot? patch_prod.lib.axis c = some lib ∧ SoOf lib

@[nock_exec] theorem msg_sock_arm (c : Noun) :
    nock c msg_sock.arm
      = some (C msg_sock.battery (C (C (C (A 1) (A 0)) (C (A 1) (A 0))) c)) := by
  nock_open msg_sock.arm; simp only [nock_exec]

theorem sock_toNoun_ne {a b : Sock} (h : a ≠ b) : ¬ (a.toNoun = b.toNoun) :=
  fun e => h (sock_toNoun_inj e)

theorem msgSock_self (a : Sock) : msgSock a a = some a := by
  rw [msgSock.eq_def]; simp

/-- One step of `msgSock` on two different socks. -/
macro "msg_unfold " h:ident : tactic => `(tactic|
  (first | rw [msgSock.eq_def, dite_eq_right $h] | rw [msgSock.eq_def, ite_eq_right $h]))

/-- The cases of `+msg-sock` that do not recurse. -/
macro "msg_simp" : tactic => `(tactic|
  (nock_open msg_sock.battery
   simp [nock_exec, sock_mk_toNoun, sock_void_toNoun, cape_yes_toNoun, cape_no_toNoun,
     cape_cell_toNoun, Tag.void, Sock.dunno, msgSock_self, *]))

set_option maxHeartbeats 1000000 in
/-- Slamming `+msg-sock` on a sock that is not `%void` and any sock, by
induction on the data of the first. -/
theorem msg_sock_gate_mk (ctx : Noun) (hc : MsgSockIn ctx) :
    ∀ (da : Noun) (ca : Cape) (b : Sock),
    nock (C msg_sock.battery (C (C (C ca.toNoun da) b.toNoun) ctx)) msg_sock.battery
      = (msgSock (Sock.mk ca da) b).map Sock.toNoun := by
  obtain ⟨lib, hlib, f, k, hf, hk, hknit, hshed, hstel, hkf, hkc, hscell, hsdark⟩ := hc
  intro da
  induction da with
  | atom n =>
    intro ca b
    by_cases hab : Sock.mk ca (A n) = b
    · subst hab; msg_simp
    have hne := sock_toNoun_ne hab
    msg_unfold hab
    cases b with
    | void => msg_simp
    | mk cb db =>
      simp only [sock_mk_toNoun, Noun.cell.injEq] at hne
      rcases ca with _ | _ | ⟨ah, aT⟩ <;> rcases cb with _ | _ | ⟨bh, bT⟩ <;>
        rcases db with _ | ⟨_, _⟩ <;>
        simp only [cape_yes_toNoun, cape_no_toNoun, cape_cell_toNoun, Noun.cell.injEq,
          Noun.atom.injEq, true_and] at hne <;> msg_simp
  | cell d1 d2 ih1 ih2 =>
    intro ca b
    by_cases hab : Sock.mk ca (C d1 d2) = b
    · subst hab; msg_simp
    have hne := sock_toNoun_ne hab
    msg_unfold hab
    cases b with
    | void => msg_simp
    | mk cb db =>
      simp only [sock_mk_toNoun, Noun.cell.injEq] at hne
      rcases ca with _ | _ | ⟨ah, aT⟩ <;> rcases cb with _ | _ | ⟨bh, bT⟩ <;>
        rcases db with _ | ⟨e1, e2⟩ <;>
        simp only [cape_yes_toNoun, cape_no_toNoun, cape_cell_toNoun, Noun.cell.injEq,
          Noun.atom.injEq, true_and] at hne
      all_goals try (msg_simp; done)
      -- both capes and both data are cells: the recursion
      have i1 := ih1 ah (Sock.mk bh e1)
      have i2 := ih2 aT (Sock.mk bT e2)
      simp only [sock_mk_toNoun] at i1 i2
      cases r1 : msgSock (Sock.mk ah d1) (Sock.mk bh e1) <;>
        cases r2 : msgSock (Sock.mk aT d2) (Sock.mk bT e2) <;>
        simp only [r1, r2, Option.map_none, Option.map_some] at i1 i2 <;>
        nock_open msg_sock.battery <;>
        simp [nock_exec, sock_mk_toNoun, cape_cell_toNoun, Tag.void, hne, hlib, hf, hk, hkf,
          so_knit_fold_arm, i1, i2, r1, r2, so_knit_fold_gate k hkc]

/-- Slamming `+msg-sock` on two socks. -/
theorem msg_sock_gate (ctx : Noun) (hc : MsgSockIn ctx) (a b : Sock) :
    nock (C msg_sock.battery (C (C a.toNoun b.toNoun) ctx)) msg_sock.battery
      = (msgSock a b).map Sock.toNoun := by
  cases a with
  | mk ca da => simpa only [sock_mk_toNoun] using msg_sock_gate_mk ctx hc da ca b
  | void =>
    by_cases hab : Sock.void = b
    · subst hab; msg_simp
    msg_unfold hab
    cases b with
    | void => exact absurd rfl hab
    | mk cb db => msg_simp

/-! ## `+msg-anno` -/

/-- What `+msg-anno` reads from its context: `hed`, `tel`, `dark`, `knit`,
`knit-fold` of `+so` and `hed`, `tel`, `cons` of `+pi` through the library
core. -/
abbrev MsgAnnoIn (c : Noun) : Prop :=
  ∃ lib, slot? patch_prod.lib.axis c = some lib ∧ SoOf lib ∧ PiOf lib

@[nock_exec] theorem msg_anno_arm (c : Noun) :
    nock c msg_anno.arm
      = some (C msg_anno.battery
          (C (C (C (C (A 1) (A 0)) (A 0)) (C (C (A 1) (A 0)) (A 0))) c)) := by
  nock_open msg_anno.arm; simp only [nock_exec]

theorem msgAnno_self (a : Anno) : msgAnno a a = a := by
  rw [msgAnno.eq_def]; simp

/-- One step of `msgAnno` on two different annotated socks. -/
macro "anno_unfold " h:ident : tactic => `(tactic|
  (first | rw [msgAnno.eq_def, dite_eq_right $h] | rw [msgAnno.eq_def, ite_eq_right $h]))

/-- The cases of `+msg-anno` that do not recurse. -/
macro "anno_simp" : tactic => `(tactic|
  (nock_open msg_anno.battery
   simp [nock_exec, anno_mk_toNoun, sock_mk_toNoun, cape_yes_toNoun, cape_no_toNoun,
     cape_cell_toNoun, anno_dunno_toNoun, Tag.void, *]))

set_option maxHeartbeats 1000000 in
/-- Slamming `+msg-anno` on two annotated socks, by induction on the measure
of the model. -/
theorem msg_anno_gate (ctx : Noun) (hc : MsgAnnoIn ctx) : ∀ (n : Nat) (a b : Anno),
    Sock.msr a.sock + Sock.msr b.sock < n →
    nock (C msg_anno.battery (C (C a.toNoun b.toNoun) ctx)) msg_anno.battery
      = some (msgAnno a b).toNoun := by
  obtain ⟨lib, hlib, hso, hpi⟩ := hc
  obtain ⟨f, k, hf, hk, hknit, hshed, hstel, hkf, hkc, hscell, hsdark⟩ := hso
  obtain ⟨g, p, hg, hp, hphed, hptel, hpcons, hpeg⟩ := hpi
  intro n
  induction n with
  | zero => intro a b h; omega
  | succ n ih =>
    intro a b hlt
    by_cases hab : a = b
    · subst hab
      nock_open msg_anno.battery
      simp [nock_exec, msgAnno_self]
    have hne := anno_toNoun_ne hab
    anno_unfold hab
    obtain ⟨sa, ra⟩ := a
    obtain ⟨sb, rb⟩ := b
    cases sa with
    | void =>
      simp only [anno_mk_toNoun, sock_void_toNoun, Noun.cell.injEq, Tag.void] at hne
      nock_open msg_anno.battery
      simp [nock_exec, anno_mk_toNoun, sock_void_toNoun, hne, Tag.void]
    | mk ca da =>
    cases sb with
    | void =>
      simp only [anno_mk_toNoun, sock_void_toNoun, sock_mk_toNoun, Noun.cell.injEq, Tag.void] at hne
      nock_open msg_anno.battery
      simp [nock_exec, anno_mk_toNoun, sock_void_toNoun, sock_mk_toNoun, hne, Tag.void]
    | mk cb db =>
    rcases ca with _ | _ | ⟨ah, aT⟩ <;> rcases cb with _ | _ | ⟨bh, bT⟩ <;>
      simp only [anno_mk_toNoun, sock_mk_toNoun, cape_yes_toNoun, cape_no_toNoun,
        cape_cell_toNoun, Noun.cell.injEq, Noun.atom.injEq, true_and] at hne
    all_goals try (anno_simp; done)
    simp only at hlt
    have m1 := msr_hed_lt (c := Cape.cell ah aT) (by simp) da
    have m2 := msr_hed_lt (c := Cape.cell bh bT) (by simp) db
    have m3 := msr_tel_lt (c := Cape.cell ah aT) (by simp) da
    have m4 := msr_tel_lt (c := Cape.cell bh bT) (by simp) db
    have hh := ih ⟨So.hed (Sock.mk (Cape.cell ah aT) da), Pi.hed ra⟩
      ⟨So.hed (Sock.mk (Cape.cell bh bT) db), Pi.hed rb⟩ (by simp only; omega)
    have ht := ih ⟨So.tel (Sock.mk (Cape.cell ah aT) da), Pi.tel ra⟩
      ⟨So.tel (Sock.mk (Cape.cell bh bT) db), Pi.tel rb⟩ (by simp only; omega)
    simp only [anno_mk_toNoun] at hh ht
    have h1 := so_hed_gate k (Sock.mk (Cape.cell ah aT) da)
    have h2 := so_hed_gate k (Sock.mk (Cape.cell bh bT) db)
    have h3 := so_tel_gate k (Sock.mk (Cape.cell ah aT) da)
    have h4 := so_tel_gate k (Sock.mk (Cape.cell bh bT) db)
    -- the two tests `dark:so`, and whether a side has provenance (`sure`)
    have d1 := so_dark_gate k (Sock.mk (Cape.cell ah aT) da)
    have d2 := so_dark_gate k (Sock.mk (Cape.cell bh bT) db)
    simp only [sock_mk_toNoun, cape_cell_toNoun] at h1 h2 h3 h4 d1 d2
    nock_open msg_anno.battery
    cases e1 : So.dark (Sock.mk (Cape.cell ah aT) da) <;>
      cases e2 : So.dark (Sock.mk (Cape.cell bh bT) db) <;>
      rw [e1] at d1 <;> rw [e2] at d2 <;>
      rcases ra with ⟨_ | _⟩ | ⟨_, _⟩ <;> rcases rb with ⟨_ | _⟩ | ⟨_, _⟩ <;>
      (try simp only [Noun.atom.injEq, Noun.cell.injEq, Nat.add_right_cancel_iff] at hne) <;>
      simp [nock_exec, anno_mk_toNoun, sock_mk_toNoun, cape_cell_toNoun, cape_no_toNoun,
        anno_dunno_toNoun, hne, Tag.void, hlib, hf, hk, hg, hp, hknit, hshed, hstel, hkf, hsdark,
        hphed, hptel, hpcons, so_hed_arm, so_tel_arm, so_dark_arm, so_knit_arm, so_knit_fold_arm,
        pi_hed_arm, pi_tel_arm, pi_cons_arm, h1, h2, h3, h4, d1, d2, e1, e2, pi_hed_gate p hpeg,
        pi_tel_gate p hpeg, hh, ht, so_knit_gate k, so_knit_fold_gate k hkc, pi_cons_gate,
        joinDark, joinKnit, sureB, Sock.darkCell]

/-- Slamming `+msg-anno` on two annotated socks. -/
theorem msg_anno_gate' (ctx : Noun) (hc : MsgAnnoIn ctx) (a b : Anno) :
    nock (C msg_anno.battery (C (C a.toNoun b.toNoun) ctx)) msg_anno.battery
      = some (msgAnno a b).toNoun :=
  msg_anno_gate ctx hc _ a b (Nat.lt_succ_self _)

/-! ## On the pill's analysis core, with no assumption -/

theorem soPullOf_lib : SoPullOf lib :=
  ⟨so.lib.arm, C so.battery lib, so.lib.arm_at, so_lib_arm, so.pull.arm_at lib, soIn_pill.2.2.1⟩

theorem patch_prod_pill (s : Sock) (src : Noun) (new : Sock) :
    nock (C patch_prod.battery (C (C (C s.toNoun src) new.toNoun) ana)) patch_prod.battery
      = some (patchProd s src new).toNoun :=
  patch_prod_gate ana ⟨lib, patch_prod.lib.arm_at, soOf_lib, piOf_lib, soPullOf_lib⟩ new src s

theorem msg_anno_pill (a b : Anno) :
    nock (C msg_anno.battery (C (C a.toNoun b.toNoun) ana)) msg_anno.battery
      = some (msgAnno a b).toNoun :=
  msg_anno_gate' ana ⟨lib, patch_prod.lib.arm_at, soOf_lib, piOf_lib⟩ a b

end Compiler
end Formalization
