import proofs.Link.Analysis.FolLoopFold
import proofs.Link.Analysis.GitMi
import proofs.Link.Analysis.FolLoopFacts
import proofs.Link.Analysis.FoldDark

/-!
The case `[%2 p=^ q=*]` of the trap `fol-loop` against `Ana.foldStep`
(`fol_loop_op2`), and so one level of the trap on every formula
(`fol_loop_step_all`).

After the two calls for `p` and `q` the battery takes the void branch, the
indirect branch (`indi` and `seek` widened through `+uni:ca` and
`+distribute`), or the direct branch, which first runs the try of the call
(`FolLoopFold.lean`).  A try that folds the call ends there.  Otherwise the
battery goes on (`op2_call`) with the inline branch (a call of the trap to itself, through
`GoIsW`, with `+inlineable` at axis `3055` of `ana` and `+safe-fol-fol`), or
kicks the trap `nock-2-direct-non-inlined` (`fol_loop.direct`) on
`[fol-new [f [s subject]]]` (`dirSubj`).  That trap folds the sock of the
site (`(fold-dark sock.prod.s)`, the gate at axis `1374` of `ana`, linked in
`FoldDark.lean`: an identity knows no `[| |]`), runs the loop `resolve` on
`[id-there trap]` with `id-there` the folded sock and `fol-new`, and then
widens `want`, `indi`, `seek` and puts `[seat id-there]` into `callees` with
`+put:in` (`fol_loop_direct`).

The loop `resolve` is the parameter `rl`, a function of the identity `orig`
the call has as it is (`[sock.prod.s fol-new]`) and of the current
`id-there`, tied to the pill by `ResIsW`: run from the trap on any
`id-there`, the loop returns `rl orig` of that identity.  The trap as a
whole then computes the lookup `fun i gen => (foldDark i.1).bind fun s => rl i
(s, i.2) gen` (the shape of `Ana.resolveR`), which is the `res` of `DirIsW`.
`CalleePutIs` says that `+put:in` on the noun of a set of callee entries is
the noun of `Treap.ins`; it is a statement about nouns only (no Nock), the
theorem `calleePutIs` of `FolLoopStep.lean`.

The loop `resolve` asks `+git:mi` with `fol-new` and `sock.prod.s` of the
trap, not with the current `id-there`, also after a `%he` generalization
(`resolve(id-there +.u.par)`), and so does `Ana.resolveStep`, which carries the
identity the loop began with as `orig`.

The theorems are stated over `nockW c` for any `c` that is `nock` off `FFar`:
`fol_loop_op2` takes the trap `nock-2-direct-non-inlined` as `c` kicks it
(`DirIsW c`), and `dirIsW_of` gives `DirIsW` for a `c` that runs that trap
inline with a `c0` (`fol_loop_direct` over `nockW c0`, from `ResIsW c0`).

The info of the `%2` nomm of a direct call is `[[less-code fol-new] memo-key
*sock]`: the third part, the sock of the site's subject, is written by
`+know` later and is `*sock` here (`Sock.dunno`).
-/

namespace Formalization
namespace Compiler

open Nock Pill SkaModel Hoon SkaModel.Ana

variable {R : Type}

/-- The noun of a result of `resolve`: `[[identity datum] gen]`. -/
noncomputable def resOutNoun (regsNoun : R → Noun) (r : (Ident × FDatum FinMap) × GenS FinMap R) : Noun :=
  C (entryNoun r.1) (r.2.toNoun regsNoun)

/-- What the case `[%2 p=^ q=*]` keeps of the try of `+ev` in the subject of the trap `nock-2-direct-non-inlined`:
`pval`, `part`, the nouns of `red`, `ran` and `try`, and `kok`. -/
structure DirX where
  pval : Option EvVal
  part : Option Anno
  red : Noun
  ran : Noun
  tr : Noun
  kok : Cape

/-- The subject of the trap `nock-2-direct-non-inlined`. -/
noncomputable def dirSubj (regsNoun : R → Noun) (rest fol : Noun) (sub : Anno) (seat mk : Option Noun)
    (bc df : Bool) (gen : GenS FinMap R) (x : DirX) (fn fN sN : Noun) : Noun :=
  C fol_loop.direct (C (unitNoun EvVal.toNoun x.pval) (C (unitNoun Anno.toNoun x.part) (C x.red (C x.ran
    (C x.kok.toNoun (C x.tr (C fn (C fN (C sN (folSubj regsNoun rest fol sub seat mk bc df gen))))))))))

/-- The loop `resolve`, run by `c` in the trap of a call whose own identity is
`[sock.prod.s fol-new]`, on any `id-there`, computes `rl` of the call's own
identity at `id-there`. -/
def ResIsW (c : Noun → Noun → Option Noun) (regsNoun : R → Noun) (rest : Noun)
    (rl : Cape → Ident → ResGo FinMap R) : Prop :=
  ∀ (s f : FolOut) (fa fb fol : Noun) (sub : Anno) (seat mk : Option Noun) (bc df : Bool)
    (gen : GenS FinMap R) (x : DirX) (m : Noun) (idT : Ident),
    c (C fol_loop.resolve (C m (C (identNoun idT)
        (dirSubj regsNoun rest fol sub seat mk bc df gen x (C fa fb) f.toNoun s.toNoun))))
        fol_loop.resolve
      = (rl x.kok (s.prod.sock, C fa fb) idT gen).map (resOutNoun regsNoun)

/-- What the trap `nock-2-direct-non-inlined` makes of what `resolve` found: `part` stands for the product where `+ev`
knows it, and `pval` is the field `e` of the call. -/
noncomputable def dirOut (seat mk : Option Noun) (fa fb : Noun) (s f : FolOut) (x : DirX) (r : (Ident × FDatum FinMap) × GenS FinMap R) :
    Option (FolOut × GenS FinMap R) :=
  match r.1.2.less with
  | Sock.void => none
  | Sock.mk lc _ =>
    some (⟨Nomm.n2 s.nomm f.nomm (some (⟨r.1.2.less, C fa fb⟩, mk, ⟨Sock.dunno, x.pval⟩)),
        x.part.getD ⟨r.1.2.prod, Pi.compose r.1.2.map s.prod.src⟩, false⟩,
      { r.2 with
        want := Ca.uni r.2.want (Ca.uni (distribute Cape.yes f.prod.src)
          (distribute lc s.prod.src)),
        indi := Ca.uni r.2.indi (distribute r.1.2.indi s.prod.src),
        seek := Ca.uni r.2.seek (distribute r.1.2.seek s.prod.src),
        callees := Treap.ins r.2.callees ⟨seat, r.1.1⟩ })

/-- `+put:in` on the noun of a set of callee entries. -/
def CalleePutIs : Prop :=
  ∀ (m : FinMap CalleeEntry Unit) (k : CalleeEntry),
    putInF mugF k.toNoun (Treap.setNoun m) = some (Treap.setNoun (Treap.ins m k))

set_option maxHeartbeats 1000000 in
/-- The trap `nock-2-direct-non-inlined`: `+fold-dark` of the site sock,
`resolve` from the folded identity, the `?>` that the code requirement is a
cell, and the widening of `gen`. -/
theorem fol_loop_direct (c : Noun → Noun → Option Noun) (hcf : ∀ s f, FFar f → c s f = nock s f)
    (regsNoun : R → Noun) (rl : Cape → Ident → ResGo FinMap R) (rest : Noun)
    (hana : slot? 1023 rest = some ana) (hres : ResIsW c regsNoun rest rl) (hput : CalleePutIs)
    (s f : FolOut) (fa fb fol : Noun) (sub : Anno) (seat mk : Option Noun) (bc df : Bool)
    (gen : GenS FinMap R) (x : DirX) :
    nockW c (dirSubj regsNoun rest fol sub seat mk bc df gen x (C fa fb) f.toNoun s.toNoun) fol_loop.direct
      = (((foldDark s.prod.sock).bind fun sd => rl x.kok (s.prod.sock, C fa fb) (sd, C fa fb) gen).bind (dirOut seat mk fa fb s f x)).map (folOutNoun regsNoun) := by
  have hr := fun sd : Sock => hres s f fa fb fol sub seat mk bc df gen x
    (A (mugF (identNoun (sd, C fa fb)))) (sd, C fa fb)
  have hmg := fun sd : Sock => mug_layer2 (identNoun (sd, C fa fb))
  obtain ⟨pv, pt, xr, xa, xt, kok⟩ := x
  have hl2 := rest_layer2 hana
  have hlib := rest_lib hana
  have hfa : slot? 1374 ana = some fold_dark.arm := fold_dark.arm_at
  unfold dirSubj at hr ⊢
  unfold folSubj at hr ⊢
  obtain ⟨ms, ⟨ss, srcs⟩, fs⟩ := s
  obtain ⟨mf, ⟨sf, srcf⟩, ff⟩ := f
  have hfd := fold_dark_pill ss
  obtain ⟨subs, subn⟩ := sub
  simp only [FolOut.toNoun, Anno.toNoun, identNoun] at hr hmg ⊢
  generalize hpv : unitNoun EvVal.toNoun pv = npv at hr ⊢
  generalize hpt : unitNoun Anno.toNoun pt = npt at hr ⊢
  generalize flag df = n1 at hr ⊢
  generalize flag bc = n2 at hr ⊢
  generalize hn3 : unitNoun id mk = n3 at hr ⊢
  generalize hn4 : unitNoun id seat = n4 at hr ⊢
  generalize GenS.toNoun regsNoun gen = n5 at hr ⊢
  generalize subs.toNoun = n6 at hr ⊢
  generalize ss.toNoun = nss at hr hfd ⊢
  generalize sf.toNoun = nsf at hr ⊢
  generalize hms : ms.toNoun = nms at hr ⊢
  generalize hmf : mf.toNoun = nmf at hr ⊢
  generalize flag fs = nfs at hr ⊢
  generalize flag ff = nff at hr ⊢
  nockW_open fol_loop.direct
  cases efd : foldDark ss with
  | none =>
    rw [efd] at hfd
    simp (disch := ffar_disch) [nock_exec, hcf, hana, hfa, hfd]
  | some sd =>
  rw [efd] at hfd
  replace hr := hr sd
  replace hmg := hmg sd
  simp only [Option.map_some, Option.bind_some] at hfd ⊢
  cases e : rl kok (ss, C fa fb) (sd, C fa fb) gen with
  | none =>
    rw [e] at hr
    simp (disch := ffar_disch) [nock_exec, hcf, hana, hfa, hfd, hr, hl2, Pill.mug.arm_at, hmg]
  | some r =>
    rw [e] at hr
    obtain ⟨⟨i, d⟩, g⟩ := r
    simp only [Option.map_some, resOutNoun, entryNoun] at hr
    have hp : putInF mugF (C (unitNoun id seat) (identNoun i)) (Treap.setNoun g.callees)
        = some (Treap.setNoun (Treap.ins g.callees ⟨seat, i⟩)) := hput _ ⟨seat, i⟩
    have hpg := put_in_gate layer2 gorIn_morIn_layer2 _ _ _ hp
    rw [hn4] at hpg
    obtain ⟨cl, nd, less, di, dk, dp, dm, da⟩ := d
    simp only [FDatum.toNoun, identNoun, GenS.toNoun] at hr hpg ⊢
    generalize hgs : g.st.toNoun regsNoun = ngs at hr ⊢
    generalize hgb : flag g.back = ngb at hr ⊢
    generalize hga : unitNoun (fun x => x) g.area = nga at hr ⊢
    generalize Treap.setNoun cl = ncl at hr ⊢
    generalize nd.toNoun = nnd at hr ⊢
    generalize hdp : dp.toNoun = ndp at hr ⊢
    generalize unitNoun (fun x => x) da = nda at hr ⊢
    cases less with
    | void =>
      simp (disch := ffar_disch) [nock_exec, hcf, hana, hfa, hfd, hr, hl2, Pill.mug.arm_at, hmg, sock_void_toNoun, dirOut]
    | mk lc ld =>
      have hu1 := distribute_pill Cape.yes srcf
      rw [cape_yes_toNoun] at hu1
      have hu2 := distribute_pill lc srcs
      have hu3 := distribute_pill di srcs
      have hu4 := distribute_pill dk srcs
      have hc1 := ca_uni_pill (distribute Cape.yes srcf) (distribute lc srcs)
      have hc2 := ca_uni_pill g.want (Ca.uni (distribute Cape.yes srcf) (distribute lc srcs))
      have hc3 := ca_uni_pill g.indi (distribute di srcs)
      have hc4 := ca_uni_pill g.seek (distribute dk srcs)
      have hcp := pi_compose_pill dm srcs
      rcases pt with _ | ⟨ps, pp⟩ <;> (subst hpt; simp only [unitNoun, Anno.toNoun] at hr ⊢) <;>
      simp (disch := ffar_disch) [nock_exec, hcf, hana, hfa, hfd, hr, Pill.mug.arm_at, hmg, sock_mk_toNoun, hl2, hlib, hpg, hu1, hu2, hu3, hu4, hc1, hc2, hc3, hc4, hcp,
        in.arm_at, in_arm, in.put.arm_at, put_in_arm, ca.lib.arm_at, ca_lib_arm, ca.uni.arm_at,
        ca_uni_arm, distribute.arm_at, distribute_arm, pi.lib.arm_at, pi_lib_arm, pi.compose.arm_at,
        pi_compose_arm, folOutNoun, FolOut.toNoun, Anno.toNoun, Nomm.toNoun, GenS.toNoun, hgs, flag, dirOut] <;>
      subst hms hmf hn3 hdp hga hgb hpv <;>
      simp [unitNoun, flag, Bell.toNoun, sock_mk_toNoun, Sock.dunno, Sock.toNoun, Cape.toNoun]

/-- The rest of the subject of `fol-loop` in the run `cx`: `kon` and the identity of the function that runs. -/
abbrev RestIs (cx : RunCtx) (rest : Noun) : Prop :=
  slot? 2 rest = some cx.kon.toNoun ∧ slot? 124 rest = some (identNoun cx.id)

/-- The trap `nock-2-direct-non-inlined`, kicked by `c`, computes what
`fol_loop_direct` says of `res`. -/
def DirIsW (c : Noun → Noun → Option Noun) (regsNoun : R → Noun) (rest : Noun) (res : Cape → ResGo FinMap R) :
    Prop :=
  ∀ (s f : FolOut) (fa fb fol : Noun) (sub : Anno) (seat mk : Option Noun) (bc df : Bool)
    (gen : GenS FinMap R) (x : DirX),
    c (dirSubj regsNoun rest fol sub seat mk bc df gen x (C fa fb) f.toNoun s.toNoun) fol_loop.direct
      = ((res x.kok (s.prod.sock, C fa fb) gen).bind (dirOut seat mk fa fb s f x)).map (folOutNoun regsNoun)

/-- `DirIsW` of a `c` that runs the trap inline with `c0`, from `ResIsW c0` of
the loop per `orig`: the trap computes the lookup that begins the loop at the
folded sock of the call's own identity (the shape of `Ana.resolveR`). -/
theorem dirIsW_of (c c0 : Noun → Noun → Option Noun)
    (hd : ∀ s, c s fol_loop.direct = nockW c0 s fol_loop.direct)
    (hcf0 : ∀ s f, FFar f → c0 s f = nock s f) (regsNoun : R → Noun) (rl : Cape → Ident → ResGo FinMap R)
    (rest : Noun) (hana : slot? 1023 rest = some ana) (hres : ResIsW c0 regsNoun rest rl)
    (hput : CalleePutIs) :
    DirIsW c regsNoun rest (fun kok i gen => (foldDark i.1).bind fun s => rl kok i (s, i.2) gen) :=
  fun s f fa fb fol sub seat mk bc df gen x =>
    (hd _).trans (fol_loop_direct c0 hcf0 regsNoun rl rest hana hres hput s f fa fb fol sub seat mk bc
      df gen x)

theorem rest_1023 {rest : Noun} (h : slot? 1023 rest = some ana) :
    ∃ x, slot? 524287 rest = some x := by
  have h' : slot? 1023 rest = slot? 1 ana := by rw [h]; rfl
  have := slot_spine (by omega) (by omega) h' 9
  simp only [show 2 ^ 9 * (1023 + 1) - 1 = 524287 from rfl,
    show 2 ^ 9 * (1 + 1) - 1 = 1023 from rfl] at this
  rw [this]
  have hs := ana_1023_some
  cases e : slot? 1023 ana with
  | none => rw [e] at hs; cases hs
  | some x => exact ⟨x, rfl⟩

/-- The `%2` case of a call with no known formula, or under `%bare`. -/
def indOut (s f : FolOut) (gen : GenS FinMap R) : FolOut × GenS FinMap R :=
  (⟨Nomm.n2 s.nomm f.nomm none, Anno.dunno, false⟩,
    { gen with indi := Ca.uni gen.indi (distribute Cape.yes f.prod.src),
               seek := Ca.uni gen.seek (distribute Cape.yes f.prod.src) })

set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
/-- The `%2` case up to the call with a known formula: the two operands, a void operand, an indirect call. -/
theorem fol_loop_op2_head (c : Noun → Noun → Option Noun) (hcf : ∀ s f, FFar f → c s f = nock s f)
    (regsNoun : R → Noun) (go : FolGoS FinMap R) (rest : Noun) (hgo : GoIsW c regsNoun rest go)
    (hana : slot? 1023 rest = some ana)
    (a b q : Noun) (sub : Anno) (seat mk : Option Noun) (bc df : Bool) (gen : GenS FinMap R) :
    nockW c (folSubj regsNoun rest (C (A 2) (C (C a b) q)) sub seat mk bc df gen) fol_loop.battery
      = (go (C a b) sub seat mk bc df gen).bind fun s => (go q sub seat mk bc df s.2).bind fun f =>
          if s.1.prod.sock = Sock.void ∨ f.1.prod.sock = Sock.void then
            some (folOutNoun regsNoun (⟨Nomm.n2 s.1.nomm f.1.nomm none, ⟨Sock.void, A 0⟩, false⟩, f.2)) else
          match f.1.prod.sock, bc with
          | Sock.mk Cape.yes (Noun.cell _ _), false =>
            nockW c (C f.1.toNoun (C s.1.toNoun
              (folSubj regsNoun rest (C (A 2) (C (C a b) q)) sub seat mk bc df f.2))) op2Direct
          | _, _ => some (folOutNoun regsNoun (indOut s.1 f.1 f.2)) := by
  have h := hgo (C a b) sub seat mk bc df gen
  have hlib := rest_lib hana
  unfold folSubj at h ⊢
  rw [folHead_eq] at h ⊢
  have hhd : ∀ s, c s fol_loop.battery = c s folHead := fun s => by rw [folHead_eq]
  conv => lhs; arg 3; unfold folHead
  cases e : go (C a b) sub seat mk bc df gen with
  | none =>
    rw [e] at h
    simp (disch := ffar_disch) [nock_exec, hcf, h]
  | some r =>
    rw [e] at h
    obtain ⟨o, g⟩ := r
    have h2 := hgo q sub seat mk bc df g
    unfold folSubj at h2
    rw [folHead_eq] at h2
    simp only [Option.map_some, folOutNoun, FolOut.toNoun] at h
    generalize hn1 : flag df = n1 at h h2 ⊢
    generalize hn2 : flag bc = n2 at h h2 ⊢
    generalize hn3 : unitNoun id mk = n3 at h h2 ⊢
    generalize hn4 : unitNoun id seat = n4 at h h2 ⊢
    generalize GenS.toNoun regsNoun gen = n5 at h ⊢
    generalize hn6 : sub.toNoun = n6 at h h2 ⊢
    simp only [Option.bind_some]
    cases e2 : go q sub seat mk bc df g with
    | none =>
      rw [e2] at h2
      simp (disch := ffar_disch) [nock_exec, hcf, h, h2]
    | some r2 =>
      rw [e2] at h2
      obtain ⟨o2, g2⟩ := r2
      simp only [Option.map_some, folOutNoun, FolOut.toNoun] at h2
      obtain ⟨m1, ⟨s1, src1⟩, f1⟩ := o
      obtain ⟨m2, ⟨s2, src2⟩, f2⟩ := o2
      simp only [Anno.toNoun] at h h2
      generalize hm1 : m1.toNoun = nm1 at h h2 ⊢
      generalize hm2 : m2.toNoun = nm2 at h h2 ⊢
      generalize hf1 : flag f1 = nf1 at h h2 ⊢
      generalize hf2 : flag f2 = nf2 at h h2 ⊢
      generalize GenS.toNoun regsNoun g = n7 at h h2 ⊢
      rcases s1 with _ | ⟨c1, d1⟩
      · simp only [sock_void_toNoun] at h
        simp (disch := ffar_disch) [nock_exec, hcf, h, h2, Tag.void, folOutNoun, FolOut.toNoun,
          Nomm.toNoun, Anno.toNoun, sock_void_toNoun, hm1, hm2, flag, unitNoun]
      rcases s2 with _ | ⟨c2, d2⟩
      · simp only [sock_void_toNoun, sock_mk_toNoun] at h h2
        simp (disch := ffar_disch) [nock_exec, hcf, h, h2, Tag.void, folOutNoun, FolOut.toNoun,
          Nomm.toNoun, Anno.toNoun, sock_void_toNoun, hm1, hm2, flag, unitNoun]
      simp only [sock_mk_toNoun] at h h2
      have hu := distribute_pill Cape.yes src2
      rw [cape_yes_toNoun] at hu
      have hci := ca_uni_pill g2.indi (distribute Cape.yes src2)
      have hcs := ca_uni_pill g2.seek (distribute Cape.yes src2)
      by_cases hdir : c2 = Cape.yes ∧ (∃ fa fb, d2 = C fa fb) ∧ bc = false
      · obtain ⟨rfl, ⟨fa, fb, rfl⟩, rfl⟩ := hdir
        generalize hn8 : GenS.toNoun regsNoun g2 = n8 at h2 ⊢
        subst hn2
        have hf0 : flag false = A 1 := rfl
        rw [hf0] at h h2 ⊢
        rw [cape_yes_toNoun] at h2
        simp only [FolOut.toNoun, Anno.toNoun, sock_mk_toNoun, hm1, hm2, hf1, hf2]
        simp (disch := ffar_disch) [nock_exec, hcf, h, h2, Tag.void, flag, cape_yes_toNoun]
        subst hn8 hm1 hm2 hf1 hf2
        rfl
      · simp only [GenS.toNoun] at h2
        generalize hcal : Treap.setNoun g2.callees = ncal at h2 ⊢
        generalize hare : unitNoun (fun x => x) g2.area = nare at h2 ⊢
        generalize hbk : flag g2.back = nbk at h2 ⊢
        generalize hst : SkaState.toNoun regsNoun g2.st = nst at h2 ⊢
        rcases c2 with _ | _ | ⟨p2, q2⟩ <;> rcases d2 with x2 | ⟨fa, fb⟩ <;> cases bc <;>
          simp [flag] at hn2 hdir <;> subst hn2 <;>
          simp (disch := ffar_disch) [nock_exec, hcf, h, h2, Tag.void, hlib,
            ca.lib.arm_at, ca_lib_arm, ca.uni.arm_at, ca_uni_arm, distribute.arm_at, distribute_arm,
            hu, hci, hcs, folOutNoun, FolOut.toNoun, Nomm.toNoun, Anno.toNoun, Anno.dunno, Sock.dunno,
            Sock.toNoun, Cape.toNoun, GenS.toNoun, hm1, hm2, hcal, hare, hbk, hst, flag, unitNoun, indOut] <;>
          (try (subst hare hbk; simp [unitNoun, flag])) <;>
          (try rfl)

/-- The result of a call with what `+ev` knows of its product. -/
def patchOut (pv : Option EvVal) (pt : Option Anno) (o : FolOut) : FolOut :=
  ⟨match pv with | some v => setVal v o.nomm | none => o.nomm, pt.getD o.prod, o.saf⟩

set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
/-- The `%2` case once the try of `+ev` is done: the inline branch, or the trap `nock-2-direct-non-inlined` (given
`DirIsW`). -/
theorem op2_call (c : Noun → Noun → Option Noun) (hcf : ∀ s f, FFar f → c s f = nock s f)
    (regsNoun : R → Noun) (cx : RunCtx) (res : Cape → ResGo FinMap R)
    (go : FolGoS FinMap R) (rest : Noun) (hgo : GoIsW c regsNoun rest go)
    (hana : slot? 1023 rest = some ana) (hdir : DirIsW c regsNoun rest res)
    (fol : Noun) (sub : Anno) (seat mk : Option Noun) (df : Bool) (gen : GenS FinMap R)
    (pv : Option EvVal) (pt : Option Anno) (nred nran ntr : Noun) (m1 m2 : Nomm) (c1 : Cape) (d1 src1 src2 fa fb : Noun)
    (f1 f2 : Bool) :
    nockW c (C (unitNoun EvVal.toNoun pv) (C (unitNoun Anno.toNoun pt) (C nred (C nran (C (konOf cx.kon src1).toNoun (C ntr
        (callSubj regsNoun rest fol sub seat mk false df (C fa fb)
          (FolOut.toNoun ⟨m2, ⟨Sock.mk Cape.yes (C fa fb), src2⟩, f2⟩)
          (FolOut.toNoun ⟨m1, ⟨Sock.mk c1 d1, src1⟩, f1⟩) gen))))))) op2Call
      = (Ana.callStep cx res go seat mk false df ⟨m1, ⟨Sock.mk c1 d1, src1⟩, f1⟩
          ⟨m2, ⟨Sock.mk Cape.yes (C fa fb), src2⟩, f2⟩ gen).map fun o => folOutNoun regsNoun (patchOut pv pt o.1, o.2) := by
  have hlib := rest_lib hana
  obtain ⟨x1023, hx⟩ := rest_1023 hana
  have hi := inlineable_gate' ana (C fa fb)
  have hsf := safe_fol_fol_pill m2
  have hcs : Ana.callStep cx res go seat mk false df ⟨m1, ⟨Sock.mk c1 d1, src1⟩, f1⟩
      ⟨m2, ⟨Sock.mk Cape.yes (C fa fb), src2⟩, f2⟩ gen
      = if mk = none ∧ df = false ∧ inlineable (C fa fb) = true ∧ safeFolFol m2 = true then
          (go (C fa fb) ⟨Sock.mk c1 d1, src1⟩ seat mk false df
            { gen with want := Ca.uni gen.want (distribute Cape.yes src2) }).bind fun i =>
          some (⟨Nomm.n7 m1 i.1.nomm, i.1.prod, false⟩, i.2)
        else (res (konOf cx.kon src1) (Sock.mk c1 d1, C fa fb) gen).bind (dirOut seat mk fa fb
          ⟨m1, ⟨Sock.mk c1 d1, src1⟩, f1⟩ ⟨m2, ⟨Sock.mk Cape.yes (C fa fb), src2⟩, f2⟩ ⟨none, none, A 0, A 0, A 0, Cape.no⟩) := by
    unfold Ana.callStep
    simp only [reduceCtorEq, or_self, ↓reduceIte]
    rfl
  rw [hcs]
  by_cases hin : mk = none ∧ df = false ∧ inlineable (C fa fb) = true ∧ safeFolFol m2 = true
  · rw [ite_eq_left hin]
    obtain ⟨rfl, rfl, ei, es⟩ := hin
    rw [ei] at hi
    rw [es] at hsf
    have hu := distribute_pill Cape.yes src2
    rw [cape_yes_toNoun] at hu
    have hcw := ca_uni_pill gen.want (distribute Cape.yes src2)
    have h3 := hgo (C fa fb) ⟨Sock.mk c1 d1, src1⟩ seat none false false
      { gen with want := Ca.uni gen.want (distribute Cape.yes src2) }
    unfold folSubj at h3
    unfold callSubj folSubj
    simp only [FolOut.toNoun, Anno.toNoun, sock_mk_toNoun, GenS.toNoun, cape_yes_toNoun] at h3 ⊢
    have hf0 : flag false = A 1 := rfl
    have hu0 : unitNoun id (none : Option Noun) = A 0 := rfl
    rw [hf0, hu0] at h3 ⊢
    generalize unitNoun id seat = n4 at h3 ⊢
    generalize Treap.setNoun gen.callees = ncal at h3 ⊢
    generalize unitNoun (fun x => x) gen.area = nare at h3 ⊢
    generalize flag gen.back = nbk at h3 ⊢
    generalize SkaState.toNoun regsNoun gen.st = nst at h3 ⊢
    generalize sub.toNoun = n6 at h3 ⊢
    generalize hm1 : m1.toNoun = nm1 at h3 ⊢
    generalize m2.toNoun = nm2 at hsf h3 ⊢
    generalize flag f1 = nf1 at h3 ⊢
    generalize flag f2 = nf2 at h3 ⊢
    generalize unitNoun EvVal.toNoun pv = npv at h3 ⊢
    nockW_open op2Call
    cases e3 : go (C fa fb) ⟨Sock.mk c1 d1, src1⟩ seat none false false
        { gen with want := Ca.uni gen.want (distribute Cape.yes src2) } with
    | none =>
      rw [e3] at h3
      simp (disch := ffar_disch) [nock_exec, hcf, h3, hlib,
        hana, hi, hsf, inlineable.arm_at_ana, inlineable_arm, safe_fol_fol.arm_at,
        safe_fol_fol_arm, Hoon.loob, ca.lib.arm_at, ca_lib_arm,
        ca.uni.arm_at, ca_uni_arm, distribute.arm_at, distribute_arm, hu, hcw]
    | some r3 =>
      rw [e3] at h3
      obtain ⟨⟨m3, p3, f3⟩, g3⟩ := r3
      simp only [Option.map_some, folOutNoun, FolOut.toNoun] at h3
      have hpo : patchOut pv pt ⟨Nomm.n7 m1 m3, p3, false⟩ = ⟨Nomm.n7 m1 m3, pt.getD p3, false⟩ := by
        cases pv <;> rfl
      simp only [Option.bind_some, Option.map_some, hpo, folOutNoun, FolOut.toNoun, Nomm.toNoun, hm1, hf0]
      generalize GenS.toNoun regsNoun g3 = ng3 at h3 ⊢
      generalize flag f3 = nf3 at h3
      generalize m3.toNoun = nm3 at h3 ⊢
      cases pt <;> simp only [unitNoun, Option.getD] <;> generalize hp3 : Anno.toNoun _ = np3 at h3 ⊢ <;>
        simp (disch := ffar_disch) [nock_exec, hcf, h3, hlib,
          hana, hi, hsf, inlineable.arm_at_ana, inlineable_arm, safe_fol_fol.arm_at,
          safe_fol_fol_arm, Hoon.loob, ca.lib.arm_at, ca_lib_arm,
          ca.uni.arm_at, ca_uni_arm, distribute.arm_at, distribute_arm, hu, hcw]
  · rw [ite_eq_right hin]
    have hd := hdir ⟨m1, ⟨Sock.mk c1 d1, src1⟩, f1⟩
      ⟨m2, ⟨Sock.mk Cape.yes (C fa fb), src2⟩, f2⟩ fa fb fol sub seat mk false df gen ⟨pv, pt, nred, nran, ntr, konOf cx.kon src1⟩
    have hpat : ∀ r, (dirOut seat mk fa fb ⟨m1, ⟨Sock.mk c1 d1, src1⟩, f1⟩ ⟨m2, ⟨Sock.mk Cape.yes (C fa fb), src2⟩, f2⟩
          ⟨none, none, A 0, A 0, A 0, Cape.no⟩ r).map (fun o => folOutNoun regsNoun (patchOut pv pt o.1, o.2))
        = (dirOut seat mk fa fb ⟨m1, ⟨Sock.mk c1 d1, src1⟩, f1⟩ ⟨m2, ⟨Sock.mk Cape.yes (C fa fb), src2⟩, f2⟩
          ⟨pv, pt, nred, nran, ntr, konOf cx.kon src1⟩ r).map (folOutNoun regsNoun) := by
      intro r
      unfold dirOut
      cases r.1.2.less with
      | void => rfl
      | mk lc ld => cases pv <;> cases pt <;> rfl
    rw [Option.map_bind] at hd ⊢
    refine Eq.trans ?_ (congrArg (Option.bind _) (funext fun r => (hpat r).symm))
    refine Eq.trans ?_ hd
    unfold dirSubj callSubj folSubj
    simp only [FolOut.toNoun, Anno.toNoun, sock_mk_toNoun, cape_yes_toNoun]
    generalize gen.toNoun regsNoun = ng
    generalize unitNoun id seat = n4
    generalize sub.toNoun = n6
    generalize m1.toNoun = nm1
    generalize m2.toNoun = nm2 at hsf ⊢
    generalize unitNoun EvVal.toNoun pv = npv
    generalize unitNoun Anno.toNoun pt = npt
    generalize flag f1 = nf1
    generalize flag f2 = nf2
    nockW_open op2Call
    cases ei : inlineable (C fa fb) <;> cases es : safeFolFol m2 <;> cases df <;>
      rcases mk with _ | kx <;> rw [ei] at hi <;> rw [es] at hsf <;>
      first
      | (revert hin; simp [ei, es]; done)
      | (simp (disch := ffar_disch) [nock_exec, hcf, hana, hx, hi, hsf, inlineable.arm_at_ana, inlineable_arm,
          safe_fol_fol.arm_at, safe_fol_fol_arm, flag, unitNoun, Hoon.loob]; done)
      | (simp (disch := ffar_disch) [nock_exec, hcf, hana, hx, hi, hsf, inlineable.arm_at_ana, inlineable_arm,
          safe_fol_fol.arm_at, safe_fol_fol_arm, flag, unitNoun, Hoon.loob]; rfl)

/-- `Ana.evStep` at a call that the Hoon may try. -/
theorem evStep_eq (env : Env R) (cx : RunCtx) (df : Bool) (m1 m2 : Nomm) (c1 : Cape) (d1 src1 src2 fa fb : Noun)
    (f1 f2 : Bool) (gen : GenS FinMap R) :
    evStep env cx false df ⟨m1, ⟨Sock.mk c1 d1, src1⟩, f1⟩ ⟨m2, ⟨Sock.mk Cape.yes (C fa fb), src2⟩, f2⟩ gen
      = (if tryB cx df c1 gen = true then (env.ev ⟨Sock.mk c1 d1, gen.st.regs, gen.st.sta, src1, konOf cx.kon src1, C fa fb,
            gen.st.eva, batteryOf src1 src2⟩).map some else some none).bind fun o =>
          (pinO env src1 o (countO o gen)).map fun g => (o, g) := by
  unfold evStep tryB
  cases df with
  | true => simp [pinO, countO]
  | false =>
    by_cases h : c1 ≠ Cape.no ∧ gen.st.eva ≠ 0 ∧ gen.st.bud ≠ 0 ∧ (Treap.gut gen.st.kith cx.id Kith.bunt).dep ≤ evDeep
    · simp only [C, ite_eq_left h, h, ne_eq, not_false_eq_true, and_self, decide_true, ↓reduceIte]
      cases env.ev _ <;> rfl
    · simp only [C, ite_eq_right h, h, true_and, decide_false, Bool.false_eq_true, ↓reduceIte]
      rfl

/-- `Ana.foldStep` at a call that the Hoon may try. -/
theorem foldStep_eq (env : Env R) (cx : RunCtx) (res : Cape → ResGo FinMap R) (go : FolGoS FinMap R) (seat mk : Option Noun)
    (df : Bool) (m1 m2 : Nomm) (c1 : Cape) (d1 src1 src2 fa fb : Noun) (f1 f2 : Bool) (gen : GenS FinMap R) :
    let s : FolOut := ⟨m1, ⟨Sock.mk c1 d1, src1⟩, f1⟩
    let f : FolOut := ⟨m2, ⟨Sock.mk Cape.yes (C fa fb), src2⟩, f2⟩
    Ana.foldStep env cx res go seat mk false df s f gen
      = (if tryB cx df c1 gen = true then (env.ev ⟨Sock.mk c1 d1, gen.st.regs, gen.st.sta, src1, konOf cx.kon src1, C fa fb,
            gen.st.eva, batteryOf src1 src2⟩).map some else some none).bind fun o =>
          (pinO env src1 o (countO o gen)).bind fun g =>
          match o with
          | some (EvEnd.full pro _ _ used) => some (foldOut s f pro, countFold src2 used g)
          | _ => (Ana.callStep cx res go seat mk false df s f (cntO o g)).map fun r => (patchOut (pvalO o) (partO src1 o) r.1, r.2) := by
  intro s f
  unfold Ana.foldStep
  rw [evStep_eq, Option.bind_assoc]
  congr 1; funext o
  rw [Option.bind_map]
  congr 1; funext g
  have hid : (fun r : FolOut × GenS FinMap R => (patchOut none none r.1, r.2)) = id := rfl
  rcases o with _ | ⟨_ | _ | _⟩
  · show _ = Option.map (fun r : FolOut × GenS FinMap R => (patchOut none none r.1, r.2)) _
    rw [hid, Option.map_id]; rfl
  · rfl
  · rfl
  · show _ = Option.map (fun r : FolOut × GenS FinMap R => (patchOut none none r.1, r.2)) _
    rw [hid, Option.map_id]; rfl

/-- The `%2` case of a call with a known formula after the run of `+ev`, whose end is `o`. -/
theorem op2_rest (c : Noun → Noun → Option Noun) (hcf : ∀ s f, FFar f → c s f = nock s f)
    (regsNoun : R → Noun) (env : Env R) (cx : RunCtx) (res : Cape → ResGo FinMap R)
    (go : FolGoS FinMap R) (rest : Noun) (hgo : GoIsW c regsNoun rest go)
    (hana : slot? 1023 rest = some ana) (hreg : RegisterFastIs regsNoun env)
    (hdir : DirIsW c regsNoun rest res)
    (fol : Noun) (sub : Anno) (seat mk : Option Noun) (df : Bool) (gen : GenS FinMap R)
    (m1 m2 : Nomm) (c1 : Cape) (d1 src1 src2 fa fb : Noun) (f1 f2 : Bool) (o : Option EvEnd)
    (hb : o.isSome = true → gen.st.bud ≠ 0) :
    let s : FolOut := ⟨m1, ⟨Sock.mk c1 d1, src1⟩, f1⟩
    let f : FolOut := ⟨m2, ⟨Sock.mk Cape.yes (C fa fb), src2⟩, f2⟩
    nockW c (C (unitNoun EvEnd.toNoun o) (C (konOf cx.kon src1).toNoun (C (flag o.isSome) (callSubj regsNoun rest fol sub seat mk
        false df (C fa fb) (prodN m2.toNoun Cape.yes (C fa fb) src2 (flag f2)) (prodN m1.toNoun c1 d1 src1 (flag f1)) gen))))
        (C (A 7) (C op2Bud (C (A 7) (C op2Tries (C (A 7) (C op2Waste (C (A 8) (C op2Red (C (A 7) (C op2Pin op2After))))))))))
      = ((pinO env src1 o (countO o gen)).bind fun g =>
          match o with
          | some (EvEnd.full pro _ _ used) => some (foldOut s f pro, countFold src2 used g)
          | _ => (Ana.callStep cx res go seat mk false df s f (cntO o g)).map fun r =>
              (patchOut (pvalO o) (partO src1 o) r.1, r.2)).map (folOutNoun regsNoun) := by
  intro s f
  rw [op2_count c hcf regsNoun rest hana fol sub seat mk false df o _ _ _ _ _ _ _ _ gen hb, nockW_op8, op2_red c hcf,
    Option.bind_some, nockW_op7, op2_pin c hcf regsNoun rest hana fol sub seat mk false df hreg, Option.map_bind, Option.bind_map]
  congr 1; funext g
  show nockW c _ op2After = Option.map _ _
  unfold op2After
  rw [nockW_op6, op2_foldTest]
  rcases o with _ | ⟨⟨pro, rid, fas, used⟩ | _ | _⟩
  · show nockW c _ (C (A 8) _) = _
    rw [op2_part c hcf regsNoun rest hana fol sub seat mk false df]
    refine (op2_call c hcf regsNoun cx res go rest hgo hana hdir fol sub seat mk df _ _ _ _ _ _ m1 m2 c1 d1 src1 src2 fa fb
      f1 f2).trans ?_
    rw [Option.map_map]; rfl
  · exact op2_fold c hcf regsNoun rest hana fol sub seat mk false df pro rid fas used _ _ _ _ s f g
  · show nockW c _ (C (A 8) _) = _
    rw [op2_part c hcf regsNoun rest hana fol sub seat mk false df]
    refine (op2_call c hcf regsNoun cx res go rest hgo hana hdir fol sub seat mk df _ _ _ _ _ _ m1 m2 c1 d1 src1 src2 fa fb
      f1 f2).trans ?_
    rw [Option.map_map]; rfl
  · show nockW c _ (C (A 8) _) = _
    rw [op2_part c hcf regsNoun rest hana fol sub seat mk false df]
    refine (op2_call c hcf regsNoun cx res go rest hgo hana hdir fol sub seat mk df _ _ _ _ _ _ m1 m2 c1 d1 src1 src2 fa fb
      f1 f2).trans ?_
    rw [Option.map_map]; rfl

/-- **The `%2` case of a call with a known formula** is `Ana.foldStep`. -/
theorem op2_direct (c : Noun → Noun → Option Noun) (hcf : ∀ s f, FFar f → c s f = nock s f)
    (regsNoun : R → Noun) (env : Env R) (cx : RunCtx) (res : Cape → ResGo FinMap R)
    (go : FolGoS FinMap R) (rest : Noun) (hcx : RestIs cx rest) (hgo : GoIsW c regsNoun rest go)
    (hana : slot? 1023 rest = some ana) (hreg : RegisterFastIs regsNoun env) (hev : EvRuns c regsNoun env.ev)
    (hdir : DirIsW c regsNoun rest res)
    (fol : Noun) (sub : Anno) (seat mk : Option Noun) (df : Bool) (gen : GenS FinMap R)
    (m1 m2 : Nomm) (c1 : Cape) (d1 src1 src2 fa fb : Noun) (f1 f2 : Bool) :
    nockW c (C (FolOut.toNoun ⟨m2, ⟨Sock.mk Cape.yes (C fa fb), src2⟩, f2⟩) (C (FolOut.toNoun ⟨m1, ⟨Sock.mk c1 d1, src1⟩, f1⟩)
        (folSubj regsNoun rest fol sub seat mk false df gen))) op2Direct
      = (Ana.foldStep env cx res go seat mk false df ⟨m1, ⟨Sock.mk c1 d1, src1⟩, f1⟩
          ⟨m2, ⟨Sock.mk Cape.yes (C fa fb), src2⟩, f2⟩ gen).map (folOutNoun regsNoun) := by
  rw [foldStep_eq]
  have hs1 : FolOut.toNoun ⟨m1, ⟨Sock.mk c1 d1, src1⟩, f1⟩ = prodN m1.toNoun c1 d1 src1 (flag f1) := rfl
  have hs2 : FolOut.toNoun ⟨m2, ⟨Sock.mk Cape.yes (C fa fb), src2⟩, f2⟩ = prodN m2.toNoun Cape.yes (C fa fb) src2 (flag f2) := rfl
  rw [hs1, hs2]
  have h0 : nockW c (C (prodN m2.toNoun Cape.yes (C fa fb) src2 (flag f2)) (C (prodN m1.toNoun c1 d1 src1 (flag f1))
      (folSubj regsNoun rest fol sub seat mk false df gen))) op2New = some (C fa fb) := by
    unfold prodN; nockW_open op2New; simp [nock_exec]
  have h1 := op2_try c hcf regsNoun cx rest hana fol sub seat mk false df hcx.2 (C fa fb)
    (prodN m2.toNoun Cape.yes (C fa fb) src2 (flag f2)) m1.toNoun d1 src1 (flag f1) c1 gen
  have h2 := op2_kok c hcf regsNoun cx rest hana fol sub seat mk false df hcx.1 (flag (tryB cx df c1 gen)) (C fa fb)
    (prodN m2.toNoun Cape.yes (C fa fb) src2 (flag f2)) m1.toNoun d1 src1 (flag f1) c1 gen
  have h3 := op2_ran c hcf regsNoun rest hana fol sub seat mk false df hev (tryB cx df c1 gen) (konOf cx.kon src1) (C fa fb)
    m1.toNoun m2.toNoun d1 src1 src2 (flag f1) (flag f2) fa fb c1 Cape.yes gen
  unfold callSubj at h1 h2 h3
  unfold op2Direct
  rw [nockW_op8, h0, Option.bind_some, nockW_op8, h1, Option.bind_some, nockW_op8, h2, Option.bind_some, nockW_op8, h3]
  rw [Option.map_bind]
  cases ht : tryB cx df c1 gen with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_some]
    exact op2_rest c hcf regsNoun env cx res go rest hgo hana hreg hdir fol sub seat mk df gen m1 m2 c1 d1 src1 src2 fa fb f1 f2
      none (fun h => by cases h)
  | true =>
    simp only [↓reduceIte]
    have hb : gen.st.bud ≠ 0 := by
      unfold tryB at ht; exact (of_decide_eq_true ht).2.2.2.1
    cases env.ev _ with
    | none => rfl
    | some e =>
      simp only [Option.map_some, Option.bind_some]
      exact op2_rest c hcf regsNoun env cx res go rest hgo hana hreg hdir fol sub seat mk df gen m1 m2 c1 d1 src1 src2 fa fb
        f1 f2 (some e) (fun _ => hb)

/-- `[%2 p=^ q=*]`: a call.  `+ev` tries it and folds it, or it goes through the inline branch, the trap
`nock-2-direct-non-inlined` (given `DirIsW`), or is an indirect call. -/
theorem fol_loop_op2 (c : Noun → Noun → Option Noun) (hcf : ∀ s f, FFar f → c s f = nock s f)
    (regsNoun : R → Noun) (env : Env R) (cx : RunCtx) (res : Cape → ResGo FinMap R)
    (go : FolGoS FinMap R) (rest : Noun) (hcx : RestIs cx rest) (hgo : GoIsW c regsNoun rest go)
    (hana : slot? 1023 rest = some ana) (hreg : RegisterFastIs regsNoun env) (hev : EvRuns c regsNoun env.ev)
    (hdir : DirIsW c regsNoun rest res)
    (a b q : Noun) (sub : Anno) (seat mk : Option Noun) (bc df : Bool) (gen : GenS FinMap R) :
    nockW c (folSubj regsNoun rest (C (A 2) (C (C a b) q)) sub seat mk bc df gen) fol_loop.battery
      = (Ana.folStep env cx res go (C (A 2) (C (C a b) q)) sub seat mk bc df gen).map
          (folOutNoun regsNoun) := by
  rw [fol_loop_op2_head c hcf regsNoun go rest hgo hana]
  have hstep : Ana.folStep env cx res go (C (A 2) (C (C a b) q)) sub seat mk bc df gen
      = (go (C a b) sub seat mk bc df gen).bind fun s => (go q sub seat mk bc df s.2).bind fun f =>
          Ana.foldStep env cx res go seat mk bc df s.1 f.1 f.2 := by
    simp [Ana.folStep, shape]
  rw [hstep, Option.map_bind]
  congr 1; funext s
  show _ = Option.map _ _
  rw [Option.map_bind]
  congr 1; funext f
  obtain ⟨⟨m1, ⟨s1, src1⟩, f1⟩, g⟩ := s
  obtain ⟨⟨m2, ⟨s2, src2⟩, f2⟩, g2⟩ := f
  have hoff : ∀ h : evStep env cx bc df ⟨m1, ⟨s1, src1⟩, f1⟩ ⟨m2, ⟨s2, src2⟩, f2⟩ g2 = some (none, g2),
      Ana.foldStep env cx res go seat mk bc df ⟨m1, ⟨s1, src1⟩, f1⟩ ⟨m2, ⟨s2, src2⟩, f2⟩ g2
        = Ana.callStep cx res go seat mk bc df ⟨m1, ⟨s1, src1⟩, f1⟩ ⟨m2, ⟨s2, src2⟩, f2⟩ g2 := by
    intro h; unfold Ana.foldStep; rw [h]; rfl
  rcases s1 with _ | ⟨c1, d1⟩
  · simp only [Function.comp, true_or, ↓reduceIte]
    rw [hoff (by unfold evStep; rfl)]
    simp [Ana.callStep]
  rcases s2 with _ | ⟨c2, d2⟩
  · simp only [Function.comp, or_true, ↓reduceIte]
    rw [hoff (by unfold evStep; rfl)]
    simp [Ana.callStep]
  simp only [Function.comp, reduceCtorEq, or_self, ↓reduceIte]
  by_cases hd : c2 = Cape.yes ∧ (∃ fa fb, d2 = C fa fb) ∧ bc = false
  · obtain ⟨rfl, ⟨fa, fb, rfl⟩, rfl⟩ := hd
    exact op2_direct c hcf regsNoun env cx res go rest hcx hgo hana hreg hev hdir _ sub seat mk df g2 m1 m2 c1 d1 src1 src2
      fa fb f1 f2
  · rcases c2 with _ | _ | ⟨p2, q2⟩ <;> rcases d2 with x2 | ⟨fa, fb⟩ <;> cases bc <;>
      first
      | exact absurd ⟨rfl, ⟨_, _, rfl⟩, rfl⟩ hd
      | (rw [hoff (by unfold evStep; cases df <;> rfl)]; simp [Ana.callStep, indOut])

/-- One level of the trap is `Ana.folStep` on every formula, given its calls
to itself (`GoIsW`), the trap `nock-2-direct-non-inlined` (`DirIsW`), `+put:in` on callee sets
(`CalleePutIs`), `ana` at axis `1023` of the rest of `+run`'s subject, and
`+soft-spot` and `+register-fast` as `env` says. -/
theorem fol_loop_step_all (c : Noun → Noun → Option Noun) (hcf : ∀ s f, FFar f → c s f = nock s f)
    (regsNoun : R → Noun) (env : Env R) (cx : RunCtx) (res : Cape → ResGo FinMap R)
    (go : FolGoS FinMap R) (rest : Noun) (hcx : RestIs cx rest) (hgo : GoIsW c regsNoun rest go)
    (hana : slot? 1023 rest = some ana) (hsoft : SoftSpotIs env) (hreg : RegisterFastIs regsNoun env)
    (hev : EvRuns c regsNoun env.ev) (hdir : DirIsW c regsNoun rest res)
    (fol : Noun) (sub : Anno) (seat mk : Option Noun) (bc df : Bool) (gen : GenS FinMap R) :
    nockW c (folSubj regsNoun rest fol sub seat mk bc df gen) fol_loop.battery
      = (Ana.folStep env cx res go fol sub seat mk bc df gen).map (folOutNoun regsNoun) := by
  rcases shape_fol fol with hs | hs
  · exact fol_loop_step c hcf regsNoun env cx res go rest hgo hana hsoft hreg fol
      (fun a b q h => by rw [hs] at h; cases h) sub seat mk bc df gen
  · generalize hsh : shape fol = sh at hs
    subst hs
    by_cases h2 : ∃ a b q, sh = Shape.op2 a b q
    · obtain ⟨a, b, q, rfl⟩ := h2
      exact fol_loop_op2 c hcf regsNoun env cx res go rest hcx hgo hana hreg hev hdir a b q sub seat mk bc df gen
    · have hn : ∀ a b q, shape sh.fol ≠ Shape.op2 a b q := fun a b q h => h2 ⟨a, b, q, hsh ▸ h⟩
      exact fol_loop_step c hcf regsNoun env cx res go rest hgo hana hsoft hreg _ hn sub seat mk bc df gen

end Compiler
end Formalization
