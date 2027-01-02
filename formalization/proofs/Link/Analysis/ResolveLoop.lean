import proofs.Link.Analysis.FolLoopStep
import proofs.Link.Analysis.FamArms
import proofs.Nock.Iter
import proofs.generated.Pill.Arm.Ska_analyze

/-!
# The loop `resolve` of `fol-loop`

The loop `resolve` (`fol_loop.resolve`) of the trap `nock-2-direct-non-inlined`
against one turn of a model, with its call to itself after a `%he` step and
`+analyze` as parameters (`resolve_stepW`).

The loop's subject is `[fol_loop.resolve [id-there D]]` with `D` the subject
of the trap (`dirSubj`): `id-there` at `6`, `fol-new` at `30`, `s` at `126`
(so `sock.prod.s` at `1012`) and the trap's subject `folSubj` at `127`, with
`gen` at `126` of it.  A `%he` step edits only `id-there` and kicks the loop
again (`[9 2 10 [6 0 11] 0 15]`), so `D` (and with it `fol-new`,
`sock.prod.s` and `gen`) is the same on every turn.

The loop reads nothing else of `D`: of `folSubj` it reads `gen` and the rest,
of `s` only `sock.prod.s`.  So `ResIsW`, which quantifies over the whole
`dirSubj` and over `id-there`, holds of any `rl` that is a function of the
call's own identity `[sock.prod.s fol-new]`, of `id-there` and of `gen`.

In the `%rec` branch the Hoon patches the product of the function in progress
with `sock.prod.s` (`(patch-prod [prod map]:d sock.prod.s)`, the sample
`[... 0 32756]` of the gate at `[9 22 0 0x7ffffff]`), the sock of the call's
site as it is, not with the current `id-there`.  The two differ from the first
turn on: the trap begins the loop at `[(fold-dark sock.prod.s) fol-new]` (an
identity knows no `[| |]`; that step is before the loop and not in this file,
the model has it in `Ana.resolveR`), and a `%he` step generalizes `id-there`
further.  `Ana.resolveStep` is written after the Hoon with `orig` the pair
`[sock.prod.s fol-new]`, and `Ana.resolveStep` patches with `orig.1` as well.
The case theorem `resolve_stepW` is stated over an evaluator (`nockW c` with
`c` equal to `nock` off `FFar`) and over any `id-there`, and `c := nock` is one
case.
-/

namespace Formalization
namespace Compiler

open Nock Pill SkaModel Hoon SkaModel.Ana

variable {M : Type → Type → Type} [Treap M] {R : Type}

/-- The subject of the loop `resolve` on the identity `idT`. -/
noncomputable def resSubj (regsNoun : R → Noun) (rest fol : Noun) (sub : Anno) (seat mk : Option Noun)
    (bc df : Bool) (gen : GenS FinMap R) (x : DirX) (fa fb : Noun) (f s : FolOut) (m : Noun) (idT : Ident) : Noun :=
  C fol_loop.resolve (C m (C (identNoun idT)
    (dirSubj regsNoun rest fol sub seat mk bc df gen x (C fa fb) f.toNoun s.toNoun)))

/-- The gate `+analyze` in the context `K`, slammed by `c`, computes `an`, as
`[low st]`. -/
def AnaIsW (c : Noun → Noun → Option Noun) (regsNoun : R → Noun) (K : Noun) (an : AnaGo FinMap R) :
    Prop :=
  ∀ id st, c (C ska_analyze.battery (C (C (identNoun id) (st.toNoun regsNoun)) K)) ska_analyze.battery
    = (an id st).map fun r => C (A r.1) (r.2.toNoun regsNoun)

/-- The gate `+analyze` in the context `K` computes `an`, as `[low st]`. -/
abbrev AnaIs (regsNoun : R → Noun) (K : Noun) (an : AnaGo FinMap R) : Prop :=
  AnaIsW nock regsNoun K an

/-- The sample of the gate `+analyze` before it is slammed. -/
abbrev ska_analyze.bunt : Noun :=
  (C (C (C (A 1) (A 0)) (C (A 0) (A 0)))
    (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0))))) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0)))))))))))))))))))))))))))))

@[nock_exec] theorem ska_analyze_arm (c : Noun) :
    nock c ska_analyze.arm = some (C ska_analyze.battery (C ska_analyze.bunt c)) := by
  nock_open ska_analyze.arm; simp only [nock_exec]

/-- `+recursive-call` as the loop `resolve` asks it for the formula `f` from a run of `id`. -/
noncomputable def resolveRec (he : Sock → Sock → Bool) (id : Ident) (st : SkaState FinMap R) (f : Noun) (idT : Ident) :
    Option (Option (Bool × Ident)) :=
  recursiveCall mugF he 32 idT (Treap.gut st.fam f []) (gCore st.g) (Treap.gut st.caps f Cape.no)
    (Treap.get (Treap.gut st.kith id Kith.bunt).near f) (kCore st.kith)

set_option maxHeartbeats 4000000 in
/-- One turn of the loop `resolve`: given its call to itself on a `%he`
step (`rl`, on the same `D`, needed only at the identity that
`+recursive-call` gives) and `+analyze` (`an`, in the context `K` at axis `63`
of the rest), the loop computes `Ana.resolveStep` with `orig` the call's own site
sock and formula. -/
theorem resolve_stepW (c : Noun → Noun → Option Noun) (hcf : ∀ s f, FFar f → c s f = nock s f)
    (regsNoun : R → Noun) (env : Env R) (cx : RunCtx) (hmug : env.mug = mugF) (hhe : env.he = heSock)
    (hth : env.threshold = 32) (rest K : Noun) (hana : slot? 1023 rest = some ana)
    (hid : slot? 124 rest = some (identNoun cx.id)) (hK : slot? 63 rest = some K) (hKa : slot? 92 K = some ska_analyze.arm)
    (an : AnaGo FinMap R) (han : AnaIsW c regsNoun K an)
    (fol : Noun) (sub : Anno) (seat mk : Option Noun) (bc df : Bool) (gen : GenS FinMap R)
    (x : DirX) (fa fb : Noun) (f s : FolOut) (rl : ResGo FinMap R)
    (m : Noun) (idT : Ident)
    (hrl : ∀ i, Treap.get gen.st.g idT = none → gitMi gen.st.done (C fa fb) idT.1 = some none →
      resolveRec heSock cx.id gen.st (C fa fb) idT = some (some (false, i)) →
      c (resSubj regsNoun rest fol sub seat mk bc df gen x fa fb f s m i) fol_loop.resolve
        = (rl i gen).map (resOutNoun regsNoun)) :
    nockW c (resSubj regsNoun rest fol sub seat mk bc df gen x fa fb f s m idT) fol_loop.resolve
      = (Ana.resolveStep env cx x.kok rl an (s.prod.sock, C fa fb) idT gen).map (resOutNoun regsNoun) := by
  have hl1 := rest_layer1 hana
  have hl2 := rest_layer2 hana
  have hmin : ∀ a b : Nat, nock (C min.battery (C (C (A a) (A b)) layer1)) min.battery
      = some (A (min a b)) := min_gate layer1 arith_layer1.2.2.2.1
  unfold resSubj dirSubj folSubj at hrl ⊢
  obtain ⟨ms, ⟨ss, srcs⟩, fs⟩ := s
  obtain ⟨want, indi, seek, callees, area, low, back, st⟩ := gen
  obtain ⟨pv, pt, xr, xa, xt, kok⟩ := x
  obtain ⟨g, done, order, stk, fam, kith, next, moved, tick, ticks, regs, sta, eva, bud, faz, caps, kons, stats⟩ := st
  simp only [FolOut.toNoun, Anno.toNoun, GenS.toNoun, SkaState.toNoun] at hrl ⊢
  generalize unitNoun EvVal.toNoun pv = npv at hrl ⊢
  generalize unitNoun Anno.toNoun pt = npt at hrl ⊢
  generalize flag df = n1 at hrl ⊢
  generalize flag bc = n2 at hrl ⊢
  generalize unitNoun id mk = n3 at hrl ⊢
  generalize unitNoun id seat = n4 at hrl ⊢
  generalize sub.toNoun = n6 at hrl ⊢
  generalize f.toNoun = nf at hrl ⊢
  generalize ms.toNoun = nms at hrl ⊢
  generalize flag fs = nfs at hrl ⊢
  generalize hwant : want.toNoun = nwant at hrl ⊢
  generalize hindi : indi.toNoun = nindi at hrl ⊢
  generalize hseek : seek.toNoun = nseek at hrl ⊢
  generalize hcal : Treap.setNoun callees = ncal at hrl ⊢
  generalize harea : unitNoun (fun x => x) area = narea at hrl ⊢
  generalize hback : flag back = nback at hrl ⊢
  generalize hnext : A next = nnext at hrl ⊢
  generalize hmoved : Treap.setNoun moved = nmoved at hrl ⊢
  generalize htick : A tick = ntick at hrl ⊢
  generalize hticks : Treap.toNoun (fun p => C (A p.1) (A p.2)) ticks = nticks at hrl ⊢
  generalize hregs : regsNoun regs = nregs at hrl ⊢
  generalize hstats : stats.toNoun = nstats at hrl ⊢
  have hg := FinMap.getF_toNoun FDatum.toNoun g idT
  have ho := FinMap.getF_toNoun A order idT
  have hsg : SomeIn layer2 ∧ GorIn mugF layer2 := ⟨someIn_layer2, gorIn_morIn_layer2.1⟩
  have hgg : nock (C by.get.battery (C (identNoun idT) (C by.battery (C (Treap.toNoun FDatum.toNoun g)
      layer2)))) by.get.battery = some (unitNoun FDatum.toNoun (Treap.get g idT)) :=
    get_gate layer2 hsg _ _ _ hg
  have hog : nock (C by.get.battery (C (identNoun idT) (C by.battery (C (Treap.toNoun A order)
      layer2)))) by.get.battery = some (unitNoun A (Treap.get order idT)) :=
    get_gate layer2 hsg _ _ _ ho
  have hgit := mi_git_pill done (C fa fb) idT.1
  have hrc := recursive_call_pill idT (Treap.gut fam (C fa fb) []) g (Treap.gut caps (C fa fb) Cape.no)
    (Treap.get (Treap.gut kith cx.id Kith.bunt).near (C fa fb)) kith
  have hfam := fam_gut fam (C fa fb)
  have hcaps : nock (C by.gut.battery (C (C (C fa fb) Cape.no.toNoun) (C by.battery (C (Treap.toNoun Cape.toNoun caps) layer2))))
      by.gut.battery = some (Treap.gut caps (C fa fb) Cape.no).toNoun := gut_finMap layer2 ⟨fall.arm_at, someIn_layer2, gorIn_morIn_layer2.1⟩ Cape.toNoun caps (C fa fb) Cape.no
  have hkith : nock (C by.gut.battery (C (C (identNoun cx.id) (Kith.bunt : Kith FinMap).toNoun)
      (C by.battery (C (Treap.toNoun Kith.toNoun kith) layer2)))) by.gut.battery
      = some (Treap.gut kith cx.id Kith.bunt).toNoun := gut_finMap layer2 ⟨fall.arm_at, someIn_layer2, gorIn_morIn_layer2.1⟩ Kith.toNoun kith cx.id Kith.bunt
  have hu0 : ∀ {α : Type} (e : α → Noun), unitNoun e none = A 0 := fun _ => rfl
  have hus : ∀ {α : Type} (e : α → Noun) (x : α), unitNoun e (some x) = C (A 0) (e x) := fun _ _ => rfl
  nockW_open fol_loop.resolve
  cases eg : Treap.get g idT with
  | some d =>
    rw [eg, hus] at hgg
    cases eo : Treap.get order idT with
    | none =>
      rw [eo, hu0] at hog
      simp (disch := ffar_disch) [nock_exec, hcf, hl2, by_arm, by.get.arm_at, hgg, hog, Ana.resolveStep, eg, eo, resOutNoun, entryNoun]
      subst hwant hindi hseek hcal harea hback hnext hmoved htick hticks hregs hstats
      simp [GenS.toNoun, SkaState.toNoun]
    | some o =>
      rw [eo, hus] at hog
      simp (disch := ffar_disch) [nock_exec, hcf, hl1, hl2, by_arm, by.get.arm_at, hgg, hog, Ana.resolveStep, eg, eo, resOutNoun,
        entryNoun, min.arm_at, min_arm, hmin]
      subst hwant hindi hseek hcal harea hback hnext hmoved htick hticks hregs hstats
      simp [GenS.toNoun, SkaState.toNoun, flag]
  | none =>
    rw [eg, hu0] at hgg
    cases em : gitMi done (C fa fb) idT.1 with
    | none =>
      rw [em] at hgit
      simp (disch := ffar_disch) [nock_exec, hcf, hl2, by_arm, by.get.arm_at, hgg, Ana.resolveStep, eg, em, hana, mi.arm_at, mi_arm,
        mi.git.arm_at, mi_git_arm, hgit]
    | some mm =>
    cases mm with
    | some m =>
      rw [em] at hgit
      simp (disch := ffar_disch) [nock_exec, hcf, hl2, by_arm, by.get.arm_at, hgg, Ana.resolveStep, eg, em, hana, mi.arm_at, mi_arm,
        mi.git.arm_at, mi_git_arm, hgit, resOutNoun, hus]
      subst hwant hindi hseek hcal harea hback hnext hmoved htick hticks hregs hstats
      simp [GenS.toNoun, SkaState.toNoun]
    | none =>
      rw [em] at hgit
      simp only [Option.map_some, hu0] at hgit
      generalize hme : Treap.gut kith cx.id Kith.bunt = me at hrc hkith ⊢
      obtain ⟨mup, mn, mnear, mdep⟩ := me
      have hnear : nock (C by.get.battery (C (C fa fb) (C by.battery (C (Treap.toNoun identNoun mnear) layer2))))
          by.get.battery = some (unitNoun identNoun (Treap.get mnear (C fa fb))) :=
        get_gate layer2 hsg _ _ _ (FinMap.getF_toNoun identNoun mnear (C fa fb))
      have er0 : resolveRec heSock cx.id ⟨g, done, order, stk, fam, kith, next, moved, tick, ticks, regs, sta, eva,
          bud, faz, caps, kons, stats⟩ (C fa fb) idT = recursiveCall mugF heSock 32 idT (Treap.gut fam (C fa fb) []) (gCore g)
            (Treap.gut caps (C fa fb) Cape.no) (Treap.get mnear (C fa fb)) (kCore kith) := by
        unfold resolveRec; simp only [hme]
      have hbK : Kith.toNoun (Kith.bunt : Kith FinMap) = C (A 0) (C (A 0) (C (A 0) (A 0))) := by
        unfold Kith.bunt Kith.toNoun; simp [unitNoun, empty_toNoun]
      have hbC : Cape.no.toNoun = A 1 := rfl
      rw [hbK] at hkith
      simp only [Kith.toNoun] at hkith
      rw [hbC] at hcaps
      simp only [rcSamp] at hrc
      cases er : recursiveCall mugF heSock 32 idT (Treap.gut fam (C fa fb) []) (gCore g)
            (Treap.gut caps (C fa fb) Cape.no) (Treap.get mnear (C fa fb)) (kCore kith) with
      | none =>
        rw [er] at hrc
        simp (disch := ffar_disch) [nock_exec, hcf, hl2, by_arm, by.get.arm_at, hgg, Ana.resolveStep, eg, em, hana, mi.arm_at, mi_arm, mi.git.arm_at,
          mi_git_arm, hgit, hid, by.gut.arm_at, hkith, hnear, hfam, hcaps, hme, recursive_call.arm_at, recursive_call_arm,
          hrc, hmug, hhe, hth, er]
      | some rr =>
      cases rr with
      | none =>
        rw [er] at hrc
        simp only [Option.map_some, hu0] at hrc
        have hpk : nock (C by.put.battery (C (C (identNoun idT) kok.toNoun) (C by.battery (C (Treap.toNoun Cape.toNoun kons) layer2)))) by.put.battery
            = some (Treap.toNoun Cape.toNoun (Treap.put kons idT kok)) :=
          put_gate layer2 gorIn_morIn_layer2 _ _ _ _ (FinMap.putF_toNoun Cape.toNoun kons idT kok)
        have hpn : nock (C by.put.battery (C (C (C fa fb) (identNoun idT)) (C by.battery (C (Treap.toNoun identNoun mnear) layer2)))) by.put.battery
            = some (Treap.toNoun identNoun (Treap.put mnear (C fa fb) idT)) :=
          put_gate layer2 gorIn_morIn_layer2 _ _ _ _ (FinMap.putF_toNoun identNoun mnear (C fa fb) idT)
        have hpt : ∀ k : Kith FinMap, nock (C by.put.battery (C (C (identNoun idT) k.toNoun) (C by.battery (C (Treap.toNoun Kith.toNoun kith) layer2)))) by.put.battery
            = some (Treap.toNoun Kith.toNoun (Treap.put kith idT k)) := fun k =>
          put_gate layer2 gorIn_morIn_layer2 _ _ _ _ (FinMap.putF_toNoun Kith.toNoun kith idT k)
        have hfn : ∀ n, n = (match (Treap.get mnear (C fa fb)).bind (Treap.get kith) with
                | none => 0
                | some k => k.n + 1) → findNew ⟨g, done, order, stk, fam, kith, next, moved, tick, ticks, regs, sta, eva,
              bud, faz, caps, kons, stats⟩ cx.id (C fa fb) idT kok = ⟨g, done, order, stk, fam, Treap.put kith idT
              ⟨Treap.get mnear (C fa fb), n, Treap.put mnear (C fa fb) idT, mdep + 1⟩, next, moved, tick, ticks, regs, sta, eva, bud, faz, caps, Treap.put kons idT kok, stats⟩ := by
          intro n hn; subst hn; unfold findNew; simp only [hme]
          cases (Treap.get mnear (C fa fb)).bind (Treap.get kith) <;> rfl
        have hfin : ∀ n, n = (match (Treap.get mnear (C fa fb)).bind (Treap.get kith) with
                | none => 0
                | some k => k.n + 1) →
            (an idT ⟨g, done, order, stk, fam, Treap.put kith idT
              ⟨Treap.get mnear (C fa fb), n, Treap.put mnear (C fa fb) idT, mdep + 1⟩, next, moved, tick, ticks, regs, sta, eva, bud, faz, caps, Treap.put kons idT kok, stats⟩).map (fun r =>
                C (A r.1) (r.2.toNoun regsNoun)) = c (C ska_analyze.battery (C (C (identNoun idT)
              (C (Treap.toNoun FDatum.toNoun g) (C (memoNoun done) (C (Treap.toNoun A order) (C (listNoun identNoun stk)
              (C (Treap.toNoun (listNoun identNoun) fam) (C (Treap.toNoun Kith.toNoun (Treap.put kith idT
              ⟨Treap.get mnear (C fa fb), n, Treap.put mnear (C fa fb) idT, mdep + 1⟩)) (C nnext (C nmoved (C ntick (C nticks
              (C nregs (C (A 0) (C (flag sta) (C (A eva) (C (A bud) (C (Treap.setNoun faz) (C (Treap.toNoun Cape.toNoun caps)
              (C (Treap.toNoun Cape.toNoun (Treap.put kons idT kok)) nstats))))))))))))))))))) K)) ska_analyze.battery := by
          intro n _
          have ha := han idT ⟨g, done, order, stk, fam, Treap.put kith idT
              ⟨Treap.get mnear (C fa fb), n, Treap.put mnear (C fa fb) idT, mdep + 1⟩, next, moved, tick, ticks, regs, sta, eva, bud, faz, caps, Treap.put kons idT kok, stats⟩
          simp only [SkaState.toNoun, hnext, hmoved, htick, hticks, hregs, hstats] at ha
          exact ha.symm
        simp only [Kith.toNoun] at hpt
        cases et : Treap.get mnear (C fa fb) with
        | none =>
          rw [et] at hnear hrc hfn hfin
          replace hfn := hfn 0 (by simp [et])
          replace hfin := hfin 0 (by simp [et])
          have hp := hpt ⟨none, 0, Treap.put mnear (C fa fb) idT, mdep + 1⟩
          simp only [Kith.toNoun, unitNoun_none, unitNoun_some] at hp hpn hpk hnear hrc
          cases ea : an idT ⟨g, done, order, stk, fam, Treap.put kith idT ⟨none, 0, Treap.put mnear (C fa fb) idT, mdep + 1⟩, next, moved, tick, ticks, regs, sta, eva, bud, faz, caps, Treap.put kons idT kok, stats⟩ with
          | none =>
            rw [ea] at hfin
            simp (disch := ffar_disch) [nock_exec, hcf, hl2, by_arm, by.get.arm_at, hgg, Ana.resolveStep, eg, em, hana, mi.arm_at, mi_arm, mi.git.arm_at,
                    mi_git_arm, hgit, hid, by.gut.arm_at, hkith, hnear, hfam, hcaps, hme, recursive_call.arm_at, recursive_call_arm,
                    hrc, hmug, hhe, hth, er, hfn, ea,
              hK, hKa, ska_analyze_arm, ← hfin, by.put.arm_at, hpk, hpn, hp, unitNoun_none, unitNoun_some]
          | some r =>
            rw [ea] at hfin
            obtain ⟨lowT, st'⟩ := r
            have hgg' := git_g_pill st'.g idT
            simp (disch := ffar_disch) [hl1, nock_exec, hcf, hl2, by_arm, by.get.arm_at, hgg, Ana.resolveStep, eg, em, hana, mi.arm_at, mi_arm, mi.git.arm_at,
                    mi_git_arm, hgit, hid, by.gut.arm_at, hkith, hnear, hfam, hcaps, hme, recursive_call.arm_at, recursive_call_arm,
                    hrc, hmug, hhe, hth, er, hfn, ea,
              hK, hKa, ska_analyze_arm, ← hfin, by.put.arm_at, hpk, hpn, hp, unitNoun_none, unitNoun_some,
              SkaState.toNoun, git_g.arm_at, git_g_arm, hgg', min.arm_at, min_arm, hmin, resOutNoun, entryNoun]
            subst hwant hindi hseek hcal harea hback hnext hmoved htick hticks hregs hstats
            simp [GenS.toNoun, SkaState.toNoun]
        | some u =>
          rw [et] at hnear hrc hfn hfin
          have hku := kith_get kith u
          cases eu : Treap.get kith u with
          | none =>
            rw [eu] at hku
            simp only [unitNoun_none] at hku
            replace hfn := hfn 0 (by simp [et, eu])
            replace hfin := hfin 0 (by simp [et, eu])
            have hp := hpt ⟨some u, 0, Treap.put mnear (C fa fb) idT, mdep + 1⟩
            simp only [Kith.toNoun, unitNoun_none, unitNoun_some] at hp hpn hpk hnear hrc
            cases ea : an idT ⟨g, done, order, stk, fam, Treap.put kith idT ⟨some u, 0, Treap.put mnear (C fa fb) idT, mdep + 1⟩, next, moved, tick, ticks, regs, sta, eva, bud, faz, caps, Treap.put kons idT kok, stats⟩ with
            | none =>
              rw [ea] at hfin
              simp (disch := ffar_disch) [nock_exec, hcf, hl2, by_arm, by.get.arm_at, hgg, Ana.resolveStep, eg, em, hana, mi.arm_at, mi_arm, mi.git.arm_at,
                      mi_git_arm, hgit, hid, by.gut.arm_at, hkith, hnear, hfam, hcaps, hme, recursive_call.arm_at, recursive_call_arm,
                      hrc, hmug, hhe, hth, er, hfn, ea,
                hK, hKa, ska_analyze_arm, ← hfin, by.put.arm_at, hpk, hpn, hp, unitNoun_none, unitNoun_some, hku]
            | some r =>
              rw [ea] at hfin
              obtain ⟨lowT, st'⟩ := r
              have hgg' := git_g_pill st'.g idT
              simp (disch := ffar_disch) [hl1, nock_exec, hcf, hl2, by_arm, by.get.arm_at, hgg, Ana.resolveStep, eg, em, hana, mi.arm_at, mi_arm, mi.git.arm_at,
                      mi_git_arm, hgit, hid, by.gut.arm_at, hkith, hnear, hfam, hcaps, hme, recursive_call.arm_at, recursive_call_arm,
                      hrc, hmug, hhe, hth, er, hfn, ea,
                hK, hKa, ska_analyze_arm, ← hfin, by.put.arm_at, hpk, hpn, hp, unitNoun_none, unitNoun_some, hku,
                SkaState.toNoun, git_g.arm_at, git_g_arm, hgg', min.arm_at, min_arm, hmin, resOutNoun, entryNoun]
              subst hwant hindi hseek hcal harea hback hnext hmoved htick hticks hregs hstats
              simp [GenS.toNoun, SkaState.toNoun]
          | some q =>
            rw [eu] at hku
            simp only [Kith.toNoun, unitNoun_some] at hku
            replace hfn := hfn (q.n + 1) (by simp [et, eu])
            replace hfin := hfin (q.n + 1) (by simp [et, eu])
            have hp := hpt ⟨some u, q.n + 1, Treap.put mnear (C fa fb) idT, mdep + 1⟩
            simp only [Kith.toNoun, unitNoun_none, unitNoun_some] at hp hpn hpk hnear hrc
            cases ea : an idT ⟨g, done, order, stk, fam, Treap.put kith idT ⟨some u, q.n + 1, Treap.put mnear (C fa fb) idT, mdep + 1⟩, next, moved, tick, ticks, regs, sta, eva, bud, faz, caps, Treap.put kons idT kok, stats⟩ with
            | none =>
              rw [ea] at hfin
              simp (disch := ffar_disch) [nock_exec, hcf, hl2, by_arm, by.get.arm_at, hgg, Ana.resolveStep, eg, em, hana, mi.arm_at, mi_arm, mi.git.arm_at,
                      mi_git_arm, hgit, hid, by.gut.arm_at, hkith, hnear, hfam, hcaps, hme, recursive_call.arm_at, recursive_call_arm,
                      hrc, hmug, hhe, hth, er, hfn, ea,
                hK, hKa, ska_analyze_arm, ← hfin, by.put.arm_at, hpk, hpn, hp, unitNoun_none, unitNoun_some, hku]
            | some r =>
              rw [ea] at hfin
              obtain ⟨lowT, st'⟩ := r
              have hgg' := git_g_pill st'.g idT
              simp (disch := ffar_disch) [hl1, nock_exec, hcf, hl2, by_arm, by.get.arm_at, hgg, Ana.resolveStep, eg, em, hana, mi.arm_at, mi_arm, mi.git.arm_at,
                      mi_git_arm, hgit, hid, by.gut.arm_at, hkith, hnear, hfam, hcaps, hme, recursive_call.arm_at, recursive_call_arm,
                      hrc, hmug, hhe, hth, er, hfn, ea,
                hK, hKa, ska_analyze_arm, ← hfin, by.put.arm_at, hpk, hpn, hp, unitNoun_none, unitNoun_some, hku,
                SkaState.toNoun, git_g.arm_at, git_g_arm, hgg', min.arm_at, min_arm, hmin, resOutNoun, entryNoun]
              subst hwant hindi hseek hcal harea hback hnext hmoved htick hticks hregs hstats
              simp [GenS.toNoun, SkaState.toNoun]
      | some p =>
        obtain ⟨b, i⟩ := p
        rw [er] at hrc
        simp only [Option.map_some, hus] at hrc
        cases b with
        | false =>
          have h1 := hrl i eg em (er0.trans er)
          simp (disch := ffar_disch) [nock_exec, hcf, hl2, by_arm, by.get.arm_at, hgg, Ana.resolveStep, eg, em, hana, mi.arm_at, mi_arm, mi.git.arm_at,
          mi_git_arm, hgit, hid, by.gut.arm_at, hkith, hnear, hfam, hcaps, hme, recursive_call.arm_at, recursive_call_arm,
          hrc, hmug, hhe, hth, er, rcNoun, h1]
        | true =>
          have hgi := git_g_pill g i
          have hoi : getF mugF (identNoun i) (Treap.toNoun A order)
              = some (unitNoun A (Treap.get order i)) := FinMap.getF_toNoun A order i
          have hpp := patch_prod_pill (gitG g i).prod (gitG g i).map ss
          have hnd : NeedIn layer2 ∧ SomeIn layer2 ∧ GorIn mugF layer2 := ⟨need.arm_at, hsg⟩
          generalize hd : gitG g i = d at hgi hpp ⊢
          cases eo : Treap.get order i with
          | none =>
            rw [eo, hu0] at hoi
            have hgot := got_gate_nil layer2 hnd (identNoun i) (Treap.toNoun A order) hoi
            simp (disch := ffar_disch) [hl1, nock_exec, hcf, hl2, by_arm, by.get.arm_at, hgg, Ana.resolveStep, eg, em, hana, mi.arm_at, mi_arm, mi.git.arm_at,
          mi_git_arm, hgit, hid, by.gut.arm_at, hkith, hnear, hfam, hcaps, hme, recursive_call.arm_at, recursive_call_arm,
          hrc, hmug, hhe, hth, er, rcNoun, git_g.arm_at, git_g_arm, hgi, patch_prod.arm_at,
              patch_prod_arm, hpp, FDatum.toNoun, by.got.arm_at, hgot, hd, eo]
          | some o =>
            rw [eo, hus] at hoi
            have hgot := got_gate layer2 hnd (identNoun i) (Treap.toNoun A order) (A o) hoi
            simp (disch := ffar_disch) [hl1, nock_exec, hcf, hl2, by_arm, by.get.arm_at, hgg, Ana.resolveStep, eg, em, hana, mi.arm_at, mi_arm, mi.git.arm_at,
          mi_git_arm, hgit, hid, by.gut.arm_at, hkith, hnear, hfam, hcaps, hme, recursive_call.arm_at, recursive_call_arm,
          hrc, hmug, hhe, hth, er, rcNoun, git_g.arm_at, git_g_arm, hgi, patch_prod.arm_at,
              patch_prod_arm, hpp, FDatum.toNoun, by.got.arm_at, hgot, hd, min.arm_at, min_arm, hmin, resOutNoun,
              entryNoun, eo]
            subst hwant hindi hseek hcal harea hback hnext hmoved htick hticks hregs hstats
            simp [GenS.toNoun, SkaState.toNoun, flag]

end Compiler
end Formalization
