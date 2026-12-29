import proofs.Link.Workers.DirectLaw
import proofs.Link.Workers.MeanLaw
import proofs.Sound.Workers.Primitive
import proofs.Sound.Workers.Steps
namespace Formalization.Link.Workers.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Worker
noncomputable section
set_option maxRecDepth 2048
set_option maxHeartbeats 180000
open Lazy SkaModel.RunSpec SkaModel.Raw
open AtLayout
variable {L : LongB FinMap} {j : JX FinMap Total.Regs} {b : Bell} {p q : Nomm}
  {key : Option Noun} {a : Sock} {offer v : Lay} {z : Worker.Entry} {t sur : NeedOrd} {sf : Bool}
variable {libS : Lib} [LibAt libS]
variable {blQ : Type} {blT : Frame → blQ} {blO : Frame → Frame} {blG : Trace → Prop} [BlurAt blT blO blG]
variable {ans : CallAns} {gul : Noun} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm}
variable {c : CacheX}

/-- The execution equation for the candidate run, on every subject matching
the layout at the current point. Formation of the blocks is unconditional. -/
theorem law (hL : Valid L) (hm : Memo L j c) (mode : Bool)
    (hcode : CodeOK libT code) (hen : EnvOK (gul := gul) (env L j) (sndOf (codeTabOf L.code).nomm) code)
    (hsr : SureRead (gul := gul) (env L j) code)
    (n : Nomm) (ha : Axis10 n) (hc : Closed L n) (k : Nat) (hk : nsz n ≤ k) (v : Lay) :
    LawOn (subject v) ans gul (Ents (WorkerE (env L j).need)) (EnvIf True (env L j).need)
      (run L j mode k v n) (env L j) code n := by
  have hE := EntClass.worker (env L j).need
  have hPc : ∀ s q, WorkerE (env L j).need s q → PieceQ s q := fun _ _ h => h.1.1.1
  induction k generalizing n v with
  | zero => cases n <;> simp [Total.nsz] at hk
  | succ k ih =>
    rw [run]
    cases n <;> simp only [Total.nsz] at hk
    case n2 p q info =>
      rcases info with _ | ⟨b,key,a⟩
      · exact AtLayout.law_two_none _ (sndOf (codeTabOf L.code).nomm) code p q hE
          (ih p ha.1 (hc.left rfl) (by omega) v) (ih q ha.2 (hc.right rfl) (by omega) v)
      · obtain ⟨hx,cp,cq⟩ := hc.direct (who := b) (p := p) (q := q) rfl
        obtain ⟨z,sur,sf,he,_⟩ := prepare_total hL hm hx ha.1 cp.hint cq.hint v key a
        exact direct_law hcode hen hsr (ih p ha.1 cp (by omega) v) (ih q ha.2 cq (by omega) v) he
    case mean p b q body key =>
      obtain ⟨hx,cp,cq⟩ := hc.direct (who := b) (p := p) (q := q) rfl
      obtain ⟨t,ht,_⟩ := baked_ok hL hx j
      obtain ⟨m,hb⟩ := hx
      exact mean_law hcode hen (Drv.sockNorm_of_normSock (hL.inv.bellNorm b m hb)) ht body
        (ih p ha.1 cp (by omega) v) (ih q ha.2 cq (by omega) v)
    case n7 p q =>
      obtain ⟨after,hl⟩ := layOf_some p v ha.1
      have e : step L j mode (run L j mode k) v (.n7 p q) =
          fun goal region => run L j mode k after q goal region >>= fun nex =>
            run L j mode k v p nex.goal region := by
        funext goal region; simp only [step,hl]
      rw [e]
      exact AtLayout.seven_law hl hcode (ih p ha.1 (hc.left rfl) (by omega) v)
        (ih q ha.2 (hc.right rfl) (by omega) after)
    case n0 ax => exact AtLayout.slot (subrun := run L j mode k v) _ (sndOf (codeTabOf L.code).nomm) code ax hE
    case n1 x => exact AtLayout.constant (subrun := run L j mode k v) _ (sndOf (codeTabOf L.code).nomm) code x
    case n3 p => exact AtLayout.law_three (subrun := run L j mode k v) _ (sndOf (codeTabOf L.code).nomm) code p hE (ih p ha hc (by omega) v)
    case n4 p => exact AtLayout.law_four (subrun := run L j mode k v) _ (sndOf (codeTabOf L.code).nomm) code p hE (ih p ha hc (by omega) v)
    case cons p q =>
      exact AtLayout.law_cons (subrun := run L j mode k v) _ (sndOf (codeTabOf L.code).nomm) code p q hE hPc
        (ih p ha.1 (hc.left rfl) (by omega) v) (ih q ha.2 (hc.right rfl) (by omega) v)
    case n5 p q =>
      exact AtLayout.law_five (subrun := run L j mode k v) _ (sndOf (codeTabOf L.code).nomm) code p q hE
        (ih p ha.1 (hc.left rfl) (by omega) v) (ih q ha.2 (hc.right rfl) (by omega) v)
    case n6 p q r =>
      obtain ⟨cp,cq,cr⟩ := hc.three
      exact AtLayout.law_sixS (subrun := run L j mode k v) _ (sndOf (codeTabOf L.code).nomm) code p q r hE hPc
        (ih p ha.1 cp (by omega) v) (ih q ha.2.1 cq (by omega) v) (ih r ha.2.2 cr (by omega) v)
    case n10 a p q =>
      exact AtLayout.law_ten (subrun := run L j mode k v) _ (sndOf (codeTabOf L.code).nomm) code a p q hE hPc
        (ih p ha.2.1 (hc.left rfl) (by omega) v) (ih q ha.2.2 (hc.right rfl) (by omega) v)
    case n11s tag q body =>
      have hq := ih q ha hc (by omega) v
      cases hs : hintStatic tag
      · exact AtLayout.law_hintPlain (subrun := run L j mode k v) _ (sndOf (codeTabOf L.code).nomm) code tag q body hs hq
      · exact AtLayout.law_hintStat (subrun := run L j mode k v) _ (sndOf (codeTabOf L.code).nomm) code hen tag q body hE hs hq
    case n11d tag p q body =>
      have hp := ih p ha.1 (hc.left rfl) (by omega) v
      have hq := ih q ha.2 (hc.right rfl) (by omega) v
      cases hd : hintDynamic tag
      · cases hs : safeNomm p
        · exact AtLayout.law_hintDrop (subrun := run L j mode k v) _ (sndOf (codeTabOf L.code).nomm) code tag p q body hE hd hs hp hq
        · exact AtLayout.law_hintSafe (subrun := run L j mode k v) _ (sndOf (codeTabOf L.code).nomm) code tag p q body hd hs hq
      · exact AtLayout.law_hintDyn (subrun := run L j mode k v) _ (sndOf (codeTabOf L.code).nomm) code hen tag p q body hE hd hp hq
    case n12 p q =>
      exact AtLayout.law_twelve (subrun := run L j mode k v) _ (sndOf (codeTabOf L.code).nomm) code p q hE
        (ih p ha.1 (hc.left rfl) (by omega) v) (ih q ha.2 (hc.right rfl) (by omega) v)

variable {mode : Bool} {n : Nomm} {nx : NextL LS} {s : GenSf TM}

theorem Generated.checked (h : Generated L j b mode n t nx s)
    (hL : Valid L) (hm : Memo L j c)
    (hcode : CodeOK libT code) (hen : EnvOK (gul := gul) (env L j) (sndOf (codeTabOf L.code).nomm) code)
    (hsr : SureRead (gul := gul) (env L j) code) :
    WorkerWalk (env L j).need s nx ∧ TreeEnts s.sofp nx.laz.ents ∧
    FlatEqOn (subject (input mode t)) ans gul (env L j) code n .done start s nx ∧
    ∃ y, Final b t s mode nx y := by
  have w := law (ans := ans) hL hm mode hcode hen hsr n h.axes h.closed _ (Nat.le_refl _) (input mode t)
  obtain ⟨he,hp,eq,hE⟩ := w.flat .done [] start s nx h.built trivial
    (fun _ => EnvSoft.ofNone (fun o => HoonMap.get_empty o)) stOK_gen0 trivial (StatPre.of_flat rfl)
  exact ⟨⟨hp,hE.workerPiece,he trivial⟩,hE.workerTree,eq,h.final hL hp hE he⟩

end
end Formalization.Link.Workers.Run
