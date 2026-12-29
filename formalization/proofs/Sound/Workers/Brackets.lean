import proofs.Sound.Run.RunClose
import proofs.Total.RetRun
import proofs.Sound.Workers.EntryClass

namespace Formalization.SkaModel.RunSpec.AtLayout
open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy
open Formalization.SkaModel.Total (RunFn stepS)
variable {libS : Lib} [LibAt libS]
variable {blQ : Type} {blT : Frame → blQ} {blO : Frame → Frame} {blG : Trace → Prop} [BlurAt blT blO blG]
variable {Ev : Prop} {ans : CallAns} {gul : Noun}
variable {Dom : Type} {project : Dom → Noun} {subrun : RunFn}
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

theorem sameAs {G : GenSf TM → Lazy LS → Prop} {pre : GenSf TM → Prop}
    {run : CGoalL LS → List Nat → CMS TM (NextL LS)} {env : CallEnv} {code : Bell → Option Nomm} {nm q : Nomm}
    (hF : ∀ subj, Fits (gul := gul) code nm subj → Fits (gul := gul) code q subj)
    (hH : hinted env.cod nm = some false → hinted env.cod q = some false)
    (hS : ∀ {σ : Type} (O : Oracle σ) (n k : Nat), OracleAtA O ans gul code env n k → ∀ t s,
      (nommA libT gul ans n t s nm).isSome = true →
      ∃ m, m ≤ n ∧ RunSpec.blur (nommA libT gul ans m t s q) = RunSpec.blur (nommA libT gul ans n t s nm))
    (h : LawOn project ans gul G pre run env code q) : LawOn project ans gul G pre run env code nm := by
  refine ⟨?_, ?_⟩
  · intro goal region sa sb nex hr hflat hpre hok hG hst
    obtain ⟨a, b, c, d⟩ := h.flat goal region sa sb nex hr hflat hpre hok hG hst
    refine ⟨a, b, ?_, d⟩
    intro σ w argD subj rs fuel f hW hN hRA hD hO hFs hR hSome
    obtain ⟨m, hmn, hm⟩ := hS w.O fuel 0 hO w.trace subj hSome
    obtain ⟨f', hf'⟩ := c w argD rs m f hW hN hRA hD (hO.weaken hmn (by omega)) (hF subj hFs)
      (fun r hr => ridesOn_sub env.cod _ _ r.1 r.2.1 hH (hR r hr)) (blur_isSomeL hm hSome)
    exact ⟨f', Eq.trans hf' (blur_kont _ hm)⟩
  · intro laz th region sa sb nex hr hpre hok hG hg hst
    obtain ⟨a, b, c, d⟩ := h.next laz th region sa sb nex hr hpre hok hG hg hst
    refine ⟨a, b, ?_, d⟩
    intro σ w argD subj rs fuel f hW hN hRA hL hO hFs hR hSome
    obtain ⟨m, hmn, hm⟩ := hS w.O fuel 0 hO w.trace subj hSome
    obtain ⟨f', hf'⟩ := c w argD rs m f hW hN hRA hL (hO.weaken hmn (by omega)) (hF subj hFs)
      (fun r hr => ridesOn_sub env.cod _ _ r.1 r.2.1 hH (hR r hr)) (blur_isSomeL hm hSome)
    exact ⟨f', Eq.trans hf' (blur_kont _ hm)⟩

theorem sameAsEq {G : GenSf TM → Lazy LS → Prop} {pre : GenSf TM → Prop}
    {run : CGoalL LS → List Nat → CMS TM (NextL LS)} {env : CallEnv} {code : Bell → Option Nomm} {nm q : Nomm}
    (hF : ∀ subj, Fits (gul := gul) code nm subj → Fits (gul := gul) code q subj)
    (hH : hinted env.cod nm = some false → hinted env.cod q = some false)
    (hS : ∀ n t s, (nommA libT gul ans n t s nm).isSome = true →
      ∃ m, m ≤ n ∧ nommA libT gul ans m t s q = nommA libT gul ans n t s nm)
    (h : LawOn project ans gul G pre run env code q) : LawOn project ans gul G pre run env code nm :=
  sameAs (gul := gul) hF hH (fun _ n _ _ t s hs =>
    let ⟨m, hm, e⟩ := hS n t s hs
    ⟨m, hm, congrArg RunSpec.blur e⟩) h

theorem for_hintPlain (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (tag : Nat) (q : Nomm)
    (body : Noun) (h : hintStatic tag = false) :
    (stepS env snd subrun (Nomm.n11s tag q body) : CGoalL LS → List Nat → CMS TM (NextL LS)) =
      subrun q := by
  funext goal region
  rw [stepS, h]
  rfl

theorem law_hintPlain (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (tag : Nat) (q : Nomm) (body : Noun) {G : GenSf TM → Lazy LS → Prop} (ht : hintStatic tag = false)
    (hq : LawOn project ans gul G (EnvIf Ev env.need) (subrun q) env code q) :
    LawOn project ans gul G (EnvIf Ev env.need) (stepS env snd subrun (Nomm.n11s tag q body)) env code (Nomm.n11s tag q body) := by
  rw [for_hintPlain env snd tag q body ht]
  exact sameAsEq (gul := gul) (fun _ h => h.hintS) (hinted_hintS env.cod tag q body) (nommA_hintS ans tag q body) hq

theorem for_hintSafe (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (tag : Nat) (hh q : Nomm)
    (body : Noun) (h : hintDynamic tag = false) (hs : safeNomm hh = true) :
    (stepS env snd subrun (Nomm.n11d tag hh q body) : CGoalL LS → List Nat → CMS TM (NextL LS)) =
      subrun q := by
  funext goal region
  rw [stepS, h]
  simp only [Bool.not_false, ite_true, hs]
  funext s
  simp only [bind, StateT.bind]
  cases subrun q goal region s with
  | none => rfl
  | some r => rfl

theorem law_hintSafe (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (tag : Nat) (hh q : Nomm) (body : Noun) {G : GenSf TM → Lazy LS → Prop} (ht : hintDynamic tag = false)
    (hs : safeNomm hh = true) (hq : LawOn project ans gul G (EnvIf Ev env.need) (subrun q) env code q) :
    LawOn project ans gul G (EnvIf Ev env.need) (stepS env snd subrun (Nomm.n11d tag hh q body)) env code (Nomm.n11d tag hh q body) := by
  rw [for_hintSafe env snd tag hh q body ht hs]
  exact sameAsEq (gul := gul) (fun _ h => h.hintD.2) (fun h => (hinted_hintD env.cod tag hh q body h).2)
    (nommA_hintSafe ans tag hh q body ht hs) hq

theorem for_hintDrop (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (tag : Nat)
    (hh q : Nomm) (body : Noun) (h : hintDynamic tag = false) (hs : safeNomm hh = false) :
    (stepS env snd subrun (Nomm.n11d tag hh q body) : CGoalL LS → List Nat → CMS TM (NextL LS)) =
      hintDropS env.cod (subrun hh) (subrun q) hh := by
  funext goal region
  rw [stepS, h]
  simp only [Bool.not_false, ite_true, hs, Bool.false_eq_true, ite_false]
  rfl

theorem law_hintDrop (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (tag : Nat) (hh q : Nomm) (body : Noun)
    {E : GenSf TM → Req → Prop} (hE : EntClass E) (hd : hintDynamic tag = false) (hs : safeNomm hh = false)
    (hp : LawOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun hh) env code hh)
    (hq : LawOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun q) env code q) :
    LawOn project ans gul (Ents E) (EnvIf Ev env.need) (stepS env snd subrun (Nomm.n11d tag hh q body)) env code
      (Nomm.n11d tag hh q body) := by
  rw [for_hintDrop env snd tag hh q body hd hs]
  refine ⟨fun goal region sa sb nex hr hflat hps hok hG hst => ?_,
    fun laz th region sa sb nex hr hps hok hG hg hS => ?_⟩
  · unfold hintDropS at hr
    obtain ⟨nq, s1, hrq, hr⟩ := bind_some hr
    obtain ⟨nf, s5, h5, hr⟩ := bind_some hr
    obtain ⟨nt, s6, h6, h7⟩ := bind_some hr
    exact drop_coreF (gul := gul) env code PreOK.envIf hE _ _ tag hh q body hd hp.next hq.flat hflat hps hok hG hst hrq h5 h6
      ((copyLS_noSofp (D := fun _ => False) nt nf.laz).toLift h7)
  · unfold hintDropS at hr
    obtain ⟨nq, s1, hrq, hr⟩ := bind_some hr
    obtain ⟨nf, s5, h5, hr⟩ := bind_some hr
    obtain ⟨nt, s6, h6, h7⟩ := bind_some hr
    exact drop_coreN (gul := gul) env code PreOK.envIf hE _ _ tag hh q body hd hp.next hq.next hps hok hG hg hS hrq h5 h6
      ((copyLS_noSofp (D := fun _ => False) nt nf.laz).toLift h7)

theorem for_hintStat (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (tag : Nat) (q : Nomm)
    (body : Noun) (h : hintStatic tag = true) :
    (stepS env snd subrun (Nomm.n11s tag q body) : CGoalL LS → List Nat → CMS TM (NextL LS)) =
      hintStatS snd (subrun q) tag q body := by
  funext goal region
  rw [stepS, h]
  rfl

theorem law_hintStat (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hen : EnvOK (gul := gul) env snd code) (tag : Nat) (q : Nomm) (body : Noun)
    {E : GenSf TM → Req → Prop} (hE : EntClass E) (hst : hintStatic tag = true)
    (hq : LawOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun q) env code q) :
    LawOn project ans gul (Ents E) (EnvIf Ev env.need) (stepS env snd subrun (Nomm.n11s tag q body)) env code (Nomm.n11s tag q body) := by
  rw [for_hintStat env snd tag q body hst]
  have hn := stat_nextS (gul := gul) env snd code hE hen _ tag q body hst hq.next
  refine ⟨flat_of_simple (fun s sur => Ents.ofSure E s sur) PreOK.envIf (fun goal region sa r h => ?_) hn, hn⟩
  unfold hintStatS at h
  obtain ⟨nz, s1, hsn, h⟩ := bind_some h
  refine ⟨nz, s1, hsn, ?_⟩
  show (liftS (simpleNextL (CGoalL.next nz.laz nz.th)) >>= _) s1 = some r
  rw [cms_bind_some _ (show liftS (simpleNextL (CGoalL.next nz.laz nz.th)) s1 = some (nz, s1) from rfl)]
  exact h

theorem for_hintDyn (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (tag : Nat)
    (hh q : Nomm) (body : Noun) (h : hintDynamic tag = true) :
    (stepS env snd subrun (Nomm.n11d tag hh q body) : CGoalL LS → List Nat → CMS TM (NextL LS)) =
      hintDynS snd (subrun hh) (subrun q) tag q body := by
  funext goal region
  rw [stepS, h]
  rfl

theorem law_hintDyn (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hen : EnvOK (gul := gul) env snd code) (tag : Nat) (hh q : Nomm) (body : Noun)
    {E : GenSf TM → Req → Prop} (hE : EntClass E) (hdy : hintDynamic tag = true)
    (hp : LawOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun hh) env code hh)
    (hq : LawOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun q) env code q) :
    LawOn project ans gul (Ents E) (EnvIf Ev env.need) (stepS env snd subrun (Nomm.n11d tag hh q body)) env code
      (Nomm.n11d tag hh q body) := by
  rw [for_hintDyn env snd tag hh q body hdy]
  have hn := dyn_nextS (gul := gul) env snd code hE hen _ _ tag hh q body hdy hp.next hq.next
  refine ⟨flat_of_simple (fun s sur => Ents.ofSure E s sur) PreOK.envIf (fun goal region sa r h => ?_) hn, hn⟩
  unfold hintDynS at h
  obtain ⟨nz, s1, hsn, h⟩ := bind_some h
  refine ⟨nz, s1, hsn, ?_⟩
  show (liftS (simpleNextL (CGoalL.next nz.laz nz.th)) >>= _) s1 = some r
  rw [cms_bind_some _ (show liftS (simpleNextL (CGoalL.next nz.laz nz.th)) s1 = some (nz, s1) from rfl)]
  exact h

theorem for_meanKonst (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (p : Nomm)
    (b : Bell) (q : Nomm) (body : Noun) (k : Option Noun) (n : Noun) (hk : meanKonst env b = some n) :
    (stepS env snd subrun (Nomm.mean p b q body k) : CGoalL LS → List Nat → CMS TM (NextL LS)) =
      meanKonstS snd (subrun p) (subrun q) p q b n body := by
  funext goal region
  rw [stepS]
  simp only [hk]
  rfl

theorem law_meanKonst (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hen : EnvOK (gul := gul) env snd code) (hc : CodeOK libT code) (p : Nomm) (b : Bell) (q : Nomm)
    (body : Noun)
    (k : Option Noun) (n : Noun) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hk : meanKonst env b = some n)
    (hp : LawOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun p) env code p)
    (hq : LawOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun q) env code q) :
    LawOn project ans gul (Ents E) (EnvIf Ev env.need) (stepS env snd subrun (Nomm.mean p b q body k)) env code
      (Nomm.mean p b q body k) := by
  rw [for_meanKonst env snd p b q body k n hk]
  have hn := konst_nextS (gul := gul) env snd code hE hen hc _ _ p q b n body k hk hp.next hq.next
  refine ⟨flat_of_simple (fun s sur => Ents.ofSure E s sur) PreOK.envIf (fun goal region sa r h => ?_) hn, hn⟩
  unfold meanKonstS at h
  obtain ⟨nz, s1, hsn, h⟩ := bind_some h
  refine ⟨nz, s1, hsn, ?_⟩
  show (liftS (simpleNextL (CGoalL.next nz.laz nz.th)) >>= _) s1 = some r
  rw [cms_bind_some _ (show liftS (simpleNextL (CGoalL.next nz.laz nz.th)) s1 = some (nz, s1) from rfl)]
  exact h

theorem for_meanDefer (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (p : Nomm)
    (b : Bell) (q : Nomm) (body : Noun) (k : Option Noun) (bNed : NeedOrd) (hk : meanKonst env b = none)
    (hbn : env.need b = some bNed) :
    (stepS env snd subrun (Nomm.mean p b q body k) : CGoalL LS → List Nat → CMS TM (NextL LS)) =
      meanDeferS snd (subrun p) (subrun q) p q b body bNed := by
  funext goal region
  rw [stepS]
  simp only [hk, hbn]
  rfl

theorem law_meanDefer_of (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (p : Nomm) (b : Bell) (q : Nomm) (body : Noun) (k : Option Noun) (bNed : NeedOrd)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hk : meanKonst env b = none) (hbn : env.need b = some bNed)
    (CORE : ∀ subNed, (flattenNeed subNed).Nodup → needToOrd subNed = bNed → NoPNN subNed → NoBNN subNed →
      DeferLawOn project ans gul E (EnvIf Ev env.need) (meanDeferEnd snd (subrun p) (subrun q) p q b body bNed
        subNed) env code (Nomm.mean p b q body k) subNed) :
    LawOn project ans gul (Ents E) (EnvIf Ev env.need) (stepS env snd subrun (Nomm.mean p b q body k)) env code
      (Nomm.mean p b q body k) := by
  rw [for_meanDefer env snd p b q body k bNed hk hbn]
  exact ⟨defer_flat env snd code PreOK.envIf hE _ _ p q b body k bNed CORE,
    defer_next env snd code PreOK.envIf hE _ _ p q b body k bNed CORE⟩

theorem law_meanDefer_sound (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hen : EnvOK (gul := gul) env snd code) (hc : CodeOK libT code) (p : Nomm) (b : Bell) (q : Nomm) (body : Noun)
    (k : Option Noun) (bNed : NeedOrd) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hk : meanKonst env b = none) (hbn : env.need b = some bNed) (hs : snd p bNed = true)
    (hp : LawOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun p) env code p)
    (hq : LawOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun q) env code q) :
    LawOn project ans gul (Ents E) (EnvIf Ev env.need) (stepS env snd subrun (Nomm.mean p b q body k)) env code
      (Nomm.mean p b q body k) :=
  law_meanDefer_of (gul := gul) env snd code p b q body k bNed hE hk hbn (fun _ hnd hord hnn hnb =>
    defer_sound (gul := gul) env snd code PreOK.envIf hE hen hc _ _ p q b body k hp.next hq.next hs hbn (hen.nolax b _ hbn) hnd
      hord
      hnn hnb)

theorem law_meanDefer_soft (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hen : EnvOK (gul := gul) env snd code) (p : Nomm) (b : Bell) (q : Nomm) (body : Noun)
    (k : Option Noun) (bNed : NeedOrd) {E : GenSf TM → Req → Prop} (hE : EntClass E) (hEB : BornIn env.need E)
    (hk : meanKonst env b = none) (hbn : env.need b = some bNed) (hs : snd p bNed = false)
    (hc : CodeOK libT code) (htc : Drv.sockNorm b.less = true) (hvoid : b.less ≠ Sock.void)
    (hp : LawOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun p) env code p)
    (hq : LawOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun q) env code q) :
    LawOn project ans gul (Ents E) (EnvIf Ev env.need) (stepS env snd subrun (Nomm.mean p b q body k)) env code
      (Nomm.mean p b q body k) :=
  law_meanDefer_of (gul := gul) env snd code p b q body k bNed hE hk hbn (fun _ hnd hord hnn hnb =>
    defer_soft (gul := gul) env snd code hE hEB hen _ _ p q b body k hp.next hq.next hbn hs (hen.nolax b _ hbn) hc htc hvoid hnd
      hord hnn hnb)

end Formalization.SkaModel.RunSpec.AtLayout
