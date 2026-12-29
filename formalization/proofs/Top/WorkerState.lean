import proofs.Sound.Compile.FinPureStatic
import proofs.Top.Workers
import proofs.Sound.Compile.FinRoot
import proofs.Total.ScanGrow

/-!
# The part of the invariant independent of compiled code

Scanning and registering templates happen before the worker compiler
runs. Their proofs need no hypotheses about the representation of a
worker's arguments or the completeness of the cache.
-/
namespace Formalization.Top.Worker
open Nock SkaModel SkaModel.Comp SkaModel.Ana SkaModel.Bake SkaModel.Frame
open SkaModel.PokeM SkaModel.Total SkaModel.Top SkaModel.Raw.RawStGenCheck
open SkaModel.Glue Link Link.Gate Compiler

set_option autoImplicit false

structure Analysis (s : SX) : Prop where
  ok : OkX s
  bake : InvB libP s.long
  memo : MemoNoCallees s.long.memo
  cover : CallsCover s.long.code
  closed : CallsIn s.long.code
  tidy : CodeTidy s.long.code
  static : ∀ (lib : Lib) (gul : Noun), @QRet.InvPS lib ⟨⟩ FinMap _ s.long gul

def Known (s : SX) (b : Bell) := ∃ e, Treap.get s.long.code b = some e

abbrev ScanResult := Bell × LongB FinMap × JX FinMap Total.Regs × Noun
def scanned (s : SX) (r : ScanResult) : SX := {s with long := r.2.1, jets := r.2.2.1}

theorem initial : Analysis (emptyN ()) :=
  ⟨okX_emptyN (), InvB.init _, memoNoCallees_empty, callsCover_empty, callsIn_empty, codeTidy_empty,
    fun lib gul => by haveI : LibAt lib := ⟨⟩; exact QRet.invPS_empty⟩

variable {s : SX} {r : ScanResult} {sub f : Noun}

theorem Analysis.cache (h : Analysis s) (c : CacheX) : Analysis {s with cache := c} :=
  ⟨⟨h.ok.new,h.ok.coleIn,h.ok.codeCell,h.ok.memoCell⟩,h.bake,h.memo,h.cover,h.closed,h.tidy,h.static⟩

theorem Analysis.accept (h : Analysis s) {b : Bell} (hb : Known s b) (m : Bool) :
    Accepted (.dire b m) := by
  obtain ⟨e,he⟩ := hb
  obtain ⟨f,g,hf⟩ := h.ok.codeCell b e he
  have hn := h.bake.bellNV b e.nomm (by simp [realOf,he])
  rcases b with ⟨_ | ⟨c,d⟩,fol⟩
  · contradiction
  · exact ⟨c,d,f,g,by rw [← hf]⟩

theorem Analysis.total (h : Analysis s) (sub a b : Noun) :
    ∃ r, AP.skaPoke sub (C a b) s.long s.jets s.hot = some r :=
  scanArmX_ret (jetX XN) pillFold pillFrozen XN (modelEnv_he pillSoftSpot)
    (fastOK_N (modelEnv_registerFast pillSoftSpot)) regsOK_N h.bake h.memo h.cover h.tidy
    sub (C a b) s.hot ⟨a,b,rfl⟩

structure Scanned (s : SX) (sub f : Noun) (r : ScanResult) : Prop where
  valid : Analysis (scanned s r)
  grow : GrowS s.long s.jets r.2.1 r.2.2.1
  root : Known (scanned s r) r.1
  fol : r.1.fol = f
  fits : SkaModel.Fits r.1.less sub

theorem Analysis.scan (h : Analysis s) (hs : AP.skaPoke sub f s.long s.jets s.hot = some r) :
    Scanned s sub f r := by
  have hx : scanArmX (modelEnv pillSoftSpot) (jetX XN) pillFold pillFrozen
      (anaFuel (modelEnv pillSoftSpot) (regX XN)) bakeFuel XN sub f s.long s.jets s.hot = some r := hs
  obtain ⟨hb,hc,hi,⟨n,hn⟩,_,ht,L,reg,hk,hw,_⟩ := scanArmX_keeps h.bake h.cover h.closed hx
  obtain ⟨e,he,_⟩ := Option.map_eq_some_iff.mp hn
  have hm : MemoNoCallees r.2.1.memo := hw.1 ▸ skaPokeB_memo h.memo hk
  obtain ⟨hmc,hcc⟩ := scanArmX_codeCell h.ok.memoCell h.ok.codeCell hx
  have h' := scanArmX_some hx
  have ho : OkX (scanned s r) :=
    ⟨scanX_stored_new h',scanX_keysIn h' h.ok.coleIn,hcc,hmc⟩
  have hr := QRet.scanArmX_root h.bake hx
  exact ⟨⟨ho,hb,hm,hc,hi,ht h.tidy,fun lib gul => by
    haveI : LibAt lib := ⟨⟩
    exact QRet.invPS_scanArmX (h.static lib gul) hx⟩,scanArmX_grow h.bake h.cover h.closed hx,⟨e,he⟩,hr.1,hr.2⟩

theorem Analysis.fast (h : Analysis s) {reset : Bool} {p : Noun} {j c}
    (hf : fastPokeN s reset p = some (j,c)) :
    Analysis {s with jets := j, cache := c} ∧
    ((c = s.cache ∧ j.cole = s.jets.cole) ∨ c = dropCache s.cache) := by
  obtain ⟨hn,hc⟩ := fastPokeN_keysIn hf h.ok.coleIn
  refine ⟨⟨⟨hn,hc,h.ok.codeCell,h.ok.memoCell⟩,h.bake,h.memo,h.cover,h.closed,h.tidy,h.static⟩,?_⟩
  unfold fastPokeN at hf
  obtain ⟨reg,_,hr⟩ := Option.bind_eq_some_iff.mp hf
  cases reset with
  | false =>
    simp only [Bool.false_eq_true,ite_false,Option.some.injEq] at hr
    cases hr
    exact .inl ⟨rfl,rfl⟩
  | true =>
    rw [ite_eq_left rfl] at hr
    obtain ⟨cole,_,he⟩ := Option.map_eq_some_iff.mp hr
    cases he
    split
    · next ht => exact .inl ⟨rfl,tap_eq_ext ht⟩
    · exact .inr rfl

end Formalization.Top.Worker
