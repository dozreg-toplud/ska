import proofs.Link.Entries.EntryContract
import proofs.Link.Entries.CompileNary
namespace Formalization.Link.Entries.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Nary
noncomputable section
set_option maxRecDepth 2048
set_option maxHeartbeats 550000
open Lazy SkaModel.RunSpec SkaModel.Raw
open AtLayout
variable {L : LongB FinMap} {j : JX FinMap Total.Regs} {b : Bell} {t : NeedOrd}
variable {libS : Lib} [LibAt libS] {gul : Noun}
open SkaModel.QRet Drv PokeM
variable {n : Nomm}

variable {mode : Bool} {nx : NextL LS} {s : GenSf TM} {c : CacheX}

theorem memoEmpty (L j) : Memo L j (emptyN () : SX).cache :=
  ⟨⟨sccsOK_empty _,inlInv_empty _ _,fun b _ h => by simp [emptyN,Treap.get_empty] at h⟩,
    fun b _ h => by simp [emptyN,Treap.get_empty] at h⟩

structure Product where
  src : Straight TM
  out : Straight TM
  order : List Nat

def Product.raw (r : Product) : Nary.Raw TM :=
  ⟨r.out.blocks,r.order.reverse,r.out.nargs⟩

def Product.Is (r : Product) (b : Bell) (mode : Bool) (t : NeedOrd)
    (nx : NextL LS) (s : GenSf TM) :=
  Final b t s mode nx r.src ∧ Optimized r.src r.out r.order

def make (b : Bell) (mode : Bool) (t : NeedOrd) (nx : NextL LS) (s : GenSf TM) : Product := by
  classical
  exact if h : ∃ r : Product, r.Is b mode t nx s then h.choose else
    ⟨⟨.none,0,HoonMap.empty⟩,⟨.none,0,HoonMap.empty⟩,[]⟩

def build (L : LongB FinMap) (j : JX FinMap Total.Regs) (b : Bell) (mode : Bool) : Product :=
  (do
    let n ← Cold.model L j b
    let t ← inputShape b n
    let (nx,s) ← bodyRun L j mode n t
    pure (make b mode t nx s) : Option Product).getD
      ⟨⟨.none,0,HoonMap.empty⟩,⟨.none,0,HoonMap.empty⟩,[]⟩

theorem Generated.build_eq (h : Generated L j b mode n t nx s) :
    build L j b mode = make b mode t nx s := by
  simp [build,h.inlined,h.shape,h.built]

theorem Generated.made (h : Generated L j b mode n t nx s) (stat : StaticCode L)
    (hL : Valid L) : (build L j b mode).Is b mode t nx s := by
  haveI : LibAt libP := ⟨⟩
  have hP := (stat libP (A 0)).invP
  let ans := CallAns.ref (codeTabOf L.code).nomm (A 0)
  obtain ⟨_,_,_,y,hf⟩ := h.checked (ans := ans) hL (memoEmpty L j)
    (code_ok hP) (sound_env hL hP j) (sure_summary hP j)
  obtain ⟨_,ho,_⟩ := h.straight (ans := ans) hP hL (memoEmpty L j) (known_of_model h.inlined) hf
  obtain ⟨z,k,hz⟩ := Entries.optimized ho
  have ex : ∃ r : Product, r.Is b mode t nx s := ⟨⟨y,z,k⟩,hf,hz⟩
  rw [h.build_eq,make,dite_eq_left ex]
  exact ex.choose_spec

abbrev Has (L : LongB FinMap) (b : Bell) := ∃ m, realOf L.code b = some m

structure Built (L j b mode) (r : Product) : Prop where
  gen : ∃ n t nx s, Generated L j b mode n t nx s ∧ Final b t s mode nx r.src
  opt : Optimized r.src r.out r.order
  cert : Compiled L j b mode r.out r.order

theorem built (stat : StaticCode L) (hL : Valid L) (hb : Has L b) (j mode) :
    Built L j b mode (build L j b mode) := by
  obtain ⟨n,t,nx,s,h⟩ := generate hL (memoEmpty L j) hb mode
  obtain ⟨hf,ho⟩ := h.made stat hL
  exact ⟨⟨n,t,nx,s,h,hf⟩,ho,h.compiled stat hL (memoEmpty L j) hb hf ho⟩

theorem Built.tree {r : Product} (h : Built L j b false r) : Tree r.out.need :=
  env_tree L j b _ (h.cert.sig.2 rfl)

def network (L : LongB FinMap) (j : JX FinMap Total.Regs) : Network TM where
  active b := StaticCode L ∧ Valid L ∧ Has L b
  raw b := (build L j b false).raw
  boundary _ _ := true
  ok _ h := (built h.1 h.2.1 h.2.2 j false).opt.scan

def logical (L j b) :=
  guardInput ((network L j).live b) (build L j b false).out.need 0

def before (L : LongB FinMap) (j : JX FinMap Total.Regs) : Needs :=
  fun b m => (Treap.get L.code b).map fun _ =>
    if m then .this else (build L j b false).out.need

def after (L : LongB FinMap) (j : JX FinMap Total.Regs) : Needs :=
  fun b m => (Treap.get L.code b).map fun _ =>
    if m then .this else logical L j b

theorem has_iff : Has L b ↔ ∃ e, Treap.get L.code b = some e :=
  Option.isSome_iff_exists.symm.trans (realOf_some_iff.trans Option.isSome_iff_exists)

theorem tables (stat : StaticCode L) (hL : Valid L) (j : JX FinMap Total.Regs) :
    Tables (network L j).live (before L j) (after L j) (codeTabOf L.code).nomm (env L j).need where
  table := by
    intro b m x
    unfold argsFor before after
    cases he : Treap.get L.code b with
    | none => rfl
    | some e =>
      cases m
      · exact guard_split _ (built stat hL (has_iff.mpr ⟨_,he⟩) j false).tree 0 x
      · rfl
  args := by
    intro b d hd
    have hb := (known_of_need hd).1
    obtain ⟨e,he⟩ := has_iff.mp hb
    unfold before
    rw [he]
    exact ((built stat hL hb j false).cert.sig.2 rfl).symm.trans hd
  mono := by
    intro b n hn
    rw [Shape.codeTab_nomm] at hn
    obtain ⟨e,he⟩ := (has_iff (L := L) (b := b)).mp ⟨_,hn⟩
    exact ⟨.this,by simp [before,he]⟩
  dom := by
    intro b m
    simp [after,before]
  unused := by
    intro b he
    apply (network L j).outside
    intro h
    obtain ⟨_,e⟩ := has_iff.mp h.2.2
    simp [after,e] at he

end
end Formalization.Link.Entries.Run
