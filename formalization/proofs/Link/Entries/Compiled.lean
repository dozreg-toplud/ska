import proofs.generated.ArmParts.EntryCut
import proofs.Link.Entries.Cut
import proofs.Link.Compile.Callee

/-!
The compiled entry points take a bell alone. On a mono miss, the compiler
builds and optimizes a body, runs `+compile-nary` on the outgoing edges, then trims
the mono body before caching it. The nary gate always runs `+compile-nary` first.
-/
namespace Formalization.Link.Entries
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Frame SkaModel.Ana SkaModel.Glue
open SkaModel.Raw.RawStGenCheck

attribute [local irreducible] corB6 corLib layer2

theorem mono_body : monoFol = monoBody := by
  unfold monoFol plainBody monoA
  kernel_rfl

theorem nary_body : naryFol = naryBody := by
  unfold naryFol plainBody naryA
  kernel_rfl

noncomputable def compileNaryArm := (slot? armtab.«s3/compile-nary».bax corB6).getD (A 0)
noncomputable def compileNaryFol := plainBody compileNaryArm

theorem compileNary_at (x : Noun) : slot? armtab.«s3/compile-nary».cax (C corB6 x) = some compileNaryArm := by
  have h : slot? armtab.«s3/compile-nary».bax corB6 = some compileNaryArm := by unfold compileNaryArm; kernel_rfl
  exact h

theorem compileNary_plain : PlainArm compileNaryArm := by
  unfold PlainArm plainBunt plainBody compileNaryArm
  kernel_rfl

theorem compileNary_gate (x : Noun) :
    nock (C corB6 x) compileNaryArm = some (C compileNaryFol (C (plainBunt compileNaryArm) (C corB6 x))) :=
  plainArm_nock compileNary_plain _

noncomputable def compilerCtx (long : Noun) (c : CacheX) :=
  C corB6 (C (gSt long (A 0) (cacheNoun c)) corLib)

noncomputable def returns (body sample ctx value : Noun) : Prop :=
  nock (C body (C sample ctx)) body = some value

theorem mono_hit (long : Noun) (c : CacheX) (b : Bell) (s : Straight TM)
    (h : Treap.get c.mono b = some s) :
    returns monoFol b.toNoun (compilerCtx long c) (C s.toNoun (cacheNoun c)) := by
  have hg := nock_of_minkR (getByB_link libP Straight.toNoun c.mono b (A 0) [])
  rw [h] at hg
  unfold returns compilerCtx gSt
  rw [mono_body]
  simp [monoBody, nock_exec, cacheNoun, lib_layer2, by.arm_at, by_arm, by.get.arm_at, get_arm, hg, unitNoun]

theorem nary_run (long : Noun) (c c' : CacheX) (b : Bell) (s : Straight TM)
    (hw : returns compileNaryFol (C b.toNoun (A 0)) (compilerCtx long c) (cacheNoun c'))
    (hg : Treap.get c'.nary b = some s) :
    returns naryFol b.toNoun (compilerCtx long c) (C s.toNoun (cacheNoun c')) := by
  have hgot := nock_of_minkR (gotByB_link libP Straight.toNoun c'.nary b s (A 0) [] hg)
  unfold returns compilerCtx gSt at *
  rw [nary_body]
  simp only [cacheNoun] at hw
  simp [naryBody, nock_exec, compileNary_at, compileNary_gate, hw, lib_layer2, cacheNoun, by.arm_at, by_arm,
    by.got.arm_at, got_arm, hgot]

noncomputable def compileArm := (slot? armtab.«s6/compile-body».cax compileSccContext).getD (A 0)
noncomputable def compileFol := plainBody compileArm

theorem compile_plain : PlainArm compileArm := by
  unfold PlainArm plainBunt plainBody compileArm compileSccContext
  kernel_rfl

theorem compile_at : slot? armtab.«s6/compile-body».cax compileSccContext = some compileArm := by
  unfold compileArm compileSccContext
  kernel_rfl

theorem compile_gate :
    nock compileSccContext compileArm = some (C compileFol (C (plainBunt compileArm) compileSccContext)) :=
  plainArm_nock compile_plain _

noncomputable def edgesArm := (slot? armtab.«s5/nary-edges».cax optimizeContext).getD (A 0)
noncomputable def edgesFol := plainBody edgesArm

theorem edges_plain : PlainArm edgesArm := by
  unfold PlainArm plainBunt plainBody edgesArm optimizeContext
  kernel_rfl

theorem edges_at : slot? armtab.«s5/nary-edges».cax optimizeContext = some edgesArm := by
  unfold edgesArm optimizeContext
  kernel_rfl

theorem edges_gate :
    nock optimizeContext edgesArm = some (C edgesFol (C (plainBunt edgesArm) optimizeContext)) :=
  plainArm_nock edges_plain _

noncomputable def trimArm := (slot? armtab.«s5/trim-inputs».cax optimizeContext).getD (A 0)
noncomputable def trimFol := plainBody trimArm

theorem trim_plain : PlainArm trimArm := by
  unfold PlainArm plainBunt plainBody trimArm optimizeContext
  kernel_rfl

theorem trim_at : slot? armtab.«s5/trim-inputs».cax optimizeContext = some trimArm := by
  unfold trimArm optimizeContext
  kernel_rfl

theorem trim_gate :
    nock optimizeContext trimArm = some (C trimFol (C (plainBunt trimArm) optimizeContext)) :=
  plainArm_nock trim_plain _

theorem loop_at : slot? armtab.«s5/optimize-ssa».cax optimizeContext = some loopArm := by
  unfold loopArm optimizeContext
  kernel_rfl

theorem loop_gate :
    nock optimizeContext loopArm = some (C loopFol (C (plainBunt loopArm) optimizeContext)) :=
  plainArm_nock loop_plain _

attribute [local irreducible] compileSccContext optimizeContext

theorem mono_miss (jets memo code calls rest : Noun) (c c₁ c₂ : CacheX) (b : Bell)
    (raw opt out : Straight TM) (edges used : Noun)
    (h : Treap.get c.mono b = none)
    (hc : returns compileFol
      (C b.toNoun (C (C code (C jets calls)) (C (A 0) (C (cacheNoun c) (A 0)))))
      compileSccContext (C raw.toNoun (cacheNoun c₁)))
    (ho : returns loopFol raw.toNoun optimizeContext opt.toNoun)
    (he : returns edgesFol opt.toNoun optimizeContext edges)
    (hw : returns compileNaryFol edges (compilerCtx (gLong jets memo code calls rest) c₁) (cacheNoun c₂))
    (ht : returns trimFol
      (C opt.toNoun (C (FinMap.toNoun FinMap.setNoun c₂.rest.live) (A 0))) optimizeContext
      (C used out.toNoun)) :
    returns monoFol b.toNoun (compilerCtx (gLong jets memo code calls rest) c)
      (C out.toNoun (cacheNoun {c₂ with mono := Treap.put c₂.mono b out})) := by
  have hg := nock_of_minkR (getByB_link libP Straight.toNoun c.mono b (A 0) [])
  have hp := nock_of_minkR (putByB_link libP Straight.toNoun c₂.mono b out (A 0) [])
  rw [h] at hg
  unfold returns compilerCtx gSt gLong at *
  rw [mono_body]
  simp only [cacheNoun] at hw hc
  simp [monoBody, nock_exec, cacheNoun, lib_layer2, by.arm_at, by_arm, by.get.arm_at, get_arm,
    hg, unitNoun, lib_optimizeContext, lib_compileSccContext, compile_at, compile_gate, hc, loop_at,
    loop_gate, ho, edges_at, edges_gate, he, compileNary_at, compileNary_gate, hw, trim_at, trim_gate, ht,
    by.put.arm_at, put_arm, hp]

end Formalization.Link.Entries
