import proofs.Link.Mono.RunParts
import proofs.Link.Mono.MonoRun

/-!
# The links of `+compiled-mono` and `+compiled-nary`, with no hypothesis

The statements `CompiledMonoLinkAtRings` and `CompiledNaryLinkAtRings` are in
`proofs/Link/State/PokeLinkAtRings.lean`.  Each is proved here by one composition of theorems of other files.
Both rest on the link of the gate of `+run`, which is a generated theorem of the table `RunTrap` under
`proofs/generated/Link/`, once with the flag `mono` set and once without it.

* `runLinkInCompileUnary` (`MonoRun.lean`) is the link of the gate of `+run` with `mono` set, as the trap of
  `+compile-unary` calls it.
* `compileSccPartsLinkAtMember` (`RunParts.lean`) is the link of the parts of the body of `+compile-scc-in` at
  any member of a strongly connected class of bells that has code.  It uses the gate of `+run` without `mono`.
* `compileUnaryTrapLink_of_run_links` (`Cut.lean`) gives the link of the trap of `+compile-unary` from the two,
  and `compiledMonoLink_of_trap` (`proofs/Link/Compile/CompiledLinks.lean`) gives the link of `+compiled-mono`
  from that.
* `compileSccPartsLinkAtHead_of_member`, `compileSccBodyLink_of_parts_at_head` and `compiledNaryLink_of_body`
  (all in `CompiledLinks.lean`) give the link of `+compiled-nary` from the second.
-/

namespace Formalization.Link

/-- **The link of `+compiled-mono`**, with no hypothesis. -/
theorem compiledMonoLinkAtRings : CompiledMonoLinkAtRings :=
  compiledMonoLink_of_trap (compileUnaryTrapLink_of_run_links compileSccPartsLinkAtMember runLinkInCompileUnary)

/-- **The link of `+compiled-nary`**, with no hypothesis. -/
theorem compiledNaryLinkAtRings : CompiledNaryLinkAtRings :=
  compiledNaryLink_of_body
    (compileSccBodyLink_of_parts_at_head (compileSccPartsLinkAtHead_of_member compileSccPartsLinkAtMember))

end Formalization.Link
