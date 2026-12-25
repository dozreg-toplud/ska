module

public import Lean
@[expose] public section

/-- The rewrite rules that run `+mink` without fuel (`minkR`,
`proofs/Sound/Interpreter/MinkExec.lean`): one per opcode.  Use them with `nock_exec`,
which holds the simprocs for `slot?` and `edit?`. -/
register_simp_attr mink_exec

end
