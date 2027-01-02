import proofs.generated.Link.Ev.SecondFact.s8_ev_last
import proofs.generated.Link.Ev.SecondFact.s8_ev_bat
import proofs.generated.Link.Ev.SecondFact.s8_ev_built_0
import proofs.generated.Link.Ev.SecondFact.s8_ev_built
import proofs.generated.Link.Ev.SecondFact.s8_ev_get
import proofs.generated.Link.Ev.SecondFact.s8_ev_has_0
import proofs.generated.Link.Ev.SecondFact.s8_ev_has
import proofs.generated.Link.Ev.SecondFact.s8_ev_slot_0
import proofs.generated.Link.Ev.SecondFact.s8_ev_slot
import proofs.generated.Link.Ev.SecondFact.s8_ev_shape
import proofs.generated.Link.Ev.SecondFact.s8_ev_wide_0
import proofs.generated.Link.Ev.SecondFact.s8_ev_wide
import proofs.generated.Link.Ev.SecondFact.s8_ev_edit_0
import proofs.generated.Link.Ev.SecondFact.s8_ev_edit
import proofs.generated.Link.Ev.SecondFact.s8_chain_cape_0_0
import proofs.generated.Link.Ev.SecondFact.s8_chain_cape_0
import proofs.generated.Link.Ev.SecondFact.s8_chain_cape
import proofs.generated.Link.Ev.SecondFact.s8_ev_code_0
import proofs.generated.Link.Ev.SecondFact.s8_ev_code_pass
import proofs.generated.Link.Ev.SecondFact.s8_ev_code
import proofs.generated.Link.Ev.SecondFact.s8_ev_real
import proofs.generated.Link.Ev.SecondFact.s8_ev_flag
import proofs.generated.Link.Ev.SecondFact.s8_ev_cell
import proofs.generated.Link.Ev.SecondFact.s8_ev_firm_0
import proofs.generated.Link.Ev.SecondFact.s8_ev_firm
import proofs.generated.Link.Ev.SecondFact.s8_ev_pure
import proofs.generated.Link.Ev.SecondFact.s8_ev_jet_0
import proofs.generated.Link.Ev.SecondFact.s8_ev_jet_1
import proofs.generated.Link.Ev.SecondFact.s8_ev_jet
import proofs.generated.Link.Ev.SecondFact.s8_ev_peak
import proofs.generated.Link.Ev.SecondFact.s8_ev_sock_of
import proofs.generated.Link.Ev.SecondFact.s8_ev_spring_of
import proofs.generated.Link.Ev.SecondFact.s8_ev_bat_core
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_11s
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_11d
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_11f
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_11x
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_11y
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_atom
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_cons
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_0
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_1
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_2
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_3
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_4
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_5
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_6
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_7
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_8
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_9
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_10
import proofs.generated.Link.Ev.SecondFact.s8_ev_go_more
import proofs.generated.Link.Ev.SecondFact.s8_ev_eval

/-
The second facts of the table `Ev`: this file imports the file of every arm (`SecondFact/SLUG.lean`, one arm each; what they
share is in `SecondFact/Common.lean`), so a hand-written file imports this one.
Written by the link script proofs/generated/tools/linkgen/secondfact.py; do not edit.
Arms: s8/ev/last/$ s8/ev/bat/$ s8/ev/built/$/^0/$ s8/ev/built/$ s8/ev/get/$ s8/ev/has/$/^0/$ s8/ev/has/$ s8/ev/slot/$/^0/$ s8/ev/slot/$ s8/ev/shape/$ s8/ev/wide/$/^0/$ s8/ev/wide/$ s8/ev/edit/$/^0/$ s8/ev/edit/$ s8/chain-cape/$/^0/$/^0/$ s8/chain-cape/$/^0/$ s8/chain-cape/$ s8/ev/code/$/^0/$ s8/ev/code/$@pass s8/ev/code/$ s8/ev/real/$ s8/ev/flag/$ s8/ev/cell/$ s8/ev/firm/$/^0/$ s8/ev/firm/$ s8/ev/pure/$ s8/ev/jet/$/^0/$ s8/ev/jet/$/^1/$ s8/ev/jet/$ s8/ev/peak/$ s8/ev/sock-of/$ s8/ev/spring-of/$ s8/ev-bat/$@core s8/ev/go/$@11s s8/ev/go/$@11d s8/ev/go/$@11f s8/ev/go/$@11x s8/ev/go/$@11y s8/ev/go/$@atom s8/ev/go/$@cons s8/ev/go/$@0 s8/ev/go/$@1 s8/ev/go/$@2 s8/ev/go/$@3 s8/ev/go/$@4 s8/ev/go/$@5 s8/ev/go/$@6 s8/ev/go/$@7 s8/ev/go/$@8 s8/ev/go/$@9 s8/ev/go/$@10 s8/ev/go/$@more s8/ev/eval/$.
-/
