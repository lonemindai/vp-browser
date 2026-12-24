import Http
/-! NEGATIVE CONTROL: the proof script of `Http.parse_print` with the well-formedness
hypothesis removed. It must NOT check (the statement is false, see
`Http.roundtrip_false_without_WF`). Expected: error "unsolved goals ... ⊢ WF m", rc != 0. -/
namespace Http
theorem parse_print_noWF (m : Message) : parse (print m) = .ok m := by
  unfold parse
  rw [messageP_print m ?wf]
end Http
