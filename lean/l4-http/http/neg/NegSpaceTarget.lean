import Http
/-! NEGATIVE CONTROL: a false concrete round-trip claim. The request-target "/ /" contains a
space, so the printed request line is `G / / HTTP/1.1`, which the parser rejects.
Claimed via `parse_print` as if it were well-formed; must NOT check.
Expected: the only unsolved goal is the target-byte condition (isVchar 32), rc != 0. -/
namespace Http
theorem bad_target :
    parse (print ⟨.request [71] [47, 32, 47] 49 49, [], .bytes []⟩) =
      .ok ⟨.request [71] [47, 32, 47] 49 49, [], .bytes []⟩ := by
  apply parse_print
  refine ⟨?start, ?fields, .none, ?framing, ?body⟩
  case fields => intro f hf; cases hf
  case framing => rfl
  case body => rfl
  case start =>
    refine ⟨by simp, by decide, by simp, ?targetBytes, by decide, by decide⟩
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h | h | h <;> subst h <;> decide
end Http
