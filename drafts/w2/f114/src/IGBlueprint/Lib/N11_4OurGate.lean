import IGBlueprint.Lib.N11_4TrimGateStmt

/-! # Node 11.4: the gates of half the width are closed

The gates of half the width are in `N11_4TrimGateStmt`; this module keeps the name under which the
theorem is used. -/

set_option autoImplicit false

namespace IGBlueprint.Lib.N11_4

/-- The gates of half the width are closed. -/
theorem trimGate_closed_ofHalf {κ : Shape} (h : TrimGateStmt κ) : TrimGateClosedStmt κ :=
  trimGate_closed h

end IGBlueprint.Lib.N11_4
