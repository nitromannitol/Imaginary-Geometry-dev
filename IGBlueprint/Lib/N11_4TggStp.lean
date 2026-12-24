import IGBlueprint.Lib.N11_4Tgg

/-! # Node 11.4, `TrimGateStmt`, L3: `SiteStep`

`siteStep`: which curves lie where at one chord, and the marks; from `site_of`, with the clause `Hull.turns`. -/

set_option autoImplicit false

namespace IGBlueprint.Lib.N11_4Tgg
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tga

/-- **L3.** -/
theorem siteStep : SiteStep .redraw := fun _ _ E _ _ _ _ _ _ _ _ _ _ _ _ ok hx _ _ _ _ _ _ H s => site_of E ok hx H H.turns s

end IGBlueprint.Lib.N11_4Tgg
