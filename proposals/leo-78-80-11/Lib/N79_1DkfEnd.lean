import IGBlueprint.Lib.N79_1DkfDiskF
import IGBlueprint.Lib.N79_1FedSndTwo
import IGBlueprint.Lib.N28_4Fin

/-!
# Node 79.1, first line: closed

`diskFollowStep`: the radial path of the disc runs along the rays of its field (the statement `disk_followed`, proved by the other group in the files `N79_1Dkf*`;
the plane graph which it needs is node 28.3). `followsEdge`: with it `follows_edge` has no hypothesis left.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N79_1Dkf

/-- **`DiskFollowStep`** without hypotheses. -/
theorem diskFollowStep : N79_1Fed.DiskFollowStep := fun p hp L hL w v ho Ω hΩ hΩD Z hZ =>
  QLines.disk_followed_of_graph p hp L hL w v ho Ω hΩ hΩD Z hZ (n28_3 p.q 0 0 hp.1 (neg_neg_of_pos (N28_4Fin.chi_pos' hp.1))).2.2.1

/-- The same in the words of `GaLines79`. -/
theorem diskFollowed : type_of% @QLines.disk_followed := diskFollowStep

/-- **The first line runs along the lines of the edge**: `follows_edge` without hypotheses. -/
theorem followsEdge : type_of% @QLines.follows_edge := N79_1FedSnd.follows_edge_of_disk diskFollowStep

end IGBlueprint.Lib.N79_1Dkf
