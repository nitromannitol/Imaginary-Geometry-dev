import IGBlueprint.Lib.N27_1StopSeq
import IGBlueprint.Lib.N27_1Lands
import IGBlueprint.Lib.N27_1HullRead
import IGBlueprint.Lib.N27_1StopAgree
import IGBlueprint.Lib.N27_1PrefixState

/-! Node 27.1 (board draft, igc-c2): **the cap image read from the past**, the `Ψ` of `StopSeq`.

`capRead Gc F (s, a) w = value (Gc (prefixRead (s, a), F (s, a) w))`. Here:
* `Gc` is the Borel prefix chart read (`HullRead.exists_prefix_chart_read`);
* `prefixRead` is Lib `N22_1.prefixRead`, jointly Borel in (time, ray);
* `F (s, a)` is the opening map at the stop, for instance `(O (ι (s, a))).f` for a countable family
  with a past-determined index.

Results:
* `measurable_capRead`: jointly measurable in `(s, a)` for each `w`;
* `capRead_absolute`: past-determined on `PrefixRegular` (`a.absolute t` reads the same for `s ≤ t`),
  given that `F` is;
* `capRead_eq_chart`: for the freezing `a = e.absolute T` of a generated ray at `s ≤ T` (prefix
  regular) and `F (s, a) w` in the closed disc, `capRead` is the actual cap chart
  `localCoord (a.inv s) (F (s, a) w)`. This is `fromExit`'s chart, so the hitting set of `StopSeq` is
  the plane image of the inner edge under that chart. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

namespace CapImage

/-- The cap image read from the past at a stop. -/
def capRead (Gc : Curve × ℂ → Sph) (F : ℝ × PlaneRay → ℂ → ℂ) (x : ℝ × PlaneRay) (w : ℂ) : ℂ :=
  value (Gc (N22_1.prefixRead x, F x w))

theorem measurable_capRead {Gc : Curve × ℂ → Sph} (hGc : Measurable Gc)
    {F : ℝ × PlaneRay → ℂ → ℂ} (hF : ∀ w, Measurable fun x => F x w) (w : ℂ) :
    Measurable fun x => capRead Gc F x w :=
  N1_1.measurable_value.comp (hGc.comp (N22_1.measurable_prefixRead.prodMk (hF w)))

/-- **The cap image read is past-determined** on prefix-regular rays. -/
theorem capRead_absolute (Gc : Curve × ℂ → Sph) {F : ℝ × PlaneRay → ℂ → ℂ} {a : PlaneRay}
    (ha : a ∈ N22_1.PrefixRegular) {s t : ℝ} (hst : s ≤ t)
    (hF : ∀ w, F (s, a.absolute t) w = F (s, a) w) :
    capRead Gc F (s, a.absolute t) = capRead Gc F (s, a) := by
  funext w
  unfold capRead
  rw [N22_1.prefixRead_eq (absolute_mem_prefixRegular ha t) s, N22_1.prefixRead_eq ha s,
    StopAgree.prefixTo_absolute hst, hF w]

/-- **The cap image read is the actual cap chart** for a frozen generated ray. -/
theorem capRead_eq_chart {Gc : Curve × ℂ → Sph}
    (hGc : ∀ (e : PlaneRay), e.generated → ∀ (s : ℝ) (c : Curve), c.trace = pt '' e.trace s →
        c.run 0 = pt 0 → ∀ z ∈ closure D, Gc (c, z) = e.inv s (pt z))
    {F : ℝ × PlaneRay → ℂ → ℂ} {e : PlaneRay} (hg : e.generated) {T s : ℝ} (hs : s ≤ T)
    (hreg : e.absolute T ∈ N22_1.PrefixRegular) {w : ℂ}
    (hw : F (s, e.absolute T) w ∈ closure D) :
    capRead Gc F (s, e.absolute T) w =
      localCoord ((e.absolute T).inv s) (F (s, e.absolute T) w) := by
  have hinv := PrefixState.inv_prefixTo hg s
  unfold capRead
  rw [N22_1.prefixRead_eq hreg s, StopAgree.prefixTo_absolute hs,
    hGc e hg s _ hinv.1 hinv.2.1 _ hw, StopAgree.inv_absolute (e := e) (T := T) hs]
  try rfl

end CapImage

end IGBlueprint.Lib.N27_1
