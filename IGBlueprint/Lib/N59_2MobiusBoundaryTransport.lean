import IGBlueprint.Lib.N59_2MobiusFamily
import IGBlueprint.Lib.N59_2LiteralCorrection

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open QuantumZipper.CA
namespace IGBlueprint.Lib.N59_2

/-- Literal readings of every bounded H³ family are invariant under a
regular real Möbius coordinate change, with the stated literal
additive correction. -/
theorem mobius_boundary_value {U V : Window} {a b c d x ε : ℝ}
    (hdet : 0<a*d-b*c) (hε : 0<ε)
    (hV : points V=ball (x:ℂ) ε∩H)
    (hm : MapsTo (realMobius d (-b) (-c) a) (points V) (points U))
    {e : ℂ→ℝ} (he : ContinuousOn e (points V)) {h : Fld U}
    {I J : Set ℝ} (hI : IsOpen I) (hJ : J⊆Ioo (x-ε) (x+ε))
    (hclear : ∀ y∈J,-c*y+a≠0)
    (hIJ : ∀ y∈J,(d*y-b)/(-c*y+a)∈I)
    {r s : ℝ} (hr : boundaryValue h I r)
    (hs : ∀ y∈J,Tendsto e (𝓝[H] (y:ℂ)) (𝓝 s)) :
    boundaryValue (pullAdd V (realMobius d (-b) (-c) a) e h) J (r+s) := by
  have hdet' : 0<d*a-(-b)*(-c) := by nlinarith
  have hVH : points V⊆H := by rw [hV]; exact inter_subset_right
  have hF : DifferentiableOn ℂ (realMobius d (-b) (-c) a) (points V) := fun z hz =>
    (N28_3.hasDerivAt_realMobius (realMobius_denom_ne_zero hdet' (hVH hz))).differentiableAt.differentiableWithinAt
  have hi := (bijOn_realMobius_H hdet').injOn.mono hVH
  refine boundary_value_pullAdd hF hi hm he hr ?_ ?_
  · intro P hPs hPj K hK hKH hKJ Φ hΦ hB
    exact mobius_profile_family hdet hε hV hI hJ hclear hIJ hPs hPj hK hKH hKJ Φ hΦ hB
  · intro K hK hKH hKJ Φ hΦ hB
    apply literal_correction_limit he hs hK hKH hKJ Φ hΦ hB
    rw [hV]
    exact thinTest_eventually_halfDisk hK hKH hε (hKJ.trans hJ) Φ hΦ

end IGBlueprint.Lib.N59_2
