import IGBlueprint.Lib.N27_1_OrientImage

/-! Node 27.1, card 241: the orientation reversing change of endpoints. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.SphereRiemann (HoloAt shiftH shiftH_pt)
open IGBlueprint.Lib.HydroBdry (mulH mulH_pt extended_comp isRegion_half' toPole_pt)
open IGBlueprint.Lib.SphereTopology (toPole)

theorem FlipEnds {U : Set Sph} {F : SphereMap} (hf : Extended F half U)
    {x y : ℝ} (hxy : x ≠ y) :
    ∃ (G : SphereMap) (v : ℝ), Extended G half U ∧ (y-x)*v < 0 ∧
      G (realPt 0) = F (realPt x) ∧ G (realPt v) = F (realPt y) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (x+y)/2 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (x-c)⁻¹ := ⟨_, rfl⟩
  have hxc : x - c ≠ 0 := by
    intro h
    exact hxy (by rw [hc] at h; linarith)
  have hd0 : d ≠ 0 := hd ▸ inv_ne_zero hxc
  have hG : Extended (F ∘ orientH c d) half U := by
    refine extended_comp hf (OrientImage c d) isRegion_half' (fun z hz => ?_)
    obtain ⟨z', hz', e⟩ := hz
    have hz0 : 0 < z.im := (OnePoint.coe_injective e) ▸ hz'
    have hne : z ≠ (d : ℂ) := by
      intro h
      rw [h, Complex.ofReal_im] at hz0
      exact lt_irrefl _ hz0
    exact ⟨_, (OrientEval c d hne).1, (OrientEval c d hne).2⟩
  have h0 : orientH c d (realPt 0) = realPt x := by
    have hne : ((0:ℝ):ℂ) ≠ (d : ℂ) := fun h => hd0 (Complex.ofReal_injective h).symm
    show orientH c d (pt ((0:ℝ):ℂ)) = pt (x:ℂ)
    rw [(OrientEval c d hne).1]
    congr 1
    have hr : -((0:ℝ) - d)⁻¹ + c = x := by
      rw [zero_sub, inv_neg, neg_neg, hd, inv_inv]
      ring
    exact_mod_cast hr
  have h1 : orientH c d (realPt (2*d)) = realPt y := by
    have hne : ((2*d:ℝ):ℂ) ≠ (d : ℂ) := by
      intro h
      have h' : 2*d = d := Complex.ofReal_injective h
      exact hd0 (by linarith)
    show orientH c d (pt ((2*d:ℝ):ℂ)) = pt (y:ℂ)
    rw [(OrientEval c d hne).1]
    congr 1
    have hr : -(2*d - d)⁻¹ + c = y := by
      have e : 2*d - d = d := by ring
      rw [e, hd, inv_inv, hc]
      ring
    exact_mod_cast hr
  refine ⟨F ∘ orientH c d, 2*d, hG, ?_, congrArg F h0, congrArg F h1⟩
  have e : (y-x)*(2*d) = -4 := by
    have e1 : x - c = (x-y)/2 := by rw [hc]; ring
    have e2 : x - y ≠ 0 := sub_ne_zero.2 hxy
    rw [hd, e1]
    field_simp
    ring
  rw [e]
  norm_num

end IGBlueprint.Lib.N27_1
