import IGBlueprint.Lib.N9_3_WeakStrip
import IGBlueprint.Bands
import IGBlueprint.Lib.N9_2
import IGBlueprint.Lib.N10_1Tail
import IGBlueprint.Lib.N10_1MarkedTail
import IGBlueprint.Lib.N10_2Ext
import IGBlueprint.Lib.N5_4Mirror
import IGBlueprint.Lib.N25_1ZeroOnly
import IGBlueprint.Lib.N25_2Dual
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N9_3_StripInterior
import IGBlueprint.Lib.N9_3_CapCompact

/-! 9.3/15. Every component of the cap meets the tested bank. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3

open IGBlueprint IGBlueprint.Lib

theorem continuousOn_value : ContinuousOn value {p : Sph | p ≠ pole} := by
  intro p hp
  induction p using OnePoint.rec with
  | infty => exact absurd rfl hp
  | coe z =>
    exact (OnePoint.continuousAt_coe.2 (show ContinuousAt (fun w : ℂ => w) z from
      continuousAt_id)).continuousWithinAt

theorem CapBank {f : SphereMap} {U : Region} (hf : Extended f half U)
    (hu : U ⊆ half) {s : Side} {x : ℂ} {v r : ℝ} (hv : 0 < v) (hvr : v < r/4)
    (hx : pt x ∉ U) (ho : Disjoint (pt '' Metric.ball x r) (f '' closure s.opp.physicalRay)) :
    ∀ z ∈ (Sclosed ∩ (fun z : ℂ => f (logPoint z)) ⁻¹' (pt '' Metric.closedBall x v)),
      ∃ y ∈ (Sclosed ∩ (fun z : ℂ => f (logPoint z)) ⁻¹' (pt '' Metric.closedBall x v)),
      y.im = bankCoord s ∧
      y ∈ connectedComponentIn
        (Sclosed ∩ (fun z : ℂ => f (logPoint z)) ⁻¹' (pt '' Metric.closedBall x v)) z := by
  intro z hz
  obtain ⟨hcont, hval, hdiff, hbij, hinj⟩ := StripInterior hf hu
  have hcap := (CapCompact hf hu hv hvr hx ho).1
  set A := Sclosed ∩ (fun z : ℂ => f (logPoint z)) ⁻¹' (pt '' Metric.closedBall x v) with hA
  set C := connectedComponentIn A z with hC
  have hzC : z ∈ C := mem_connectedComponentIn hz
  have hCA : C ⊆ A := connectedComponentIn_subset A z
  have hCc : IsClosed C := by
    refine isClosed_of_closure_subset ?_
    exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure hzC) (closure_minimal hCA hcap.isClosed)
  have hCk : IsCompact C := hcap.of_isClosed_subset hCc hCA
  have hfin : ∀ y ∈ A, f (logPoint y) ≠ pole := by
    rintro y ⟨-, w, -, hw⟩ h
    exact OnePoint.coe_ne_infty w (hw.trans h)
  have hm : ContinuousOn (fun y => ‖value (f (logPoint y)) - x‖) C := by
    refine ((continuousOn_value.comp (hcont.mono fun y hy => (hCA hy).1)
      fun y hy => hfin y (hCA hy)).sub continuousOn_const).norm
  obtain ⟨y, hyC, hmin⟩ := hCk.exists_isMinOn ⟨z, hzC⟩ hm
  have hyA := hCA hyC
  refine ⟨y, hyA, ?_, hyC⟩
  by_contra hne
  by_cases hopp : y.im = bankCoord s.opp
  · have h1 := subset_closure (logPoint_mem_ray hopp)
    have h2 : f (logPoint y) ∈ pt '' Metric.ball x r :=
      image_mono (Metric.closedBall_subset_ball (by linarith)) hyA.2
    exact Set.disjoint_left.1 ho h2 ⟨_, h1, rfl⟩
  have hyS : y ∈ Sopen := by
    have h0 : y.im ≠ 0 := by
      cases s
      · exact fun h => hopp (by simpa [bankCoord, Side.select, Side.opp] using h)
      · exact fun h => hne (by simpa [bankCoord, Side.select] using h)
    have hπ : y.im ≠ π := by
      cases s
      · exact fun h => hne (by simpa [bankCoord, Side.select] using h)
      · exact fun h => hopp (by simpa [bankCoord, Side.select, Side.opp] using h)
    exact ⟨lt_of_le_of_ne hyA.1.1 (Ne.symm h0), lt_of_le_of_ne hyA.1.2 hπ⟩
  set G := localCoord f ∘ Complex.exp with hG
  have hFG : ∀ w ∈ Sopen, f (logPoint w) = pt (G w) := hval
  have himg : G '' Sopen = pt ⁻¹' U := by
    ext w
    constructor
    · rintro ⟨t, ht, rfl⟩
      show pt (G t) ∈ U
      rw [← hFG t ht]; exact hbij.mapsTo ht
    · intro hw
      obtain ⟨t, ht, htw⟩ := hbij.surjOn hw
      exact ⟨t, ht, OnePoint.coe_injective ((hFG t ht).symm.trans htw)⟩
  have hopen : IsOpen (G '' Sopen) := by
    rw [himg]; exact hf.1.2.1.1.preimage OnePoint.continuous_coe
  set ψ := Function.invFunOn G Sopen with hψ
  have hψG : ∀ w ∈ Sopen, ψ (G w) = w := fun w hw => hinj.leftInvOn_invFunOn hw
  have hψmem : ∀ w ∈ G '' Sopen, ψ w ∈ Sopen ∧ G (ψ w) = w := by
    rintro _ ⟨t, ht, rfl⟩
    rw [hψG t ht]; exact ⟨ht, rfl⟩
  have hψd : DifferentiableOn ℂ ψ (G '' Sopen) :=
    SmallGammaGeodesics.CC.differentiableOn_leftInv isOpen_Sopen hdiff hinj hψG
  set b := G y with hb
  have hbU : b ∈ G '' Sopen := ⟨y, hyS, rfl⟩
  have hbv : ‖b - x‖ ≤ v := by
    obtain ⟨w, hw, hwe⟩ := hyA.2
    have : w = b := OnePoint.coe_injective (hwe.trans (hFG y hyS))
    rw [← this, ← dist_eq_norm]; exact hw
  have hbx : b ≠ x := by
    intro h
    apply hx
    rw [← h]
    have h1 : f (logPoint y) ∈ U := hbij.mapsTo hyS
    rwa [hFG y hyS] at h1
  set d := ‖b - x‖ with hd
  have hd0 : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 hbx)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen b hbU
  set t := min (1/2 : ℝ) (ε / (2*d)) with ht
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  set b' := b + (t : ℂ) * (x - b) with hb'
  have hb'b : ‖b' - b‖ = t * d := by
    rw [hb', add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le,
      norm_sub_rev]
  have hb'x : ‖b' - x‖ = (1 - t) * d := by
    have e : b' - x = ((1 - t : ℝ) : ℂ) * (b - x) := by rw [hb']; push_cast; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have htd : t * d < ε := by
    have h1 : t * d ≤ ε / (2*d) * d := mul_le_mul_of_nonneg_right (min_le_right _ _) hd0.le
    have h2 : ε / (2*d) * d = ε / 2 := by field_simp
    linarith
  have hsegball : segment ℝ b b' ⊆ Metric.ball b ε :=
    (convex_ball b ε).segment_subset (Metric.mem_ball_self hε)
      (by rw [Metric.mem_ball, dist_eq_norm, hb'b]; exact htd)
  have hsegv : segment ℝ b b' ⊆ Metric.closedBall x v := by
    refine (convex_closedBall x v).segment_subset
      (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hbv) ?_
    rw [Metric.mem_closedBall, dist_eq_norm, hb'x]
    have : (1 - t) * d ≤ 1 * d := mul_le_mul_of_nonneg_right (by linarith) hd0.le
    linarith
  have hsegG : segment ℝ b b' ⊆ G '' Sopen := hsegball.trans hball
  have hsub : ψ '' segment ℝ b b' ⊆ A := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨h1, h2⟩ := hψmem w (hsegG hw)
    refine ⟨⟨h1.1.le, h1.2.le⟩, w, hsegv hw, ?_⟩
    show pt w = f (logPoint (ψ w))
    rw [hFG _ h1, h2]
  have hpre : IsPreconnected (ψ '' segment ℝ b b') :=
    (convex_segment b b').isPreconnected.image ψ (hψd.continuousOn.mono hsegG)
  have hyψ : y ∈ ψ '' segment ℝ b b' := ⟨b, left_mem_segment ℝ b b', hψG y hyS⟩
  have hb'C : ψ b' ∈ C := by
    have h1 := hpre.subset_connectedComponentIn hyψ hsub
    have h2 : connectedComponentIn A y = C := (connectedComponentIn_eq hyC).symm
    exact h2 ▸ h1 ⟨b', right_mem_segment ℝ b b', rfl⟩
  have h1 := isMinOn_iff.1 hmin _ hb'C
  obtain ⟨hψ1, hψ2⟩ := hψmem b' (hsegG (right_mem_segment ℝ b b'))
  have e1 : value (f (logPoint y)) = b := by rw [hFG y hyS]; rfl
  have e2 : value (f (logPoint (ψ b'))) = b' := by rw [hFG _ hψ1, hψ2]; rfl
  rw [e1, e2, ← hd, hb'x] at h1
  have : (1 - t) * d < 1 * d := mul_lt_mul_of_pos_right (by linarith) hd0
  linarith

end IGBlueprint.Lib.N9_3
