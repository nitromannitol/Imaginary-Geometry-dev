import IGBlueprint.Lib.N77_2FinFut
import IGBlueprint.Lib.N77_2FinLift
import IGBlueprint.Lib.N77_3FinChart
import IGBlueprint.Lib.N74_1Norm
import IGBlueprint.Lib.N24_3FinTopo

/-!
# Node 77.2: the normalized exterior chart and the lifts of the future

For a path with `Fut`: `exists_chart` (the exterior of each piece has a normalized chart with a boundary extension),
`exists_inv` (its inverse is continuous) and `Fut.exists_beta` (the future has a continuous lift to the closed disc).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped Real

namespace IGBlueprint.Lib.N77_2Fin

open IGBlueprint IGBlueprint.Lib

/-- The piece up to time `s` with the clock `[0,1]`. -/
def pre (γ : ℝ → ℂ) (s τ : ℝ) : ℂ := if τ ≤ 0 then 0 else γ (s + Real.log τ)

theorem image_pre (γ : ℝ → ℂ) (s : ℝ) : pre γ s '' Icc 0 1 = seg γ s := by
  ext z
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    unfold pre
    split_ifs with h
    · exact Or.inl rfl
    · refine Or.inr ⟨s + Real.log τ, ?_, rfl⟩
      have : Real.log τ ≤ 0 := Real.log_nonpos (by linarith [hτ.1]) hτ.2
      show s + Real.log τ ≤ s; linarith
  · rintro (rfl | ⟨u, hu, rfl⟩)
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [pre]⟩
    · refine ⟨Real.exp (u - s), ⟨(Real.exp_pos _).le, ?_⟩, ?_⟩
      · rw [Real.exp_le_one_iff]; exact sub_nonpos.2 hu
      · unfold pre
        rw [ite_eq_right (not_le.2 (Real.exp_pos _)), Real.log_exp]
        ring_nf

theorem continuous_pre {γ : ℝ → ℂ} (hc : Continuous γ) (h0 : Tendsto γ atBot (𝓝 0)) (s : ℝ) :
    Continuous (pre γ s) := by
  refine continuous_iff_continuousAt.2 fun τ => ?_
  rcases lt_trichotomy τ 0 with h | rfl | h
  · refine continuousAt_const.congr (f := fun _ => (0 : ℂ)) ?_
    filter_upwards [Iio_mem_nhds h] with σ hσ
    exact (ite_eq_left (le_of_lt hσ)).symm
  · have e : pre γ s 0 = 0 := by simp [pre]
    refine continuousAt_iff_continuous_left'_right'.2 ⟨?_, ?_⟩
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      rw [e]; exact (ite_eq_left (le_of_lt hσ)).symm
    · rw [ContinuousWithinAt, e]
      refine (h0.comp (tendsto_atBot_add_const_left _ s Real.tendsto_log_nhdsGT_zero)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      exact (ite_eq_right (not_le.2 hσ)).symm
  · have h1 : ContinuousAt (fun σ => γ (s + Real.log σ)) τ :=
      hc.continuousAt.comp (continuousAt_const.add (Real.continuousAt_log h.ne'))
    refine h1.congr ?_
    filter_upwards [Ioi_mem_nhds h] with σ hσ
    exact (ite_eq_right (not_le.2 hσ)).symm

theorem zero_mem_seg (γ : ℝ → ℂ) (s : ℝ) : (0 : ℂ) ∈ seg γ s := Or.inl rfl

theorem continuum {γ : ℝ → ℂ} (hc : Continuous γ) (h0 : Tendsto γ atBot (𝓝 0)) (hne : ∀ t, γ t ≠ 0) (s : ℝ) :
    IsContinuum (pt '' seg γ s) := by
  have e : pt '' seg γ s = range fun τ : unitInterval => pt (pre γ s τ) := by
    rw [← image_pre, image_image, image_eq_range]
  have hC : Continuous fun τ : unitInterval => pt (pre γ s τ) :=
    pt_cont.comp ((continuous_pre hc h0 s).comp continuous_subtype_val)
  have := N74_1Full.locallyConnectedSpace_unitInterval
  refine ⟨(isCompact_seg hc h0 s).image pt_cont, ?_, ?_, ?_⟩
  · rw [e]; exact isConnected_range hC
  · refine ⟨pt 0, mem_image_of_mem _ (zero_mem_seg _ _), pt (γ s), ⟨_, Or.inr ⟨s, self_mem_Iic, rfl⟩, rfl⟩, fun h => ?_⟩
    exact hne s (OnePoint.coe_injective h).symm
  · rw [e]; exact SphereRiemann.locallyConnectedSpace_of_locConn (N77_3Fin.locConn_range hC)

theorem exists_chart {γ : ℝ → ℂ} (hc : Continuous γ) (h0 : Tendsto γ atBot (𝓝 0)) (hne : ∀ t, γ t ≠ 0) (s : ℝ) :
    ∃ (c : ℝ) (F : SphereMap), reciprocalDisk (seg γ s) c F ∧ ∀ x ∉ closure disc, F x = pole := by
  obtain ⟨h1, h2, h3, h4⟩ := continuum hc h0 hne s
  exact N74_1Norm.exists_reciprocalDisk_of (zero_mem_seg γ s) h1 h2 h3 h4

/-- The inverse of a normalized chart is continuous. -/
theorem exists_inv {K : Set ℂ} (hK : (0 : ℂ) ∈ K) {c : ℝ} {F : SphereMap} (hF : reciprocalDisk K c F) :
    ∃ J : Sph → ℂ, ContinuousOn J (unboundedComp K) ∧
      ∀ y ∈ unboundedComp K, J y ∈ D ∧ F (pt (J y)) = y := by
  set g := N21_3.recipChart F
  have hd : DifferentiableOn ℂ g D := N21_3.differentiableOn_recipChart hF hK
  have hi : InjOn g D := N21_3.injOn_recipChart hF hK
  have hz : ∀ y ∈ unboundedComp K, y ≠ pt 0 := fun y hy h =>
    N21_3.unboundedComp_subset K hy ⟨0, hK, h.symm⟩
  have hval : ∀ y ∈ unboundedComp K, value (invert y) ∈ g '' D ∧ pt (value (invert y)) = invert y := by
    intro y hy
    have h1 : invert (pt (value (invert y))) = y := N21_3.invert_pt_value_invert (hz y hy)
    refine ⟨?_, by rw [← SphereTopology.invert_invert (pt (value (invert y))), h1]⟩
    rw [show g '' D = N21_3.recipDom K from N21_3.image_recipChart hF hK]
    show invert (pt (value (invert y))) ∈ unboundedComp K
    rwa [h1]
  refine ⟨fun y => invFunOn g D (value (invert y)), ?_, fun y hy => ?_⟩
  · have h1 : ContinuousOn (invFunOn g D) (g '' D) := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := hw
      intro V hV
      have e : invFunOn g D (g z) = z := hi.leftInvOn_invFunOn hz
      rw [e] at hV
      obtain ⟨O, hO, hOo, hzO⟩ := _root_.mem_nhds_iff.1 hV
      have h2 := N24_3Fin.isOpen_image (hOo.inter (isOpen_ball : IsOpen (ball (0 : ℂ) 1))) (hd.mono inter_subset_right)
        (hi.mono inter_subset_right)
      refine mem_map.2 (mem_of_superset (mem_nhdsWithin_of_mem_nhds (h2.mem_nhds ⟨z, ⟨hzO, hz⟩, rfl⟩)) ?_)
      rintro _ ⟨v, ⟨hv1, hv2⟩, rfl⟩
      show invFunOn g D (g v) ∈ V
      rw [hi.leftInvOn_invFunOn hv2]
      exact hO hv1
    refine h1.comp ?_ fun y hy => (hval y hy).1
    intro y hy
    have h2 : invert y ≠ pole := by rw [← (hval y hy).2]; exact OnePoint.coe_ne_infty _
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.comp (g := value) ?_ SphereTopology.continuous_invert.continuousAt
    rw [← (hval y hy).2]
    exact N74_1Full.continuousAt_value' _
  · have h1 := invFunOn_mem (hval y hy).1
    have h2 := invFunOn_eq (hval y hy).1
    refine ⟨h1, ?_⟩
    have h3 : F (pt (invFunOn g D (value (invert y)))) ∈ unboundedComp K := hF.1.1.2.2.1.mapsTo ⟨_, h1, rfl⟩
    change value (invert (F (pt (invFunOn g D (value (invert y)))))) = value (invert y) at h2
    show F (pt (invFunOn g D (value (invert y)))) = y
    rw [← N21_3.invert_pt_value_invert (hz _ h3), h2, N21_3.invert_pt_value_invert (hz y hy)]

variable {γ : ℝ → ℂ} (h : Fut γ)
include h

/-- **The lift of the future to a chart with a boundary extension.** -/
theorem Fut.exists_beta {s : ℝ} {f : SphereMap} (hf : Extended f disc (Ex γ s)) {J : Sph → ℂ}
    (hJc : ContinuousOn J (Ex γ s)) (hJ : ∀ y ∈ Ex γ s, J y ∈ D ∧ f (pt (J y)) = y) :
    ∃ β : ℝ → ℂ, ContinuousOn β (Ici s) ∧ ∀ t, s ≤ t → β t ∈ closedBall (0 : ℂ) 1 ∧ f (pt (β t)) = pt (γ t) :=
  exists_lift hf (J := J ∘ pt) (hJc.comp pt_cont.continuousOn fun _ hz => hz) (fun _ hz => hJ _ hz)
    (h.dense s) (h.acc s)

end IGBlueprint.Lib.N77_2Fin
