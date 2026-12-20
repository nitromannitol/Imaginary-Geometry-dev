import IGBlueprint.Lib.N29_4JointRead
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.OpenMapping

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

/-- A finite clock integral of the surviving Loewner vector field is
holomorphic on the entire surviving domain. -/
theorem surviving_integral_holomorphic {a : HalfPath} (ha : a.valid) {W : ℝ≥0 → ℝ} (hW : Continuous W)
    (T : ℝ≥0) (ν : Measure ℝ≥0) [IsFiniteMeasure ν] :
    DifferentiableOn ℂ (fun z => ∫ u, (a.g (min u T) z-(W (min u T) : ℂ))⁻¹ ∂ν) (a.exterior T) := by
  let F := fun z u => (a.g (min u T) z-(W (min u T) : ℂ))⁻¹
  let G := fun z u => -(deriv (a.g (min u T)) z)/(a.g (min u T) z-(W (min u T) : ℂ))^2
  let X := a.exterior T
  have hX : IsOpen X := exterior_open ha T
  have hI : IsCompact (Iic T) := by
    convert (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)) using 1
    ext u; simp
  have hn (z : ℂ) (hz : z ∈ X) (u : ℝ≥0) : a.g (min u T) z-(W (min u T) : ℂ) ≠ 0 := by
    have hs := exterior_antitone ha (min_le_right u T) hz
    rw [exterior_eq_fill ha] at hs
    have hi := (actual_mapOut ha (min u T)).1.2.mapsTo hs
    intro he
    have h := congrArg im he
    simp [sub_im] at h
    exact (ne_of_gt (show 0 < (a.g (min u T) z).im from hi)) h
  have hJ (z : ℂ) (hz : z ∈ X) :
      Continuous (F z) ∧ Continuous (G z) := by
    let p : ℝ≥0 → Iic T × X := fun u => (⟨min u T,mem_Iic.2 (min_le_right _ _)⟩,⟨z,hz⟩)
    have hp : Continuous p := ((continuous_id.min continuous_const).subtype_mk _).prodMk continuous_const
    have hg := (actual_joint_read ha T).1.comp hp
    have hd := (actual_joint_read ha T).2.comp hp
    have hh : Continuous (fun u => a.g (min u T) z-(W (min u T) : ℂ)) :=
      hg.sub (continuous_ofReal.comp (hW.comp (continuous_id.min continuous_const)))
    exact ⟨hh.inv₀ (hn z hz),hd.neg.div (hh.pow 2) (fun u => pow_ne_zero _ (hn z hz u))⟩
  have hD (z : ℂ) (hz : z ∈ X) (u : ℝ≥0) : HasDerivAt (fun v => F v u) (G z u) z := by
    have hs := exterior_antitone ha (min_le_right u T) hz
    have hd : DifferentiableOn ℂ (a.g (min u T)) (a.exterior (min u T)) := by
      rw [exterior_eq_fill ha]; exact (actual_mapOut ha _).1.1
    exact ((hd.differentiableAt ((exterior_open ha _).mem_nhds hs)).hasDerivAt.sub_const _).inv (hn z hz u)
  have hbound (z : ℂ) (hz : z ∈ X) : ∃ δ > 0, ∃ K : ℝ, ∀ v ∈ ball z δ, ∀ u, ‖G v u‖ ≤ K := by
    obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.1 hX z hz
    have hc : closedBall z (δ/2) ⊆ X := (closedBall_subset_ball (by linarith)).trans hball
    let K := Iic T ×ˢ closedBall z (δ/2)
    have hK : IsCompact K := hI.prod (isCompact_closedBall z (δ/2))
    let p : K → Iic T × X := fun x => (⟨x.1.1,x.2.1⟩,⟨x.1.2,hc x.2.2⟩)
    have hp : Continuous p := (continuous_fst.comp continuous_subtype_val).subtype_mk _ |>.prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    have hg := (actual_joint_read ha T).1.comp hp
    have hd := (actual_joint_read ha T).2.comp hp
    have hw : Continuous (fun x : K => (W x.1.1 : ℂ)) :=
      continuous_ofReal.comp (hW.comp (continuous_fst.comp continuous_subtype_val))
    have hh : Continuous (fun x : K => a.g x.1.1 x.1.2-(W x.1.1 : ℂ)) := hg.sub hw
    have hn' (x : K) : a.g x.1.1 x.1.2-(W x.1.1 : ℂ) ≠ 0 := by
      have he := hn x.1.2 (hc x.2.2) x.1.1
      rwa [min_eq_left (mem_Iic.1 x.2.1)] at he
    have hfin : Continuous (fun x : K => -(deriv (a.g x.1.1) x.1.2)/(a.g x.1.1 x.1.2-(W x.1.1 : ℂ))^2) :=
      hd.neg.div (hh.pow 2) (fun x => pow_ne_zero _ (hn' x))
    haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hfin.continuousOn
    refine ⟨δ/2,by positivity,B,fun v hv u => ?_⟩
    exact hB ⟨(min u T,v),⟨mem_Iic.2 (min_le_right _ _),ball_subset_closedBall hv⟩⟩ (mem_univ _)
  intro z hz
  obtain ⟨δ,hδ,B,hB⟩ := hbound z hz
  have hFint : Integrable (F z) ν := by
    obtain ⟨K,hK⟩ := hI.exists_bound_of_continuousOn (hJ z hz).1.continuousOn
    refine Integrable.mono' (integrable_const K) (hJ z hz).1.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    have h := hK (min u T) (mem_Iic.2 (min_le_right _ _))
    simpa [F,min_assoc] using h
  have hmeas : ∀ᶠ v in 𝓝 z, AEStronglyMeasurable (F v) ν := by
    filter_upwards [hX.mem_nhds hz] with v hv
    exact (hJ v hv).1.aestronglyMeasurable
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (inter_mem (ball_mem_nhds z hδ) (hX.mem_nhds hz)) hmeas hFint (hJ z hz).2.aestronglyMeasurable
    (ae_of_all ν fun u v hv => hB v hv.1 u) (integrable_const B)
    (ae_of_all ν fun u v hv => hD v hv.2 u)
  exact h.2.differentiableAt.differentiableWithinAt

end IGBlueprint.Lib.N29_4
