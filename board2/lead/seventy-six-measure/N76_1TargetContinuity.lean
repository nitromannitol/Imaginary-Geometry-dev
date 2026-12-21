import IGBlueprint.Lib.N76_1BumpJets
import IGBlueprint.Lib.N76_1TestContinuity

/-! At positive smoothing widths the actual distribution pairing is
continuous under uniform changes of the image circle and the width.
Uniform derivative convergence follows from compactness and the fixed
probability law of the source parameter. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology Metric TopologicalSpace
open scoped Classical Distributions

namespace IGBlueprint.Lib.N76_1TargetContinuity

open N76_1BumpJets N76_1TargetSmooth N76_1CircleRead N76_1TestContinuity

/-- Joint changes of width and image points give uniform convergence of
every test derivative on a common bounded set. -/
theorem uniform_target_jet {A Z : Type*} [MeasurableSpace Z] {l : Filter A}
    (ν : Measure Z) [IsProbabilityMeasure ν] (M : A→Z→ℂ) (M₀ : Z→ℂ)
    (hM : ∀ a,Measurable (M a)) (hM₀ : Measurable M₀) {s : A→ℝ} {s₀ B R : ℝ}
    (hs₀ : 0 < s₀) (hs : Tendsto s l (𝓝 s₀))
    (hMb : ∀ a,∀ᵐ u∂ν,‖M a u‖≤B) (hM₀b : ∀ᵐ u∂ν,‖M₀ u‖≤B)
    (hclose : ∀ ε : ℝ,0<ε→∀ᶠ a in l,∀ᵐ u∂ν,dist (M a u) (M₀ u)≤ε)
    (n : ℕ) {η : ℝ} (hη : 0<η) :
    ∀ᶠ a in l,∀ z∈closedBall (0:ℂ) R,
      dist (iteratedFDeriv ℝ n (targetKernel (s a) (ν.map (M a))) z)
        (iteratedFDeriv ℝ n (targetKernel s₀ (ν.map M₀)) z)≤η := by
  let J (p : ℝ × ℂ) := iteratedFDeriv ℝ n (scaledBump p.1) p.2
  let S : Set (ℝ × ℂ) := Icc (s₀/2) (s₀+1) ×ˢ closedBall 0 (R+B)
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hcont : ContinuousOn J S := (continuousOn_bumpJet n).mono (fun p hp=>(half_pos hs₀).trans_le hp.1.1)
  obtain ⟨δ,hδ,huc⟩ := Metric.uniformContinuousOn_iff.1 (hS.uniformContinuousOn_of_continuous hcont) η hη
  have hS₀ : s₀∈Ioo (s₀/2) (s₀+1) := ⟨by linarith,by linarith⟩
  have hWidth := hs.eventually (Ioo_mem_nhds hS₀.1 hS₀.2)
  have hWidth' := Metric.tendsto_nhds.1 hs (δ/2) (by positivity)
  filter_upwards [hWidth,hWidth',hclose (δ/2) (by positivity)] with a ha ha' hac
  intro z hz
  have hsa : 0 < s a := (half_pos hs₀).trans ha.1
  have hI (s : ℝ) (hs : 0 < s) (M : Z→ℂ) (hM : Measurable M) :
      Integrable (fun u=>iteratedFDeriv ℝ n (scaledBump s) (z-M u)) ν := by
    have hcont : Continuous (iteratedFDeriv ℝ n (scaledBump s)) :=
      ((scaledBump_smooth s).iteratedFDeriv_right (m:=0) (by simp)).continuous
    obtain ⟨C,hC⟩ := hcont.bounded_above_of_compact_support ((scaledBump_compact hs).iteratedFDeriv n)
    apply Integrable.of_bound ((hcont.comp (continuous_const.sub continuous_id)).stronglyMeasurable.comp_measurable hM).aestronglyMeasurable C
    exact ae_of_all _ (fun u=>hC _)
  rw [target_jet ν (hM a) hsa n z,target_jet ν hM₀ hs₀ n z,dist_eq_norm,
    ←integral_sub (hI _ hsa _ (hM a)) (hI _ hs₀ _ hM₀)]
  have hz0 : ‖z‖≤R := by simpa [mem_closedBall,dist_zero_right] using hz
  have hb : ∀ᵐ u∂ν,‖J (s a,z-M a u)-J (s₀,z-M₀ u)‖≤η := by
    filter_upwards [hMb a,hM₀b,hac] with u hb hb₀ hd
    rw [←dist_eq_norm]
    have hx : (s a,z-M a u)∈S := ⟨⟨ha.1.le,ha.2.le⟩,mem_closedBall.2 (by
      rw [dist_zero_right];exact (norm_sub_le _ _).trans (add_le_add hz0 hb))⟩
    have hy : (s₀,z-M₀ u)∈S := ⟨⟨by linarith,by linarith⟩,mem_closedBall.2 (by
      rw [dist_zero_right];exact (norm_sub_le _ _).trans (add_le_add hz0 hb₀))⟩
    apply (huc _ hx _ hy ?_).le
    rw [Prod.dist_eq]
    refine max_lt_iff.2 ⟨ha'.trans (by linarith),?_⟩
    have he : dist (z-M a u) (z-M₀ u)=dist (M a u) (M₀ u) := by
      rw [dist_eq_norm,dist_eq_norm,show (z-M a u)-(z-M₀ u)=-(M a u-M₀ u) by abel,norm_neg]
    rw [he]
    exact hd.trans_lt (by linarith)
  simpa [J] using norm_integral_le_of_norm_le_const hb

/-- At positive width, every fixed distribution reads the continuous
limit of the actual smoothed tests supported in the common compact. -/
theorem target_pairing_limit {A Z : Type*} [MeasurableSpace Z] {l : Filter A}
    {U : Window} {K : Compacts ℂ} (hK : (K:Set ℂ)⊆U) (g : Fld U)
    (ν : Measure Z) [IsProbabilityMeasure ν] (M : A→Z→ℂ) (M₀ : Z→ℂ)
    (hM : ∀ a,Measurable (M a)) (hM₀ : Measurable M₀) {s : A→ℝ} {s₀ B : ℝ}
    (hs₀ : 0 < s₀) (hs : Tendsto s l (𝓝 s₀))
    (hMb : ∀ a,∀ᵐ u∂ν,‖M a u‖≤B) (hM₀b : ∀ᵐ u∂ν,‖M₀ u‖≤B)
    (hclose : ∀ ε : ℝ,0<ε→∀ᶠ a in l,∀ᵐ u∂ν,dist (M a u) (M₀ u)≤ε)
    {φ : A→𝓓^{⊤}_{K}(ℂ,ℝ)} {ψ : 𝓓^{⊤}_{K}(ℂ,ℝ)}
    (hφ : ∀ a z,φ a z=targetKernel (s a) (ν.map (M a)) z)
    (hψ : ∀ z,ψ z=targetKernel s₀ (ν.map M₀) z) :
    Tendsto (fun a=>g (TestFunction.ofSupportedIn hK (φ a))) l (𝓝 (g (TestFunction.ofSupportedIn hK ψ))) := by
  obtain ⟨R,hR⟩ := K.isCompact.isBounded.subset_closedBall (0:ℂ)
  apply tendsto_pairing_of_uniform_jets hK g
  intro n ε hε
  filter_upwards [uniform_target_jet ν M M₀ hM hM₀ hs₀ hs hMb hM₀b hclose n hε (R:=R)] with a ha
  intro z hz
  rw [show (φ a : ℂ→ℝ)=targetKernel (s a) (ν.map (M a)) from funext (hφ a),
      show (ψ : ℂ→ℝ)=targetKernel s₀ (ν.map M₀) from funext hψ]
  exact ha z (hR hz)

end IGBlueprint.Lib.N76_1TargetContinuity

#print axioms IGBlueprint.Lib.N76_1TargetContinuity.uniform_target_jet
#print axioms IGBlueprint.Lib.N76_1TargetContinuity.target_pairing_limit
