import IGBlueprint.Lib.N22_1AmbientCommonProjection

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N30_2EnergyDistribution N30_2CompletedMultiplier N30_2MultiplierRiesz

/-- The residual determined by a convergent observed collar predictor
is the actual orthogonal projection to the collar-null subspace. -/
theorem ambient_projection_residual_of_limit {V Y : Window} (hV : ZBAdmissible V)
    (hYV : Y≤V) (φ : PlaneTest) (χ : ℕ→Test Y)
    {v : gradClosure V (zeroSpace V)} (hv : v∈collarNull V (points Y))
    (hLim : Tendsto (fun n=>ambientVector V (testIncl Y ⊤ (χ n))) atTop
      (𝓝 (ambientVector V φ-v))) :
    let T := collarNull V (points Y)
    letI : CompleteSpace ↥T := (isClosed_collarNull V (points Y)).completeSpace_coe
    v=T.starProjection (ambientVector V φ) := by
  intro T
  letI : CompleteSpace ↥T := (isClosed_collarNull V (points Y)).completeSpace_coe
  have hχ (n : ℕ) : ambientVector V (testIncl Y ⊤ (χ n))∈Tᗮ := by
    have he : testIncl Y ⊤ (χ n)=testIncl V ⊤ (testIncl Y V (χ n)) := by
      ext z
      rw [coe_testIncl le_top,coe_testIncl le_top,coe_testIncl hYV]
    rw [he,plane_ambientVector_incl hV]
    apply (Submodule.mem_orthogonal _ _).2
    intro x hx
    rw [real_inner_comm]
    apply (mem_collarNull.1 hx)
    rw [coe_testIncl hYV]
    exact (χ n).tsupport_subset
  have hOrth : ambientVector V φ-v∈Tᗮ :=
    (Submodule.isClosed_orthogonal T).mem_of_tendsto hLim (Eventually.of_forall hχ)
  exact T.eq_starProjection_of_mem_orthogonal' hv hOrth (by abel)

/-- In the common killed projection, the larger residual is supported
on the same open side as the smaller residual. -/
theorem ambient_projection_supported_side {V D A B Y : Window}
    (hV : ZBAdmissible V) (hVne : (points V).Nonempty)
    (hDV : D≤V) (hAne : (points A).Nonempty) (hAD : A≤D) (hYA : Y≤A)
    {C : Set ℂ} (hBA : points V∩points B⊆points A) (hBC : Disjoint (points B) C)
    {ψ θ : ℂ→ℝ} (hψ : smooth ψ) (hθ : smooth θ)
    (hψK : HasCompactSupport (fderiv ℝ ψ)) (hθK : HasCompactSupport (fderiv ℝ θ))
    (hvalψ : ∀ z,|ψ z|≤1) (hvalθ : ∀ z,|θ z|≤1)
    (hψB : tsupport ψ⊆points B) (hθC : tsupport θ⊆C)
    (hcut : tsupport (fun z=>1-ψ z-θ z)⊆points Y)
    (φ : PlaneTest) (hφC : Disjoint (tsupport φ) C)
    (χ : ℕ→Test Y) {v : gradClosure V (zeroSpace V)} (hv : v∈collarNull V (points Y))
    (hLim : Tendsto (fun n=>ambientVector V (testIncl Y ⊤ (χ n))) atTop
      (𝓝 (ambientVector V φ-v))) :
    v∈supportedEnergy V (points B) := by
  let T := collarNull V (points Y)
  let S := collarNull A (points Y) ⊓ supportedEnergy A (points B)
  letI : CompleteSpace ↥T := (isClosed_collarNull V (points Y)).completeSpace_coe
  letI : CompleteSpace ↥S := ((isClosed_collarNull A (points Y)).inter
    (Submodule.isClosed_topologicalClosure _)).completeSpace_coe
  have he : v=T.starProjection (ambientVector V φ) :=
    ambient_projection_residual_of_limit hV (hYA.trans (hAD.trans hDV)) φ χ hv hLim
  have he' : T.starProjection (ambientVector V φ)=inclEnergy (hAD.trans hDV)
        (S.starProjection (ambientVector A φ)) :=
    plane_ambient_collar_residual_transport_of_intersect hV hVne hAne (hAD.trans hDV)
      hBA hYA hBC hψ hθ hψK hθK zero_le_one zero_le_one hvalψ hvalθ hψB hθC hcut φ hφC
  rw [he,he']
  exact inclEnergy_supported_open (hAD.trans hDV) (S.starProjection_apply_mem _).2

end IGBlueprint.Lib.N22_1
