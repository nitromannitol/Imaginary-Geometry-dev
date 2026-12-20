import IGBlueprint.Lib.N22_1CollarProjection
import IGBlueprint.Lib.N22_1EnergyRange
import InteractingSLE.GFF.Markov

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
namespace IGBlueprint.Lib.N22_1
open InteractingSLE.GFF
open N30_2CompletedMultiplier N30_2MultiplierRiesz N30_2EnergyDistribution

/-- Energy vectors invisible on the open observed collar. -/
def collarNull (U : Opens ℂ) (Y : Set ℂ) : Submodule ℝ (gradClosure U (zeroSpace U)) :=
  (Submodule.span ℝ (testVector '' {φ : TestOn U|tsupport φ⊆Y}))ᗮ

theorem mem_collarNull {U : Opens ℂ} {Y : Set ℂ} {v : gradClosure U (zeroSpace U)} :
    v∈collarNull U Y ↔ ∀ φ : TestOn U,tsupport φ⊆Y → ⟪testVector φ,v⟫=0 := by
  unfold collarNull
  constructor
  · intro h φ hφ
    exact (Submodule.mem_orthogonal _ _).1 h _ (Submodule.subset_span ⟨φ,hφ,rfl⟩)
  · intro h
    apply (Submodule.mem_orthogonal _ _).2
    intro u hu
    have he : Submodule.span ℝ (testVector '' {φ : TestOn U|tsupport φ⊆Y})≤(ℝ ∙ v)ᗮ := by
      apply Submodule.span_le.2
      rintro _ ⟨φ,hφ,rfl⟩
      exact (Submodule.mem_orthogonal_singleton_iff_inner_left).2 (h φ hφ)
    exact (Submodule.mem_orthogonal_singleton_iff_inner_left).1 (he hu)

theorem isClosed_collarNull (U : Opens ℂ) (Y : Set ℂ) : IsClosed (↑(collarNull U Y) : Set (gradClosure U (zeroSpace U))) := Submodule.isClosed_orthogonal _

def localTest {U A : Opens ℂ} (φ : TestOn U) (hφ : tsupport φ⊆(A:Set ℂ)) : TestOn A :=
  ⟨φ,φ.contDiff,φ.hasCompactSupport,hφ⟩

theorem inner_inclEnergy_local {U A : Opens ℂ} (hUne : (U:Set ℂ).Nonempty) (hU : ZBAdmissible U)
    (hAne : (A:Set ℂ).Nonempty) (hAU : A≤U) (φ : TestOn U) (hφ : tsupport φ⊆(A:Set ℂ))
    (v : gradClosure A (zeroSpace A)) :
    ⟪testVector φ,inclEnergy hAU v⟫=⟪testVector (localTest φ hφ),v⟫ := by
  refine (denseRange_gradLin A).induction_on v ?_ (fun f=>?_)
  · exact isClosed_eq (continuous_const.inner (inclEnergy hAU).continuous) (continuous_const.inner continuous_id)
  · rw [inclEnergy_gradLin]
    change ⟪zbRiesz U φ,gradFeat U (inclEnergyTest hAU f).1⟫=⟪zbRiesz A (localTest φ hφ),gradFeat A f.1⟫
    rw [inner_zbRiesz_gradFeat hU (exists_pos_energy_zeroSpace_m7d U.isOpen hUne) φ (inclEnergyTest hAU f).2,
      inner_zbRiesz_gradFeat (zbAdmissible_mono hAU hU) (exists_pos_energy_zeroSpace_m7d A.isOpen hAne) (localTest φ hφ) f.2]
    rfl

/-- The local side projection under conditioning on a collar can be
computed in any common larger interior domain containing that side and
the observed collar. It is independent of the ambient outer boundary. -/
theorem collar_residual_transport {U A : Opens ℂ} (hUne : (U:Set ℂ).Nonempty) (hU : ZBAdmissible U)
    (hAne : (A:Set ℂ).Nonempty) (hAU : A≤U) {B C Y : Set ℂ}
    (hBA : B⊆(A:Set ℂ)) (hYA : Y⊆(A:Set ℂ)) (hBC : Disjoint B C)
    {ψ θ : ℂ→ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hθ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ)
    (hψK : HasCompactSupport (fderiv ℝ ψ)) (hθK : HasCompactSupport (fderiv ℝ θ))
    {P Q : ℝ} (hP : 0≤P) (hQ : 0≤Q) (hvalψ : ∀ z,|ψ z|≤P) (hvalθ : ∀ z,|θ z|≤Q)
    (hψB : tsupport ψ⊆B) (hθC : tsupport θ⊆C) (hcut : tsupport (fun z=>1-ψ z-θ z)⊆Y)
    (φ : TestOn U) (hφ : tsupport φ⊆(A:Set ℂ)) (hφC : Disjoint (tsupport φ) C) :
    let S := collarNull A Y ⊓ supportedEnergy A B
    let T := collarNull U Y
    letI : CompleteSpace ↥S := (isClosed_collarNull A Y |>.inter (Submodule.isClosed_topologicalClosure _)).completeSpace_coe
    letI : CompleteSpace ↥T := (isClosed_collarNull U Y).completeSpace_coe
    T.starProjection (testVector φ)=inclEnergy hAU (S.starProjection (testVector (localTest φ hφ))) := by
  intro S T
  letI : CompleteSpace ↥S := (isClosed_collarNull A Y |>.inter (Submodule.isClosed_topologicalClosure _)).completeSpace_coe
  letI : CompleteSpace ↥T := (isClosed_collarNull U Y).completeSpace_coe
  have hSA (v : gradClosure A (zeroSpace A)) : v∈supportedEnergy A B ↔ inclEnergy hAU v∈supportedEnergy U B := by
    let R (W : Opens ℂ) := ((zsSub ((W:Set ℂ)∩B)).comap (zsSub W).subtype).map (gradLin W)
    have hRA : (inclEnergy hAU).toLinearMap '' (R A:Set _)=R U := by
      ext w
      constructor
      · rintro ⟨v,⟨f,hf,rfl⟩,rfl⟩
        change f.1∈zeroSpace ((A:Set ℂ)∩B) at hf
        refine ⟨inclEnergyTest hAU f,?_,(inclEnergy_gradLin hAU f).symm⟩
        exact ⟨hf.1,hf.2.1,hf.2.2.trans (inter_subset_inter_left _ hAU)⟩
      · rintro ⟨f,hf,rfl⟩
        change f.1∈zeroSpace ((U:Set ℂ)∩B) at hf
        let g : zsSub A := ⟨f.1,hf.1,hf.2.1,hf.2.2.trans (inter_subset_right.trans hBA)⟩
        refine ⟨gradLin A g,⟨g,?_,rfl⟩,?_⟩
        · exact ⟨hf.1,hf.2.1,hf.2.2.trans (by intro z hz;exact ⟨hBA hz.2,hz.2⟩)⟩
        · rw [LinearIsometry.coe_toLinearMap,inclEnergy_gradLin];rfl
    change v∈closure (R A:Set _) ↔ inclEnergy hAU v∈closure (R U:Set _)
    rw [←hRA]
    change v∈closure (R A:Set _) ↔ inclEnergy hAU v∈closure (Set.image (⇑(inclEnergy hAU)) (R A:Set _))
    rw [(inclEnergy hAU).isometry.isClosedEmbedding.closure_image_eq]
    exact ⟨fun hv=>⟨v,hv,rfl⟩,fun ⟨w,hw,he⟩=>(inclEnergy hAU).injective he ▸ hw⟩
  have hNull (v : gradClosure A (zeroSpace A)) : v∈collarNull A Y ↔ inclEnergy hAU v∈collarNull U Y := by
    rw [mem_collarNull,mem_collarNull]
    constructor
    · intro h φ hφ
      rw [inner_inclEnergy_local hUne hU hAne hAU φ (hφ.trans hYA)]
      exact h _ hφ
    · intro h φ hφ
      let χ : TestOn U := ⟨φ,φ.contDiff,φ.hasCompactSupport,φ.tsupport_subset.trans hAU⟩
      have hχ := h χ hφ
      rw [inner_inclEnergy_local hUne hU hAne hAU χ φ.tsupport_subset] at hχ
      exact hχ
  refine projection_transport (inclEnergy hAU) S T (fun x=>inner_inclEnergy_local hUne hU hAne hAU φ hφ x) ?_ ?_
  · intro x hx
    exact (hNull x).1 hx.1
  · intro y hy
    obtain ⟨v₁,hv₁,v₂,hv₂,he,hEyes⟩ := energy_split_of_collar hUne hU hψ hθ hψK hθK hP hQ hvalψ hvalθ hψB hθC hcut ((mem_collarNull).1 hy)
    have hr : v₁∈LinearMap.range (inclEnergy hAU).toLinearMap := by
      rw [←supportedEnergy_eq_range hAU]
      exact Submodule.topologicalClosure_mono (by rintro _ ⟨f,hf,rfl⟩;exact ⟨f,⟨hf.1,hf.2.1,hf.2.2.trans (inter_subset_inter_right _ hBA)⟩,rfl⟩) hv₁
    obtain ⟨x,rfl⟩ := hr
    have hx : x∈S := ⟨(hNull x).2 ((mem_collarNull).2 fun χ hχ=>(hEyes χ hχ).1),(hSA x).2 hv₁⟩
    refine ⟨x,hx,v₂,he,testVector_inner_supported_zero hUne hU φ hφC hv₂,?_⟩
    intro w
    exact (Submodule.mem_orthogonal' _ _).1 (supportedEnergy_orthogonal hBC ((hSA w.1).1 w.2.2)) v₂ hv₂

end IGBlueprint.Lib.N22_1
