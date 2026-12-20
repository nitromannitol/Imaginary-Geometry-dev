import IGBlueprint.Lib.N22_1PlanePredictorPin
import IGBlueprint.Lib.N22_1PlaneAmbientTransport

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB
open InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N30_2CompletedMultiplier N30_2MultiplierRiesz

/-- A Gaussian residual supported on one side and invisible on the
observed collar is invisible on the entire retained window. The
retained tests may cross the obstacle inside the other side. -/
theorem ambient_collar_null_retained {V A Y : Window} (hV : ZBAdmissible V)
    (hVne : (points V).Nonempty) (hYV : Y≤V) {B : Set ℂ}
    (hA : points A⊆points Y∪(closure B)ᶜ)
    {v : gradClosure V (zeroSpace V)} (hY : v∈collarNull V (points Y))
    (hB : v∈supportedEnergy V B) (φ : PlaneTest) (hφ : tsupport φ⊆points A) :
    ⟪ambientVector V φ,v⟫=0 := by
  let K := tsupport φ∩closure B
  have hK : IsCompact K := φ.hasCompactSupport.isCompact.inter_right isClosed_closure
  have hKY : K⊆points Y := fun z hz=>(hA (hφ hz.1)).resolve_right (not_not_intro hz.2)
  obtain ⟨δ,hδ,hδY⟩ := hK.exists_cthickening_subset_open Y.isOpen hKY
  obtain ⟨χ,hχb,hχ1⟩ := InteractingSLE.Sobolev.exists_cutoff_testOn (D:=Y)
    (hK.cthickening (r:=δ)) hδY
  let ξ : PlaneTest := ⟨fun z=>χ z*φ z,χ.contDiff.mul φ.contDiff,
    φ.hasCompactSupport.mul_left,subset_univ _⟩
  let ζ : PlaneTest := φ-ξ
  have hξ : tsupport ξ⊆points Y := tsupport_mul_subset_left.trans χ.tsupport_subset
  have hζ : Disjoint (tsupport ζ) B := by
    apply Set.disjoint_left.2
    intro z hz hzB
    have hzφ : z∈tsupport φ := by
      have hs : tsupport ζ⊆tsupport φ :=
        (tsupport_sub _ _).trans (union_subset subset_rfl tsupport_mul_subset_right)
      exact hs hz
    have hzK : z∈K := ⟨hzφ,subset_closure hzB⟩
    have hz' : z∈thickening δ K := self_subset_thickening hδ _ hzK
    have hzero : (ζ:ℂ→ℝ)=ᶠ[𝓝 z] 0 := by
      filter_upwards [isOpen_thickening.mem_nhds hz'] with w hw
      change φ w-χ w*φ w=0
      rw [hχ1 (thickening_subset_cthickening _ _ hw)]
      change φ w-1*φ w=0
      ring
    exact (notMem_tsupport_iff_eventuallyEq.2 hzero) hz
  let ξY : Test Y := ⟨ξ,ξ.contDiff,ξ.hasCompactSupport,hξ⟩
  let ξV := testIncl Y V ξY
  have hξe : testIncl V ⊤ ξV=ξ := by
    ext z
    rw [coe_testIncl le_top,coe_testIncl hYV]
    rfl
  have hi : ⟪ambientVector V ξ,v⟫=0 := by
    rw [←hξe,plane_ambientVector_incl hV]
    apply (mem_collarNull.1 hY)
    rw [coe_testIncl hYV]
    exact hξ
  have hj := plane_ambient_inner_supported_zero hV hVne ζ hζ hB
  let L := plane_ambientVectorLin hV hVne
  have he : φ=ξ+ζ := by dsimp [ζ];abel
  change ⟪L φ,v⟫=0
  rw [he,map_add,inner_add_left]
  change ⟪ambientVector V ξ,v⟫+⟪ambientVector V ζ,v⟫=0
  rw [hi,hj,add_zero]

end IGBlueprint.Lib.N22_1
