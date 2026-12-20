import IGBlueprint.Lib.N22_1PlaneCollarRange
import IGBlueprint.Lib.N22_1PlaneCollarApprox
import IGBlueprint.Lib.N22_1CollarTestSplit

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss LQGMetric.MarkovGermVer
open InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- An exterior whole-plane residual orthogonal to the common collar
is orthogonal to every pinned retained test. The actual test may
overlap the collar; split off that observed part. -/
theorem plane_null_retained {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→PlaneField} (hh : IsWholePlaneGFF h P) {Y B : Window}
    (α : PlaneTest) (hα : mass α=1) (hαY : tsupport α⊆points Y)
    (hαB : Disjoint (tsupport α) (points B))
    (w : gradClosure B (zeroSpace B))
    (hw : cmIso hh B w∈(germSpan hh (points Y))ᗮ)
    (φ : PlaneTest) (hφ : tsupport φ∩closure (points B)⊆points Y) :
    ⟪(memLp_pair hh (pinZeroTest α hα φ)).toLp (pairProc h (pinZeroTest α hα φ)),cmIso hh B w⟫=0 := by
  obtain ⟨f,g,hφfg,hfB,_⟩ := split_test_at_collar (U:=⊤) (Y:=Y) (C:=B) le_top φ hφ
  let ψ := testIncl Y ⊤ g
  let f₀ := pinZeroTest α hα f
  let ψ₀ := pinZeroTest α hα ψ
  let φ₀ := pinZeroTest α hα φ
  have hf₀ : EqOn f₀.1 (fun _=>0) (points B) := by
    intro z hz
    change f z-mass f*α z=0
    rw [image_eq_zero_of_notMem_tsupport (fun h=>Set.disjoint_left.1 hfB h hz),
      image_eq_zero_of_notMem_tsupport (fun h=>Set.disjoint_left.1 hαB h hz),mul_zero,sub_zero]
  have hψ₀ : tsupport ψ₀.1⊆points Y := by
    change tsupport (fun z=>ψ z-mass ψ*α z)⊆_
    apply (tsupport_sub _ _).trans
    apply union_subset
    · change tsupport (testIncl Y ⊤ g)⊆_
      rw [coe_testIncl le_top]
      exact g.tsupport_subset
    · exact (tsupport_smul_subset_right (fun _ : ℂ=>mass ψ) (⇑α)).trans hαY
  let E (ξ : TestC0) := (memLp_pair hh ξ).toLp (pairProc h ξ)
  have hmass : mass φ=mass f+mass ψ := by
    rw [hφfg]
    change (∫ z,f z+ψ z)=(∫ z,f z)+∫ z,ψ z
    rw [integral_add (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
      (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport)]
  have hsum : φ₀.1=f₀.1+ψ₀.1 := by
    change φ-mass φ • α=(f-mass f • α)+(ψ-mass ψ • α)
    rw [hmass,hφfg,add_smul]
    change f+ψ-_ = _
    abel
  have hE : E φ₀=E f₀+E ψ₀ := by
    apply Lp.ext
    filter_upwards [(memLp_pair hh φ₀).coeFn_toLp,(memLp_pair hh f₀).coeFn_toLp,
      (memLp_pair hh ψ₀).coeFn_toLp,Lp.coeFn_add (E f₀) (E ψ₀)] with x h1 h2 h3 h4
    change E φ₀ x=(E f₀+E ψ₀) x
    rw [h1,h4]
    change pairProc h φ₀ x=E f₀ x+E ψ₀ x
    rw [h2,h3]
    change h x φ₀.1=h x f₀.1+h x ψ₀.1
    rw [hsum,map_add]
  change ⟪E φ₀,cmIso hh B w⟫=0
  rw [hE,inner_add_left,cmIso_inner_pair_zero hh f₀ hf₀ w]
  have hz := (Submodule.mem_orthogonal _ _).1 hw _ (toLp_mem_germSpan hh ψ₀ hψ₀)
  change ⟪E ψ₀,cmIso hh B w⟫=0 at hz
  rw [hz,add_zero]

end IGBlueprint.Lib.N22_1
