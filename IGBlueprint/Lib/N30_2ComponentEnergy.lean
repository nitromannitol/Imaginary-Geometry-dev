import IGBlueprint.Lib.N30_2ComponentTest
import IGBlueprint.Lib.N30_2TruncRepresentation

/-! A completed supported energy vector can be restricted to one
surviving component while preserving its actual continuous compact-test
representative on that component and vanishing on the others. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB

namespace IGBlueprint.Lib.N30_2ComponentEnergy

open N30_2ComponentTest N30_2CompletedTruncation N30_2CompletedMultiplier
open N30_2LocalEnergySpace N30_2EnergyTesting N30_2EnergyLocalRep N30_2PlanarSquare
open N30_2BoundaryHilbertSchmidt N30_2WeakEnergy N30_2MultiplierRiesz

/-- A supported energy vector with ordinary continuous representative
has a supported energy representative of its restriction to any
component of an open set containing the smooth approximants. -/
theorem exists_component_energyRep {U : TopologicalSpace.Opens ℂ} (hUne : (U : Set ℂ).Nonempty)
    (hU : ZBAdmissible U) {B W : Set ℂ} (hW : IsOpen W) (hBW : (U : Set ℂ) ∩ B ⊆ W)
    (x : ℂ) (v : supportedEnergy U B) {q : ℂ → ℝ} (hq : ContinuousOn q U) (hr : EnergyRep v.1 q) :
    ∃ w : supportedEnergy U B, EnergyRep w.1 ((connectedComponentIn W x).indicator q) := by
  let C := connectedComponentIn W x
  have hC : IsOpen C := hW.connectedComponentIn
  let S := supportedEnergy U B
  have hS : IsClosed (S : Set (gradClosure U (zeroSpace U))) := Submodule.isClosed_topologicalClosure _
  obtain ⟨f,hf,hlim⟩ := exists_supported_approximation v
  have hfW (n : ℕ) : tsupport (f n).1 ⊆ W := (subset_inter (f n).2.2.2 (hf n)).trans hBW
  let g (n : ℕ) := componentTest hW x (f n) (hfW n)
  let u (n : ℕ) := gradLin U (g n)
  have hg (n : ℕ) : (g n).1 = C.indicator (f n).1 := rfl
  have hu (n : ℕ) : u n ∈ S := gradLin_mem_supported _ ((tsupport_indicator_subset C (f n).1).trans (hf n))
  obtain ⟨c,hc⟩ := (Metric.isBounded_range_of_tendsto _ hlim).exists_norm_le
  have hbound (n : ℕ) : ‖u n‖ ≤ c := (norm_gradLin_componentTest_le hW x (f n) (hfW n)).trans (hc _ (mem_range_self n))
  obtain ⟨w,k,hk,hw⟩ := exists_weak_subseq u hbound
  have hwS : w ∈ S := by
    rw [← hS.submodule_topologicalClosure_eq,← S.orthogonal_orthogonal_eq_closure]
    refine (Sᗮ.mem_orthogonal w).2 (fun a ha => ?_)
    have hzero (n : ℕ) : ⟪u (k n),a⟫ = 0 := (S.mem_orthogonal a).1 ha _ (hu (k n))
    have ht : Tendsto (fun n => ⟪u (k n),a⟫) atTop (𝓝 0) := by simp only [hzero]; exact tendsto_const_nhds
    rw [real_inner_comm]
    exact tendsto_nhds_unique (hw a) ht
  refine ⟨⟨w,hwS⟩,fun φ => ?_⟩
  obtain ⟨χ,hχone⟩ := exists_unit_anchor hUne
  obtain ⟨a,b,l,hl,hbig⟩ := exists_interior_square (χ.hasCompactSupport.isCompact.union φ.hasCompactSupport.isCompact)
  have hχK : tsupport (χ : ℂ → ℝ) ⊆ meshSquare a b l := fun z hz => openSquare_subset_mesh _ _ _ (hbig (Or.inl hz))
  have hφO : tsupport (φ : ℂ → ℝ) ⊆ (U : Set ℂ) ∩ openSquare a b l := fun z hz =>
    ⟨φ.tsupport_subset hz,hbig (Or.inr hz)⟩
  have hφK : tsupport (φ : ℂ → ℝ) ⊆ meshSquare a b l := fun z hz => openSquare_subset_mesh _ _ _ (hφO hz).2
  let ν := volume.restrict (meshSquare a b l)
  let L := localSquareL2 U a b l
  have hφlp : MemLp (C.indicator (φ : ℂ → ℝ)) 2 ν := (test_memLp_square (asEnergyTest φ) a b l).indicator hC.measurableSet
  let t := hφlp.toLp _
  have hstep (n : ℕ) : ⟪testVector φ,u n⟫ = ⟪t,L (gradLin U (f n))⟫ := by
    rw [inner_testVector_square hUne hU hl χ hχK hχone φ hφK]
    change ⟪testSquareLin U a b l (asEnergyTest φ),L (gradLin U (g n))⟫ = _
    dsimp only [L]
    rw [localSquareL2_gradLin hU hl χ hχK hχone,localSquareL2_gradLin hU hl χ hχK hχone,L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(test_memLp_square (asEnergyTest φ) a b l).coeFn_toLp,
      (test_memLp_square (f n) a b l).coeFn_toLp,(test_memLp_square (g n) a b l).coeFn_toLp,hφlp.coeFn_toLp] with z hφ hfz hgz htz
    rw [show testSquareLin U a b l (asEnergyTest φ) z = φ z from hφ,
      show testSquareLin U a b l (f n) z = (f n).1 z from hfz,
      show testSquareLin U a b l (g n) z = (g n).1 z from hgz,show t z = C.indicator (φ : ℂ → ℝ) z from htz,hg]
    simp only [RCLike.inner_apply,conj_trivial]
    by_cases hz : z ∈ C <;> simp [hz,mul_comm]
  have ht : Continuous fun y : Lp ℝ 2 ν => ⟪t,y⟫ := continuous_const.inner continuous_id
  have hstrong : Tendsto (fun n => ⟪t,L (gradLin U (f (k n)))⟫) atTop (𝓝 ⟪t,L v.1⟫) :=
    ht.continuousAt.tendsto.comp (L.continuous.continuousAt.tendsto.comp (hlim.comp hk.tendsto_atTop))
  have hweak : Tendsto (fun n => ⟪testVector φ,u (k n)⟫) atTop (𝓝 ⟪testVector φ,w⟫) := by
    simpa only [real_inner_comm] using hw (testVector φ)
  have hwpair : ⟪testVector φ,w⟫ = ⟪t,L v.1⟫ := tendsto_nhds_unique hweak (hstrong.congr (fun n => (hstep (k n)).symm))
  change ⟪testVector φ,w⟫ = ∫ z, C.indicator q z*φ z
  rw [hwpair,L2.inner_def]
  have hloc := localSquare_ae_of_rep hUne hU hl χ hχK hχone hq hr
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := meshSquare a b l) (f := fun z => C.indicator q z*φ z)
    (fun z hz => by rw [show φ z = 0 from image_eq_zero_of_notMem_tsupport (fun hs => hz (hφK hs)),mul_zero])]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hloc,hφlp.coeFn_toLp] with z hz htz
  rw [show t z = C.indicator (φ : ℂ → ℝ) z from htz]
  simp only [RCLike.inner_apply,conj_trivial]
  by_cases hzero : φ z = 0
  · by_cases hzC : z ∈ C <;> simp [hzC,hzero]
  · have hs : z ∈ tsupport (φ : ℂ → ℝ) := subset_tsupport _ hzero
    rw [show L v.1 z = q z from hz (hφO hs)]
    by_cases hzC : z ∈ C <;> simp [hzC,mul_comm]

end IGBlueprint.Lib.N30_2ComponentEnergy
