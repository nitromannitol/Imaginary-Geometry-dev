import IGBlueprint.Lib.N30_2EnergyLocalRep
import LQGMetric.Field.StandardBorelRange

/-! The actual energy compact-test functional is continuous on each
fixed compact support. Consequently its countable generating pairings
suffice for simultaneous almost-sure identification of its representative. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace Distributions ENNReal BoundedContinuousFunction
open QuantumZipper QuantumZipper.K3 LQGMetric

namespace IGBlueprint.Lib.N30_2EnergyTestFamily

open N30_2EnergyLocalRep N30_2EnergyTesting N30_2LocalEnergySpace N30_2PlanarSquare
open N30_2BoundaryHilbertSchmidt N30_2MultiplierRiesz

/-- Integration of an integrable density against a bounded continuous
function is a continuous linear functional with the ordinary sup norm. -/
def integralPairingBCF {ν : Measure ℂ} {f : ℂ → ℝ} (hf : Integrable f ν) :
    (BoundedContinuousFunction ℂ ℝ) →L[ℝ] ℝ := by
  have hi (g : BoundedContinuousFunction ℂ ℝ) : Integrable (fun z => f z*g z) ν :=
    hf.mul_bdd g.continuous.aestronglyMeasurable (ae_of_all _ g.norm_coe_le_norm)
  let A : (BoundedContinuousFunction ℂ ℝ) →ₗ[ℝ] ℝ := {
    toFun g := ∫ z, f z*g z ∂ν
    map_add' g h := by
      rw [← integral_add (hi g) (hi h)]
      congr 1
      funext z
      change f z*(g z+h z) = f z*g z+f z*h z
      ring
    map_smul' t g := by
      rw [RingHom.id_apply,smul_eq_mul,← integral_const_mul]
      congr 1
      funext z
      change f z*(t*g z) = t*(f z*g z)
      ring }
  refine A.mkContinuous (∫ z, ‖f z‖ ∂ν) (fun g => ?_)
  change ‖∫ z, f z*g z ∂ν‖ ≤ (∫ z, ‖f z‖ ∂ν)*‖g‖
  calc
    _ ≤ ∫ z, ‖f z*g z‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ z, ‖f z‖*‖g‖ ∂ν := integral_mono (hi g).norm (hf.norm.mul_const _) (fun z => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm z) (norm_nonneg _))
    _ = _ := integral_mul_const _ _

/-- The topology on fixed-compact smooth tests controls the energy
pairing through a containing anchored square. -/
theorem continuous_energyPair_compact {U : TopologicalSpace.Opens ℂ} (hUne : (U : Set ℂ).Nonempty)
    (hU : ZBAdmissible U) {C : Compacts ℂ} (hCU : (C : Set ℂ) ⊆ U)
    (v : gradClosure U (zeroSpace U)) :
    Continuous (fun φ : 𝓓^{⊤}_{C}(ℂ, ℝ) => ⟪testVector (TestFunction.ofSupportedIn hCU φ),v⟫) := by
  obtain ⟨χ,hχone⟩ := exists_unit_anchor hUne
  obtain ⟨a,c,l,hl,hbig⟩ := exists_interior_square (χ.hasCompactSupport.isCompact.union C.isCompact)
  have hχ : tsupport (χ : ℂ → ℝ) ⊆ meshSquare a c l := fun z hz => openSquare_subset_mesh _ _ _ (hbig (Or.inl hz))
  have hC : (C : Set ℂ) ⊆ meshSquare a c l := fun z hz => openSquare_subset_mesh _ _ _ (hbig (Or.inr hz))
  let ν := volume.restrict (meshSquare a c l)
  haveI : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 (N30_2SubsquareL2.meshSquare_measure_ne_top _ _ _)⟩
  let f := localSquareL2 U a c l v
  have hi : Integrable (fun z => f z) ν := (Lp.memLp f).integrable one_le_two
  let A := integralPairingBCF hi
  let incl : 𝓓^{⊤}_{C}(ℂ, ℝ) →L[ℝ] BoundedContinuousFunction ℂ ℝ := ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℝ
  have he : (fun φ : 𝓓^{⊤}_{C}(ℂ, ℝ) => ⟪testVector (TestFunction.ofSupportedIn hCU φ),v⟫) = A ∘ incl := by
    funext φ
    have hs : tsupport ((TestFunction.ofSupportedIn hCU φ : TestOn U) : ℂ → ℝ) ⊆ meshSquare a c l := φ.tsupport_subset.trans hC
    rw [inner_testVector_integral_square hUne hU hl χ hχ hχone _ hs]
    rfl
  rw [he]
  exact A.continuous.comp incl.continuous

/-- If a distribution agrees with an energy vector on the countable
standard Borel generating tests, it agrees on every compact test. -/
theorem energyPair_eq_of_distGen {U : TopologicalSpace.Opens ℂ} (hUne : (U : Set ℂ).Nonempty)
    (hU : ZBAdmissible U) {v : gradClosure U (zeroSpace U)} {T : DistOn U}
    (h : ∀ j : ℕ × ℕ, ⟪testVector (distGen U j),v⟫ = T (distGen U j)) :
    ∀ φ : TestOn U, ⟪testVector φ,v⟫ = T φ := by
  intro φ
  obtain ⟨n,hn⟩ := exists_exhaustK_superset U φ.hasCompactSupport.isCompact φ.tsupport_subset
  let f : 𝓓^{⊤}_{exhaustK U n}(ℂ, ℝ) :=
    ⟨φ,φ.contDiff,fun z hz => image_eq_zero_of_notMem_tsupport (fun h' => hz (hn h'))⟩
  have hf : TestFunction.ofSupportedIn (exhaustK_subset U n) f = φ := by ext z; rfl
  have hc : Continuous (fun g : 𝓓^{⊤}_{exhaustK U n}(ℂ, ℝ) => T (TestFunction.ofSupportedIn (exhaustK_subset U n) g)) :=
    T.continuous.comp (TestFunction.ofSupportedInCLM ℝ (exhaustK_subset U n)).continuous
  have hEq := (denseRange_denseSeqK U n).equalizer (continuous_energyPair_compact hUne hU (exhaustK_subset U n) v) hc
    (funext fun k => h (n,k))
  simpa only [hf] using congrFun hEq f

/-- Countable testing suffices for a continuous actual scalar energy
representative on the domain. -/
theorem energyRep_of_distGen {U : TopologicalSpace.Opens ℂ} (hUne : (U : Set ℂ).Nonempty)
    (hU : ZBAdmissible U) {v : gradClosure U (zeroSpace U)} {q : ℂ → ℝ} (hq : ContinuousOn q U)
    (h : ∀ j : ℕ × ℕ, ⟪testVector (distGen U j),v⟫ = ∫ z, q z*distGen U j z) : EnergyRep v q := by
  have hqL : LocallyIntegrableOn q U := hq.locallyIntegrableOn U.isOpen.measurableSet
  let T := Distribution.ofFun U q volume ⊤
  have hT (φ : TestOn U) : T φ = ∫ z, q z*φ z := by
    rw [show T = Distribution.ofFun U q volume ⊤ from rfl,Distribution.ofFun_apply hqL]
    simp only [smul_eq_mul,mul_comm]
  have hEq : ∀ j, ⟪testVector (distGen U j),v⟫ = T (distGen U j) := fun j => (h j).trans (hT _).symm
  exact fun φ => (energyPair_eq_of_distGen hUne hU hEq φ).trans (hT φ)

end IGBlueprint.Lib.N30_2EnergyTestFamily
