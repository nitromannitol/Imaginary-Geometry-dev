import MoT.S04L3F
import MoT.S04L3G
import MoT.S04L1

/-!
# Node L3: the last zero of Brownian motion with drift (text Lemma 4.1, second part; 06-levels lines 62 to 67)

The proof is not the flux computation of the text. All levels `a` are treated at once: with `L_a` the last visit to `a`, the Markov property at a
fixed time gives `∫ da ∫ dt 1{t < L_a ≤ t + h} … = c_h ∫ dt …` exactly (part C); then `h → 0`, and then the level tends to zero (parts D to F).
The law of the path after the last zero is `S04L1.map_after_lastZero`.

`lemma_4_1_zero` is word for word `MoT.Lev.lemma_4_1_zero` of `LevDrift`. The measurability of the map (which `Measure.map` does not
contain) is `measurable_lastZero`. The symmetry under reversal and sign, which the text uses for the bridge, is `reversal`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real BoundedContinuousFunction

namespace MoT.S04L3

open MoT.Lev MoT.S04L1

/-- The three maps of the statement in the words of the proof. -/
theorem split_eq : (fun x : C(ℝ≥0, ℝ) => ((lastVisit x 0, toC fun u => x (min u (lastVisit x 0))), toC fun u => x (lastVisit x 0 + u))) =
    fun x => (pre 0 x, post 0 x) := by
  funext x
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · ext u; exact toC_apply (by fun_prop) u
  · ext u; dsimp only; rw [toC_apply (by fun_prop)]; simp [post]

theorem measurable_pre0 : Measurable (pre 0) := measurable_pre.comp measurable_prodMk_right

theorem measurable_post0 : Measurable (post 0) := measurable_pst.comp measurable_prodMk_right

theorem map_post {v d : ℝ} (hv : 0 < v) (hd : 0 < d) : (driftLaw v d 0).map (post 0) = condPosLaw v d := by
  rw [← map_after_lastZero hv hd]
  congr 1
  funext x; ext u; simp [post, shiftPath]

/-- The density `d g_t(dt)` of the last zero has total mass one. -/
theorem bridgeLaw_mass {v d : ℝ} (hv : 0 < v) (hd : 0 < d) : IsProbabilityMeasure (bridgeLaw v d) :=
  isProbabilityMeasure_bridgeLaw hv hd

/-- The law of the two parts is the product. -/
theorem map_split {v d : ℝ} (hv : 0 < v) (hd : 0 < d) :
    (driftLaw v d 0).map (fun x => (pre 0 x, post 0 x)) = (bridgeLaw v d).prod (condPosLaw v d) := by
  have := bridgeLaw_mass hv hd
  have hP : IsProbabilityMeasure (condPosLaw v d) := by
    have := measurable_post0
    rw [← map_post hv hd]; infer_instance
  have h1 : ∀ (F : HalfPath →ᵇ ℝ≥0) {A : Set (ℝ≥0 × HalfPath)}, MeasurableSet A →
      ∫⁻ x in pre 0 ⁻¹' A, (F (post 0 x) : ℝ≥0∞) ∂driftLaw v d 0 =
        bridgeLaw v d A * ∫⁻ x, (F (post 0 x) : ℝ≥0∞) ∂driftLaw v d 0 := by
    intro F A hA
    have hF : Measurable fun x => (F (post 0 x) : ℝ≥0∞) := (F.continuous.measurable.comp measurable_post0).coe_nnreal_ennreal
    set J := ∫⁻ x, (F (post 0 x) : ℝ≥0∞) ∂driftLaw v d 0 with hJ
    have hJt : J ≠ ∞ := by
      refine ((lintegral_mono fun x => ENNReal.coe_le_coe.2 (bcf_le F _)).trans_lt ?_).ne
      simp only [lintegral_const, measure_univ, mul_one]; exact ENNReal.coe_lt_top
    have : IsFiniteMeasure ((driftLaw v d 0).withDensity fun x => (F (post 0 x) : ℝ≥0∞)) := isFiniteMeasure_withDensity hJt
    have h2 : ((driftLaw v d 0).withDensity fun x => (F (post 0 x) : ℝ≥0∞)).map (pre 0) = J • bridgeLaw v d := by
      refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun Φ => ?_
      have hΦ : Measurable fun q => (Φ q : ℝ≥0∞) := Φ.continuous.measurable.coe_nnreal_ennreal
      have hΦp : Measurable fun x => (Φ (pre 0 x) : ℝ≥0∞) := hΦ.comp measurable_pre0
      rw [lintegral_map hΦ measurable_pre0, lintegral_withDensity_eq_lintegral_mul _ hF hΦp, lintegral_smul_measure,
        lintegral_bridgeLaw hv hd hΦ, smul_eq_mul, mul_comm J, ← lintegral_split hv hd Φ F]
      exact lintegral_congr fun x => mul_comm (F (post 0 x) : ℝ≥0∞) (Φ (pre 0 x))
    have h3 := congrArg (fun m => m A) h2
    rw [Measure.map_apply measurable_pre0 hA, withDensity_apply _ (measurable_pre0 hA), Measure.smul_apply, smul_eq_mul, mul_comm] at h3
    exact h3
  refine (Measure.prod_eq fun A B hA hB => ?_).symm
  have h4 : ((driftLaw v d 0).restrict (pre 0 ⁻¹' A)).map (post 0) = bridgeLaw v d A • condPosLaw v d := by
    refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun F => ?_
    have hF : Measurable fun x => (F x : ℝ≥0∞) := F.continuous.measurable.coe_nnreal_ennreal
    rw [lintegral_map hF measurable_post0, h1 F hA, lintegral_smul_measure, smul_eq_mul, ← map_post hv hd,
      lintegral_map hF measurable_post0]
  have h5 := congrArg (fun m => m B) h4
  rw [Measure.map_apply measurable_post0 hB, Measure.restrict_apply (measurable_post0 hB), Measure.smul_apply, smul_eq_mul] at h5
  rw [Measure.map_apply (measurable_pre0.prodMk measurable_post0) (hA.prod hB), ← h5]
  congr 1
  ext x; exact and_comm

/-- **Lemma 4.1**, second part (`Lev.lemma_4_1_zero`): for `d > 0`, `√v B + d t` after its last zero is `R^{v,d}`, independent of the
preceding path; this has a random duration of density `d g_t(dt)` and is, given its duration, a Brownian bridge from zero to zero. -/
theorem lemma_4_1_zero {v d : ℝ} (hv : 0 < v) (hd : 0 < d) :
    (∀ᵐ x ∂driftLaw v d 0, BddAbove {t | x t = 0}) ∧
      (driftLaw v d 0).map (fun x : C(ℝ≥0, ℝ) => ((lastVisit x 0, toC fun u => x (min u (lastVisit x 0))), toC fun u => x (lastVisit x 0 + u))) =
        (bridgeLaw v d).prod (condPosLaw v d) := by
  refine ⟨?_, by rw [split_eq]; exact map_split hv hd⟩
  filter_upwards [ae_good' v hd] with x hx using hx.bdd 0

/-- The path up to the last zero, with its duration, has the law `Lev.bridgeLaw`. -/
theorem map_pre {v d : ℝ} (hv : 0 < v) (hd : 0 < d) : (driftLaw v d 0).map (pre 0) = bridgeLaw v d := by
  have hP : IsProbabilityMeasure (condPosLaw v d) := by
    have := measurable_post0
    rw [← map_post hv hd]; infer_instance
  have := bridgeLaw_mass hv hd
  have h := congrArg (fun m => m.map Prod.fst) (map_split hv hd)
  rw [Measure.map_map measurable_fst (measurable_pre0.prodMk measurable_post0), Measure.map_fst_prod, measure_univ, one_smul] at h
  exact h

end MoT.S04L3
