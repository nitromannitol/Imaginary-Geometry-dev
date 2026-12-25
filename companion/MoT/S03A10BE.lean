import IGBlueprint.Lib.N4_1FieldLimit
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N76_1FinTransport
import IGBlueprint.S76WeldingData
import MoT.S03A3
import MoT.S03S2B

/-!
# 3.A10c, part E: a field with a mark is small on small bumps at the mark

`Van p y`: the field `y` tends to zero on the bumps of height one at `p`, uniformly, as their size tends to zero. This is a Borel property of
the field (`meas_van`); it holds for a zero boundary field, by the uniform test estimate 3.A3 (text: "the discarded Gaussian pairings are
`O(2^{-3j/2})`"), and for a locally integrable function (`van_of`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical Distributions

namespace MoT.S03A10B

open MoT.Anc MoT.S03S2 MoT.S03A3 LQGMetric

/-- The field tends to zero on small bumps at `p`. -/
def Van {B : Window} (p : ℂ) (y : Fld B) : Prop :=
  ∀ m : ℕ, ∃ l : ℕ, ∀ (ψ : Test B) (ρ : ℝ), 0 < ρ → ρ ≤ 1 / ((l : ℝ) + 1) → IsBump p ρ 1 ψ → |y ψ| ≤ 1 / ((m : ℝ) + 1)

/-- Countably many bumps decide. -/
theorem bump_seq {B : Window} (p : ℂ) {s : ℝ} (hs : 0 < s) (hB : Metric.closedBall p s ⊆ points B) :
    ∃ d : ℕ → Test B, ∀ (y : Fld B) (c : ℝ), (∀ i, |y (d i)| ≤ c) ↔ ∀ (ψ : Test B) (ρ : ℝ), 0 < ρ → ρ ≤ s → IsBump p ρ 1 ψ → |y ψ| ≤ c := by
  let K : TopologicalSpace.Compacts ℂ := ⟨Metric.closedBall p s, isCompact_closedBall p s⟩
  have hK : (K : Set ℂ) ⊆ (B : Set ℂ) := hB
  let S : Set 𝓓^{⊤}_{K}(ℂ, ℝ) := {ψ | ∃ ρ, 0 < ρ ∧ ρ ≤ s ∧ IsBump p ρ 1 ψ}
  have h1 : SecondCountableTopology 𝓓^{⊤}_{K}(ℂ, ℝ) := secondCountableTopology_testK _
  have h2 : SecondCountableTopology S := TopologicalSpace.Subtype.secondCountableTopology _
  have h0 : IsBump p s 1 (0 : 𝓓^{⊤}_{K}(ℂ, ℝ)) :=
    ⟨fun _ _ => rfl, fun _ => by simp, fun w w' => by
      simp only [FunLike.coe_zero, Pi.zero_apply, sub_self, abs_zero]; positivity⟩
  have hne : Nonempty S := ⟨⟨0, s, hs, le_rfl, h0⟩⟩
  let d : ℕ → S := TopologicalSpace.denseSeq S
  refine ⟨fun i => TestFunction.ofSupportedIn hK (d i).1, fun y c => ⟨fun h ψ ρ hρ hρs hb => ?_, fun h i => ?_⟩⟩
  · have hsupp : tsupport (ψ : ℂ → ℝ) ⊆ K := closure_minimal (fun w hw => by
      by_contra hn
      exact hw (hb.supp w (hρs.trans_lt (by
        have : ¬ dist w p ≤ s := hn
        rw [dist_eq_norm] at this; exact not_le.1 this)))) Metric.isClosed_closedBall
    let x : S := ⟨mkT B ψ hsupp, ρ, hρ, hρs, hb⟩
    have h3 : ∀ x : S, |y (TestFunction.ofSupportedIn hK x.1)| ≤ c := fun x => by
      refine (TopologicalSpace.denseRange_denseSeq S).induction_on
        (p := fun x : S => |y (TestFunction.ofSupportedIn hK x.1)| ≤ c) x ?_ h
      exact isClosed_le (continuous_abs.comp ((map_continuous y).comp
        ((TestFunction.continuous_ofSupportedIn hK).comp continuous_subtype_val))) continuous_const
    have h4 : TestFunction.ofSupportedIn hK x.1 = ψ := by ext z; rfl
    have h5 := h3 x
    rwa [h4] at h5
  · obtain ⟨ρ, hρ, hρs, hb⟩ := (d i).2
    exact h _ ρ hρ hρs hb

theorem meas_van (p : ℂ) {r : ℝ} (hr : 0 < r) : MeasurableSet {y : Fld (ballW p r) | Van p y} := by
  have hl : ∃ l₀ : ℕ, 1 / ((l₀ : ℝ) + 1) < r := exists_nat_one_div_lt hr
  obtain ⟨l₀, hl₀⟩ := hl
  have hB : ∀ l, Metric.closedBall p (1 / (((l₀ + l : ℕ) : ℝ) + 1)) ⊆ points (ballW p r) := fun l =>
    Metric.closedBall_subset_ball ((Nat.one_div_le_one_div (Nat.le_add_right l₀ l)).trans_lt hl₀)
  choose d hd using fun l => bump_seq (B := ballW p r) p (Nat.one_div_pos_of_nat (n := l₀ + l)) (hB l)
  have e : {y : Fld (ballW p r) | Van p y} = ⋂ m : ℕ, ⋃ l : ℕ, ⋂ i : ℕ, {y | |y (d l i)| ≤ 1 / ((m : ℝ) + 1)} := by
    ext y
    simp only [mem_iInter, mem_iUnion, mem_ofPred_eq]
    refine forall_congr' fun m => ⟨fun ⟨l, h⟩ => ⟨l, (hd l y _).2 fun ψ ρ hρ hs hb => ?_⟩, fun ⟨l, h⟩ => ⟨l₀ + l, (hd l y _).1 h⟩⟩
    exact h ψ ρ hρ (hs.trans (Nat.one_div_le_one_div (Nat.le_add_left l l₀))) hb
  rw [e]
  exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun l => MeasurableSet.iInter fun i =>
    measurableSet_le (Lib.N2_3R.measurable_fld_iff.1 measurable_id (d l i)).abs measurable_const

/-- The uniform test estimate, and a locally integrable addition. -/
theorem van_of {p : ℂ} {r : ℝ} (hr : 0 < r) {T : Fld (ballW p r)} (hT : UnifTest (ballW p r) T) {u : ℂ → ℝ}
    (hu : LocallyIntegrableOn u (Metric.ball p r)) : Van p (T + regular (ballW p r) u) := by
  intro m
  obtain ⟨C, hC, hTC⟩ := hT
  let s : ℕ → ℝ := fun l => 1 / ((l : ℝ) + 1)
  have hs : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hs0 : ∀ l, 0 < s l := fun l => Nat.one_div_pos_of_nat
  have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) / 2 := half_pos Nat.one_div_pos_of_nat
  have hint : IntegrableOn u (Metric.closedBall p (r / 2)) :=
    hu.integrableOn_compact_subset (Metric.closedBall_subset_ball (by linarith)) (isCompact_closedBall _ _)
  have hvol : Tendsto (fun l => (volume.restrict (Metric.closedBall p (r / 2))) (Metric.closedBall p (s l))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun l => ENNReal.ofReal (s l) ^ 2 * NNReal.pi) atTop (𝓝 0) := by
      have h2 := ENNReal.Tendsto.mul_const (b := (NNReal.pi : ℝ≥0∞))
        (ENNReal.Tendsto.pow (n := 2) ((ENNReal.continuous_ofReal.tendsto 0).comp hs)) (Or.inr ENNReal.coe_ne_top)
      simpa using h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) fun l => ?_
    rw [← Complex.volume_closedBall]
    exact Measure.restrict_apply_le _ _
  have hI : Tendsto (fun l => ∫ w in Metric.closedBall p (s l), |u w| ∂(volume.restrict (Metric.closedBall p (r / 2)))) atTop (𝓝 0) :=
    hint.abs.tendsto_setIntegral_nhds_zero hvol
  have hC' : Tendsto (fun l => C * 1 * s l ^ (3 / 2 : ℝ)) atTop (𝓝 0) := by
    have h1 := (hs.rpow_const (p := (3 / 2 : ℝ)) (Or.inr (by norm_num))).const_mul (C * 1)
    rwa [Real.zero_rpow (by norm_num), mul_zero] at h1
  obtain ⟨l, h1, h2, h3⟩ := ((hI.eventually (gt_mem_nhds hm)).and ((hC'.eventually (gt_mem_nhds hm)).and
    (hs.eventually (gt_mem_nhds (half_pos hr))))).exists
  refine ⟨l, fun ψ ρ hρ hρl hb => ?_⟩
  have h4 : |T ψ| ≤ C * 1 * s l ^ (3 / 2 : ℝ) := by
    refine (hTC ψ p ρ 1 hρ (Metric.ball_subset_ball (by have : ρ ≤ s l := hρl; linarith)) hb).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hρ.le hρl (by norm_num)) (by linarith)
  have hsub : Metric.closedBall p (s l) ⊆ Metric.closedBall p (r / 2) := Metric.closedBall_subset_closedBall h3.le
  have h5 : |regular (ballW p r) u ψ| ≤ ∫ w in Metric.closedBall p (s l), |u w| ∂(volume.restrict (Metric.closedBall p (r / 2))) := by
    rw [reg_apply hu, Measure.restrict_restrict_of_subset hsub, ← integral_indicator Metric.isClosed_closedBall.measurableSet,
      ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (g := (Metric.closedBall p (s l)).indicator fun w => |u w|)
      ((integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2 (hint.mono_set hsub).abs)
      (ae_of_all _ fun w => ?_)
    by_cases hw : w ∈ Metric.closedBall p (s l)
    · rw [indicator_of_mem hw, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hb.bdd w)
    · rw [indicator_of_notMem hw, hb.supp w (hρl.trans_lt (by
        have : ¬ dist w p ≤ s l := hw
        rw [dist_eq_norm] at this; exact not_le.1 this)), mul_zero, norm_zero]
  rw [add_app]
  have h6 := abs_add_le (T ψ) (regular (ballW p r) u ψ)
  linarith

/-- Almost every marked field is small on small bumps at the marks. -/
theorem van_ae {n : ℕ} {p : Fin n → ℂ} {μ : Measure PlaneField} (hμ : MarkedGFF p μ) :
    ∀ᵐ h ∂μ, ∀ i, ∃ r > 0, Van (p i) (restrictField (ballW (p i) r) h) := by
  refine ae_all_iff.2 fun i => ?_
  obtain ⟨r, hr, Ω, _, P, Z, u, hZ, -, hu, hm, hac⟩ := hμ.2 i
  have h1 : ∀ᵐ ω ∂P, Van (p i) (Z ω + regular (ballW (p i) r) (u ω)) :=
    (uniform_test (U := ballW (p i) r) (Metric.isBounded_ball (x := p i) (r := r)) (gff_iff_zb.1 hZ).2).mono fun ω hω =>
      van_of hr hω (hu ω)
  have h2 := hac.ae_le ((ae_map_iff hm (meas_van (p i) hr)).2 h1)
  exact (ae_of_ae_map (Lib.N2_3R.measurable_restrictField le_top).aemeasurable h2).mono fun h hh => ⟨r, hr, hh⟩

end MoT.S03A10B
