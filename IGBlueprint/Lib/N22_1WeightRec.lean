import IGBlueprint.Lib.N22_1WeightGap
import IGBlueprint.Lib.N26_1FinShift

/-!
# Node 22.1, finite weights: the levels of the record

At the time `t` stopped at the exit from `V`, let `ℓ` be the conditional mean of the cutoff variable
`h(Lθ)` and `Q > 0` the amount by which its conditional variance is smaller than `E(θ)`
(`ae_gap`). `exists_levels`: the record space is covered, up to a null set, by the measurable sets
`C n` on which `|ℓ| ≤ n + 1` and `Q ≥ 1/(n + 1)`; on `C n` the density of the field tilted by `y θ`
has total mass at most `exp((n+1)|y| - y²/(2(n+1)))`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Weight

open IGBlueprint LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm IGBlueprint.Lib.N22_1Fin

variable {U V O : Window} {m : ℂ → ℝ} {p : Seed}

theorem ae_gap (hU : properData U m) (hV : exitWindow V U) {J : Measure (ExitPair U)}
    (hJ : ExitPrescription p m V J) (h0 : (0 : ℂ) ∈ points O) (θ : zsSub (U : Set ℂ))
    (hθ : ∀ z ∈ points O, θ.1 z = 1) (t : ℝ) :
    ∀ᵐ x ∂J, greenCov (slitU U V t x.1) (cmTestOn θ) (cmTestOn θ) < energy (points U) θ.1 := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 O.isOpen 0 h0
  have hUne : (U : Set ℂ).Nonempty := ⟨0, hU.2.2.1⟩
  filter_upwards [ae_adm hJ] with x hx
  obtain ⟨B, hBe, hB, hBne⟩ := hx.slit hU hV t
  have hsub : (B : Set ℂ) ⊆ (U : Set ℂ) := by rw [hBe]; exact sdiff_subset
  have h1 := gap_pos (A := U) (B := B) (anch_of_adm hU.1.2 hUne) hUne hB hBne hsub
    (hx.pit (cap_le V t x.1)) (by rw [hBe]; exact fun z hz => hz.2) θ hρ fun z hz =>
      hθ z (hball (by rwa [Metric.mem_ball, dist_zero_right]))
  rw [hBe] at h1
  rw [← N26_1Fin.energy_eq_cov hU.1.2 θ]
  exact h1

/-- the density of the tilt by a cutoff function: the mean vanishes -/
theorem dens_eq (hU : properData U m) (θ : zsSub (U : Set ℂ)) (y : ℝ) (T : Fld U) :
    N26_1Fin.dens m θ y T =
      Real.exp (y * T (cmTestOn θ)) * Real.exp (-(y ^ 2 * energy (points U) θ.1 / 2)) := by
  have h0 : ∫ z, m z * cmTestOn θ z = 0 :=
    HarmLoc.integral_mul_cmTest_of_harmonic U.isOpen hU.2.2.2.2 (zsTest θ.2) θ.2.2.2
  unfold N26_1Fin.dens
  rw [h0, ← Real.exp_add]
  congr 1; ring

theorem exists_levels (hU : properData U m) (hV : exitWindow V U) {J : Measure (ExitPair U)}
    (hJ : ExitPrescription p m V J) (h0 : (0 : ℂ) ∈ points O) (θ : zsSub (U : Set ℂ))
    (hθ : ∀ z ∈ points O, θ.1 z = 1) (t : ℝ) :
    ∃ C : ℕ → Set (ℝ × PlaneRay), (∀ n, MeasurableSet (C n)) ∧
      (∀ᵐ x ∂J, ∃ n, capRec V t x.1 ∈ C n) ∧
      ∀ (n : ℕ) (y : ℝ), ∫⁻ x, ENNReal.ofReal ((C n).indicator (fun _ => (1 : ℝ)) (capRec V t x.1) *
          N26_1Fin.dens m θ y x.2) ∂J ≤
        ENNReal.ofReal (Real.exp ((n + 1) * |y| - y ^ 2 / (2 * (n + 1)))) := by
  have hP := hJ.1.1
  have hG := rec_le J V t
  set ψ := cmTestOn θ
  set E := energy (points U) θ.1
  obtain ⟨M, -, hM⟩ := hJ.2.2 _ (exitStop_cap hJ t)
  have hM' : GreenGiven J (Rec J V t) Prod.snd M fun x => slitU U V t x.1 := hM
  obtain ⟨g, hg, hgM⟩ := known_factor (P := J) (F := fun x : ExitPair U => capRec V t x.1)
    (M := M) fun B hB => known_read (hM'.2.1 B hB)
  -- the variance is read from the record
  obtain ⟨_, _, _, hcg⟩ := exists_mean hU hV hJ t
  have hvm := (hcg ψ).vm
  obtain ⟨q, hq, hqv⟩ := known_factor (P := J) (F := fun x : ExitPair U => capRec V t x.1)
    (M := hvm.mk _) fun B hB => (mem_readSigma.1 (hvm.stronglyMeasurable_mk.measurable hB)).2
  have hv : ∀ᵐ x ∂J, greenCov (slitU U V t x.1) ψ ψ = q (capRec V t x.1) := by
    filter_upwards [hvm.ae_eq_mk, hqv] with x h1 h2
    rw [← h2]; exact h1
  have hgap := ae_gap hU hV hJ h0 θ hθ t
  set a : ℝ × PlaneRay → ℝ := fun r => g r ψ
  have ha : Measurable a := (measurable_distOn_apply ψ).comp hg
  refine ⟨fun n => {r | |a r| ≤ n + 1 ∧ 1 / ((n : ℝ) + 1) ≤ E - q r}, fun n => ?_, ?_, fun n y => ?_⟩
  · exact (measurableSet_le ha.abs measurable_const).inter
      (measurableSet_le measurable_const (measurable_const.sub hq))
  · filter_upwards [hv, hgap] with x h1 h2
    rw [h1] at h2
    obtain ⟨n₁, hn₁⟩ := exists_nat_ge |a (capRec V t x.1)|
    obtain ⟨n₂, hn₂⟩ := exists_nat_one_div_lt (sub_pos.2 h2)
    refine ⟨max n₁ n₂, ?_, ?_⟩
    · have : (n₁ : ℝ) ≤ (max n₁ n₂ : ℕ) := by exact_mod_cast le_max_left _ _
      linarith
    · refine le_trans ?_ hn₂.le
      have : (n₂ : ℝ) ≤ (max n₁ n₂ : ℕ) := by exact_mod_cast le_max_right _ _
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · set S : Set (ℝ × PlaneRay) := {r | |a r| ≤ n + 1 ∧ 1 / ((n : ℝ) + 1) ≤ E - q r}
    have hS : MeasurableSet S := (measurableSet_le ha.abs measurable_const).inter
      (measurableSet_le measurable_const (measurable_const.sub hq))
    set I : ExitPair U → ℝ := fun x => S.indicator (fun _ => (1 : ℝ)) (capRec V t x.1)
    have hIm : AEStronglyMeasurable[Rec J V t] I J :=
      aesm_rec hJ t (measurable_const.indicator hS)
    have hI0 : ∀ x, 0 ≤ I x := fun x => indicator_nonneg (fun _ _ => zero_le_one) _
    have hI1 : ∀ x, I x ≤ 1 := fun x =>
      indicator_le_self' (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) _
    set c := Real.exp (-(y ^ 2 * E / 2))
    set X : ExitPair U → ℝ := fun x => Real.exp (y * x.2 ψ)
    have hXi : Integrable X J := N26_1Fin.gff_exp hJ.1 ψ y
    have hIX : Integrable (I * X) J :=
      hXi.bdd_mul (c := 1) (hIm.mono hG) (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (hI0 x)]; exact hI1 x)
    have h1 : J[X | Rec J V t] =ᵐ[J] fun x =>
        Real.exp (y * M x ψ + y ^ 2 * greenCov (slitU U V t x.1) ψ ψ / 2) :=
      N26_1Fin.greenGiven_exp_real hG measurable_snd hU.1.2
        (N26_1Fin.holes_trace (ae_adm hJ) (cap V t)) hM' ψ (N26_1Fin.gff_exp hJ.1 ψ) y
    have h2 : ∫ x, I x * X x ∂J = ∫ x, I x * (J[X | Rec J V t]) x ∂J := by
      rw [← integral_condExp hG (f := fun x => I x * X x)]
      exact integral_congr_ae (condExp_mul_of_aestronglyMeasurable_left hIm hIX hXi)
    have hbound : (∫ x, I x * X x ∂J) * c ≤ Real.exp ((n + 1) * |y| - y ^ 2 / (2 * (n + 1))) := by
      rw [h2, ← integral_mul_const]
      have hconst : ∫ _x : ExitPair U, Real.exp ((n + 1) * |y| - y ^ 2 / (2 * (n + 1))) ∂J =
          Real.exp ((n + 1) * |y| - y ^ 2 / (2 * (n + 1))) := by simp
      rw [← hconst]
      refine integral_mono_of_nonneg ?_ (integrable_const _) ?_
      · filter_upwards [h1] with x hx
        show 0 ≤ I x * (J[X | Rec J V t]) x * c
        rw [hx]
        have := hI0 x
        positivity
      · filter_upwards [h1, hgM, hv] with x hx h3 h4
        show I x * (J[X | Rec J V t]) x * c ≤ _
        rw [hx, h3, h4]
        by_cases hxS : capRec V t x.1 ∈ S
        · obtain ⟨h5, h6⟩ := hxS
          have h7 : I x = 1 := indicator_of_mem (show capRec V t x.1 ∈ S from ⟨h5, h6⟩) _
          rw [h7, one_mul, ← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have h8 : y * a (capRec V t x.1) ≤ (n + 1) * |y| := by
            refine (le_abs_self _).trans ?_
            rw [abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right h5 (abs_nonneg y)
          have h9 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ y ^ 2 / 2 by positivity)
          have e1 : y ^ 2 / 2 * (1 / ((n : ℝ) + 1)) = y ^ 2 / (2 * (n + 1)) := by
            field_simp
          rw [e1] at h9
          have h8' : y * (g (capRec V t x.1)) ψ ≤ (n + 1) * |y| := h8
          linarith
        · have h7 : I x = 0 := indicator_of_notMem hxS _
          rw [h7, zero_mul, zero_mul]
          exact (Real.exp_pos _).le
    have e : ∀ x : ExitPair U, S.indicator (fun _ => (1 : ℝ)) (capRec V t x.1) *
        N26_1Fin.dens m θ y x.2 = I x * X x * c := fun x => by
      rw [dens_eq hU θ y x.2, ← mul_assoc]
    have hi : Integrable (fun x => I x * X x * c) J := hIX.mul_const c
    refine (le_of_eq (lintegral_congr fun x => congrArg ENNReal.ofReal (e x))).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x =>
      mul_nonneg (mul_nonneg (hI0 x) (Real.exp_pos _).le) (Real.exp_pos _).le), integral_mul_const]
    exact ENNReal.ofReal_le_ofReal hbound

end IGBlueprint.Lib.N22_1Weight
