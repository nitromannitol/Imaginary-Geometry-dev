import IGBlueprint.Lib.N19_4FinSup

/-!
# Node 19.4: a martingale of finite variation

`riemann`: left Riemann sums of a continuous integrand against an integral. `core`: if the combination
`α ∫ 1/gL - β ∫ 1/gR` has centred increments against a bounded function of the gaps, then `α gR = β gL`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N19_4Fin

open IGBlueprint IGBlueprint.Lib

/-- A bounded increasing function. -/
def sg (x : ℝ) : ℝ := x / (1 + |x|)

theorem sg_cont : Continuous sg :=
  continuous_id.div (continuous_const.add continuous_abs) fun x => by positivity

theorem sg_le (x : ℝ) : |sg x| ≤ 1 := by
  unfold sg
  rw [abs_div, abs_of_pos (show (0 : ℝ) < 1 + |x| by positivity)]
  exact (div_le_one (by positivity)).2 (by linarith)

theorem sg_mul (x : ℝ) : 0 ≤ sg x * x := by
  unfold sg
  rw [div_mul_eq_mul_div]
  exact div_nonneg (mul_self_nonneg x) (by positivity)

theorem sg_mul_zero {x : ℝ} (h : sg x * x = 0) : x = 0 := by
  unfold sg at h
  rcases mul_eq_zero.1 h with h | h
  · exact (div_eq_zero_iff.1 h).resolve_right (by positivity)
  · exact h

/-- The points of the grid. -/
def gp (n i : ℕ) : ℝ := (i : ℝ) / ((n : ℝ) + 1)

theorem gp_mono {n i j : ℕ} (h : i ≤ j) : gp n i ≤ gp n j :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

theorem gp_nonneg (n i : ℕ) : 0 ≤ gp n i := by unfold gp; positivity

theorem gp_zero (n : ℕ) : gp n 0 = 0 := by simp [gp]

theorem gp_last (n : ℕ) : gp n (n + 1) = 1 := by
  unfold gp; push_cast; exact div_self (by positivity)

theorem gp_le_one {n i : ℕ} (h : i ≤ n + 1) : gp n i ≤ 1 := gp_last n ▸ gp_mono h

theorem gp_step (n i : ℕ) : gp n (i + 1) - gp n i = 1 / ((n : ℝ) + 1) := by
  unfold gp; push_cast; ring

/-- The left Riemann sum of `ψ` against the integral of `g`. -/
def rs (ψ g : ℝ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range (n + 1), ψ (gp n i) * ∫ s in gp n i..gp n (i + 1), g s

variable {ψ g : ℝ → ℝ}

theorem piece (hg : IntervalIntegrable g volume 0 1) {n i : ℕ} (hi : i < n + 1) :
    IntervalIntegrable g volume (gp n i) (gp n (i + 1)) := by
  refine hg.mono_set ?_
  rw [uIcc_of_le (gp_mono i.le_succ), uIcc_of_le zero_le_one]
  exact Icc_subset_Icc (gp_nonneg n i) (gp_le_one hi)

theorem sum_piece (hg : IntervalIntegrable g volume 0 1) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), ∫ s in gp n i..gp n (i + 1), g s = ∫ s in (0 : ℝ)..1, g s := by
  rw [intervalIntegral.sum_integral_adjacent_intervals (a := gp n) fun k hk => piece hg hk, gp_zero, gp_last]

theorem rs_le (hψ : ∀ s, |ψ s| ≤ 1) (hg : IntervalIntegrable g volume 0 1) (n : ℕ) :
    |rs ψ g n| ≤ ∫ s in (0 : ℝ)..1, |g s| := by
  rw [← sum_piece hg.abs n]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (hψ _)).trans ?_
  exact intervalIntegral.abs_integral_le_integral_abs (gp_mono i.le_succ)

/-- **Convergence of the left Riemann sums.** -/
theorem riemann (hψ : Continuous ψ) (hg : IntervalIntegrable g volume 0 1) :
    Tendsto (rs ψ g) atTop (𝓝 (∫ s in (0 : ℝ)..1, ψ s * g s)) := by
  have hp : IntervalIntegrable (fun s => ψ s * g s) volume 0 1 := hg.continuousOn_mul hψ.continuousOn
  set A := ∫ s in (0 : ℝ)..1, |g s| with hA
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg zero_le_one fun s _ => abs_nonneg _
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  set ε' := ε / (A + 1) with hε'
  have hε0 : 0 < ε' := by positivity
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ) 1) hψ.continuousOn) ε' hε0
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, fun n hn => ?_⟩
  have hstep : 1 / ((n : ℝ) + 1) < δ :=
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)).trans_lt hN
  rw [Real.dist_eq, ← sum_piece hp n, rs, ← Finset.sum_sub_distrib]
  have h1 : ∀ i ∈ Finset.range (n + 1), |ψ (gp n i) * (∫ s in gp n i..gp n (i + 1), g s) -
      ∫ s in gp n i..gp n (i + 1), ψ s * g s| ≤ ε' * ∫ s in gp n i..gp n (i + 1), |g s| := fun i hi => by
    have hi := Finset.mem_range.1 hi
    have hle := gp_mono (n := n) i.le_succ
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((piece hg hi).const_mul _) (piece hp hi)]
    refine (Real.norm_eq_abs _).symm.le.trans ?_
    refine intervalIntegral.norm_integral_le_of_norm_le hle (ae_of_all _ fun s hs => ?_)
      ((piece hg hi).abs.const_mul _)
    rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have h2 := gp_step n i
    have h3 := gp_le_one (Nat.succ_le_of_lt hi)
    have h4 := gp_nonneg n i
    have h5 := hu _ ⟨h4, hle.trans h3⟩ s ⟨h4.trans hs.1.le, hs.2.trans h3⟩ (by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 hs.1)]
      linarith [hs.2])
    rw [Real.dist_eq] at h5
    exact h5.le
  calc _ ≤ ∑ i ∈ Finset.range (n + 1), ε' * ∫ s in gp n i..gp n (i + 1), |g s| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h1)
    _ = ε' * A := by rw [← Finset.mul_sum, sum_piece hg.abs n]
    _ < ε := by
        rw [hε', div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {K l r α β : ℝ}

/-- The combination of the inverse gaps. -/
def cb (α β : ℝ) (c : Curve) (s : ℝ) : ℝ := α * (gL c s)⁻¹ - β * (gR c s)⁻¹

/-- The bounded test function. -/
def tst (α β : ℝ) (c : Curve) (s : ℝ) : ℝ := sg (α * gR c s - β * gL c s)

theorem tst_cont (c : Curve) : Continuous (tst α β c) :=
  sg_cont.comp ((continuous_const.mul (gR_cont c)).sub (continuous_const.mul (gL_cont c)))

theorem tst_meas (s : ℝ) : Measurable fun c => tst α β c s :=
  sg_cont.measurable.comp (((gR_meas s).const_mul α).sub ((gL_meas s).const_mul β))

/-- The product is not negative where the gaps are open. -/
theorem prod_nonneg {c : Curve} {s : ℝ} (h1 : gL c s ≠ 0) (h2 : gR c s ≠ 0) :
    0 ≤ tst α β c s * cb α β c s ∧ (tst α β c s * cb α β c s = 0 → α * gR c s = β * gL c s) := by
  have p1 := lt_of_le_of_ne (gL_nonneg c s) h1.symm
  have p2 := lt_of_le_of_ne (gR_nonneg c s) h2.symm
  have e : cb α β c s = (α * gR c s - β * gL c s) * (gL c s * gR c s)⁻¹ := by
    unfold cb; field_simp
  have hp : 0 < (gL c s * gR c s)⁻¹ := inv_pos.2 (mul_pos p1 p2)
  rw [tst, e, ← mul_assoc]
  refine ⟨mul_nonneg (sg_mul _) hp.le, fun h => ?_⟩
  exact sub_eq_zero.1 (sg_mul_zero ((mul_eq_zero.1 h).resolve_right hp.ne'))

/-- **Centred increments force the relation between the gaps.** -/
theorem core [IsProbabilityMeasure P] {U : Ω → Curve} (hU : AEMeasurable U P) {B : ℝ≥0 → Ω → ℝ}
    (hok : ∀ᵐ ω ∂P, Ok K l r (U ω) fun t => B t ω)
    (iL1 : Integrable (fun ω => iL (U ω) 1) P) (iR1 : Integrable (fun ω => iR (U ω) 1) P)
    (h : ∀ s t : ℝ≥0, s ≤ t → t ≤ 1 → ∫ ω, tst α β (U ω) s *
      ((α * iL (U ω) t - β * iR (U ω) t) - (α * iL (U ω) s - β * iR (U ω) s)) ∂P = 0) :
    ∀ᵐ ω ∂P, ∀ s ∈ Ioc (0 : ℝ) 1, α * gR (U ω) s = β * gL (U ω) s := by
  set D : Ω → ℝ → ℝ := fun ω t => α * iL (U ω) t - β * iR (U ω) t with hD
  set S : ℕ → Ω → ℝ := fun n ω => ∑ i ∈ Finset.range (n + 1),
    tst α β (U ω) (gp n i) * (D ω (gp n (i + 1)) - D ω (gp n i)) with hS
  set bd : Ω → ℝ := fun ω => |α| * iL (U ω) 1 + |β| * iR (U ω) 1 with hbd
  have hbdi : Integrable bd P := (iL1.const_mul _).add (iR1.const_mul _)
  have hDm : ∀ t, AEMeasurable (fun ω => D ω t) P := fun t =>
    (((iL_meas t).const_mul α).sub ((iR_meas t).const_mul β)).comp_aemeasurable hU
  have hTm : ∀ t, AEMeasurable (fun ω => tst α β (U ω) t) P := fun t => (tst_meas t).comp_aemeasurable hU
  have hcb : ∀ᵐ ω ∂P, IntervalIntegrable (cb α β (U ω)) volume 0 1 ∧
      (∀ n, S n ω = rs (tst α β (U ω)) (cb α β (U ω)) n) ∧ ∫ s in (0 : ℝ)..1, |cb α β (U ω) s| ≤ bd ω := by
    filter_upwards [hok] with ω ho
    have i1 : IntervalIntegrable (fun s => (gL (U ω) s)⁻¹) volume 0 1 := by simpa using ho.intL 1
    have i2 : IntervalIntegrable (fun s => (gR (U ω) s)⁻¹) volume 0 1 := by simpa using ho.intR 1
    have i3 : IntervalIntegrable (cb α β (U ω)) volume 0 1 := (i1.const_mul α).sub (i2.const_mul β)
    refine ⟨i3, fun n => Finset.sum_congr rfl fun i hi => ?_, ?_⟩
    · have hi := Finset.mem_range.1 hi
      have e1 : iL (U ω) (gp n (i + 1)) - iL (U ω) (gp n i) = ∫ s in gp n i..gp n (i + 1), (gL (U ω) s)⁻¹ :=
        ho.iL_sub ⟨gp n i, gp_nonneg n i⟩ ⟨gp n (i + 1), gp_nonneg n (i + 1)⟩
      have e2 : iR (U ω) (gp n (i + 1)) - iR (U ω) (gp n i) = ∫ s in gp n i..gp n (i + 1), (gR (U ω) s)⁻¹ :=
        ho.iR_sub ⟨gp n i, gp_nonneg n i⟩ ⟨gp n (i + 1), gp_nonneg n (i + 1)⟩
      congr 1
      unfold cb
      rw [intervalIntegral.integral_sub ((piece i1 hi).const_mul α) ((piece i2 hi).const_mul β),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← e1, ← e2]
      simp only [hD]; ring
    · have e : bd ω = ∫ s in (0 : ℝ)..1, (|α| * (gL (U ω) s)⁻¹ + |β| * (gR (U ω) s)⁻¹) := by
        rw [intervalIntegral.integral_add (i1.const_mul _) (i2.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        rfl
      rw [e]
      refine intervalIntegral.integral_mono_on zero_le_one i3.abs ((i1.const_mul _).add (i2.const_mul _))
        fun s _ => ?_
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.2 (gL_nonneg _ _)), abs_of_nonneg (inv_nonneg.2 (gR_nonneg _ _))]
  have hT1 : ∀ ω s, |tst α β (U ω) s| ≤ 1 := fun ω s => sg_le _
  have hSm : ∀ n, AEStronglyMeasurable (S n) P := fun n =>
    (Finset.aemeasurable_fun_sum _ fun i _ => (hTm _).mul ((hDm _).sub (hDm _))).aestronglyMeasurable
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => S n ω) atTop (𝓝 (∫ s in (0 : ℝ)..1, tst α β (U ω) s * cb α β (U ω) s)) := by
    filter_upwards [hcb] with ω ⟨h1, h2, _⟩
    simp only [h2]
    exact riemann (tst_cont _) h1
  have hSb : ∀ n, ∀ᵐ ω ∂P, ‖S n ω‖ ≤ bd ω := fun n => by
    filter_upwards [hcb] with ω ⟨h1, h2, h3⟩
    rw [h2, Real.norm_eq_abs]
    exact (rs_le (hT1 ω) h1 n).trans h3
  have hE : ∀ n, ∫ ω, S n ω ∂P = 0 := fun n => by
    have hterm : ∀ i ∈ Finset.range (n + 1), Integrable (fun ω => tst α β (U ω) (gp n i) *
        (D ω (gp n (i + 1)) - D ω (gp n i))) P := fun i hi => by
      refine hbdi.mono' ((hTm _).mul ((hDm _).sub (hDm _))).aestronglyMeasurable ?_
      filter_upwards [hok] with ω ho
      have hi := Finset.mem_range.1 hi
      have m1 : iL (U ω) (gp n i) ≤ iL (U ω) (gp n (i + 1)) :=
        ho.iL_mono (s := ⟨gp n i, gp_nonneg n i⟩) (t := ⟨gp n (i + 1), gp_nonneg n (i + 1)⟩) (gp_mono i.le_succ)
      have m2 : iR (U ω) (gp n i) ≤ iR (U ω) (gp n (i + 1)) :=
        ho.iR_mono (s := ⟨gp n i, gp_nonneg n i⟩) (t := ⟨gp n (i + 1), gp_nonneg n (i + 1)⟩) (gp_mono i.le_succ)
      have m3 : iL (U ω) 0 ≤ iL (U ω) (gp n i) := ho.iL_mono (s := 0) (t := ⟨gp n i, gp_nonneg n i⟩) (gp_nonneg n i)
      have m4 : iR (U ω) 0 ≤ iR (U ω) (gp n i) := ho.iR_mono (s := 0) (t := ⟨gp n i, gp_nonneg n i⟩) (gp_nonneg n i)
      have m5 : iL (U ω) (gp n (i + 1)) ≤ iL (U ω) 1 :=
        ho.iL_mono (s := ⟨gp n (i + 1), gp_nonneg n (i + 1)⟩) (t := 1) (gp_le_one hi)
      have m6 : iR (U ω) (gp n (i + 1)) ≤ iR (U ω) 1 :=
        ho.iR_mono (s := ⟨gp n (i + 1), gp_nonneg n (i + 1)⟩) (t := 1) (gp_le_one hi)
      rw [show iL (U ω) 0 = 0 from intervalIntegral.integral_same] at m3
      rw [show iR (U ω) 0 = 0 from intervalIntegral.integral_same] at m4
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine (mul_le_of_le_one_left (abs_nonneg _) (hT1 _ _)).trans ?_
      have e : D ω (gp n (i + 1)) - D ω (gp n i) = α * (iL (U ω) (gp n (i + 1)) - iL (U ω) (gp n i)) -
          β * (iR (U ω) (gp n (i + 1)) - iR (U ω) (gp n i)) := by simp only [hD]; ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 m1), abs_of_nonneg (sub_nonneg.2 m2)]
      exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
    rw [show (fun ω => S n ω) = fun ω => ∑ i ∈ Finset.range (n + 1), tst α β (U ω) (gp n i) *
        (D ω (gp n (i + 1)) - D ω (gp n i)) from rfl, integral_finsetSum _ hterm]
    exact Finset.sum_eq_zero fun i hi => h ⟨gp n i, gp_nonneg n i⟩ ⟨gp n (i + 1), gp_nonneg n (i + 1)⟩
      (gp_mono i.le_succ) (gp_le_one (Finset.mem_range.1 hi))
  set J : Ω → ℝ := fun ω => ∫ s in (0 : ℝ)..1, tst α β (U ω) s * cb α β (U ω) s with hJ
  have hJ0 : ∫ ω, J ω ∂P = 0 := by
    have h1 := tendsto_integral_of_dominated_convergence bd hSm hbdi hSb hlim
    simp only [hE] at h1
    exact (tendsto_nhds_unique h1 tendsto_const_nhds)
  have hJi : Integrable J P := hbdi.mono' (aestronglyMeasurable_of_tendsto_ae _ hSm hlim) (by
    filter_upwards [hlim, ae_all_iff.2 hSb] with ω h1 h2
    exact le_of_tendsto h1.norm (Eventually.of_forall h2))
  have hpos : ∀ᵐ ω ∂P, 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun s => tst α β (U ω) s * cb α β (U ω) s := by
    filter_upwards [hok] with ω ho
    filter_upwards [ae_restrict_of_ae ho.nzL, ae_restrict_of_ae ho.nzR, ae_restrict_mem measurableSet_Ioc]
      with s h1 h2 h3
    exact (prod_nonneg (h1 h3.1.le) (h2 h3.1.le)).1
  have hJn : 0 ≤ᵐ[P] J := hpos.mono fun ω h1 => by
    show 0 ≤ ∫ s in (0 : ℝ)..1, tst α β (U ω) s * cb α β (U ω) s
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact integral_nonneg_of_ae h1
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hJn hJi).1 hJ0, hok, hpos, hcb] with ω h1 ho h2 ⟨h3, _⟩
  have h4 := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one h2
    (h3.continuousOn_mul (tst_cont _).continuousOn)).1 h1
  have h5 : (fun s => α * gR (U ω) s) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun s => β * gL (U ω) s := by
    filter_upwards [h4, ae_restrict_of_ae ho.nzL, ae_restrict_of_ae ho.nzR, ae_restrict_mem measurableSet_Ioc]
      with s h6 h7 h8 h9
    exact (prod_nonneg (h7 h9.1.le) (h8 h9.1.le)).2 h6
  exact Measure.eqOn_Ioc_of_ae_eq _ h5 (continuous_const.mul (gR_cont _)).continuousOn
    (continuous_const.mul (gL_cont _)).continuousOn

end IGBlueprint.Lib.N19_4Fin
