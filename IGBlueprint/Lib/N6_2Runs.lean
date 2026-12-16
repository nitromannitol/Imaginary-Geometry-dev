import IGBlueprint.Lib.BesselAe
import IGBlueprint.Lib.N6_2Assembly
import InteractingSLE.Spec.Sec2.TerminalPath
import InteractingSLE.Spec.Sec4.RepulsionNoncollision

/-!
# Node 6.2: early contacts on every run, by Bessel comparison

For an integrated path whose marks at `0` on the other side carry a nonnegative total weight, the
innermost gap `Z = V_{s,0} - W` of side `s` divided by `√κ` satisfies, up to a small time `T`,
`Z/√κ = -B + ∫ c/(Z/√κ) + ∫ D` with `c = (2 + w.cum s 0)/κ` and a drift `D` bounded above (the marks at
`0` on side `s` move together, `BesselDom.eq_of_flow`; the other marks at `0` push towards side `s`;
the remote marks stay at distance at least half their initial distance). With the deterministic
profile of `BesselDom` the gap lies below the Bessel path driven by `-(B + ∫ theta n)`, whose zeros
come arbitrarily early almost surely (`BesselAe.ae_zero_early_girsanov_ae`).

* `side_le`, `bound_alg`: the drift bound;
* `coincide`, `exists_small`: marks at `0` coincide, remote gaps stay large up to a small time;
* `early_right`: the pathwise comparison;
* `early_of_runs`: on every run, contacts at arbitrarily small times (the input `hrun` of
  `N6_2Assembly.n6_2_of_runs`) when `0 ≤ w.cum s.opp 0`; the left side by reflection.
* `n6_2_of_nonneg`: node 6.2 from `hafter` and `hsw` in that case.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_2Runs

open IGBlueprint

/-! ## Integrability and algebra -/

theorem int_div {g : ℝ → ℝ} {T : ℝ} (hg : IntervalIntegrable (fun s => (g s)⁻¹) volume 0 T)
    (r : ℝ) : IntervalIntegrable (fun s => r / g s) volume 0 T := by
  simpa only [div_eq_mul_inv] using hg.const_mul r

theorem int_two_div {v u : ℝ → ℝ} {T : ℝ}
    (hg : IntervalIntegrable (fun s => (u s - v s)⁻¹) volume 0 T) :
    IntervalIntegrable (fun s => 2 / (v s - u s)) volume 0 T := by
  have e : (fun s => 2 / (v s - u s)) = fun s => (-2) * (u s - v s)⁻¹ := by
    funext s
    rw [show u s - v s = -(v s - u s) by ring, inv_neg, div_eq_mul_inv]
    ring
  rw [e]
  exact hg.const_mul _

theorem int_sum {n : ℕ} {g : Fin n → ℝ → ℝ} {T : ℝ}
    (h : ∀ i, IntervalIntegrable (g i) volume 0 T) :
    IntervalIntegrable (fun s => ∑ i, g i s) volume 0 T := by
  have := IntervalIntegrable.sum Finset.univ fun i _ => h i
  have e : (∑ i ∈ Finset.univ, g i) = fun s => ∑ i, g i s := by
    funext s
    simp [Finset.sum_apply]
  rw [e] at this
  exact this

theorem neg_div_le {ρ y m : ℝ} (hm : 0 < m) (hy : m / 2 ≤ |y|) : -(ρ / y) ≤ 2 * |ρ| / m := by
  have hy0 : 0 < |y| := lt_of_lt_of_le (by linarith) hy
  calc -(ρ / y) ≤ |ρ / y| := neg_le_abs _
    _ = |ρ| / |y| := abs_div _ _
    _ ≤ |ρ| / (m / 2) := div_le_div_of_nonneg_left (abs_nonneg _) (by linarith) hy
    _ = 2 * |ρ| / m := by rw [div_div_eq_mul_div]; ring

/-- The drift of one side at a time where the marks at `0` share the gap `y₀` and every other gap
is at least half the distance of its mark. -/
theorem side_le {n : ℕ} (x ρ y : Fin n → ℝ) (y₀ : ℝ) (h0 : ∀ i, x i = 0 → y i = y₀)
    (h1 : ∀ i, x i ≠ 0 → |x i| / 2 ≤ |y i|) :
    -∑ i, ρ i / y i ≤ -((∑ i ∈ Finset.univ.filter (fun i => x i = 0), ρ i) / y₀) +
      ∑ i, 2 * |ρ i| / |x i| := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => x i = 0)
    (fun i => ρ i / y i), neg_add, Finset.sum_div]
  have e1 : ∑ i ∈ Finset.univ.filter (fun i => x i = 0), ρ i / y i =
      ∑ i ∈ Finset.univ.filter (fun i => x i = 0), ρ i / y₀ :=
    Finset.sum_congr rfl fun i hi => by rw [h0 i (Finset.mem_filter.1 hi).2]
  rw [e1]
  refine add_le_add le_rfl ?_
  calc -∑ i ∈ Finset.univ.filter (fun i => ¬ x i = 0), ρ i / y i
      = ∑ i ∈ Finset.univ.filter (fun i => ¬ x i = 0), -(ρ i / y i) := by
        rw [Finset.sum_neg_distrib]
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i => ¬ x i = 0), 2 * |ρ i| / |x i| :=
        Finset.sum_le_sum fun i hi =>
          neg_div_le (abs_pos.2 (Finset.mem_filter.1 hi).2) (h1 i (Finset.mem_filter.1 hi).2)
    _ ≤ ∑ i, 2 * |ρ i| / |x i| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => by
          positivity

theorem bound_alg {Z r a M n cR cL y0 SL SR ML MR p : ℝ} (hZ : 0 < Z) (hr : 0 < r)
    (hrr : r * r = a) (hM : ML + MR = M) (hn : 2 * M / r ≤ n) (hp : p ≤ -(n / 2))
    (hcL : 0 ≤ cL) (hy0 : 0 ≤ y0) (hLb : -SL ≤ -(cL / y0) + ML)
    (hRb : -SR ≤ -(cR / -Z) + MR) :
    (2 / Z - (SL + SR)) / r + p ≤ (2 + cR) / a / (Z / r) := by
  subst hrr hM
  have hZ' := hZ.ne'
  have hr' := hr.ne'
  have h1 : (2 + cR) / (r * r) / (Z / r) = (2 / Z + cR / Z) / r := by
    field_simp <;> ring
  have h2 : -(cR / -Z) = cR / Z := by rw [div_neg, neg_neg]
  have h3 : 0 ≤ cL / y0 := div_nonneg hcL hy0
  have h4 : (ML + MR) / r ≤ n / 2 := by
    rw [mul_div_assoc] at hn
    linarith
  have h5 : 2 / Z - (SL + SR) ≤ (2 / Z + cR / Z) + (ML + MR) := by linarith
  have h6 := (div_le_div_iff_of_pos_right hr).2 h5
  rw [add_div (2 / Z + cR / Z) (ML + MR) r] at h6
  rw [h1]
  linarith

/-! ## The integrated path near time zero -/

section Path

variable {a : ℝ} {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ}
  {ρR : Fin nR → ℝ} {w : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ} {vR : Fin nR → ℝ≥0 → ℝ}
  {b : ℝ≥0 → ℝ} {ζ : ℝ≥0∞}

theorem lt_of_mem {T : ℝ≥0} (hT : (T : ℝ≥0∞) < ζ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
    ((s.toNNReal : ℝ≥0) : ℝ≥0∞) < ζ :=
  lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs.2)) hT

theorem contOn_Icc {f : ℝ≥0 → ℝ} (hf : ContinuousOn f {t | (t : ℝ≥0∞) < ζ}) {T : ℝ≥0}
    (hT : (T : ℝ≥0∞) < ζ) : ContinuousOn (fun s : ℝ => f s.toNNReal) (Icc 0 T) :=
  hf.comp continuous_real_toNNReal.continuousOn fun _ hs => lt_of_mem hT hs

theorem life_pos (hp : InteractingSLE.IsIntegratedSLEPath a xL xR ρL ρR w vL vR b ζ)
    (hth : ¬ InteractingSLE.ForceWord.ThresholdCondition ρL ρR 0 xL xR) : 0 < ζ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h0, -⟩ := hp
  exact pos_iff_ne_zero.2 fun hz => hth (h0 hz)

/-- Two right marks at `0` coincide up to any time before the lifetime. -/
theorem coincide (hp : InteractingSLE.IsIntegratedSLEPath a xL xR ρL ρR w vL vR b ζ) {T : ℝ≥0}
    (hT : (T : ℝ≥0∞) < ζ) {i j : Fin nR} (hij : i ≤ j) (hi : xR i = 0) (hj : xR j = 0) :
    ∀ t : ℝ≥0, t ≤ T → vR j t = vR i t := by
  obtain ⟨-, -, -, -, -, hvc, -, -, hwv, hmono, -, hiR, -, -, hveq, -, hcol, -⟩ := hp
  have hTt : ∀ t : ℝ≥0, t ≤ T → (t : ℝ≥0∞) < ζ := fun t ht =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 ht) hT
  refine BesselDom.eq_of_flow (x := 0) (W := w) (contOn_Icc (hvc i) hT) (contOn_Icc (hvc j) hT)
    (int_two_div (hiR T hT i)) (int_two_div (hiR T hT j)) ?_ ?_ ?_
    fun t ht => hmono t (hTt t ht) hij
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hcol i)] with s hs hsI
    have hne : w s.toNNReal ≠ vR i s.toNNReal := fun h => hs ⟨hsI.1, lt_of_mem hT hsI, h⟩
    exact sub_pos.2 (lt_of_le_of_ne (hwv _ (lt_of_mem hT hsI) i) hne)
  · intro t ht
    rw [hveq t (hTt t ht) i, hi]
  · intro t ht
    rw [hveq t (hTt t ht) j, hj]

/-- Up to a small time the remote gaps are at least half the distance of their marks. -/
theorem exists_small (hp : InteractingSLE.IsIntegratedSLEPath a xL xR ρL ρR w vL vR b ζ)
    (hζ : 0 < ζ) :
    ∃ T : ℝ≥0, 0 < T ∧ (T : ℝ≥0∞) < ζ ∧ (T : ℝ) ≤ 1 / 2 ∧
      ∀ t : ℝ≥0, t ≤ T → (∀ i, xL i ≠ 0 → |xL i| / 2 ≤ |w t - vL i t|) ∧
        ∀ i, xR i ≠ 0 → |xR i| / 2 ≤ |w t - vR i t| := by
  obtain ⟨hw0, hvL0, hvR0, hwc, hvLc, hvRc, -⟩ := hp
  have hopen : ∀ᶠ t : ℝ≥0 in 𝓝 0, (t : ℝ≥0∞) < ζ :=
    (isOpen_lt ENNReal.continuous_coe continuous_const).mem_nhds (by
      show ((0 : ℝ≥0) : ℝ≥0∞) < ζ
      rw [ENNReal.coe_zero]
      exact hζ)
  have key : ∀ (v : ℝ≥0 → ℝ) (x : ℝ), ContinuousOn v {t | (t : ℝ≥0∞) < ζ} → v 0 = x →
      ∀ᶠ t in 𝓝 (0 : ℝ≥0), x ≠ 0 → |x| / 2 ≤ |w t - v t| := by
    intro v x hv hv0
    by_cases hx : x = 0
    · exact Eventually.of_forall fun _ h => absurd hx h
    · have hc : ContinuousAt (fun t => |w t - v t|) 0 :=
        ((hwc.sub hv).continuousAt
          (show {t : ℝ≥0 | (t : ℝ≥0∞) < ζ} ∈ 𝓝 (0 : ℝ≥0) from hopen)).abs
      have h0 : |w 0 - v 0| = |x| := by rw [hw0, hv0, zero_sub, abs_neg]
      have hlt : |x| / 2 < |w 0 - v 0| := by rw [h0]; linarith [abs_pos.2 hx]
      exact (hc.eventually (lt_mem_nhds hlt)).mono fun t ht _ => ht.le
  have hall : ∀ᶠ t : ℝ≥0 in 𝓝 0, (t : ℝ≥0∞) < ζ ∧
      (∀ i, xL i ≠ 0 → |xL i| / 2 ≤ |w t - vL i t|) ∧
      ∀ i, xR i ≠ 0 → |xR i| / 2 ≤ |w t - vR i t| :=
    hopen.and ((eventually_all.2 fun i => key _ _ (hvLc i) (hvL0 i)).and
      (eventually_all.2 fun i => key _ _ (hvRc i) (hvR0 i)))
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 hall
  have hm : 0 < min (ε / 2) (1 / 2 : ℝ) := lt_min (by linarith) (by norm_num)
  have hd : ∀ t : ℝ≥0, t ≤ (min (ε / 2) (1 / 2 : ℝ)).toNNReal → dist t 0 < ε := fun t ht => by
    have h1 : (t : ℝ) ≤ min (ε / 2) (1 / 2) := by
      have := NNReal.coe_le_coe.2 ht
      rwa [Real.coe_toNNReal _ hm.le] at this
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg t.coe_nonneg]
    linarith [min_le_left (ε / 2) (1 / 2 : ℝ)]
  refine ⟨(min (ε / 2) (1 / 2 : ℝ)).toNNReal, Real.toNNReal_pos.2 hm, (hP (hd _ le_rfl)).1, ?_,
    fun t ht => (hP (hd t ht)).2⟩
  rw [Real.coe_toNNReal _ hm.le]
  exact min_le_right _ _

/-- The drift of the right innermost gap `V_{i₀} - W`. -/
def drift (vL : Fin nL → ℝ≥0 → ℝ) (vR : Fin nR → ℝ≥0 → ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ)
    (w : ℝ≥0 → ℝ) (i₀ : Fin nR) (s : ℝ) : ℝ :=
  2 / (vR i₀ s.toNNReal - w s.toNNReal) -
    ((∑ i, ρL i / (w s.toNNReal - vL i s.toNNReal)) +
      ∑ i, ρR i / (w s.toNNReal - vR i s.toNNReal))

/-- **Pathwise comparison.** If the marks at `0` on the left carry a nonnegative total weight,
the right innermost mark at `0` meets the driver at arbitrarily small positive times, provided
every Bessel path of drift `c` driven by `-(b + ∫ prof n)` vanishes arbitrarily early. -/
theorem early_right (ha : 0 < a)
    (hp : InteractingSLE.IsIntegratedSLEPath a xL xR ρL ρR w vL vR b ζ) (hζ : 0 < ζ)
    (hxL : ∀ i, xL i ≤ 0) (hxR : ∀ i, 0 ≤ xR i) (i₀ : Fin nR) (hi₀ : xR i₀ = 0)
    (hL : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i => xL i = 0), ρL i) {c : ℝ}
    (hc : c = (2 + ∑ i ∈ Finset.univ.filter (fun i => xR i = 0), ρR i) / a) (hc0 : 0 ≤ c)
    (hX : ∀ n : ℕ, ∃ X : ℝ≥0 → ℝ, InteractingSLE.Bessel.IsBesselPath c 0
      (fun t => -(b t + ∫ u in (0 : ℝ)..(t : ℝ), BesselDom.prof (n : ℝ) u.toNNReal)) X ∧
      ∀ δ : ℝ, 0 < δ → ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < δ ∧ X t = 0) :
    ∀ δ : ℝ, 0 < δ → ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < δ ∧ vR i₀ t = w t := by
  obtain ⟨T, hT0, hTζ, hT2, hgap⟩ := exists_small hp hζ
  obtain ⟨-, -, -, hwc, -, hvRc, -, hvLw, hwvR, -, hiL, hiR, hweq, -, hveq, -⟩ := id hp
  have hTt : ∀ t : ℝ≥0, t ≤ T → (t : ℝ≥0∞) < ζ := fun t ht =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 ht) hTζ
  have hr0 : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  -- the marks at `0` move together
  have hcR : ∀ i, xR i = 0 → ∀ t : ℝ≥0, t ≤ T → vR i t = vR i₀ t := fun i hi t ht => by
    rcases le_total i₀ i with h | h
    · exact coincide hp hTζ h hi₀ hi t ht
    · exact (coincide hp hTζ h hi hi₀ t ht).symm
  have hcL : ∀ i j, xL i = 0 → xL j = 0 → ∀ t : ℝ≥0, t ≤ T → vL i t = vL j t :=
    fun i j hi hj t ht => by
      have hr := hp.reflect
      have hi' : (-xL) i = 0 := by rw [Pi.neg_apply, hi, neg_zero]
      have hj' : (-xL) j = 0 := by rw [Pi.neg_apply, hj, neg_zero]
      rcases le_total i j with h | h
      · have := coincide hr hTζ h hi' hj' t ht
        simp only [Pi.neg_apply, neg_inj] at this
        exact this.symm
      · have := coincide hr hTζ h hj' hi' t ht
        simp only [Pi.neg_apply, neg_inj] at this
        exact this
  -- the equation of the gap
  have hfi : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ →
      IntervalIntegrable (drift vL vR ρL ρR w i₀) volume 0 t := fun t ht =>
    (int_two_div (hiR t ht i₀)).sub ((int_sum fun i => int_div (hiL t ht i) (ρL i)).add
      (int_sum fun i => int_div (hiR t ht i) (ρR i)))
  have hZ : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ →
      vR i₀ t - w t = -(Real.sqrt a * b t) + ∫ s in (0 : ℝ)..t, drift vL vR ρL ρR w i₀ s := by
    intro t ht
    have h1 := int_two_div (hiR t ht i₀)
    have h2 := int_sum fun i => int_div (hiL t ht i) (ρL i)
    have h3 := int_sum fun i => int_div (hiR t ht i) (ρR i)
    simp only [drift]
    rw [intervalIntegral.integral_sub h1 (h2.add h3), intervalIntegral.integral_add h2 h3,
      intervalIntegral.integral_finset_sum fun i _ => int_div (hiL t ht i) (ρL i),
      intervalIntegral.integral_finset_sum fun i _ => int_div (hiR t ht i) (ρR i),
      hveq t ht i₀, hweq t ht, hi₀]
    ring
  -- the profile
  obtain ⟨n, hn⟩ := exists_nat_ge
    (2 * ((∑ i, 2 * |ρL i| / |xL i|) + ∑ i, 2 * |ρR i| / |xR i|) / Real.sqrt a)
  obtain ⟨Y, hY, hYz⟩ := hX n
  have hprof : ∀ t : ℝ, IntervalIntegrable (fun u : ℝ => BesselDom.prof (n : ℝ) u.toNNReal)
      volume 0 t := fun t =>
    ((BesselDom.continuous_prof _).comp continuous_real_toNNReal).intervalIntegrable 0 t
  have heq : ∀ t : ℝ≥0, t ≤ T → (vR i₀ t - w t) / Real.sqrt a =
      0 + (-(b t + ∫ u in (0 : ℝ)..(t : ℝ), BesselDom.prof (n : ℝ) u.toNNReal)) +
        ∫ s in (0 : ℝ)..(t : ℝ),
          (drift vL vR ρL ρR w i₀ s / Real.sqrt a + BesselDom.prof (n : ℝ) s.toNNReal) := by
    intro t ht
    rw [intervalIntegral.integral_add ((hfi t (hTt t ht)).div_const _) (hprof t),
      intervalIntegral.integral_div, hZ t (hTt t ht), add_div, neg_div,
      mul_div_cancel_left₀ _ hr0.ne']
    ring
  have hfle : ∀ᵐ s ∂volume, s ∈ Icc (0 : ℝ) T →
      0 < (vR i₀ s.toNNReal - w s.toNNReal) / Real.sqrt a →
      drift vL vR ρL ρR w i₀ s / Real.sqrt a + BesselDom.prof (n : ℝ) s.toNNReal ≤
        c / ((vR i₀ s.toNNReal - w s.toNNReal) / Real.sqrt a) := by
    refine ae_of_all _ fun s hs hpos => ?_
    have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 hs.2
    have hZ0 : 0 < vR i₀ s.toNNReal - w s.toNNReal := (div_pos_iff_of_pos_right hr0).1 hpos
    obtain ⟨hgL, hgR⟩ := hgap _ hsT
    obtain ⟨y0, hy0, hy0eq⟩ : ∃ y0 : ℝ, 0 ≤ y0 ∧
        ∀ i, xL i = 0 → w s.toNNReal - vL i s.toNNReal = y0 := by
      by_cases hex : ∃ j, xL j = 0
      · obtain ⟨j, hj⟩ := hex
        exact ⟨w s.toNNReal - vL j s.toNNReal, sub_nonneg.2 (hvLw _ (hTt _ hsT) j),
          fun i hi => by rw [hcL i j hi hj _ hsT]⟩
      · push_neg at hex
        exact ⟨0, le_rfl, fun i hi => absurd hi (hex i)⟩
    have hLb := side_le xL ρL (fun i => w s.toNNReal - vL i s.toNNReal) y0 hy0eq hgL
    have hRb := side_le xR ρR (fun i => w s.toNNReal - vR i s.toNNReal)
      (-(vR i₀ s.toNNReal - w s.toNNReal)) (fun i hi => by
        show w s.toNNReal - vR i s.toNNReal = -(vR i₀ s.toNNReal - w s.toNNReal)
        rw [hcR i hi _ hsT]
        ring) hgR
    have hprofle : BesselDom.prof (n : ℝ) s.toNNReal ≤ -((n : ℝ) / 2) :=
      BesselDom.prof_le_half (Nat.cast_nonneg n) (by
        rw [Real.coe_toNNReal _ hs.1]
        linarith [hs.2])
    rw [hc]
    exact bound_alg hZ0 hr0 (Real.mul_self_sqrt ha.le) rfl hn hprofle hL hy0 hLb hRb
  have key : ∀ t : ℝ≥0, t ≤ T → Y t = 0 → (vR i₀ t - w t) / Real.sqrt a = 0 :=
    fun t ht hYt => BesselDom.eq_zero_of_local
      (b := fun t => -(b t + ∫ u in (0 : ℝ)..(t : ℝ), BesselDom.prof (n : ℝ) u.toNNReal))
      (G := fun t => (vR i₀ t - w t) / Real.sqrt a)
      (f := fun s => drift vL vR ρL ρR w i₀ s / Real.sqrt a + BesselDom.prof (n : ℝ) s.toNNReal)
      hc0 hY (((contOn_Icc (hvRc i₀) hTζ).sub (contOn_Icc hwc hTζ)).div_const _)
      (((hfi T hTζ).div_const _).add (hprof T)) hfle heq
      (fun t ht => div_nonneg (sub_nonneg.2 (hwvR t (hTt t ht) i₀)) (Real.sqrt_nonneg a)) ht hYt
  intro δ hδ
  obtain ⟨t, ht0, htδ, hYt⟩ := hYz (min δ T) (lt_min hδ (NNReal.coe_pos.2 hT0))
  have htT : t ≤ T := NNReal.coe_le_coe.1 (lt_of_lt_of_le htδ (min_le_right _ _)).le
  have hG : (vR i₀ t - w t) / Real.sqrt a = 0 := key t htT hYt
  refine ⟨t, ht0, lt_of_lt_of_le htδ (min_le_left _ _), ?_⟩
  rcases div_eq_zero_iff.1 hG with h | h
  · linarith
  · exact absurd h hr0.ne'

end Path

/-! ## Runs -/

theorem cum_eq_right (w : Word) :
    w.cum .right 0 = ∑ i ∈ Finset.univ.filter (fun i => w.xR i = 0), w.ρR i := by
  have h : w.cum .right 0 = ∑ i : Fin w.right.length, if |w.xR i| ≤ 0 then w.ρR i else 0 := rfl
  rw [h, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => if_congr abs_nonpos_iff rfl rfl

theorem cum_eq_left (w : Word) :
    w.cum .left 0 = ∑ i ∈ Finset.univ.filter (fun i => w.xL i = 0), w.ρL i := by
  have h : w.cum .left 0 = ∑ i : Fin w.left.length, if |w.xL i| ≤ 0 then w.ρL i else 0 := rfl
  rw [h, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => if_congr abs_nonpos_iff rfl rfl

theorem sum_filter_neg {n : ℕ} (x ρ : Fin n → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i => (-x) i = 0), ρ i =
      ∑ i ∈ Finset.univ.filter (fun i => x i = 0), ρ i := by
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => if_congr (by rw [Pi.neg_apply, neg_eq_zero]) rfl rfl

/-- **Early contacts on every run** when the other side carries a nonnegative weight at `0`. -/
theorem early_of_runs {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready) (s : Side)
    (hs : w.cum s 0 < avoid k) (hother : 0 ≤ w.cum s.opp 0) (e : Experiment)
    (X : e.space → Stage) (hR : Runs k w e.law X) :
    ∀ᵐ ω ∂e.law, ∀ δ : ℝ, 0 < δ → ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < δ ∧
      (X ω).V s 0 t = (X ω).W t := by
  obtain ⟨-, ⟨F, B, hP, hE⟩, -⟩ := hR
  haveI := hP
  have hBm : ∀ r, Measurable (B r) := fun r => (hE.1.2.1 r).mono (F.le r) le_rfl
  have hk0 := hk.1
  obtain ⟨hL2, hR2⟩ := not_or.1 hw.2
  obtain ⟨h0, hx0⟩ := N6_2Core.first_mark_zero hw.1 (N6_2Core.cum_neg hk hs)
  have hav : avoid k = k / 2 - 2 := rfl
  have hcR := cum_eq_right w
  have hcL := cum_eq_left w
  cases s with
  | right =>
    set c := (2 + ∑ i ∈ Finset.univ.filter (fun i => w.xR i = 0), w.ρR i) / k with hcdef
    have hc : 0 < c := div_pos (by linarith [not_le.1 hR2]) hk0
    have hc2 : c < 1 / 2 := by
      rw [hcdef, div_lt_iff₀ hk0]
      have := hs
      rw [hcR, hav] at this
      linarith
    have hX : ∀ n : ℕ, ∀ᵐ ω ∂e.law, ∃ Y : ℝ≥0 → ℝ, InteractingSLE.Bessel.IsBesselPath c 0
        (fun t => -InteractingSLE.Girsanov.girsanovProcess B (BesselDom.theta (n : ℝ)) t ω) Y ∧
        ∀ δ : ℝ, 0 < δ → ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < δ ∧ Y t = 0 :=
      fun n => BesselAe.ae_zero_early_girsanov_ae hE.1 hBm (n : ℝ) hc hc2
    filter_upwards [ae_all_iff.2 hX, hE.2.2.2.2] with ω hXω hp
    exact early_right hk0 hp (life_pos hp hw.2) hw.1.2.1 hw.1.2.2.2 ⟨0, h0⟩ hx0
      (by rw [← hcL]; exact hother) hcdef hc.le hXω
  | left =>
    set c := (2 + ∑ i ∈ Finset.univ.filter (fun i => w.xL i = 0), w.ρL i) / k with hcdef
    have hc : 0 < c := div_pos (by linarith [not_le.1 hL2]) hk0
    have hc2 : c < 1 / 2 := by
      rw [hcdef, div_lt_iff₀ hk0]
      have := hs
      rw [hcL, hav] at this
      linarith
    have hX : ∀ n : ℕ, ∀ᵐ ω ∂e.law, ∃ Y : ℝ≥0 → ℝ, InteractingSLE.Bessel.IsBesselPath c 0
        (fun t => -InteractingSLE.Girsanov.girsanovProcess (-B) (BesselDom.theta (n : ℝ)) t ω) Y ∧
        ∀ δ : ℝ, 0 < δ → ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < δ ∧ Y t = 0 :=
      fun n => BesselAe.ae_zero_early_girsanov_ae hE.reflect.1 (fun r => (hBm r).neg) (n : ℝ)
        hc hc2
    filter_upwards [ae_all_iff.2 hX, hE.2.2.2.2] with ω hXω hp
    have h := early_right hk0 hp.reflect (life_pos hp hw.2)
      (fun i => by rw [Pi.neg_apply]; linarith [hw.1.2.2.2 i])
      (fun i => by rw [Pi.neg_apply]; linarith [hw.1.2.1 i]) ⟨0, h0⟩
      (by rw [Pi.neg_apply, neg_eq_zero]; exact hx0)
      (by rw [sum_filter_neg, ← hcR]; exact hother)
      (by rw [sum_filter_neg]) hc.le hXω
    intro δ hδ
    obtain ⟨t, ht, htδ, he⟩ := h δ hδ
    refine ⟨t, ht, htδ, ?_⟩
    have he' : -(X ω).V .left 0 t = -(X ω).W t := he
    exact neg_inj.1 he'

/-- **Node 6.2 when the other side carries a nonnegative weight at `0`**, from the two remaining
inputs of `N6_2Assembly.n6_2_of_runs`. -/
theorem n6_2_of_nonneg (k : ℝ) (w : Word) (s : Side) (hk : ordinary k) (hw : w.ready)
    (h : w.cum s 0 < avoid k) (hother : 0 ≤ w.cum s.opp 0)
    (hafter : ∀ᵐ a ∂stageLaw k w, ∀ v : ℝ≥0, a.life ≤ (v : ℝ≥0∞) → 0 < v → a.η v ≠ 0)
    (hsw : ∀ᵐ a ∂stageLaw k w, ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < a.life → a.V s 0 t = a.W t →
      ∃ x ∈ s.ray, a.toDrive.swallows x t) :
    ∀ᵐ c ∂chordal k w, ∀ ε : ℝ, 0 < ε →
      ∃ t ∈ Ioo (0 : ℝ) (min 1 ε), c.run t ∈ s.physicalRay :=
  N6_2Assembly.n6_2_of_runs k w s hk hw hafter hsw (early_of_runs hk hw s h hother)

end IGBlueprint.Lib.N6_2Runs
