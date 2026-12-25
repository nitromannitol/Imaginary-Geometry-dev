import IGBlueprint.Lib.PrintedP1TailDrop
import IGBlueprint.Lib.N26_1FinRecover
import LQGMetric.Papers.GM.S2.SpatialIndepMV

/-!
# Mean values, agreement of grounded means and sums over a lattice

The mean value of a harmonic function against a radial bump, the equality of two grounded means on test
functions off the trace, and a bound of the square integral by sums over finer and finer lattices.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric QuantumZipper QuantumZipper.K3 LQGMetric
open scoped Real ContDiff ENNReal

namespace IGBlueprint.PrintedIV.Tail

/-- The mean of a harmonic function against a radial bump is its value at the centre. -/
lemma integral_mul_ringBump {g : ℂ → ℝ} {V : Set ℂ} (hV : IsOpen V) (hg : IGBlueprint.Harmonic V g)
    {z : ℂ} {r : ℝ} (hr : 0 < r) (h : closedBall z r ⊆ V) :
    ∫ x, g x * ringBump z r x = g z := by
  have key := LQGMetric.GM.integral_mul_radial_of_harmonic hV hg h (ψ := ringBump 0 r)
    (contDiff_ringBump 0 r).continuous
    (fun y hy => ringBump_far hr (by simpa using hy.le))
    (fun a y => by simp [ringBump])
  rw [integral_ringBump 0 hr, mul_one] at key
  rw [← key, ← integral_add_left_eq_self (fun x => g x * ringBump z r x) z]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [ringBump]

/-- Two grounded means of the same stopped path agree on test functions off the trace. -/
lemma grounded_agree {U : Window} {p : Seed} {m : ℂ → ℝ} {e : PlaneRay} {s : ℝ}
    (hK : IsCompact (e.trace s)) (hKU : e.trace s ⊆ points U) {M M' : Fld U}
    (h : e.grounded p m s M) (h' : e.grounded p m s M') (φ : Test U)
    (hφ : tsupport φ ⊆ points U \ e.trace s) : M φ = M' φ := by
  obtain ⟨ψ, hψ⟩ := IGBlueprint.Lib.N26_1Fin.exists_plateau hK hKU
  rw [h.2 ψ hψ φ hφ, h'.2 ψ hψ φ hφ]

/-- The point of the lattice of mesh `1 / (N + 1)` with the indices `a`. -/
def latticePoint (N : ℕ) (a : ℤ × ℤ) : ℂ := ⟨a.1 / ((N : ℝ) + 1), a.2 / ((N : ℝ) + 1)⟩

/-- The indices of the lattice points in a ball. -/
def latticeBall (c : ℂ) (ρ : ℝ) (N : ℕ) : Finset (ℤ × ℤ) :=
  open scoped Classical in
  ((Finset.Icc ⌈((N : ℝ) + 1) * (c.re - ρ)⌉ ⌊((N : ℝ) + 1) * (c.re + ρ)⌋) ×ˢ
    (Finset.Icc ⌈((N : ℝ) + 1) * (c.im - ρ)⌉ ⌊((N : ℝ) + 1) * (c.im + ρ)⌋)).filter
      fun a => latticePoint N a ∈ ball c ρ

lemma latticePoint_mem {c : ℂ} {ρ : ℝ} {N : ℕ} {a : ℤ × ℤ} (h : a ∈ latticeBall c ρ N) :
    latticePoint N a ∈ ball c ρ := by
  classical
  exact (Finset.mem_filter.1 h).2

lemma card_latticeBall (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) :
    ((latticeBall c ρ N).card : ℝ) ≤ ((2 * ρ + 1) * ((N : ℝ) + 1)) ^ 2 := by
  classical
  have h1 : ∀ x : ℝ, ((Finset.Icc ⌈((N : ℝ) + 1) * (x - ρ)⌉ ⌊((N : ℝ) + 1) * (x + ρ)⌋).card : ℝ)
      ≤ (2 * ρ + 1) * ((N : ℝ) + 1) := by
    intro x
    have hN : (0 : ℝ) ≤ N := N.cast_nonneg
    have hb : 0 ≤ (2 * ρ + 1) * ((N : ℝ) + 1) := by positivity
    rw [Int.card_Icc]
    rcases le_or_gt (⌊((N : ℝ) + 1) * (x + ρ)⌋ + 1 - ⌈((N : ℝ) + 1) * (x - ρ)⌉) 0 with h | h
    · rw [Int.toNat_of_nonpos h, Nat.cast_zero]; exact hb
    have e : (((⌊((N : ℝ) + 1) * (x + ρ)⌋ + 1 - ⌈((N : ℝ) + 1) * (x - ρ)⌉).toNat : ℕ) : ℝ)
        = ((⌊((N : ℝ) + 1) * (x + ρ)⌋ + 1 - ⌈((N : ℝ) + 1) * (x - ρ)⌉ : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg h.le
    rw [e]
    push_cast
    nlinarith [Int.floor_le (((N : ℝ) + 1) * (x + ρ)), Int.le_ceil (((N : ℝ) + 1) * (x - ρ))]
  refine le_trans (Nat.cast_le.2 (Finset.card_filter_le _ _)) ?_
  rw [Finset.card_product, Nat.cast_mul, sq]
  exact mul_le_mul (h1 _) (h1 _) (Nat.cast_nonneg _) (by positivity)

/-- The square cell of the lattice with the indices `a`. -/
private def cell (N : ℕ) (a : ℤ × ℤ) : Set ℂ :=
  {w | ⌊((N : ℝ) + 1) * w.re⌋ = a.1 ∧ ⌊((N : ℝ) + 1) * w.im⌋ = a.2}

private lemma cell_eq (N : ℕ) (a : ℤ × ℤ) :
    cell N a = Complex.measurableEquivRealProd ⁻¹'
      (Ico (a.1 / ((N : ℝ) + 1)) ((a.1 + 1) / ((N : ℝ) + 1)) ×ˢ
        Ico (a.2 / ((N : ℝ) + 1)) ((a.2 + 1) / ((N : ℝ) + 1))) := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h : ∀ (x : ℝ) (k : ℤ), ⌊((N : ℝ) + 1) * x⌋ = k ↔
      x ∈ Ico (k / ((N : ℝ) + 1)) ((k + 1) / ((N : ℝ) + 1)) := by
    intro x k
    rw [Int.floor_eq_iff, mem_Ico, div_le_iff₀ hN, lt_div_iff₀ hN, mul_comm x]
  ext w
  exact and_congr (h _ _) (h _ _)

private lemma measurableSet_cell (N : ℕ) (a : ℤ × ℤ) : MeasurableSet (cell N a) := by
  rw [cell_eq]
  exact Complex.measurableEquivRealProd.measurable (measurableSet_Ico.prod measurableSet_Ico)

private lemma volume_cell (N : ℕ) (a : ℤ × ℤ) :
    volume (cell N a) = ENNReal.ofReal ((((N : ℝ) + 1) ^ 2)⁻¹) := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have e : ∀ k : ℤ, ((k : ℝ) + 1) / ((N : ℝ) + 1) - k / ((N : ℝ) + 1) = ((N : ℝ) + 1)⁻¹ := by
    intro k; field_simp; ring
  rw [cell_eq, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ico, Real.volume_Ico, e, e,
    ← ENNReal.ofReal_mul (by positivity), ← mul_inv, sq]

private lemma tendsto_floor_div (x : ℝ) :
    Tendsto (fun N : ℕ => (⌊((N : ℝ) + 1) * x⌋ : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 x) := by
  have h0 : Tendsto (fun N : ℕ => x - 1 / ((N : ℝ) + 1)) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds (fun N => ?_) fun N => ?_
  · have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    simp only
    rw [le_div_iff₀ hN, sub_mul, one_div_mul_cancel hN.ne', mul_comm]
    exact (Int.sub_one_lt_floor _).le
  · have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    simp only
    rw [div_le_iff₀ hN, mul_comm x]
    exact Int.floor_le _

/-- The square integral of a continuous function over a part of a ball is at most the liminf of its
sums over the lattices. -/
theorem lintegral_sq_le_lattice {O : Set ℂ} (hO : IsOpen O) {u : ℂ → ℝ} (hu : ContinuousOn u O)
    (c : ℂ) (ρ : ℝ) (S : ℕ → ℝ≥0∞)
    (hS : ∀ N, ∀ T : Finset (ℤ × ℤ), T ⊆ latticeBall c ρ N → (∀ a ∈ T, latticePoint N a ∈ O) →
      ∑ a ∈ T, ENNReal.ofReal (u (latticePoint N a) ^ 2) ≤ S N) :
    ∫⁻ w in O ∩ ball c ρ, ENNReal.ofReal (u w ^ 2)
      ≤ liminf (fun N : ℕ => S N * ENNReal.ofReal ((((N : ℝ) + 1) ^ 2)⁻¹)) atTop := by
  classical
  set T : ℕ → Finset (ℤ × ℤ) := fun N => (latticeBall c ρ N).filter fun a => latticePoint N a ∈ O
    with hT
  set f : ℕ → ℂ → ℝ≥0∞ := fun N w => ∑ a ∈ T N,
    (cell N a).indicator (fun _ => ENNReal.ofReal (u (latticePoint N a) ^ 2)) w with hf
  have hfm : ∀ N, Measurable (f N) := fun N =>
    Finset.measurable_sum _ fun a _ => measurable_const.indicator (measurableSet_cell N a)
  have hfi : ∀ N, ∫⁻ w, f N w ≤ S N * ENNReal.ofReal ((((N : ℝ) + 1) ^ 2)⁻¹) := by
    intro N
    rw [lintegral_finsetSum _ fun a _ => measurable_const.indicator (measurableSet_cell N a)]
    simp_rw [lintegral_indicator_const (measurableSet_cell N _), volume_cell]
    rw [← Finset.sum_mul]
    exact mul_le_mul_left (hS N (T N) (Finset.filter_subset _ _)
      fun a ha => (Finset.mem_filter.1 ha).2) _
  have hpt : ∀ w ∈ O ∩ ball c ρ, ENNReal.ofReal (u w ^ 2) ≤ liminf (fun N => f N w) atTop := by
    intro w hw
    set k : ℕ → ℤ × ℤ := fun N => (⌊((N : ℝ) + 1) * w.re⌋, ⌊((N : ℝ) + 1) * w.im⌋) with hk
    have ht : Tendsto (fun N => latticePoint N (k N)) atTop (𝓝 w) := by
      have h := (Complex.continuous_ofReal.tendsto _ |>.comp (tendsto_floor_div w.re)).add
        ((Complex.continuous_ofReal.tendsto _ |>.comp (tendsto_floor_div w.im)).mul_const Complex.I)
      rw [Complex.re_add_im] at h
      refine h.congr fun N => ?_
      apply Complex.ext <;> simp [latticePoint, hk, Complex.div_re, Complex.div_im,
        Complex.normSq_apply, mul_div_mul_right _ _ (N.cast_add_one_ne_zero (R := ℝ))]
    have hc : Tendsto (fun N => ENNReal.ofReal (u (latticePoint N (k N)) ^ 2)) atTop
        (𝓝 (ENNReal.ofReal (u w ^ 2))) :=
      ENNReal.tendsto_ofReal (((hu.continuousAt (hO.mem_nhds hw.1)).tendsto.comp ht).pow 2)
    rw [← hc.liminf_eq]
    refine liminf_le_liminf ?_
    filter_upwards [ht.eventually (hO.mem_nhds hw.1), ht.eventually (isOpen_ball.mem_nhds hw.2)]
      with N h1 h2
    have hmem : k N ∈ T N := by
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2 ?_, h2⟩, h1⟩
      have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hb : ‖latticePoint N (k N) - c‖ < ρ := by rwa [← mem_ball_iff_norm]
      have co : ∀ (a : ℤ) (x : ℝ), |a / ((N : ℝ) + 1) - x| < ρ →
          a ∈ Finset.Icc ⌈((N : ℝ) + 1) * (x - ρ)⌉ ⌊((N : ℝ) + 1) * (x + ρ)⌋ := by
        intro a x h
        rw [abs_sub_lt_iff] at h
        have e : (a : ℝ) / ((N : ℝ) + 1) * ((N : ℝ) + 1) = a := div_mul_cancel₀ _ hN.ne'
        refine Finset.mem_Icc.2 ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩
        · nlinarith [mul_lt_mul_of_pos_right h.2 hN]
        · nlinarith [mul_lt_mul_of_pos_right h.1 hN]
      exact ⟨co _ _ (lt_of_le_of_lt (Complex.abs_re_le_norm (latticePoint N (k N) - c)) hb),
        co _ _ (lt_of_le_of_lt (Complex.abs_im_le_norm (latticePoint N (k N) - c)) hb)⟩
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) hmem)
    rw [indicator_of_mem (show w ∈ cell N (k N) from ⟨rfl, rfl⟩)]
  calc ∫⁻ w in O ∩ ball c ρ, ENNReal.ofReal (u w ^ 2)
      ≤ ∫⁻ w in O ∩ ball c ρ, liminf (fun N => f N w) atTop :=
        setLIntegral_mono (Measurable.liminf hfm) hpt
    _ ≤ ∫⁻ w, liminf (fun N => f N w) atTop := setLIntegral_le_lintegral _ _
    _ ≤ liminf (fun N => ∫⁻ w, f N w) atTop := lintegral_liminf_le hfm
    _ ≤ _ := liminf_le_liminf (Eventually.of_forall hfi)

end IGBlueprint.PrintedIV.Tail
