import IGBlueprint.Lib.ExtBeffaraEvent
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# From occupation events to the dimension of the trace

If the occupation event occurs at infinitely many heights and the approximations `f̂_t(iy)` converge
uniformly to `γ`, then `γ[1, 2]` has dimension at least `a`: a cheap cover would make the occupation
sum too small.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.ExtBeffara

open QuantumZipper QuantumZipper.RS QuantumZipper.FwdHolo QuantumZipper.FrozenMart InteractingSLE
  UnzipInvariance

/-- A number slightly larger than `x` whose power is almost the same. -/
theorem exists_gt_rpow_le {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : 0 ≤ x) {e : ℝ} (he : 0 < e) :
    ∃ d, x < d ∧ d ^ a ≤ x ^ a + e := by
  have hc : ContinuousAt (fun u : ℝ => u ^ a) x := Real.continuousAt_rpow_const x a (Or.inr ha.le)
  have h1 : ∀ᶠ u in 𝓝 x, u ^ a < x ^ a + e := hc.eventually (Iio_mem_nhds (by linarith))
  have h2 : ∀ᶠ u in 𝓝[>] x, u ^ a < x ^ a + e := h1.filter_mono nhdsWithin_le_nhds
  obtain ⟨u, hu1, hu2⟩ := (h2.and self_mem_nhdsWithin).exists
  exact ⟨u, hu2, hu1.le⟩

/-- **Cheap finite open covers of compact null sets.** -/
theorem exists_open_cover {S : Set ℂ} (hS : IsCompact S) {a : ℝ} (ha : 0 < a)
    (h0 : μH[a] S = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Finset ℕ) (U : ℕ → Set ℂ) (d : ℕ → ℝ), (∀ i, IsOpen (U i)) ∧ (∀ i, 0 < d i) ∧
      (∀ i, ∀ x ∈ U i, ∀ z ∈ U i, dist x z ≤ d i) ∧ S ⊆ ⋃ i ∈ F, U i ∧
      ∑ i ∈ F, d i ^ a ≤ ε := by
  have hε2 : 0 < ε / 2 := by positivity
  rw [Measure.hausdorffMeasure_apply] at h0
  have h1 : (⨅ (t : ℕ → Set ℂ) (_ : S ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ 1),
      ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ a) < ENNReal.ofReal (ε / 2) := by
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_pos.2 hε2)
    rw [← h0]
    exact le_iSup₂ (f := fun (r : ℝ≥0∞) (_ : 0 < r) => ⨅ (t : ℕ → Set ℂ) (_ : S ⊆ ⋃ n, t n)
      (_ : ∀ n, ediam (t n) ≤ r), ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ a) 1 one_pos
  simp only [iInf_lt_iff] at h1
  obtain ⟨t, htS, htd, hsum⟩ := h1
  have hfin : ∀ n, ediam (t n) ≠ ∞ := fun n => ne_top_of_le_ne_top ENNReal.one_ne_top (htd n)
  have hterm : ∀ n, ENNReal.ofReal (diam (t n) ^ a) ≤ ⨆ _ : (t n).Nonempty, ediam (t n) ^ a := by
    intro n
    rcases (t n).eq_empty_or_nonempty with h | h
    · rw [h]; simp [Real.zero_rpow ha.ne']
    · rw [iSup_pos h, diam, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg ha.le,
        ENNReal.ofReal_toReal (hfin n)]
  have hsum2 : ∀ F : Finset ℕ, ∑ n ∈ F, diam (t n) ^ a ≤ ε / 2 := by
    intro F
    rw [← ENNReal.ofReal_le_ofReal_iff hε2.le,
      ENNReal.ofReal_sum_of_nonneg fun n _ => Real.rpow_nonneg diam_nonneg _]
    exact (Finset.sum_le_sum fun n _ => hterm n).trans
      ((ENNReal.sum_le_tsum F).trans hsum.le)
  have hchoose : ∀ n, ∃ d, diam (t n) < d ∧ d ^ a ≤ diam (t n) ^ a + ε / 2 / 2 * (1 / 2) ^ n :=
    fun n => exists_gt_rpow_le ha diam_nonneg (by positivity)
  choose d hd1 hd2 using hchoose
  set U : ℕ → Set ℂ := fun n => thickening ((d n - diam (t n)) / 2) (t n) with hU
  have hUo : ∀ i, IsOpen (U i) := fun i => isOpen_thickening
  have hcov : S ⊆ ⋃ n, U n := htS.trans (iUnion_mono fun n =>
    self_subset_thickening (by linarith [hd1 n]) _)
  obtain ⟨F, hF⟩ := hS.elim_finite_subcover U hUo hcov
  refine ⟨F, U, d, hUo, fun i => diam_nonneg.trans_lt (hd1 i), ?_, hF, ?_⟩
  · intro i x hx z hz
    obtain ⟨x', hx', hxx⟩ := mem_thickening_iff.1 hx
    obtain ⟨z', hz', hzz⟩ := mem_thickening_iff.1 hz
    have h3 := dist_le_diam_of_mem (isBounded_iff_ediam_ne_top.2 (hfin i)) hx' hz'
    have h4 := dist_triangle4 x x' z' z
    rw [dist_comm z' z] at h4
    linarith
  · calc ∑ i ∈ F, d i ^ a ≤ ∑ i ∈ F, (diam (t i) ^ a + ε / 2 / 2 * (1 / 2) ^ i) :=
          Finset.sum_le_sum fun i _ => hd2 i
      _ = ∑ i ∈ F, diam (t i) ^ a + ε / 2 / 2 * ∑ i ∈ F, (1 / 2 : ℝ) ^ i := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ ε / 2 + ε / 2 / 2 * 2 := by
          have h5 : ∑ i ∈ F, (1 / 2 : ℝ) ^ i ≤ 2 := by
            refine le_trans ?_ tsum_geometric_two.le
            exact summable_geometric_two.sum_le_tsum F fun _ _ => by positivity
          have := hsum2 F
          gcongr
      _ = ε := by ring

/-- **Occupation events force dimension.** -/
theorem Par.dimH_ge {κ r δ Λ c L : ℝ} (hp : Par κ r δ Λ) (hc : 0 < c) (hL : 0 < L) {W : ℝ → ℝ}
    (hW : Continuous W) (hW0 : W 0 = 0) {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 1 2)) {C e : ℝ}
    (he : 0 < e) (hconv : ∀ t ∈ Icc (1 : ℝ) 2, ∀ y ∈ Ioc (0 : ℝ) 1,
      ‖fwdMapInv W t (y * Complex.I) - γ t‖ ≤ C * y ^ e)
    (hO : Often κ r δ Λ c L W) : ENNReal.ofReal (rsLam κ r) ≤ dimH (γ '' Icc 1 2) := by
  classical
  have ha := lam_pos hp.hκ hp.hκ8 hp.hr0 hp.hr
  set a := rsLam κ r with haa
  set S := γ '' Icc 1 2 with hS
  have hSc : IsCompact S := isCompact_Icc.image_of_continuousOn hγ
  by_contra hlt
  push Not at hlt
  have h0 : μH[a] S = 0 := by
    have h := hausdorffMeasure_of_dimH_lt (d := a.toNNReal) hlt
    rwa [Real.coe_toNNReal _ ha.le] at h
  have hpC := pairC_pos
  have hC0 : 0 ≤ C := by
    have h := hconv 1 ⟨le_rfl, one_le_two⟩ 1 ⟨one_pos, le_rfl⟩
    rw [Real.one_rpow, mul_one] at h
    exact (norm_nonneg _).trans h
  set ε := c ^ 2 / (4 * pairC ^ a * L) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨F, U, d, hUo, hd0, hUd, hcov, hsum⟩ := exists_open_cover hSc ha h0 hε0
  obtain ⟨η, hη, hleb⟩ := lebesgue_number_lemma_of_metric (c := fun i : {i // i ∈ F} => U i) hSc
    (fun i => hUo i) (by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hcov hx)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩)
  -- a common lower bound for the diameters
  obtain ⟨m₀, hm₀, hm₀d⟩ : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ i ∈ F, m₀ ≤ d i := by
    rcases F.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨i, _, hmin⟩ := F.exists_min_image d h
      exact ⟨d i, hd0 i, hmin⟩
  have hlim : Tendsto (fun n => C * hgt n ^ e) atTop (𝓝 0) := by
    have h1 : Tendsto hgt atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := (Real.continuousAt_rpow_const 0 e (Or.inr he.le)).tendsto.comp h1
    rw [Real.zero_rpow he.ne'] at h2
    simpa using h2.const_mul C
  have hev : ∀ᶠ n in atTop, C * hgt n ^ e < min η (m₀ / 192) :=
    hlim.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨m, hm⟩ := eventually_atTop.1 hev
  obtain ⟨n, hn, hocc, hene⟩ := hO m
  have hsmall := hm n hn
  have hy := hgt_pos n
  have hy1 := hgt_le_one n
  have hN := siz_pos κ r n
  set y := hgt n
  set N := siz κ r n
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set X := (N : ℝ) * y ^ rsZeta κ r with hX
  have hX0 : 0 < X := by positivity
  have hs1 : C * y ^ e < η := hsmall.trans_le (min_le_left _ _)
  have hs2 : C * y ^ e < m₀ / 192 := hsmall.trans_le (min_le_right _ _)
  have hcl : ∀ i : ℕ, ∃ k ∈ F, i < N → fwdMapInv W (grid N i) (y * Complex.I) ∈ U k := by
    have hF : ∃ k, k ∈ F := by
      obtain ⟨k, _⟩ := hleb (γ 1) ⟨1, ⟨le_rfl, one_le_two⟩, rfl⟩
      exact ⟨k.1, k.2⟩
    intro i
    by_cases hi : i < N
    · obtain ⟨k, hk⟩ := hleb (γ (grid N i)) ⟨_, grid_mem hi, rfl⟩
      refine ⟨k.1, k.2, fun _ => hk ?_⟩
      rw [mem_ball, dist_eq_norm]
      exact (hconv _ (grid_mem hi) y ⟨hy, hy1⟩).trans_lt hs1
    · obtain ⟨k, hk⟩ := hF
      exact ⟨k, hk, fun h => absurd h hi⟩
  choose cls hclsF hclsU using hcl
  have hkey := occ_sq_le (Λ := Λ) (δ := δ) ha.le hW hW0 hy (N := N) F cls (fun i _ => hclsF i) d
    (fun i hi j hj hij _ _ => by
      rw [← dist_eq_norm]
      exact hUd (cls i) _ (hclsU i hi) _ (by rw [hij]; exact hclsU j hj))
    (fun i hi _ => by
      have ht : 0 ≤ grid N i := by linarith [(grid_mem hi).1]
      refine le_trans ?_ (hm₀d _ (hclsF i))
      refine (im_mul_norm_deriv_le hW hW0 hy ht).trans ?_
      have h1 := hconv _ (grid_mem hi) y ⟨hy, hy1⟩
      have h2 := hconv _ (grid_mem hi) (y / 2) ⟨by linarith, by linarith⟩
      have h3 : (y / 2) ^ e ≤ y ^ e := Real.rpow_le_rpow (by linarith) (by linarith) he.le
      have h4 := mul_le_mul_of_nonneg_left h3 hC0
      have h5 := norm_sub_le_norm_sub_add_norm_sub (fwdMapInv W (grid N i) ((y / 2 : ℝ) * Complex.I))
        (γ (grid N i)) (fwdMapInv W (grid N i) (y * Complex.I))
      rw [norm_sub_rev (γ (grid N i))] at h5
      linarith)
  have hS1 : ∑ m ∈ F, ENNReal.ofReal ((pairC * d m) ^ a) ≤ ENNReal.ofReal (pairC ^ a * ε) := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ =>
      Real.rpow_nonneg (mul_nonneg hpC.le (hd0 i).le) _]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Finset.sum_congr rfl fun i _ => Real.mul_rpow hpC.le (hd0 i).le, ← Finset.mul_sum]
    gcongr
  have hfinal : ENNReal.ofReal (c * X) ^ 2 ≤
      2 * ENNReal.ofReal (pairC ^ a * ε) * ENNReal.ofReal (L * X ^ 2) :=
    (pow_le_pow_left₀ zero_le hocc 2).trans (hkey.trans (by gcongr))
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  rw [h2, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hfinal
  have h3 : 2 * (pairC ^ a * ε) * (L * X ^ 2) = c ^ 2 * X ^ 2 / 2 := by
    rw [hε]
    have := (Real.rpow_pos_of_pos hpC a).ne'
    field_simp; ring
  rw [h3] at hfinal
  have : 0 < c ^ 2 * X ^ 2 := by positivity
  nlinarith

end IGBlueprint.Lib.ExtBeffara
