/-
The area of the neighbourhoods of a curve which generates, up to filling, the hulls of a Loewner
chain with force points and the drift of a singularity: the area of the `2^{-n}` neighbourhood
is `o(1/n)`.
-/
import IGBlueprint.Lib.PrintedP4AreaGeom
import IGBlueprint.Lib.PrintedP4AreaMart

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical NNReal ENNReal

namespace IGBlueprint.PrintedIV.AreaRate

open QuantumZipper QuantumZipper.RS InteractingSLE InteractingSLE.Ito

/-- The hull at time `s` only sees the driving function up to any later time. -/
theorem fwdHull_congr {V V' : ℝ → ℝ} {s T : ℝ} (hs : 0 ≤ s) (hsT : s < T)
    (h : ∀ r ∈ Icc (0 : ℝ) T, V r = V' r) : fwdHull V s = fwdHull V' s := by
  have key : ∀ (U U' : ℝ → ℝ), (∀ r ∈ Icc (0 : ℝ) T, U r = U' r) → ∀ z : ℂ,
      ENNReal.ofReal s < swallowTime U z → ENNReal.ofReal s < swallowTime U' z := by
    intro U U' hU z hz
    obtain ⟨_, ⟨T', ⟨-, u, hu⟩, rfl⟩, hlt⟩ := lt_sSup_iff.1 hz
    have hsT' : s < T' := (ENNReal.ofReal_lt_ofReal_iff'.1 hlt).1
    have hm : s < min T' T := lt_min hsT' hsT
    have hm0 : 0 ≤ min T' T := hs.trans hm.le
    have hu' : IsForwardSol U' z (min T' T) u := by
      refine ⟨hu.1.mono (Icc_subset_Icc_right (min_le_left _ _)), fun r hr => ?_⟩
      have h1 := hu.2 r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩
      exact ⟨h1.1, by rw [← hU r ⟨hr.1, hr.2.trans (min_le_right _ _)⟩]; exact h1.2⟩
    refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (hs.trans_lt hm)).2 hm) ?_
    exact le_sSup ⟨min T' T, ⟨hm0, u, hu'⟩, rfl⟩
  ext z
  refine and_congr_right fun _ => ?_
  rw [← not_lt, ← not_lt]
  exact not_congr ⟨key V V' h z, key V' V (fun r hr => (h r hr).symm) z⟩

/-- The centre of a square of the grid of side `2^{-j}`. -/
def cen (j : ℕ) (k : ℤ × ℕ) : ℂ :=
  ⟨((k.1 : ℝ) + 1 / 2) * (1 / 2) ^ j, ((k.2 : ℝ) + 1 / 2) * (1 / 2) ^ j⟩

/-- The squares of side `2^{-j}` in the box of size `M` whose centre has height at least `h`. -/
def grid (M j : ℕ) (h : ℝ) : Finset (ℤ × ℕ) :=
  ((Finset.Icc (-((M * 2 ^ j : ℕ) : ℤ)) ((M * 2 ^ j : ℕ) : ℤ)) ×ˢ
    Finset.range (M * 2 ^ j + 1)).filter fun k => h ≤ (cen j k).im ∧ (cen j k).im ≤ M

theorem mem_grid {M j : ℕ} {h : ℝ} {k : ℤ × ℕ} (hk : k ∈ grid M j h) :
    h ≤ (cen j k).im ∧ (cen j k).im ≤ M := (Finset.mem_filter.1 hk).2

theorem card_grid_le {M : ℕ} (hM : 1 ≤ M) (j : ℕ) (h : ℝ) :
    ((grid M j h).card : ℝ) * ((1 / 2) ^ j) ^ 2 ≤ 6 * (M : ℝ) ^ 2 := by
  set N := M * 2 ^ j with hN
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero (by omega) (pow_ne_zero _ two_ne_zero))
  have h1 : (grid M j h).card ≤ (2 * N + 1) * (N + 1) := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_product, Finset.card_range, Int.card_Icc]
    refine Nat.mul_le_mul_right _ ?_
    rw [← hN]
    omega
  have h2 : (grid M j h).card ≤ 6 * N ^ 2 := by
    refine h1.trans ?_
    nlinarith
  have h3 : ((grid M j h).card : ℝ) ≤ 6 * (N : ℝ) ^ 2 := by exact_mod_cast h2
  have h4 : (N : ℝ) * (1 / 2) ^ j = M := by
    rw [hN]
    push_cast
    rw [mul_assoc, ← mul_pow]
    norm_num
  calc ((grid M j h).card : ℝ) * ((1 / 2) ^ j) ^ 2
      ≤ 6 * (N : ℝ) ^ 2 * ((1 / 2) ^ j) ^ 2 := by gcongr
    _ = 6 * ((N : ℝ) * (1 / 2) ^ j) ^ 2 := by ring
    _ = 6 * (M : ℝ) ^ 2 := by rw [h4]

variable {Ω : Type} {S : Sys Ω}

/-- The sizes of the driving function and the force points. -/
def Sys.size0 (S : Sys Ω) (t : ℝ≥0) (ω : Ω) : ℝ :=
  |S.W t ω| + (∑ i, |S.VL i t ω|) + ∑ i, |S.VR i t ω|

/-- The event that at some rational time the flow from `w` has conformal radius below `e`, within
the bounds. -/
def ev (S : Sys Ω) (w : ℂ) (c m e : ℝ) (N : ℝ≥0) : Set Ω :=
  ⋃ q : ℚ≥0, {ω | (q : ℝ≥0) ≤ N ∧ (((q : ℝ≥0)) : ℝ≥0∞) < S.ζ ω ∧
    (∀ r : ℚ≥0, r ≤ q → S.size0 r ω ≤ m) ∧
    c < (fwdMap (S.path ω) (q : ℝ≥0) S.z).im ∧
    0 < (fwdMap (S.path ω) (q : ℝ≥0) w).im ∧
    (fwdMap (S.path ω) (q : ℝ≥0) w).im
      * Real.exp (-(logDerivFwd (S.path ω) (q : ℝ≥0) w).re) < e}

/-- The total area of the squares of level `j` which are hit. -/
def hitArea (S : Sys Ω) (c m : ℝ) (N : ℝ≥0) (M j : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑ k ∈ grid M j (Real.sqrt (1 / 2) ^ j),
    (ev S (cen j k) c m (2 / CA.Koebe.koebeCovConst * (1 / 2) ^ j) N).indicator
      (fun _ => ENNReal.ofReal (((1 / 2) ^ j) ^ 2)) ω

section Prob

variable [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- The events are measurable. -/
theorem measurableSet_ev
    (hc : ∀ (q : ℝ≥0) (ω : Ω), (q : ℝ≥0∞) < S.ζ ω → ContinuousOn (fun s => S.W s ω) (Iic q))
    (h0 : ∀ (q : ℝ≥0) (ω : Ω), (q : ℝ≥0∞) < S.ζ ω → S.W 0 ω = 0)
    (hW : ∀ (q : ℝ≥0) (A : Set ℝ), MeasurableSet A →
      MeasurableSet {ω | (q : ℝ≥0∞) < S.ζ ω ∧ S.W q ω ∈ A})
    (hL : ∀ i (q : ℝ≥0) (A : Set ℝ), MeasurableSet A →
      MeasurableSet {ω | (q : ℝ≥0∞) < S.ζ ω ∧ S.VL i q ω ∈ A})
    (hR : ∀ i (q : ℝ≥0) (A : Set ℝ), MeasurableSet A →
      MeasurableSet {ω | (q : ℝ≥0∞) < S.ζ ω ∧ S.VR i q ω ∈ A})
    (w : ℂ) (c m e : ℝ) (N : ℝ≥0) : MeasurableSet (ev S w c m e N) := by
  unfold ev
  refine MeasurableSet.iUnion fun r => ?_
  set q : ℝ≥0 := (r : ℝ≥0) with hq
  have hsub : ∀ (X : ℝ≥0 → Ω → ℝ), (∀ (q : ℝ≥0) (A : Set ℝ), MeasurableSet A →
      MeasurableSet {ω | (q : ℝ≥0∞) < S.ζ ω ∧ X q ω ∈ A}) → ∀ s : ℝ≥0, s ≤ q →
      Measurable (fun a : {ω // (q : ℝ≥0∞) < S.ζ ω} => X s a.1) := by
    intro X hX s hs A hA
    have e1 : (fun a : {ω // (q : ℝ≥0∞) < S.ζ ω} => X s a.1) ⁻¹' A
        = Subtype.val ⁻¹' {ω | (s : ℝ≥0∞) < S.ζ ω ∧ X s ω ∈ A} := by
      ext a
      have : (s : ℝ≥0∞) < S.ζ a.1 := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hs) a.2
      simp [this]
    rw [e1]
    exact measurable_subtype_coe (hX s A hA)
  have hζ : MeasurableSet {ω | (q : ℝ≥0∞) < S.ζ ω} := by
    simpa using hW q univ MeasurableSet.univ
  have hV := flow_meas (α := {ω // (q : ℝ≥0∞) < S.ζ ω}) (fun a => S.stop a.1 q)
    (fun a => (hc q a.1 a.2).comp_continuous (continuous_real_toNNReal.min continuous_const)
      fun _ => mem_Iic.2 (min_le_right _ _))
    (fun s => hsub S.W hW _ (min_le_right _ _))
    (fun a => by
      have : (min (Real.toNNReal 0) q) = 0 := by simp
      simp only [Sys.stop, this, h0 q a.1 a.2]) (t := (q : ℝ)) (NNReal.coe_nonneg q)
  have hfl : ∀ v : ℂ, Measurable (fun a : {ω // (q : ℝ≥0∞) < S.ζ ω} =>
      fwdMap (S.path a.1) q v) ∧ Measurable (fun a : {ω // (q : ℝ≥0∞) < S.ζ ω} =>
      (logDerivFwd (S.path a.1) q v).re) := by
    intro v
    have e1 : ∀ a : {ω // (q : ℝ≥0∞) < S.ζ ω},
        fwdMap (S.path a.1) q v = fwdMap (S.stop a.1 q) q v ∧
          logDerivFwd (S.path a.1) q v = logDerivFwd (S.stop a.1 q) q v :=
      fun a => stop_flow (S := S) a.1 (NNReal.coe_nonneg q) le_rfl v
    refine ⟨?_, ?_⟩
    · rw [funext fun a => (e1 a).1]
      exact (hV v).1
    · rw [funext fun a => congrArg Complex.re (e1 a).2]
      exact (hV v).2
  have hsize : ∀ s : ℝ≥0, s ≤ q →
      Measurable (fun a : {ω // (q : ℝ≥0∞) < S.ζ ω} => S.size0 s a.1) := by
    intro s hs
    unfold Sys.size0
    exact (((hsub S.W hW s hs).norm).add
      (Finset.measurable_sum _ fun i _ => (hsub (S.VL i) (hL i) s hs).norm)).add
      (Finset.measurable_sum _ fun i _ => (hsub (S.VR i) (hR i) s hs).norm)
  set T : Set {ω // (q : ℝ≥0∞) < S.ζ ω} :=
    {a | q ≤ N ∧ (∀ s : ℚ≥0, s ≤ r → S.size0 s a.1 ≤ m) ∧
      c < (fwdMap (S.path a.1) q S.z).im ∧ 0 < (fwdMap (S.path a.1) q w).im ∧
      (fwdMap (S.path a.1) q w).im * Real.exp (-(logDerivFwd (S.path a.1) q w).re) < e} with hT
  have hTm : MeasurableSet T := by
    have h1 : MeasurableSet
        {a : {ω // (q : ℝ≥0∞) < S.ζ ω} | ∀ s : ℚ≥0, s ≤ r → S.size0 s a.1 ≤ m} := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun hs =>
        measurableSet_le (hsize s (by rw [hq]; exact_mod_cast hs)) measurable_const
    have hzi := Complex.measurable_im.comp (hfl S.z).1
    have hwi := Complex.measurable_im.comp (hfl w).1
    exact (MeasurableSet.const _).inter (h1.inter ((measurableSet_lt measurable_const hzi).inter
      ((measurableSet_lt measurable_const hwi).inter
        (measurableSet_lt (hwi.mul (hfl w).2.neg.exp) measurable_const))))
  have himg := hζ.subtype_image hTm
  have e2 : (Subtype.val '' T : Set Ω) = {ω | q ≤ N ∧ (q : ℝ≥0∞) < S.ζ ω ∧
      (∀ s : ℚ≥0, s ≤ r → S.size0 s ω ≤ m) ∧ c < (fwdMap (S.path ω) q S.z).im ∧
      0 < (fwdMap (S.path ω) q w).im ∧
      (fwdMap (S.path ω) q w).im * Real.exp (-(logDerivFwd (S.path ω) q w).re) < e} := by
    ext ω
    constructor
    · rintro ⟨a, ⟨a1, a2⟩, rfl⟩
      exact ⟨a1, a.2, a2⟩
    · rintro ⟨a1, a2, a3⟩
      exact ⟨⟨ω, a2⟩, ⟨a1, a3⟩, rfl⟩
  exact (congrArg MeasurableSet e2).mp himg

theorem measurable_hitArea {c m : ℝ} {N : ℝ≥0} {M j : ℕ}
    (hm : ∀ (w : ℂ) (e : ℝ), MeasurableSet (ev S w c m e N)) :
    Measurable (hitArea S c m N M j) :=
  Finset.measurable_sum _ fun _ _ => measurable_const.indicator (hm _ _)

/-- If the events have the one point bound then the area which is hit is `o(1/j)`. -/
theorem tendsto_hitArea {c m : ℝ} {N : ℝ≥0} {M : ℕ} (hM : 1 ≤ M)
    (hm : ∀ (w : ℂ) (e : ℝ), MeasurableSet (ev S w c m e N))
    {K a d : ℝ} (hK0 : 0 ≤ K) (ha : 0 ≤ a) (hd0 : 0 < d)
    (hP : ∀ (w : ℂ) (e : ℝ), 0 < w.im → 0 < e →
      P (ev S w c m e N) ≤ ENNReal.ofReal (K * Real.exp (a * w.im) * (e / w.im) ^ d)) :
    ∀ᵐ ω ∂P, Tendsto (fun j : ℕ => (j : ℝ≥0∞) * hitArea S c m N M j ω) atTop (𝓝 0) := by
  set c0 := CA.Koebe.koebeCovConst with hc0
  have hc00 : 0 < c0 := CA.Koebe.koebeCovConst_pos
  set h := Real.sqrt (1 / 2) with hh
  have hh0 : 0 < h := Real.sqrt_pos.2 (by norm_num)
  have hh1 : h < 1 := by
    rw [hh, Real.sqrt_lt' one_pos]
    norm_num
  have hhe : ∀ j : ℕ, ((1 : ℝ) / 2) ^ j = h ^ j * h ^ j := by
    intro j
    rw [← mul_pow, hh, Real.mul_self_sqrt (by norm_num)]
  set q := h ^ d with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hh0 _
  have hq1 : q < 1 := Real.rpow_lt_one hh0.le hh1 hd0
  set K' := K * Real.exp (a * M) * (2 / c0) ^ d with hK'
  have hK'0 : 0 ≤ K' := by
    rw [hK']
    have : 0 ≤ (2 / c0) ^ d := Real.rpow_nonneg (by positivity) _
    positivity
  have hbound : ∀ j : ℕ, ∫⁻ ω, hitArea S c m N M j ω ∂P
      ≤ ENNReal.ofReal (6 * (M : ℝ) ^ 2 * K' * q ^ j) := by
    intro j
    set e := ((1 : ℝ) / 2) ^ j with he
    have he0 : 0 < e := by positivity
    have hterm : ∀ k ∈ grid M j (h ^ j),
        ∫⁻ ω, (ev S (cen j k) c m (2 / c0 * e) N).indicator
          (fun _ => ENNReal.ofReal (e ^ 2)) ω ∂P ≤ ENNReal.ofReal (e ^ 2 * (K' * q ^ j)) := by
      intro k hk
      obtain ⟨hk1, hk2⟩ := mem_grid hk
      have hw : 0 < (cen j k).im := lt_of_lt_of_le (pow_pos hh0 j) hk1
      rw [lintegral_indicator_const (hm _ _), ENNReal.ofReal_mul (sq_nonneg e)]
      refine mul_le_mul_right ?_ _
      refine (hP _ _ hw (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : Real.exp (a * (cen j k).im) ≤ Real.exp (a * M) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hk2 ha)
      have h2 : (2 / c0 * e / (cen j k).im) ^ d ≤ (2 / c0) ^ d * q ^ j := by
        have h3 : 2 / c0 * e / (cen j k).im ≤ 2 / c0 * h ^ j := by
          rw [div_le_iff₀ hw, he, hhe j]
          have : 0 ≤ 2 / c0 * h ^ j := by positivity
          have := mul_le_mul_of_nonneg_left hk1 this
          linarith
        have h4 : (2 / c0 * h ^ j) ^ d = (2 / c0) ^ d * q ^ j := by
          rw [Real.mul_rpow (by positivity) (pow_nonneg hh0.le _), hq,
            Real.rpow_pow_comm hh0.le]
        rw [← h4]
        exact Real.rpow_le_rpow (by positivity) h3 hd0.le
      have h5 : 0 ≤ (2 / c0 * e / (cen j k).im) ^ d := Real.rpow_nonneg (by positivity) _
      calc _ ≤ K * Real.exp (a * M) * ((2 / c0) ^ d * q ^ j) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 hK0) h2 h5 (by positivity)
        _ = _ := by rw [hK']; ring
    unfold hitArea
    rw [← hc0, ← hh, ← he, lintegral_finsetSum _ fun _ _ =>
      measurable_const.indicator (hm _ _)]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h6 := card_grid_le hM j (h ^ j)
    rw [← he] at h6
    have h7 : 0 ≤ K' * q ^ j := mul_nonneg hK'0 (pow_nonneg hq0.le _)
    have := mul_le_mul_of_nonneg_right h6 h7
    linarith
  have hsum : Summable fun j : ℕ => 6 * (M : ℝ) ^ 2 * K' * ((j : ℝ) * q ^ j) := by
    refine Summable.mul_left _ ?_
    have := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := q)
      (by rwa [Real.norm_of_nonneg hq0.le])
    simpa using this
  have hfin : ∫⁻ ω, ∑' j : ℕ, (j : ℝ≥0∞) * hitArea S c m N M j ω ∂P ≠ ⊤ := by
    rw [lintegral_tsum fun j => ((measurable_hitArea hm).const_mul _).aemeasurable]
    have hle : ∀ j : ℕ, ∫⁻ ω, (j : ℝ≥0∞) * hitArea S c m N M j ω ∂P
        ≤ ENNReal.ofReal (6 * (M : ℝ) ^ 2 * K' * ((j : ℝ) * q ^ j)) := by
      intro j
      rw [lintegral_const_mul _ (measurable_hitArea hm)]
      refine (mul_le_mul_right (hbound j) _).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      ring
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => ?_) hsum]
    · exact ENNReal.ofReal_ne_top
    · have : 0 ≤ 6 * (M : ℝ) ^ 2 * K' := by positivity
      exact mul_nonneg this (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0.le _))
  have hae := ae_lt_top
    (Measurable.ennreal_tsum fun j => (measurable_hitArea (M := M) (j := j) hm).const_mul _) hfin
  filter_upwards [hae] with ω hω
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne

end Prob

/-- The area of a horizontal strip. -/
theorem volume_strip_le (a b h : ℝ) :
    volume {p : ℂ | p.re ∈ Icc (-a) a ∧ p.im ∈ Icc b h}
      ≤ ENNReal.ofReal (2 * a) * ENNReal.ofReal (h - b) := by
  have e : {p : ℂ | p.re ∈ Icc (-a) a ∧ p.im ∈ Icc b h}
      = Complex.measurableEquivRealProd ⁻¹' (Icc (-a) a ×ˢ Icc b h) := rfl
  rw [e, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  exact le_of_eq (by congr 2; ring)

/-- The area rate of a curve which generates the hulls of the chain up to filling, from the
rate of the area of the squares which are hit. -/
theorem area_of_hits {γ : ℝ≥0 → ℂ} {ω : Ω} {t T : ℝ≥0} (htT' : t < T)
    (hTζ : (T : ℝ≥0∞) < S.ζ ω)
    (hcW : ContinuousOn (fun s => S.W s ω) (Iic T))
    (hcL : ∀ i, ContinuousOn (fun s => S.VL i s ω) (Iic T))
    (hcR : ∀ i, ContinuousOn (fun s => S.VR i s ω) (Iic T))
    (hW00 : S.W 0 ω = 0) (hz0 : 0 < S.z.im) (hzT : S.z ∉ fwdHull (S.path ω) T)
    (hγ : ContinuousOn γ (Iic t)) (hγ0 : γ 0 = 0)
    (hfill : ∀ s ≤ t, IsFilling (fwdHull (S.path ω) s) (γ '' Icc 0 s))
    (hω : ∀ i m N M : ℕ, Tendsto (fun j : ℕ => (j : ℝ≥0∞) *
      hitArea S (1 / (i + 1)) m N (M + 1) j ω) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n : ℝ≥0∞) * volume (thickening ((1 / 2 : ℝ) ^ n)
      (γ '' Icc 0 t))) atTop (𝓝 0) := by
  set V := S.stop ω T with hVdef
  have hV : Continuous V :=
    hcW.comp_continuous (continuous_real_toNNReal.min continuous_const)
      fun _ => mem_Iic.2 (min_le_right _ _)
  have hV0 : V 0 = 0 := by
    have : (min (Real.toNNReal 0) T) = 0 := by simp
    simp only [hVdef, Sys.stop, this, hW00]
  have hVpath : ∀ r ∈ Icc (0 : ℝ) T, V r = S.path ω r := fun r hr => stop_eq ω hr.2
  have hfillV : ∀ s : ℝ≥0, s ≤ t → IsFilling (fwdHull V s) (γ '' Icc 0 s) := by
    intro s hs
    have hsT : (s : ℝ) < T := by exact_mod_cast hs.trans_lt htT'
    rw [fwdHull_congr (NNReal.coe_nonneg s) hsT hVpath]
    exact hfill s hs
  -- the singularity
  obtain ⟨T1, htT1, hT1T⟩ := exists_between htT'
  have hT1T' : (T1 : ℝ) < T := by exact_mod_cast hT1T
  have hz : S.z ∈ H \ fwdHull V T1 := by
    refine ⟨hz0, fun hK => hzT ?_⟩
    rw [fwdHull_congr (NNReal.coe_nonneg T1) hT1T' hVpath] at hK
    exact ⟨hK.1, hK.2.trans (ENNReal.ofReal_le_ofReal hT1T'.le)⟩
  have hzT1 : 0 < (fwdMap V T1 S.z).im := (im_fwdMap_le_of_le hV (NNReal.coe_nonneg T1) le_rfl hz).2
  obtain ⟨i, hi⟩ := exists_nat_one_div_lt hzT1
  -- the sizes
  have hsize : ContinuousOn (fun r => S.size0 r ω) (Iic T) := by
    unfold Sys.size0
    refine (hcW.abs.add ?_).add ?_
    · exact continuousOn_finsetSum _ fun i _ => (hcL i).abs
    · exact continuousOn_finsetSum _ fun i _ => (hcR i).abs
  have hIicT : IsCompact (Iic T) := by
    have e : Iic T = Icc 0 T := by
      ext x
      simp
    rw [e]
    exact isCompact_Icc
  obtain ⟨b, hb⟩ := (hIicT.image_of_continuousOn hsize).bddAbove
  obtain ⟨m, hm⟩ := exists_nat_ge b
  obtain ⟨N, hN⟩ := exists_nat_ge (T : ℝ≥0)
  -- the box
  have hcpt : IsCompact (γ '' Icc 0 t) :=
    isCompact_Icc.image_of_continuousOn (hγ.mono fun r hr => hr.2)
  obtain ⟨R, hR⟩ := hcpt.isBounded.exists_norm_le
  obtain ⟨M, hM⟩ := exists_nat_ge (R + 2)
  set M' : ℕ := M + 1 with hM'
  have hMM : R + 2 ≤ M' := by
    refine hM.trans ?_
    rw [hM']
    exact_mod_cast Nat.le_succ M
  have hlim := hω i m N M
  rw [← hM'] at hlim
  set h := Real.sqrt (1 / 2) with hh
  have hh0 : 0 < h := Real.sqrt_pos.2 (by norm_num)
  have hh1 : h < 1 := by
    rw [hh, Real.sqrt_lt' one_pos]
    norm_num
  have hhe : ∀ j : ℕ, ((1 : ℝ) / 2) ^ j = h ^ j * h ^ j := by
    intro j
    rw [← mul_pow, hh, Real.mul_self_sqrt (by norm_num)]
  set c0 := CA.Koebe.koebeCovConst with hc0
  have hc00 : 0 < c0 := CA.Koebe.koebeCovConst_pos
  set a : ℝ := (M' : ℝ) with ha
  -- the cover
  have hcover : ∀ j : ℕ, 2 ≤ j →
      volume (thickening ((1 / 2 : ℝ) ^ j) (γ '' Icc 0 t))
        ≤ ENNReal.ofReal (2 * a) * ENNReal.ofReal (h ^ j + (1 / 2) ^ j - -((1 / 2) ^ j))
          + ENNReal.ofReal Real.pi * hitArea S (1 / (i + 1)) m N M' j ω := by
    intro j hj
    set e := ((1 : ℝ) / 2) ^ j with he
    have he0 : 0 < e := by positivity
    have he1 : e ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2e : 2 * e ≤ h ^ j := by
      have h3 : h ^ j ≤ 1 / 2 := by
        have h4 : h ^ j ≤ h ^ 2 := pow_le_pow_of_le_one hh0.le hh1.le hj
        rwa [hh, Real.sq_sqrt (by norm_num), ← hh] at h4
      have h5 : e = h ^ j * h ^ j := by rw [he]; exact hhe j
      have := mul_le_mul_of_nonneg_right h3 (pow_nonneg hh0.le j)
      rw [h5]
      linarith
    set G := (grid M' j (h ^ j)).filter fun k =>
      ω ∈ ev S (cen j k) (1 / (i + 1)) m (2 / c0 * e) N with hG
    have hsub : thickening e (γ '' Icc 0 t)
        ⊆ {p : ℂ | p.re ∈ Icc (-a) a ∧ p.im ∈ Icc (-e) (h ^ j + e)}
          ∪ ⋃ k ∈ G, closedBall (cen j k) e := by
      intro p hp
      obtain ⟨_, ⟨u, hu, rfl⟩, hpu⟩ := mem_thickening_iff.1 hp
      have huR : ‖γ u‖ ≤ R := hR _ ⟨u, hu, rfl⟩
      have hpn : ‖p‖ ≤ a - 1 := by
        have h6 : ‖p‖ ≤ ‖γ u‖ + ‖p - γ u‖ := by
          have := norm_add_le (γ u) (p - γ u)
          rwa [add_sub_cancel] at this
        rw [← dist_eq_norm] at h6
        linarith
      have hpre : |p.re| ≤ a := (Complex.abs_re_le_norm p).trans (by linarith)
      have hu0 : 0 ≤ (γ u).im :=
        im_nonneg hV (hγ) hγ0 hfillV hu.2
      have hpim : -e ≤ p.im := by
        have h7 : |(p - γ u).im| ≤ ‖p - γ u‖ := Complex.abs_im_le_norm _
        rw [Complex.sub_im, ← dist_eq_norm] at h7
        have := (abs_le.1 (h7.trans hpu.le)).1
        linarith
      by_cases hlow : p.im ≤ h ^ j + e
      · exact Or.inl ⟨abs_le.1 hpre, hpim, hlow⟩
      right
      have hlow' := not_le.1 hlow
      have hp0 : 0 ≤ p.im := by
        have : 0 ≤ h ^ j + e := by positivity
        linarith
      set k : ℤ × ℕ := (⌊p.re / e⌋, ⌊p.im / e⌋₊) with hk
      have hk1 : (k.1 : ℝ) * e ≤ p.re ∧ p.re < ((k.1 : ℝ) + 1) * e := by
        constructor
        · exact (le_div_iff₀ he0).1 (Int.floor_le _)
        · exact (div_lt_iff₀ he0).1 (Int.lt_floor_add_one _)
      have hk2 : (k.2 : ℝ) * e ≤ p.im ∧ p.im < ((k.2 : ℝ) + 1) * e := by
        constructor
        · exact (le_div_iff₀ he0).1 (Nat.floor_le (div_nonneg hp0 he0.le))
        · exact (div_lt_iff₀ he0).1 (Nat.lt_floor_add_one _)
      have hwre : (cen j k).re = ((k.1 : ℝ) + 1 / 2) * e := by rw [he]; rfl
      have hwim : (cen j k).im = ((k.2 : ℝ) + 1 / 2) * e := by rw [he]; rfl
      have hdre : |(p - cen j k).re| ≤ e / 2 := by
        rw [Complex.sub_re, hwre, abs_le]
        constructor <;> linarith [hk1.1, hk1.2]
      have hdim : |(p - cen j k).im| ≤ e / 2 := by
        rw [Complex.sub_im, hwim, abs_le]
        constructor <;> linarith [hk2.1, hk2.2]
      have hpw : dist p (cen j k) ≤ e := by
        rw [dist_eq_norm]
        exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
      have hwlow : h ^ j ≤ (cen j k).im := by
        have := (abs_le.1 hdim).2
        rw [Complex.sub_im] at this
        linarith
      have hwup : (cen j k).im ≤ a := by
        have h8 := (abs_le.1 hdim).1
        rw [Complex.sub_im] at h8
        have h9 := (le_abs_self p.im).trans (Complex.abs_im_le_norm p)
        linarith
      have hw0 : 0 < (cen j k).im := lt_of_lt_of_le (pow_pos hh0 j) hwlow
      have hE : e * 2 ^ j = 1 := by
        rw [he, ← mul_pow]
        norm_num
      have hcast : (((M' * 2 ^ j : ℕ)) : ℝ) = a * 2 ^ j := by
        rw [ha]
        push_cast
        ring
      have hdiv : ∀ x : ℝ, x / e = x * 2 ^ j := by
        intro x
        rw [div_eq_iff he0.ne', mul_assoc, mul_comm ((2 : ℝ) ^ j), hE, mul_one]
      have hkmem : k ∈ grid M' j (h ^ j) := by
        refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_Icc.2 ?_, ?_⟩,
          hwlow, hwup⟩
        · have h10 := abs_le.1 ((Complex.abs_re_le_norm p).trans hpn)
          have h11 : (0 : ℝ) < 2 ^ j := by positivity
          constructor
          · refine Int.le_floor.2 ?_
            rw [hdiv, Int.cast_neg, Int.cast_natCast, hcast]
            have := mul_le_mul_of_nonneg_right (show -a ≤ p.re by linarith [h10.1]) h11.le
            linarith
          · refine Int.floor_le_iff.2 ?_
            rw [hdiv, Int.cast_natCast, hcast]
            have := mul_le_mul_of_nonneg_right (show p.re ≤ a by linarith [h10.2]) h11.le
            linarith
        · refine Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_of_le ?_))
          rw [hdiv, hcast]
          have h9 := (le_abs_self p.im).trans (Complex.abs_im_le_norm p)
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      refine mem_iUnion₂.2 ⟨k, Finset.mem_filter.2 ⟨hkmem, ?_⟩, mem_closedBall.2 hpw⟩
      have hdw : dist (γ u) (cen j k) < 2 * e := by
        have := dist_triangle (γ u) p (cen j k)
        rw [dist_comm (γ u) p] at this
        linarith
      obtain ⟨s, hst, hsw, hsr⟩ := exists_small_radius hV hV0 hγ hγ0 hfillV hw0
        (h2e.trans hwlow) hu.2 hdw
      have hs' : (s : ℝ) ≤ t := by exact_mod_cast hst
      have hsT1 : (s : ℝ) < T1 := hs'.trans_lt (by exact_mod_cast htT1)
      have hwalive : cen j k ∈ H \ fwdHull V s := ⟨hw0, hsw⟩
      obtain ⟨t2, hst2, halive2⟩ := exists_later hV (NNReal.coe_nonneg s) hwalive
      have ht20 : (0 : ℝ) ≤ t2 := (NNReal.coe_nonneg s).trans hst2.le
      obtain ⟨hfc, hfpos, -⟩ := flow_data hV ht20 halive2
      set F : ℝ → ℝ := fun r => (fwdMap V r (cen j k)).im
        * Real.exp (-(logDerivFwd V r (cen j k)).re) with hF
      have hFc : ContinuousOn F (Icc 0 t2) := by
        have hi2 : ContinuousOn (fun r => 2 / fwdMap V r (cen j k) ^ 2) (Icc 0 t2) := by
          refine continuousOn_const.div (hfc.pow 2) fun r hr => pow_ne_zero _ fun h0 => ?_
          have := hfpos r hr
          rw [h0] at this
          simp at this
        have hprim : ContinuousOn
            (fun r => ∫ u in (0 : ℝ)..r, 2 / fwdMap V u (cen j k) ^ 2) (Icc 0 t2) := by
          have := intervalIntegral.continuousOn_primitive_interval
            (a := 0) (b := t2) (μ := volume) (f := fun u => 2 / fwdMap V u (cen j k) ^ 2)
            (by rw [uIcc_of_le ht20]; exact hi2.integrableOn_Icc)
          rwa [uIcc_of_le ht20] at this
        have hld : ContinuousOn (fun r => (logDerivFwd V r (cen j k)).re) (Icc 0 t2) := by
          unfold logDerivFwd
          exact Complex.continuous_re.comp_continuousOn hprim.neg
        exact (Complex.continuous_im.comp_continuousOn hfc).mul hld.neg.rexp
      have hFs : F s < 2 / c0 * e := by
        have hwpos : 0 < (fwdMap V s (cen j k)).im := hfpos s ⟨(NNReal.coe_nonneg s), hst2.le⟩
        have h14 : Real.exp (QuantumZipper.FwdClock.fwdLogCR V s (cen j k)) = F s := by
          rw [hF, QuantumZipper.FwdClock.fwdLogCR, sub_eq_add_neg, Real.exp_add, Real.exp_log hwpos]
        rw [← h14, div_mul_eq_mul_div, lt_div_iff₀ hc00, mul_comm]
        exact hsr
      obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousWithinAt_iff.1 (hFc s ⟨(NNReal.coe_nonneg s),
          hst2.le⟩)
        (2 / c0 * e - F s) (sub_pos.2 hFs)
      have hlt : (s : ℝ) < min (min t2 T1) (s + δ) :=
        lt_min (lt_min hst2 hsT1) (by linarith)
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
      have hr0 : (0 : ℚ) ≤ r := by exact_mod_cast (NNReal.coe_nonneg s).trans hr1.le
      set r' : ℚ≥0 := ⟨r, hr0⟩ with hr'
      have hrc : (((r' : ℝ≥0)) : ℝ) = (r : ℝ) := by rw [hr']; rfl
      have hrt2 : (r : ℝ) ≤ t2 := (hr2.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le
      have hrT1 : (r : ℝ) ≤ T1 := (hr2.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
      have hrT : (r : ℝ) ≤ T := hrT1.trans hT1T'.le
      have hrT' : (r' : ℝ≥0) ≤ T := by
        rw [← NNReal.coe_le_coe, hrc]
        exact hrT
      have hr00 : (0 : ℝ) ≤ r := (NNReal.coe_nonneg s).trans hr1.le
      have hFr : F r < 2 / c0 * e := by
        have hdr : dist (r : ℝ) s < δ := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith)]
          have := hr2.trans_le (min_le_right _ _)
          linarith
        have := hδ ⟨hr00, hrt2⟩ hdr
        rw [Real.dist_eq, abs_lt] at this
        linarith [this.2]
      have hfl := stop_flow (S := S) ω (T := T) hr00 hrT (cen j k)
      rw [← hVdef] at hfl
      have hflz := stop_flow (S := S) ω (T := T) hr00 hrT S.z
      rw [← hVdef] at hflz
      refine mem_iUnion.2 ⟨r', hrT'.trans hN,
        (ENNReal.coe_le_coe.2 hrT').trans_lt hTζ, fun u hu => ?_, ?_, ?_, ?_⟩
      · have huT : ((u : ℝ≥0)) ≤ T := le_trans (by exact_mod_cast hu) hrT'
        exact (hb ⟨u, huT, rfl⟩).trans hm
      · rw [hrc, hflz.1]
        exact hi.trans_le (im_fwdMap_le_of_le hV hr00 hrT1 hz).1
      · rw [hrc, hfl.1]
        exact hfpos r ⟨hr00, hrt2⟩
      · rw [hrc, hfl.1, hfl.2]
        exact hFr
    have hsum : ∑ k ∈ G, volume (closedBall (cen j k) e)
        = ENNReal.ofReal Real.pi * hitArea S (1 / (i + 1)) m N M' j ω := by
      unfold hitArea
      rw [← hc0, ← hh, ← he, hG, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [indicator_apply]
      split_ifs
      · rw [Complex.volume_closedBall, ENNReal.ofReal_pow he0.le, mul_comm]
        congr 1
        rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi]
      · rw [mul_zero]
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
    · exact volume_strip_le _ _ _
    · exact (measure_biUnion_finset_le _ _).trans (le_of_eq hsum)
  -- the limit
  have hstrip : Tendsto (fun j : ℕ => (j : ℝ≥0∞) *
      (ENNReal.ofReal (2 * a) * ENNReal.ofReal (h ^ j + (1 / 2) ^ j - -((1 / 2) ^ j))))
      atTop (𝓝 0) := by
    have hr : Tendsto (fun j : ℕ => 2 * a * ((j : ℝ) * h ^ j + 2 * ((j : ℝ) * (1 / 2) ^ j)))
        atTop (𝓝 0) := by
      have h15 := tendsto_self_mul_const_pow_of_lt_one hh0.le hh1
      have h16 := tendsto_self_mul_const_pow_of_lt_one (r := (1 : ℝ) / 2) (by norm_num)
        (by norm_num)
      simpa using (h15.add (h16.const_mul 2)).const_mul (2 * a)
    have := ENNReal.tendsto_ofReal hr
    rw [ENNReal.ofReal_zero] at this
    refine this.congr fun j => ?_
    have ha0 : 0 ≤ 2 * a := by positivity
    have h17 : 0 ≤ h ^ j + (1 / 2) ^ j - -((1 / 2 : ℝ) ^ j) := by
      have : 0 ≤ h ^ j := pow_nonneg hh0.le _
      have : (0 : ℝ) ≤ (1 / 2) ^ j := by positivity
      linarith
    rw [← ENNReal.ofReal_natCast j, ← ENNReal.ofReal_mul ha0,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg j)]
    congr 1
    ring
  have hhit : Tendsto (fun j : ℕ => ENNReal.ofReal Real.pi *
      ((j : ℝ≥0∞) * hitArea S (1 / (i + 1)) m N M' j ω)) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal Real.pi) hlim
      (Or.inr ENNReal.ofReal_ne_top)
    rwa [mul_zero] at this
  have hboth := hstrip.add hhit
  rw [add_zero] at hboth
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hboth
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 2] with j hj
  refine (mul_le_mul_right (hcover j hj) (j : ℝ≥0∞)).trans (le_of_eq ?_)
  ring

end IGBlueprint.PrintedIV.AreaRate
