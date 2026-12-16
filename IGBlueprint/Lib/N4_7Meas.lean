import IGBlueprint.Lib.N4_7Dim
import IGBlueprint.Lib.CurveRepMeasurable

/-!
# Node 4.7, first conjunct: the dimension condition is a measurable set of curves

`measurableSet_dimH_le`: for every `d`, `{c : Curve | dimH (H ∩ c.finiteTrace) ≤ d}` is measurable.
The interior part `H ∩ c.finiteTrace` is the union of the compact pieces `Kc m ∩ c.finiteTrace`,
and for a compact set `A` and `q > 0`, `μH[q] A = 0` iff for every `n` the set `A` is covered by
finitely many balls with centres in a fixed dense sequence, rational radii and `∑ (2r)^q` small
(`hausdorff_zero_of_covers`, `covers_of_hausdorff_zero`). The covering condition for
`Kc m ∩ c.finiteTrace` says that the trace misses a compact set, which is measurable in the curve
(`measurableSet_sub`, through the measurable representative `Curve.rep`).

`conj1`: the first conjunct of node 4.7.
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_7Meas

open IGBlueprint IGBlueprint.Lib.CurveBorel

attribute [local instance] sphMetric sph_secondCountable

/-! ### Finite ball covers -/

/-- a dense sequence of centres -/
def bc : ℕ → ℂ := (TopologicalSpace.exists_dense_seq ℂ).choose

theorem denseRange_bc : DenseRange bc := (TopologicalSpace.exists_dense_seq ℂ).choose_spec

/-- the union of the balls of a finite family -/
def cover (t : Finset (ℕ × ℚ)) : Set ℂ := ⋃ q ∈ t, ball (bc q.1) (q.2 : ℝ)

theorem isOpen_cover (t : Finset (ℕ × ℚ)) : IsOpen (cover t) :=
  isOpen_biUnion fun _ _ => isOpen_ball

/-- the `p`-cost of a finite family of balls -/
def cost (p : ℝ) (t : Finset (ℕ × ℚ)) : ℝ≥0∞ := ∑ q ∈ t, ENNReal.ofReal (2 * q.2) ^ p

/-- small cost and small radii at level `n` -/
def Small (p : ℝ) (n : ℕ) (t : Finset (ℕ × ℚ)) : Prop :=
  cost p t < ENNReal.ofReal (1 / ((n : ℝ) + 1)) ∧ ∀ q ∈ t, 2 * (q.2 : ℝ) ≤ 1 / ((n : ℝ) + 1)

theorem ediam_ball_le (x : ℂ) (ρ : ℝ) : ediam (ball x ρ) ≤ ENNReal.ofReal (2 * ρ) := by
  refine ediam_le fun y hy z hz => ?_
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  rw [mem_ball] at hy hz
  linarith [dist_triangle_right y z x]

theorem hausdorff_zero_of_covers {A : Set ℂ} {p : ℝ} (hp : 0 < p)
    (h : ∀ n : ℕ, ∃ t, A ⊆ cover t ∧ Small p n t) : μH[p] A = 0 := by
  choose t hA hS using h
  have hr : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [ENNReal.ofReal_zero] at this
  have hle := Measure.hausdorffMeasure_le_liminf_sum (ι := fun n => {x // x ∈ t n}) p A
    (fun n => ENNReal.ofReal (1 / ((n : ℝ) + 1))) hr
    (fun n i => ball (bc i.1.1) (i.1.2 : ℝ))
    (Eventually.of_forall fun n i =>
      (ediam_ball_le _ _).trans (ENNReal.ofReal_le_ofReal ((hS n).2 i.1 i.2)))
    (Eventually.of_forall fun n z hz => by
      obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.1 (hA n hz)
      exact mem_iUnion.2 ⟨⟨q, hq⟩, hzq⟩)
  have hb : ∀ n, ∑ i : {x // x ∈ t n}, ediam (ball (bc i.1.1) (i.1.2 : ℝ)) ^ p ≤
      ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n
    rw [Finset.sum_coe_sort (t n) (fun q => ediam (ball (bc q.1) (q.2 : ℝ)) ^ p)]
    exact le_trans (Finset.sum_le_sum fun q _ => ENNReal.rpow_le_rpow (ediam_ball_le _ _) hp.le)
      (hS n).1.le
  refine le_antisymm (hle.trans ?_) (by positivity)
  calc liminf (fun n => ∑ i : {x // x ∈ t n}, ediam (ball (bc i.1.1) (i.1.2 : ℝ)) ^ p) atTop
      ≤ liminf (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop :=
        liminf_le_liminf (Eventually.of_forall hb)
    _ = 0 := hr.liminf_eq

theorem rpow_two_add_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) :
    ENNReal.ofReal (2 * (a + b)) ^ p ≤
      ENNReal.ofReal 4 ^ p * (ENNReal.ofReal a ^ p + ENNReal.ofReal b ^ p) := by
  have h1 : ENNReal.ofReal (2 * (a + b)) ≤ ENNReal.ofReal 4 * max (ENNReal.ofReal a) (ENNReal.ofReal b) := by
    rw [← ENNReal.ofReal_max, ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  refine (ENNReal.rpow_le_rpow h1 hp.le).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  gcongr
  rcases le_total (ENNReal.ofReal a) (ENNReal.ofReal b) with h | h
  · rw [max_eq_right h]; exact le_add_self
  · rw [max_eq_left h]; exact le_self_add

theorem covers_of_hausdorff_zero {A : Set ℂ} (hAc : IsCompact A) {p : ℝ} (hp : 0 < p)
    (h0 : μH[p] A = 0) (n : ℕ) : ∃ t, A ⊆ cover t ∧ Small p n t := by
  classical
  set r₀ : ℝ := 1 / (4 * ((n : ℝ) + 1)) with hr₀
  have hr₀0 : 0 < r₀ := by positivity
  have h4 : 4 * r₀ = 1 / ((n : ℝ) + 1) := by rw [hr₀]; field_simp
  have hε : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := ENNReal.ofReal_pos.2 (by positivity)
  have hX : ENNReal.ofReal 4 ^ p * 2 ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top) (by simp)
  obtain ⟨δr, -, hδ, hδr⟩ := ENNReal.lt_iff_exists_real_btwn.1 (ENNReal.div_pos hε.ne' hX)
  have hδε : ENNReal.ofReal 4 ^ p * 2 * ENNReal.ofReal δr < ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
    ENNReal.mul_lt_of_lt_div' hδr
  -- a countable cover with small diameters and small sum
  have hinf : (⨅ (T : ℕ → Set ℂ) (_ : A ⊆ ⋃ i, T i) (_ : ∀ i, ediam (T i) ≤ ENNReal.ofReal r₀),
      ∑' i, ⨆ _ : (T i).Nonempty, ediam (T i) ^ p) = 0 := by
    refine le_antisymm ?_ (by positivity)
    calc _ ≤ μH[p] A := by
          rw [Measure.hausdorffMeasure_apply]
          exact le_iSup₂ (f := fun (r : ℝ≥0∞) (_ : 0 < r) =>
            ⨅ (T : ℕ → Set ℂ) (_ : A ⊆ ⋃ i, T i) (_ : ∀ i, ediam (T i) ≤ r),
              ∑' i, ⨆ _ : (T i).Nonempty, ediam (T i) ^ p)
            (ENNReal.ofReal r₀) (ENNReal.ofReal_pos.2 hr₀0)
      _ = 0 := h0
  obtain ⟨T, hT⟩ := iInf_lt_iff.1 (lt_of_eq_of_lt hinf hδ)
  obtain ⟨hTA, hT⟩ := iInf_lt_iff.1 hT
  obtain ⟨hTd, hTs⟩ := iInf_lt_iff.1 hT
  -- small extra radii
  obtain ⟨ε', hε'pos, hε'sum⟩ := ENNReal.exists_pos_sum_of_countable hδ.ne' ℕ
  set η : ℕ → ℝ := fun i => min r₀ (((ε' i : ℝ)) ^ p⁻¹) with hηdef
  have hη0 : ∀ i, 0 < η i := fun i =>
    lt_min hr₀0 (Real.rpow_pos_of_pos (NNReal.coe_pos.2 (hε'pos i)) _)
  have hηp : ∀ i, ENNReal.ofReal (η i) ^ p ≤ (ε' i : ℝ≥0∞) := by
    intro i
    rw [ENNReal.ofReal_rpow_of_nonneg (hη0 i).le hp.le, ← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    calc η i ^ p ≤ (((ε' i : ℝ)) ^ p⁻¹) ^ p :=
          Real.rpow_le_rpow (hη0 i).le (min_le_right _ _) hp.le
      _ = ε' i := Real.rpow_inv_rpow (NNReal.coe_nonneg _) hp.ne'
  -- centres and radii
  set x : ℕ → ℂ := fun i => if h : (T i).Nonempty then h.some else 0 with hxdef
  set D : ℕ → ℝ := fun i => (ediam (T i)).toReal with hDdef
  have hDfin : ∀ i, ediam (T i) ≠ ⊤ := fun i => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hTd i)
  have hD : ∀ i, ENNReal.ofReal (D i) = ediam (T i) := fun i => ENNReal.ofReal_toReal (hDfin i)
  have hD0 : ∀ i, 0 ≤ D i := fun i => ENNReal.toReal_nonneg
  have hDr : ∀ i, D i ≤ r₀ := fun i => ENNReal.toReal_le_of_le_ofReal hr₀0.le (hTd i)
  have hj : ∀ i, ∃ j, dist (x i) (bc j) < η i / 2 := fun i =>
    denseRange_bc.exists_dist_lt (x i) (half_pos (hη0 i))
  choose j hjx using hj
  have hρ : ∀ i, ∃ ρ : ℚ, D i + η i / 2 < ρ ∧ (ρ : ℝ) < D i + η i := fun i =>
    exists_rat_btwn (by linarith [hη0 i])
  choose ρ hρ1 hρ2 using hρ
  have hsub : ∀ i, T i ⊆ ball (bc (j i)) (ρ i : ℝ) := by
    intro i y hy
    have hne : (T i).Nonempty := ⟨y, hy⟩
    have hxi : x i ∈ T i := by
      simp only [hxdef, dif_pos hne]
      exact hne.some_mem
    have hyx : dist y (x i) ≤ D i := by
      have := edist_le_ediam_of_mem hy hxi
      rw [edist_dist, ← hD i] at this
      exact (ENNReal.ofReal_le_ofReal_iff (hD0 i)).1 this
    rw [mem_ball]
    linarith [dist_triangle y (x i) (bc (j i)), hjx i, hρ1 i]
  have hcov : A ⊆ ⋃ i, ball (bc (j i)) (ρ i : ℝ) := fun z hz => by
    obtain ⟨i, hzi⟩ := mem_iUnion.1 (hTA hz)
    exact mem_iUnion.2 ⟨i, hsub i hzi⟩
  obtain ⟨s, hs⟩ := hAc.elim_finite_subcover (fun i => ball (bc (j i)) (ρ i : ℝ))
    (fun i => isOpen_ball) hcov
  refine ⟨s.image fun i => (j i, ρ i), fun z hz => ?_, ?_, ?_⟩
  · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (hs hz)
    exact mem_iUnion₂.2 ⟨(j i, ρ i), Finset.mem_image_of_mem _ hi, hzi⟩
  · -- the cost
    have hterm : ∀ i, ENNReal.ofReal (2 * (ρ i : ℝ)) ^ p ≤
        ENNReal.ofReal 4 ^ p * ((⨆ _ : (T i).Nonempty, ediam (T i) ^ p) + ε' i) := by
      intro i
      have h1 : ENNReal.ofReal (2 * (ρ i : ℝ)) ^ p ≤ ENNReal.ofReal (2 * (D i + η i)) ^ p :=
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (by linarith [hρ2 i])) hp.le
      refine h1.trans ((rpow_two_add_le (hD0 i) (hη0 i).le hp).trans ?_)
      gcongr
      · rw [hD i]
        by_cases hne : (T i).Nonempty
        · exact le_iSup_of_le hne le_rfl
        · rw [not_nonempty_iff_eq_empty.1 hne, ediam_empty, ENNReal.zero_rpow_of_pos hp]
          exact zero_le
      · exact hηp i
    calc cost p (s.image fun i => (j i, ρ i))
        ≤ ∑ i ∈ s, ENNReal.ofReal (2 * (ρ i : ℝ)) ^ p :=
          Finset.sum_image_le_of_nonneg fun _ _ => by positivity
      _ ≤ ∑' i, ENNReal.ofReal (2 * (ρ i : ℝ)) ^ p := ENNReal.sum_le_tsum _
      _ ≤ ∑' i, ENNReal.ofReal 4 ^ p * ((⨆ _ : (T i).Nonempty, ediam (T i) ^ p) + ε' i) :=
          ENNReal.tsum_le_tsum hterm
      _ = ENNReal.ofReal 4 ^ p * ((∑' i, ⨆ _ : (T i).Nonempty, ediam (T i) ^ p) +
            ∑' i, (ε' i : ℝ≥0∞)) := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_add]
      _ ≤ ENNReal.ofReal 4 ^ p * (ENNReal.ofReal δr + ENNReal.ofReal δr) := by
          gcongr
      _ = ENNReal.ofReal 4 ^ p * 2 * ENNReal.ofReal δr := by ring
      _ < _ := hδε
  · intro q hq
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hq
    show 2 * (ρ i : ℝ) ≤ 1 / ((n : ℝ) + 1)
    linarith [hρ2 i, hDr i, min_le_left r₀ (((ε' i : ℝ)) ^ p⁻¹)]

/-- **Dimension through covers.** For compact `A`, `dimH A ≤ d` iff for every rational
`q > max d 0` and every `n` there is a small finite ball cover. -/
theorem dimH_le_iff {A : Set ℂ} (hA : IsCompact A) (d : ℝ) :
    dimH A ≤ ENNReal.ofReal d ↔
      ∀ q : ℚ, max d 0 < q → ∀ n : ℕ, ∃ t, A ⊆ cover t ∧ Small q n t := by
  constructor
  · intro h q hq n
    have hq0 : (0 : ℝ) < q := lt_of_le_of_lt (le_max_right _ _) hq
    have hlt : dimH A < ((q : ℝ).toNNReal : ℝ≥0∞) :=
      lt_of_le_of_lt h ((ENNReal.ofReal_lt_ofReal_iff hq0).2
        (lt_of_le_of_lt (le_max_left _ _) hq))
    have h0 := hausdorffMeasure_of_dimH_lt hlt
    rw [Real.coe_toNNReal _ hq0.le] at h0
    exact covers_of_hausdorff_zero hA hq0 h0 n
  · intro h
    by_contra hlt
    push_neg at hlt
    obtain ⟨q, -, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hlt
    have h1' := ENNReal.ofReal_lt_ofReal_iff'.1 h1
    have hq : max d 0 < q := max_lt h1'.1 h1'.2
    have hq0 : (0 : ℝ) < q := h1'.2
    have h0 := hausdorff_zero_of_covers hq0 (h q hq)
    have hle : dimH A ≤ ((q : ℝ).toNNReal : ℝ≥0∞) :=
      dimH_le_of_hausdorffMeasure_ne_top (by
        rw [Real.coe_toNNReal _ hq0.le, h0]; exact ENNReal.zero_ne_top)
    exact absurd (lt_of_lt_of_le h2 hle) (lt_irrefl _)

/-! ### Measurability in the curve -/

theorem isClosed_meets {C : Set Sph} (hC : IsClosed C) :
    IsClosed {p : RawCurve | ∃ u : unitInterval, p u ∈ C} := by
  have hC' : IsClosed {q : RawCurve × unitInterval | q.1 q.2 ∈ C} :=
    hC.preimage continuous_eval
  have := isClosedMap_fst_of_compactSpace _ hC'
  convert this using 1
  ext p
  simp only [mem_setOf_eq, mem_image, Prod.exists, exists_and_right, exists_eq_right]

theorem measurableSet_sub {K O : Set ℂ} (hK : IsCompact K) (hO : IsOpen O) :
    MeasurableSet {c : Curve | K ∩ c.finiteTrace ⊆ O} := by
  have hC : IsClosed (pt '' (K \ O)) := ((hK.diff hO).image OnePoint.continuous_coe).isClosed
  have e : {c : Curve | K ∩ c.finiteTrace ⊆ O} =
      (Curve.rep ⁻¹' {p : RawCurve | ∃ u : unitInterval, p u ∈ pt '' (K \ O)})ᶜ := by
    ext c
    simp only [mem_setOf_eq, mem_compl_iff, mem_preimage]
    constructor
    · rintro h ⟨u, z, ⟨hzK, hzO⟩, hz⟩
      apply hzO
      refine h ⟨hzK, ?_⟩
      show pt z ∈ c.trace
      rw [N4_7Dim.trace_eq_range]
      exact ⟨u, hz.symm⟩
    · rintro h z ⟨hzK, hz⟩
      by_contra hzO
      change pt z ∈ c.trace at hz
      rw [N4_7Dim.trace_eq_range] at hz
      obtain ⟨u, hu⟩ := hz
      exact h ⟨u, z, ⟨hzK, hzO⟩, hu.symm⟩
  rw [e]
  exact (CurveRepMeasurable.measurable_rep (isClosed_meets hC).measurableSet).compl

theorem isClosed_finiteTrace (c : Curve) : IsClosed c.finiteTrace := by
  have h : IsClosed c.trace := by
    rw [N4_7Dim.trace_eq_range]
    exact (isCompact_range c.rep.continuous).isClosed
  exact h.preimage OnePoint.continuous_coe

/-- compact pieces of the upper half-plane -/
def Kc (m : ℕ) : Set ℂ := {z | ‖z‖ ≤ m ∧ 1 / ((m : ℝ) + 1) ≤ z.im}

theorem isCompact_Kc (m : ℕ) : IsCompact (Kc m) :=
  Metric.isCompact_of_isClosed_isBounded
    ((isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_im))
    ((isBounded_closedBall (x := (0 : ℂ)) (r := m)).subset fun z hz => by
      rw [mem_closedBall, dist_zero_right]; exact hz.1)

theorem H_inter_eq (F : Set ℂ) : IGBlueprint.H ∩ F = ⋃ m : ℕ, Kc m ∩ F := by
  ext z
  simp only [mem_inter_iff, mem_iUnion]
  constructor
  · rintro ⟨hz, hzF⟩
    have hz' : 0 < z.im := hz
    obtain ⟨m₁, hm₁⟩ := exists_nat_ge ‖z‖
    obtain ⟨m₂, hm₂⟩ := exists_nat_one_div_lt hz'
    refine ⟨max m₁ m₂, ⟨?_, ?_⟩, hzF⟩
    · exact hm₁.trans (by exact_mod_cast le_max_left m₁ m₂)
    · refine le_trans ?_ hm₂.le
      gcongr
      exact_mod_cast le_max_right m₁ m₂
  · rintro ⟨m, ⟨-, hm⟩, hzF⟩
    refine ⟨?_, hzF⟩
    show 0 < z.im
    exact lt_of_lt_of_le (by positivity) hm

/-- **The dimension condition is measurable.** -/
theorem measurableSet_dimH_le (d : ℝ) :
    MeasurableSet {c : Curve | dimH (IGBlueprint.H ∩ c.finiteTrace) ≤ ENNReal.ofReal d} := by
  have e : {c : Curve | dimH (IGBlueprint.H ∩ c.finiteTrace) ≤ ENNReal.ofReal d} =
      ⋂ m : ℕ, ⋂ q : ℚ, ⋂ (_ : max d 0 < (q : ℝ)), ⋂ n : ℕ, ⋃ t : Finset (ℕ × ℚ),
        {c : Curve | Kc m ∩ c.finiteTrace ⊆ cover t} ∩ {_c : Curve | Small q n t} := by
    ext c
    simp only [mem_setOf_eq, mem_iInter, mem_iUnion, mem_inter_iff]
    rw [H_inter_eq, dimH_iUnion, iSup_le_iff]
    exact forall_congr' fun m =>
      dimH_le_iff ((isCompact_Kc m).inter_right (isClosed_finiteTrace c)) d
  rw [e]
  refine MeasurableSet.iInter fun m => MeasurableSet.iInter fun q => MeasurableSet.iInter
    fun _ => MeasurableSet.iInter fun n => MeasurableSet.iUnion fun t => ?_
  exact (measurableSet_sub (isCompact_Kc m) (isOpen_cover t)).inter (MeasurableSet.const _)

/-- **Node 4.7, first conjunct.** -/
theorem conj1 : ∀ k : ℝ, ordinary k → ∀ w : Word, w.ready →
    ∀ᵐ c ∂chordal k w, dimH (IGBlueprint.H ∩ c.finiteTrace) ≤ ENNReal.ofReal (1 + k / 8) :=
  N4_7Dim.conj1_of_meas measurableSet_dimH_le

end IGBlueprint.Lib.N4_7Meas
