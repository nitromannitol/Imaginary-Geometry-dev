import IGBlueprint.S05
import IGBlueprint.Lib.N27_1FinZ
import IGBlueprint.Lib.PrintedR4AHalfScales

/-!
# Half discs at real points: arcs at infinitely many scales

* `s1_hits`: for constant data the line from the origin almost surely hits every right half-axis. It hits
  a bounded interval with positive chance, this chance is the same at all scales, and the event that it
  hits every interval `(0, ε)` does not change under compactly supported shifts of the field.
* `s1`: almost surely there is a `K` such that for infinitely many `j` the line from `p - 2^(-j)` lands to
  the right of `p` inside the ball of radius `K 2^(-j)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.HalfDisc

open IGBlueprint.Lib IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.ExtMillerWu (HZ tl)

variable {k c θ : ℝ}

/-! ## Curves which hit a set of reals -/

/-- The curves whose trace meets the real set `J`. -/
def Hit (J : Set ℝ) : Set Curve := {A | ∃ x ∈ J, realPt x ∈ A.trace}

theorem hit_mono {J J' : Set ℝ} (h : J ⊆ J') : Hit J ⊆ Hit J' := fun _ ⟨x, hx, hA⟩ => ⟨x, h hx, hA⟩

theorem hit_iUnion {ι : Type} (J : ι → Set ℝ) : Hit (⋃ i, J i) = ⋃ i, Hit (J i) := by
  ext A
  simp only [Hit, mem_ofPred_eq, mem_iUnion]
  exact ⟨fun ⟨x, ⟨i, hi⟩, h⟩ => ⟨i, x, hi, h⟩, fun ⟨i, x, hi, h⟩ => ⟨x, ⟨i, hi⟩, h⟩⟩

theorem measurableSet_hit_compact {J : Set ℝ} (hJ : IsCompact J) : MeasurableSet (Hit J) := by
  have e : Hit J = {A : Curve | ∃ t ∈ unitInterval, A.run t ∈ realPt '' J ∧ A.run '' Icc 0 t ⊆ univ} := by
    ext A
    constructor
    · rintro ⟨x, hx, t, ht, he⟩
      exact ⟨t, ht, ⟨x, hx, he.symm⟩, subset_univ _⟩
    · rintro ⟨t, ht, ⟨x, hx, he⟩, -⟩
      exact ⟨x, hx, t, ht, he.symm⟩
  rw [e]
  exact N15_4.measurable_hit_prefix (hJ.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed
    isClosed_univ

theorem measurableSet_hit {J : Set ℝ} (hJ : IsOpen J) : MeasurableSet (Hit J) := by
  obtain ⟨F, hFc, -, hFU, -⟩ := hJ.exists_iUnion_isClosed
  have e : J = ⋃ p : ℕ × ℕ, F p.1 ∩ Icc (-(p.2 : ℝ)) p.2 := by
    ext x
    rw [← hFU]
    simp only [mem_iUnion, Prod.exists]
    constructor
    · rintro ⟨m, h⟩
      obtain ⟨n, hn⟩ := exists_nat_ge |x|
      exact ⟨m, n, h, abs_le.1 hn⟩
    · rintro ⟨m, n, h, -⟩
      exact ⟨m, h⟩
  rw [e, hit_iUnion]
  exact MeasurableSet.iUnion fun p => measurableSet_hit_compact (isCompact_Icc.inter_left (hFc p.1))

/-- The chance to hit an open set does not change when the set is dilated. -/
theorem hit_scale (hk : flowing k) (c θ : ℝ) {r : ℝ} (hr : 0 < r) {J J' : Set ℝ} (hJ : IsOpen J)
    (h : ∀ x : ℝ, r * x ∈ J ↔ x ∈ J') : chord k c θ (Hit J) = chord k c θ (Hit J') := by
  have hd := N61_1.continuous_dilation hr.ne'
  conv_lhs => rw [← chord_dil hk c θ hr]
  rw [Measure.map_apply (N61_1.measurable_cmap hd) (measurableSet_hit hJ)]
  congr 1
  ext A
  show (∃ x ∈ J, realPt x ∈ (A.map (dilation r)).trace) ↔ ∃ x ∈ J', realPt x ∈ A.trace
  rw [N6_3Fin.map_trace_of hd]
  constructor
  · rintro ⟨x, hx, q, hq, he⟩
    induction q using OnePoint.rec with
    | infty => exact absurd he.symm (OnePoint.coe_ne_infty _)
    | coe z =>
      have h1 : (r : ℂ) * z = x := OnePoint.coe_injective he
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
      have h2 : z = ((x / r : ℝ) : ℂ) := by
        push_cast
        rw [← h1]; field_simp
      refine ⟨x / r, (h _).1 (by rwa [mul_div_cancel₀ x hr.ne']), ?_⟩
      show pt ((x / r : ℝ) : ℂ) ∈ A.trace
      rw [← h2]; exact hq
  · rintro ⟨x, hx, hA⟩
    refine ⟨r * x, (h x).2 hx, realPt x, hA, ?_⟩
    show pt ((r : ℂ) * (x : ℂ)) = pt ((r * x : ℝ) : ℂ)
    rw [Complex.ofReal_mul]

/-! ## A positive chance -/

theorem flat_reading (hk : flowing k) (hv : c + θ * chi k ∈ Ioo (-lam k) (lam k - π * chi k)) :
    ((flat c).word k 0 θ).cum .right 0 ∈ Ioo (crit k) (avoid k) := by
  have h : 1 * lam k * (1 + ((flat c).word k 0 θ).cum .right 0) = c + θ * chi k := flat_cum hk.1 c 0 θ .right le_rfl
  have hl : 0 < lam k := InteractingSLE.Sec4.sleLambda_pos hk.1
  have hs := Real.sqrt_pos.2 hk.1
  have hk2 : √k ^ 2 = k := Real.sq_sqrt hk.1.le
  have e : lam k - π * chi k = lam k * (k / 2 - 1) := by
    show π / √k - π * (2 / √k - √k / 2) = π / √k * (k / 2 - 1)
    rw [← hk2, Real.sqrt_sq hs.le]
    field_simp
    ring
  have h1 : -2 < ((flat c).word k 0 θ).cum .right 0 := (flat_legal hk hv 0).2 .right 0 le_rfl
  have h2 : lam k * (1 + ((flat c).word k 0 θ).cum .right 0) < lam k * (k / 2 - 1) := by
    rw [← e]; linarith [hv.2]
  have h3 := lt_of_mul_lt_mul_left h2 hl.le
  unfold crit avoid
  exact ⟨by linarith [hk.2], by linarith⟩

theorem hit_pos (hk : flowing k) (hv : c + θ * chi k ∈ Ioo (-lam k) (lam k - π * chi k)) :
    0 < chord k c θ (Hit (Ioo 0 2)) := by
  obtain ⟨a, ha, h0, h1, -⟩ := N27_1Fin.bow_crosscut (s := 1) (Or.inl rfl)
  have hJ : OpenReading ((flat c).word k 0 θ) .right (Ioo 0 2) (((flat c).word k 0 θ).cum .right 0) := by
    refine ⟨isOpen_Ioo, isConnected_Ioo (by norm_num), fun y hy => ?_, fun y _ => ?_⟩
    · show 0 < 1 * y
      rw [one_mul]; exact hy.1
    · exact flat_cum_eq hk.1 c 0 0 θ .right (abs_nonneg y) le_rfl
  have hd : Disjoint (Ioo (0 : ℝ) 2) ((flat c).word k 0 θ).marks := by
    refine disjoint_left.2 fun y hy hm => ?_
    rcases (word_marks (flat_valid c) k 0 θ y).1 hm with h | h
    · exact absurd hy.1 (by rw [h]; exact lt_irrefl _)
    · exact h ((flat_out c .left _).trans (flat_out c .right _).symm)
  obtain ⟨B, -, hB, hp⟩ := n5_4 k _ hk (ready_of_legal (flat_legal hk hv 0)) .right (Ioo 0 2) _ hJ hd
    (flat_reading hk hv) a ha h0 (by rw [h1]; exact ⟨1, by norm_num, rfl⟩) univ univ isOpen_univ (subset_univ _) univ_mem
  refine hp.trans_le (measure_mono (hB.trans ?_))
  rintro A ⟨t, ht, ⟨x, hx, he⟩, -⟩
  exact ⟨x, hx, t, ⟨ht.1.le, ht.2⟩, he.symm⟩

theorem hit_near (hk : flowing k) (c θ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    chord k c θ (Hit (Ioo 0 ε)) = chord k c θ (Hit (Ioo 0 2)) := by
  refine hit_scale hk c θ (half_pos hε) isOpen_Ioo fun x => ?_
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨pos_of_mul_pos_right h1 (half_pos hε).le, by by_contra h; nlinarith [not_lt.1 h]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by positivity, by nlinarith⟩

/-! ## Chance one -/

theorem law_zero (hk : flowing k) (c θ : ℝ) : (flat c).law.map ((flat c).line k 0 θ) = chord k c θ := by
  rw [flat_line_law hk]
  have e : (fun A : Curve => A.map (translate ((0 : ℝ) : ℂ))) = id := funext fun A => by
    have := N7_1L.map_translate_zero A
    rwa [Complex.ofReal_zero, neg_zero] at this
  rw [e, Measure.map_id]

/-- The fields for which the line from the origin hits every interval `(0, ε)`. -/
def Germ (k c θ : ℝ) : Set HField := ⋂ n : ℕ, (flat c).line k 0 θ ⁻¹' Hit (Ioo 0 (1 / ((n : ℝ) + 1)))

theorem measurableSet_germ (hk : flowing k) (c θ : ℝ) : MeasurableSet (Germ k c θ) :=
  MeasurableSet.iInter fun _ => N27_3Fin.measurable_line hk _ _ _ (measurableSet_hit isOpen_Ioo)

theorem germ_pos (hk : flowing k) (hv : c + θ * chi k ∈ Ioo (-lam k) (lam k - π * chi k)) :
    (flat c).law (Germ k c θ) ≠ 0 := by
  have hp := N42_1Fin.prob_law hk (flat_valid c)
  have hm := N27_3Fin.measurable_line hk (flat c) 0 θ
  have h1 : Tendsto (fun n : ℕ => (flat c).law ((flat c).line k 0 θ ⁻¹' Hit (Ioo 0 (1 / ((n : ℝ) + 1))))) atTop
      (𝓝 ((flat c).law (Germ k c θ))) := by
    refine tendsto_measure_iInter_atTop (fun n => (hm (measurableSet_hit isOpen_Ioo)).nullMeasurableSet) ?_
      ⟨0, measure_ne_top _ _⟩
    intro m n hmn
    refine preimage_mono (hit_mono (Ioo_subset_Ioo_right (one_div_le_one_div_of_le (by positivity) ?_)))
    have : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
    linarith
  have h2 : ∀ n : ℕ, (flat c).law ((flat c).line k 0 θ ⁻¹' Hit (Ioo 0 (1 / ((n : ℝ) + 1)))) =
      chord k c θ (Hit (Ioo 0 2)) := fun n => by
    rw [← Measure.map_apply hm (measurableSet_hit isOpen_Ioo), law_zero hk, hit_near hk c θ (by positivity)]
  rw [tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun n => (h2 n).symm)]
  exact (hit_pos hk hv).ne'

theorem germ_congr {g g' : HField} {ε : ℝ} (hε : 0 < ε)
    (e : ((flat c).line k 0 θ g).finiteTrace ∩ ball 0 ε = ((flat c).line k 0 θ g').finiteTrace ∩ ball 0 ε)
    (hg : g ∈ Germ k c θ) : g' ∈ Germ k c θ := by
  refine mem_iInter.2 fun n => ?_
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨x, hx, hA⟩ := mem_iInter.1 hg (max m n)
  have l1 : 1 / (((max m n : ℕ) : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by have : (m : ℝ) ≤ ((max m n : ℕ) : ℝ) := Nat.cast_le.2 (le_max_left _ _); linarith)
  have l2 : 1 / (((max m n : ℕ) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by have : (n : ℝ) ≤ ((max m n : ℕ) : ℝ) := Nat.cast_le.2 (le_max_right _ _); linarith)
  refine ⟨x, ⟨hx.1, hx.2.trans_le l2⟩, ?_⟩
  have hb : (x : ℂ) ∈ ball (0 : ℂ) ε := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hx.1.le]
    exact hx.2.trans_le (l1.trans hm.le)
  exact (e.subset ⟨hA, hb⟩).1

theorem germ_one (hk : flowing k) (hv : c + θ * chi k ∈ Ioo (-lam k) (lam k - π * chi k)) :
    (flat c).law (Germ k c θ) = 1 := by
  refine (ExtMillerWu.zero_one_of_shift hk (flat_valid c) (measurableSet_germ hk c θ) fun ϑ => ?_).resolve_left
    (germ_pos hk hv)
  filter_upwards [ExtMillerWu.germ_shift hk (flat_valid c) (flat_legal hk hv 0) ϑ] with g ⟨ε, h1, e⟩
  exact ⟨germ_congr h1 e, germ_congr h1 e.symm⟩

/-- The curve hits every right half-axis. -/
theorem hit_far (hk : flowing k) (hv : c + θ * chi k ∈ Ioo (-lam k) (lam k - π * chi k)) {y : ℝ} (hy : 0 < y) :
    chord k c θ (Hit (Ioi y)) = 1 := by
  have hp := chord_prob hk hv
  have hm := N27_3Fin.measurable_line hk (flat c) 0 θ
  have h1 : chord k c θ (Hit (Ioi 0)) = 1 := by
    refine le_antisymm prob_le_one ?_
    rw [← law_zero hk, Measure.map_apply hm (measurableSet_hit isOpen_Ioi), ← germ_one hk hv]
    exact measure_mono ((iInter_subset _ 0).trans (preimage_mono (hit_mono Ioo_subset_Ioi_self)))
  have h2 : ∀ n : ℕ, chord k c θ (Hit (Ioi (1 / ((n : ℝ) + 1)))) = chord k c θ (Hit (Ioi y)) := fun n => by
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    refine hit_scale hk c θ (div_pos hn hy) isOpen_Ioi fun x => ?_
    show 1 / ((n : ℝ) + 1) < 1 / ((n : ℝ) + 1) / y * x ↔ y < x
    rw [div_mul_eq_mul_div, lt_div_iff₀ hy]
    exact mul_lt_mul_iff_right₀ hn
  have e : (Ioi (0 : ℝ)) = ⋃ n : ℕ, Ioi (1 / ((n : ℝ) + 1)) := by
    ext x
    rw [mem_iUnion]
    constructor
    · intro h
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (mem_Ioi.1 h)
      exact ⟨n, mem_Ioi.2 hn⟩
    · rintro ⟨n, hn⟩
      have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact mem_Ioi.2 (h0.trans (mem_Ioi.1 hn))
  have h3 : Tendsto (fun n : ℕ => chord k c θ (Hit (Ioi (1 / ((n : ℝ) + 1))))) atTop (𝓝 (chord k c θ (Hit (Ioi 0)))) := by
    rw [e, hit_iUnion]
    refine tendsto_measure_iUnion_atTop fun m n hmn => hit_mono (Ioi_subset_Ioi (one_div_le_one_div_of_le (by positivity) ?_))
    have : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
    linarith
  rw [← h1]
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n => (h2 n).symm) h3

/-- **The line hits every right half-axis.** -/
theorem s1_hits (k c θ : ℝ) (hk : flowing k)
    (hv : c + θ * chi k ∈ Ioo (-lam k) (lam k - π * chi k)) (y : ℝ) :
    ∀ᵐ g ∂(flat c).law, ∃ t ∈ Ioo (0 : ℝ) 1, ∃ x : ℝ, y < x ∧
      ((flat c).line k 0 θ g).run t = realPt x := by
  have hp := N42_1Fin.prob_law hk (flat_valid c)
  have hm := N27_3Fin.measurable_line hk (flat c) 0 θ
  have hy : 0 < max y 1 := lt_max_of_lt_right one_pos
  have h1 : ∀ᵐ g ∂(flat c).law, g ∈ (flat c).line k 0 θ ⁻¹' Hit (Ioi (max y 1)) := by
    refine (mem_ae_iff_prob_eq_one (hm (measurableSet_hit isOpen_Ioi))).2 ?_
    rw [← Measure.map_apply hm (measurableSet_hit isOpen_Ioi), law_zero hk, hit_far hk hv hy]
  filter_upwards [h1, line_ends hk hv 0] with g ⟨x, hx, t, ht, he⟩ h0
  have hx' : max y 1 < x := hx
  have ht0 : t ≠ 0 := by
    rintro rfl
    have h3 : x = 0 := Complex.ofReal_injective (OnePoint.coe_injective (he.symm.trans h0.1))
    linarith
  have ht1 : t ≠ 1 := by
    rintro rfl
    exact OnePoint.coe_ne_infty _ (he.symm.trans h0.2)
  exact ⟨t, ⟨lt_of_le_of_ne ht.1 ht0.symm, lt_of_le_of_ne ht.2 ht1⟩, x, (le_max_left _ _).trans_lt hx', he⟩

/-! ## Infinitely many scales -/

theorem land_radius {K K' : ℕ} (h : K ≤ K') : N5_4Fin.Land (Ioi 1) (ball 1 (K : ℝ)) ⊆ N5_4Fin.Land (Ioi 1) (ball 1 (K' : ℝ)) :=
  N5_4Fin.land_mono subset_rfl (ball_subset_ball (Nat.cast_le.2 h))

/-- The curve lands beyond `1` inside some ball. -/
theorem land_some (hk : flowing k) (hv : c + θ * chi k ∈ Ioo (-lam k) (lam k - π * chi k)) :
    Tendsto (fun K : ℕ => chord k c θ (N5_4Fin.Land (Ioi 1) (ball 1 (K : ℝ)))) atTop (𝓝 1) := by
  have hp := chord_prob hk hv
  have h1 := tendsto_measure_iUnion_atTop (μ := chord k c θ) (s := fun K : ℕ => N5_4Fin.Land (Ioi 1) (ball 1 (K : ℝ)))
    fun _ _ h => land_radius h
  have h2 : chord k c θ (⋃ K : ℕ, N5_4Fin.Land (Ioi 1) (ball 1 (K : ℝ))) = 1 := by
    refine le_antisymm prob_le_one ?_
    rw [← hit_far hk hv one_pos]
    refine measure_mono_ae ?_
    filter_upwards [chord_ends hk hv] with A hA hH
    obtain ⟨x, hx, t, ht, he⟩ := hH
    have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun h => by
      rw [h] at he
      exact OnePoint.coe_ne_infty _ (he.symm.trans hA.2.1)
    obtain ⟨K, hK⟩ := inside_one (prefix_compact A ht) (U := fun K : ℕ => ball (1 : ℂ) K) (fun _ => isOpen_ball)
      (fun _ _ h => ball_subset_ball (Nat.cast_le.2 h)) (by
        rintro _ ⟨u, hu, rfl⟩
        have h3 := hA.2.2 u ⟨hu.1, hu.2.trans_lt ht1⟩
        generalize A.run u = q at h3
        induction q using OnePoint.rec with
        | infty => exact absurd rfl h3
        | coe z =>
          obtain ⟨n, hn⟩ := exists_nat_gt (dist z 1)
          exact ⟨z, mem_iUnion.2 ⟨n, hn⟩, rfl⟩)
    exact mem_iUnion.2 ⟨K, mem_land_iff.2 ⟨t, ht, ⟨x, hx, he.symm⟩, hK⟩⟩
  rwa [h2] at h1

/-- **S1.** Almost surely there is a `K` for which the arcs exist at infinitely many scales. -/
theorem s1 (k c θ : ℝ) (hk : flowing k)
    (hv : c + θ * chi k ∈ Ioo (-lam k) (lam k - π * chi k)) (p : ℝ) :
    ∀ᵐ g ∂(flat c).law, ∃ K : ℕ, ∃ᶠ j : ℕ in atTop, g ∈ LandsOver k c θ p K j := by
  have hp := N42_1Fin.prob_law hk (flat_valid c)
  set E : ℕ → ℕ → Set HField := fun K j =>
    (flat c).line k (startPt p j) θ ⁻¹' N5_4Fin.Land (Ioi p) (ball (p : ℂ) (K * (1 / 2 : ℝ) ^ j)) with hE
  have hEm : ∀ K j, MeasurableSet (E K j) := fun K j => N27_3Fin.measurable_line hk _ _ _ (measurableSet_land _ _ _)
  set L : ℕ → Set HField := fun K => ⋂ n : ℕ, ⋃ j ∈ Ici n, E K j with hL
  have hUm : ∀ K n, MeasurableSet (⋃ j ∈ Ici n, E K j) := fun K n =>
    MeasurableSet.biUnion (to_countable _) fun j _ => hEm K j
  have hLm : ∀ K, MeasurableSet (L K) := fun K => MeasurableSet.iInter fun n => hUm K n
  have h1 : ∀ K : ℕ, chord k c θ (N5_4Fin.Land (Ioi 1) (ball 1 (K : ℝ))) ≤ (flat c).law (L K) := fun K => by
    refine ge_of_tendsto' (tendsto_measure_iInter_atTop (fun n => (hUm K n).nullMeasurableSet)
      (fun m n hmn => biUnion_subset_biUnion_left (Ici_subset_Ici.2 hmn)) ⟨0, measure_ne_top _ _⟩) fun n => ?_
    rw [← lands_curve hk hv p K n]
    exact measure_mono (subset_biUnion_of_mem (u := fun j => E K j) (mem_Ici.2 le_rfl))
  have h2 : (flat c).law (⋃ K, L K) = 1 := le_antisymm prob_le_one
    (le_of_tendsto' (land_some hk hv) fun K => (h1 K).trans (measure_mono (subset_iUnion L K)))
  have h3 : ∀ᵐ g ∂(flat c).law, g ∈ ⋃ K, L K := (mem_ae_iff_prob_eq_one (MeasurableSet.iUnion hLm)).2 h2
  filter_upwards [h3, ae_all_iff.2 fun j : ℕ => line_ends hk hv (startPt p j)] with g hg he
  obtain ⟨K, hK⟩ := mem_iUnion.1 hg
  refine ⟨K, frequently_atTop.2 fun n => ?_⟩
  obtain ⟨j, hj, h4⟩ := mem_iUnion₂.1 (mem_iInter.1 hK n)
  exact ⟨j, hj, (lands_iff (he j).1 (he j).2).2 h4⟩

end IGBlueprint.PrintedIV.HalfDisc
