import IGBlueprint.Lib.N4_1DiffMean
import IGBlueprint.Lib.N4_1DiffPiece

/-! # Node 4.1, fact 5: the gap of the active means near the final stop

One pair of stages `a`, `b` with the same history (`ImageChart`) up to `S`.

* `continuousOn_gap`: at a point which is not swallowed at `S` the gap is continuous in time up to `S`;
* `gap_small`: at a swallowed point it tends to zero at the swallowing time (from `GapLinear`);
* `integral_gap_eq`: against a test off the hull the gap is the difference of the tested active means;
* `tendsto_gap_sum`: so the gaps at stops of the pieces of a test converge to the gap at `S`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Function
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N4_1Diff

open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Parts

/-- A function continuous on the support of a test is integrable against it. -/
theorem integrable_mul_test {V : Window} (χ : Test V) {g : ℂ → ℝ} (hg : ContinuousOn g (tsupport χ)) :
    Integrable fun y => g y * χ y := by
  have hc : ContinuousOn (fun y => g y * χ y) (tsupport χ) := hg.mul χ.continuous.continuousOn
  refine (integrableOn_iff_integrable_of_support_subset ?_).1
    (hc.integrableOn_compact χ.hasCompactSupport)
  intro z hz
  exact subset_tsupport _ fun h0 => hz (by simp only [h0, mul_zero])

/-- A stage with continuous drives started at `0`. -/
structure Reg (a : Stage) : Prop where
  W : Continuous a.W
  V : ∀ s i, Continuous (a.V s i)
  zero : a.W 0 = 0

theorem reg_of_traced {w : Word} {a : Stage} (h : Traced w a) : Reg a :=
  ⟨h.frozen.1, h.frozen.2.1, h.zero⟩

variable {q : ℝ} {N : Nest} {A B : Launch} {l r K : ℝ} {a b : Stage} {S : ℝ≥0} {s : ℝ≥0 → ℝ≥0}
  {f : ℝ≥0 → ℂ → ℂ}

theorem coord_mem (hN : N.valid) (hA : A.valid N) {y : ℂ} (hy : y ∈ points N.middle.inside) :
    localCoord A.embed y ∈ QuantumZipper.H := (embed_pt hA (middle_subset_outer hN hy)).2

theorem continuousOn_coord (hN : N.valid) (hA : A.valid N) :
    ContinuousOn (localCoord A.embed) (points N.middle.inside) := by
  obtain ⟨-, -, -, -, -, -, hd, -⟩ := id hA
  exact (hd.mono (middle_subset_outer hN)).continuousOn

theorem continuousOn_arg (hN : N.valid) (hA : A.valid N) :
    ContinuousOn A.arg (points N.middle.inside) := by
  obtain ⟨-, -, -, -, -, -, -, ⟨hac, -⟩, -⟩ := id hA
  exact hac.mono (middle_subset_outer hN)

theorem meanGap_eq {t u : ℝ≥0} {y : ℂ} (hy : localCoord A.embed y ∉ a.toDrive.hull t) :
    meanGap q A B a b t u y = activeMean q B.word b u (localCoord B.embed y) - chi q * B.arg y -
      (activeMean q A.word a t (localCoord A.embed y) - chi q * A.arg y) := by
  simp only [meanGap]
  rw [ite_eq_right hy]
  rfl

theorem gap_hull (hN : N.valid) (h : ImageChart N A B l r K a b S s f) {t : ℝ≥0} (ht : t ≤ S) {y : ℂ}
    (hy : y ∈ points N.middle.inside) (hya : localCoord A.embed y ∉ a.toDrive.hull t) :
    localCoord B.embed y ∉ b.toDrive.hull (s t) := fun h' =>
  hya ((h.hull t ht y (middle_subset_outer hN hy)).2 h')

theorem continuousOn_gap (hN : N.valid) (hA : A.valid N) (hB : B.valid N) (ha : Reg a) (hb : Reg b)
    (h : ImageChart N A B l r K a b S s f) {y : ℂ} (hy : y ∈ points N.middle.inside)
    (hya : localCoord A.embed y ∉ a.toDrive.hull S) :
    ContinuousOn (fun t => meanGap q A B a b t (s t) y) (Iic S) := by
  have h1 := continuousOn_activeMean ha.W ha.V q A.word (coord_mem hN hA hy) hya
  have h2 := (continuousOn_activeMean hb.W hb.V q B.word (coord_mem hN hB hy)
    (gap_hull hN h le_rfl hy hya)).comp h.cont fun t ht => h.mono.monotoneOn ht self_mem_Iic ht
  refine ((h2.sub (continuousOn_const (c := chi q * B.arg y))).sub
    (h1.sub (continuousOn_const (c := chi q * A.arg y)))).congr fun t ht => ?_
  exact meanGap_eq fun h' => hya (hull_mono ht h')

theorem abs_gap_le (hN : N.valid) (hA : A.valid N) (ha : Reg a) {C : ℝ}
    (hC : ∀ t ≤ S, ∀ z ∈ points N.middle.inside, localCoord A.embed z ∉ a.toDrive.hull t →
      |meanGap q A B a b t (s t) z| ≤ C * (a.toDrive.centered t (localCoord A.embed z)).im)
    {u t : ℝ≥0} (hut : u ≤ t) (ht : t ≤ S) {y : ℂ} (hy : y ∈ points N.middle.inside)
    (hya : localCoord A.embed y ∉ a.toDrive.hull t) :
    |meanGap q A B a b t (s t) y| ≤ |C| * (a.toDrive.centered u (localCoord A.embed y)).im := by
  have hz := coord_mem hN hA hy
  have h1 := im_centered_pos ha.W hz hya
  calc _ ≤ C * (a.toDrive.centered t (localCoord A.embed y)).im := hC t ht y hy hya
    _ ≤ |C| * (a.toDrive.centered t (localCoord A.embed y)).im :=
        mul_le_mul_of_nonneg_right (le_abs_self C) h1.le
    _ ≤ _ := mul_le_mul_of_nonneg_left (im_centered_anti ha.W hut hz hya) (abs_nonneg C)

/-- **Near the end the gap at a point is close to its final value.** -/
theorem gap_near (hN : N.valid) (hA : A.valid N) (hB : B.valid N) (ha : Reg a) (hb : Reg b)
    (h : ImageChart N A B l r K a b S s f) (hG : GapLinear q N A B a b S s) {y : ℂ}
    (hy : y ∈ points N.middle.inside) {ε : ℝ} (hε : 0 < ε) :
    (∀ t ≤ S, localCoord A.embed y ∉ a.toDrive.hull t →
      |meanGap q A B a b t (s t) y - meanGap q A B a b S (s S) y| ≤ ε) ∨
    ∃ u < S, localCoord A.embed y ∉ a.toDrive.hull u ∧ ∀ t ≤ S, u < t →
      localCoord A.embed y ∉ a.toDrive.hull t →
        |meanGap q A B a b t (s t) y - meanGap q A B a b S (s S) y| ≤ ε := by
  by_cases hya : localCoord A.embed y ∈ a.toDrive.hull S
  · right
    obtain ⟨C, hC⟩ := hG
    have hc : 0 < ε / (|C| + 1) := div_pos hε (by positivity)
    obtain ⟨u, huS, hu1, hu2⟩ := exists_im_centered_lt ha.W (coord_mem hN hA hy) hya hc
    refine ⟨u, huS, hu1, fun t ht hut hyt => ?_⟩
    have h0 : meanGap q A B a b S (s S) y = 0 := by
      simp only [meanGap]; exact ite_eq_left hya
    rw [h0, sub_zero]
    have hpos := im_centered_pos ha.W (coord_mem hN hA hy) hu1
    calc _ ≤ |C| * (a.toDrive.centered u (localCoord A.embed y)).im :=
          abs_gap_le hN hA ha hC hut.le ht hy hyt
      _ ≤ (|C| + 1) * (ε / (|C| + 1)) :=
          mul_le_mul (by linarith) hu2.le hpos.le (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  · have hc := continuousOn_gap (q := q) hN hA hB ha hb h hy hya S self_mem_Iic
    rcases eq_or_ne S 0 with hS | hS
    · left
      intro t ht _
      have : t = S := le_antisymm ht (by rw [hS]; exact zero_le)
      rw [this, sub_self, abs_zero]; exact hε.le
    · right
      have hev := (Metric.continuousWithinAt_iff'.1 hc) ε hε
      have hS0 : (0 : ℝ≥0) < S := pos_iff_ne_zero.2 hS
      obtain ⟨u, hu, hsub⟩ := (mem_nhdsLE_iff_exists_Ioc_subset' hS0).1 hev
      refine ⟨u, hu, fun h' => hya (hull_mono (le_of_lt hu) h'), fun t ht hut _ => ?_⟩
      have := hsub ⟨hut, ht⟩
      exact (show dist _ _ < ε from this).le

/-- The active mean read in the common coordinate is continuous off the hull. -/
theorem continuousOn_active_coord (hN : N.valid) (hA : A.valid N) (ha : Reg a) {w : Word} {t : ℝ≥0}
    {D : Set ℂ} (hD : D ⊆ points N.middle.inside)
    (hDa : ∀ y ∈ D, localCoord A.embed y ∉ a.toDrive.hull t) :
    ContinuousOn (fun y => activeMean q w a t (localCoord A.embed y)) D := by
  have hc : ContinuousOn (InteractingSLE.Ito.rpath a.W) (Icc 0 (t : ℝ)) :=
    (continuous_realDriver ha.W).continuousOn
  have h1 := InteractingSLE.Coupling.continuousOn_couplingMean q hc
    (N2_2Integrand.mean_ext (a.reword w t) q).1
  exact h1.comp ((continuousOn_coord hN hA).mono hD) fun y hy =>
    InteractingSLE.Coupling.mem_hullDom hc (coord_mem hN hA (hD hy)) (hDa y hy)

/-- **The gap against a test off the hull.** -/
theorem integral_gap_eq (hN : N.valid) (hA : A.valid N) (hB : B.valid N) (ha : Reg a) (hb : Reg b)
    (h : ImageChart N A B l r K a b S s f) {t : ℝ≥0} (ht : t ≤ S) (χ : Test N.middle.inside)
    (hχ : ∀ y ∈ tsupport χ, localCoord A.embed y ∉ a.toDrive.hull t) :
    (Integrable fun y => meanGap q A B a b t (s t) y * χ y) ∧
    ∫ y, meanGap q A B a b t (s t) y * χ y =
      (∫ y, activeMean q B.word b (s t) (localCoord B.embed y) * χ y) + (∫ y, -chi q * B.arg y * χ y) -
      ((∫ y, activeMean q A.word a t (localCoord A.embed y) * χ y) + ∫ y, -chi q * A.arg y * χ y) := by
  have hV : tsupport χ ⊆ points N.middle.inside := χ.tsupport_subset
  have i1 := integrable_mul_test χ (continuousOn_active_coord (q := q) (w := B.word) hN hB hb hV
    fun y hy => gap_hull hN h ht (hV hy) (hχ y hy))
  have i2 := integrable_mul_test χ (continuousOn_active_coord (q := q) (w := A.word) hN hA ha hV hχ)
  have i3 := integrable_mul_test χ (g := fun y => -chi q * B.arg y)
    (continuousOn_const.mul ((continuousOn_arg hN hB).mono hV))
  have i4 := integrable_mul_test χ (g := fun y => -chi q * A.arg y)
    (continuousOn_const.mul ((continuousOn_arg hN hA).mono hV))
  have e : (fun y => meanGap q A B a b t (s t) y * χ y) = fun y =>
      (activeMean q B.word b (s t) (localCoord B.embed y) * χ y + -chi q * B.arg y * χ y) -
      (activeMean q A.word a t (localCoord A.embed y) * χ y + -chi q * A.arg y * χ y) := by
    funext y
    by_cases hy : y ∈ tsupport χ
    · rw [meanGap_eq (hχ y hy)]; ring
    · rw [image_eq_zero_of_notMem_tsupport hy]; ring
  rw [e]
  refine ⟨(i1.add i3).sub (i2.add i4), ?_⟩
  exact (integral_sub (i1.add i3) (i2.add i4)).trans
    (congrArg₂ (· - ·) (integral_add i1 i3) (integral_add i2 i4))

/-- **The gaps of the pieces at their stops converge to the gap at the end.** -/
theorem tendsto_gap_sum (hN : N.valid) (hA : A.valid N) (hB : B.valid N) (ha : Reg a) (hb : Reg b)
    (h : ImageChart N A B l r K a b S s f) (hG : GapLinear q N A B a b S s) (χ : Test N.middle.inside)
    {ι : ℕ → Type} [∀ k, Fintype (ι k)] {χ' : ∀ k, ι k → Test N.middle.inside} {T : ∀ k, ι k → ℝ≥0}
    (hsum : ∀ k z, ∑ i, χ' k i z = χ z) (habs : ∀ k z, ∑ i, |χ' k i z| = |χ z|)
    (hT : ∀ k i, T k i ≤ S)
    (hsafe : ∀ k i, ∀ y ∈ tsupport (χ' k i), localCoord A.embed y ∉ a.toDrive.hull (T k i))
    (hex : ∀ y ∈ points N.middle.inside, ∀ u < S, localCoord A.embed y ∉ a.toDrive.hull u →
      ∀ᶠ k in atTop, ∀ i, χ' k i y ≠ 0 → u < T k i) :
    Tendsto (fun k => ∑ i, ∫ y, meanGap q A B a b (T k i) (s (T k i)) y * χ' k i y) atTop
      (𝓝 (∫ y, meanGap q A B a b S (s S) y * χ y)) := by
  have hint : ∀ k i, Integrable fun y => meanGap q A B a b (T k i) (s (T k i)) y * χ' k i y :=
    fun k i => (integral_gap_eq hN hA hB ha hb h (hT k i) (χ' k i) (hsafe k i)).1
  have hV : tsupport χ ⊆ points N.middle.inside := χ.tsupport_subset
  have hsupp : ∀ k i y, χ' k i y ≠ 0 → y ∈ points N.middle.inside := fun k i y hy =>
    (χ' k i).tsupport_subset (subset_tsupport _ hy)
  obtain ⟨C, hC⟩ := id hG
  simp only [← integral_finsetSum _ fun i _ => hint _ i]
  refine tendsto_integral_of_dominated_convergence
    (fun y => (|C| * (localCoord A.embed y).im) * |χ y|) (fun k =>
      (integrable_finsetSum _ fun i _ => hint k i).aestronglyMeasurable) ?_
      (fun k => Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
  · have hc : ContinuousOn (fun y => |C| * (localCoord A.embed y).im) (tsupport χ) :=
      continuousOn_const.mul (Complex.continuous_im.comp_continuousOn
        ((continuousOn_coord hN hA).mono hV))
    refine (integrable_mul_test χ hc).abs.congr (Eventually.of_forall fun y => ?_)
    simp only [abs_mul, abs_abs]
    by_cases hy : y ∈ tsupport χ
    · rw [abs_of_pos (show 0 < (localCoord A.embed y).im from coord_mem hN hA (hV hy))]
    · rw [image_eq_zero_of_notMem_tsupport hy, abs_zero, mul_zero, mul_zero]
  · rw [Real.norm_eq_abs, ← habs k y, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    by_cases hy : χ' k i y = 0
    · rw [hy, abs_zero, mul_zero, mul_zero]
    · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hyV := hsupp k i y hy
      have := abs_gap_le (q := q) (B := B) (b := b) hN hA ha hC zero_le (hT k i) hyV
        (hsafe k i y (subset_tsupport _ hy))
      rwa [centered_zero ha.W ha.zero (coord_mem hN hA hyV)] at this
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have hc : 0 < ε / (|χ y| + 1) := div_pos hε (by positivity)
    have key : ∀ᶠ k in atTop, ∀ i, χ' k i y ≠ 0 →
        |meanGap q A B a b (T k i) (s (T k i)) y - meanGap q A B a b S (s S) y| ≤ ε / (|χ y| + 1) := by
      by_cases hyV : y ∈ points N.middle.inside
      · rcases gap_near (q := q) hN hA hB ha hb h hG hyV hc with h1 | ⟨u, hu, hu1, h1⟩
        · exact Eventually.of_forall fun k i hi => h1 _ (hT k i) (hsafe k i y (subset_tsupport _ hi))
        · filter_upwards [hex y hyV u hu hu1] with k hk i hi
          exact h1 _ (hT k i) (hk i hi) (hsafe k i y (subset_tsupport _ hi))
      · exact Eventually.of_forall fun k i hi => absurd (hsupp k i y hi) hyV
    filter_upwards [key] with k hk
    rw [Real.dist_eq, ← hsum k y, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ i, (meanGap q A B a b (T k i) (s (T k i)) y * χ' k i y -
          meanGap q A B a b S (s S) y * χ' k i y)|
        ≤ ∑ i, ε / (|χ y| + 1) * |χ' k i y| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [← sub_mul, abs_mul]
          by_cases hi : χ' k i y = 0
          · rw [hi, abs_zero, mul_zero, mul_zero]
          · exact mul_le_mul_of_nonneg_right (hk i hi) (abs_nonneg _)
      _ = |χ y| / (|χ y| + 1) * ε := by rw [← Finset.mul_sum, habs]; ring
      _ < 1 * ε := mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).2 (by linarith)) hε
      _ = ε := one_mul ε

end IGBlueprint.Lib.N4_1Diff
