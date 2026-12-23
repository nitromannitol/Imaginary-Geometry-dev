import IGBlueprint.Lib.N8_1FinTv
import IGBlueprint.Lib.N8_2FinSetup
import IGBlueprint.Lib.N5_4FinTrace
import IGBlueprint.Lib.N7_1Check
import IGBlueprint.Lib.N6_3FinBox

/-!
# Node 8.3: a last change at a remote point does not matter in a ball

* `farSet R`: the outside of the ball of radius `R`, with the point at infinity.
* `cmp_last`: a ready word and the word with its last left change at `-L` satisfy the comparison
  `N8_2Cmp.Cmp` with stopping set `farSet R`, with energy `(2 + total)² R² / (k (L - 5 R)²)`.
* `tv_last`: hence their chords stopped on leaving the ball are close in total variation.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_3Fin

open IGBlueprint InteractingSLE InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow
  IGBlueprint.Lib.N6_1

/-! ### Words with a last change -/

theorem msum_eq_list (l : Marks) (f : ℝ → ℝ) : msum l f = (l.map fun p => p.2 * f p.1).sum := by
  unfold msum
  simp only [List.get_eq_getElem]
  exact Fin.sum_univ_fun_getElem l (fun p => p.2 * f p.1)

theorem msum_concat (l : Marks) (p : ℝ × ℝ) (f : ℝ → ℝ) :
    msum (l ++ [p]) f = msum l f + p.2 * f p.1 := by
  rw [msum_eq_list, msum_eq_list, List.map_append, List.sum_append]
  simp

theorem cum_last_left (u : Word) {L r : ℝ} (hL : 0 < L) :
    (u.lastLeft L).cum .left r = u.cum .left r + if L ≤ r then -2 - u.total .left else 0 := by
  rw [N6_3.cum_eq', N6_3.cum_eq']
  show ((u.left ++ [(-L, -2 - u.total .left)]).map _).sum = _
  rw [List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, abs_neg,
    abs_of_pos hL]
  rfl

theorem cum_last_right (u : Word) (L r : ℝ) : (u.lastLeft L).cum .right r = u.cum .right r := rfl

theorem ordered_last {u : Word} (hu : u.ordered) {L : ℝ} (hL : 0 < L)
    (hb : ∀ m ∈ u.left, |m.1| < L) : (u.lastLeft L).ordered := by
  rw [N7_1K.ordered_iff] at hu ⊢
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hu
  refine ⟨⟨?_, ?_⟩, h3, h4⟩
  · show (u.left ++ [(-L, -2 - u.total .left)]).Pairwise _
    rw [List.pairwise_append]
    refine ⟨h1, List.pairwise_singleton _ _, fun a ha b hb' => ?_⟩
    rw [List.mem_singleton] at hb'
    subst hb'
    exact (neg_lt_of_abs_lt (hb a ha)).le
  · intro m hm
    rcases List.mem_append.1 (show m ∈ u.left ++ [(-L, -2 - u.total .left)] from hm) with h | h
    · exact h2 m h
    · rw [List.mem_singleton] at h
      subst h
      show -L ≤ 0
      linarith

theorem ready_last {u : Word} (hu : u.ready) {L : ℝ} (hL : 0 < L)
    (hb : ∀ m ∈ u.left, |m.1| < L) (h0 : ∀ s, -2 < u.cum s 0) : (u.lastLeft L).ready := by
  refine N6_3Fin.ready_of_cum (ordered_last hu.1 hL hb) fun s => ?_
  cases s
  · rw [cum_last_left u hL, ite_eq_right (not_le.2 hL), add_zero]
    exact h0 .left
  · exact h0 .right

/-! ### The outside of a ball -/

/-- The complement of the image of the open ball of radius `R`. -/
def farSet (R : ℝ) : Set Sph := (pt '' ball (0 : ℂ) R)ᶜ

theorem isClosed_farSet (R : ℝ) : IsClosed (farSet R) :=
  (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).isClosed_compl

theorem pt_mem_farSet {R : ℝ} {z : ℂ} : pt z ∈ farSet R ↔ R ≤ ‖z‖ := by
  constructor
  · intro h
    by_contra hlt
    exact h ⟨z, by simpa using not_le.1 hlt, rfl⟩
  · rintro h ⟨y, hy, e⟩
    rw [OnePoint.coe_injective e] at hy
    simp at hy
    linarith

theorem pole_mem_farSet (R : ℝ) : pole ∈ farSet R := by
  rintro ⟨y, -, e⟩
  exact OnePoint.coe_ne_infty y e

/-! ### The gap to a remote image -/

section Gap

variable {a : Stage} {R L : ℝ}

theorem limg_le (hW : Continuous a.W) (hW0 : a.W 0 = 0) (hL : 0 ≤ L) {t : ℝ} (ht : 0 ≤ t) :
    limg a.realDriver (-L) t ≤ -L := by
  have hg := (continuous_realDriver hW).neg
  have h0 : -a.realDriver 0 = 0 := by rw [realDriver_zero hW0, neg_zero]
  have h1 := rightImg_mono_time hg L le_rfl ht
  have h2 := rightImg_zero hg h0 hL
  unfold limg
  rw [neg_neg]
  have h3 : rightImg (-a.realDriver) L 0 = L := h2
  have h4 : rightImg (-a.realDriver) L 0 ≤ rightImg (-a.realDriver) L t := h1
  have h5 : rightImg (fun s => -a.realDriver s) L t = rightImg (-a.realDriver) L t := rfl
  rw [h5]
  linarith

theorem abs_driver_le (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0) (hR : 0 < R)
    {T : ℝ≥0} (hT : (T : ℝ≥0∞) ≤ a.life) (hη : ∀ s : ℝ≥0, s < T → ‖a.η s‖ < R) {s : ℝ≥0}
    (hs : s ≤ T) : |a.W s| ≤ 5 * R := by
  have key : ∀ s : ℝ≥0, s < T → |a.W s| ≤ 5 * R := fun s hs =>
    N5_4Fin.abs_W_le_of_trace hg hW hW0 ((ENNReal.coe_lt_coe.2 hs).trans_le hT) hR
      fun u hu => by
        rw [mem_closedBall, dist_zero_right]
        exact (hη u (hu.trans_lt hs)).le
  rcases hs.lt_or_eq with h | h
  · exact key s h
  · subst h
    rcases eq_or_ne s 0 with h0 | h0
    · rw [h0, hW0, abs_zero]
      positivity
    · have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 h0⟩
      exact le_of_tendsto ((hW.abs.tendsto s).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall (s := Iio s) fun u hu => key u hu)

theorem gap_ge (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0) (hR : 0 < R)
    (hL : 0 ≤ L) {T : ℝ≥0} (hT : (T : ℝ≥0∞) ≤ a.life) (hη : ∀ s : ℝ≥0, s < T → ‖a.η s‖ < R)
    {s : ℝ≥0} (hs : s ≤ T) : L - 5 * R ≤ a.realDriver s - limg a.realDriver (-L) s := by
  have h1 := (abs_le.1 (abs_driver_le hg hW hW0 hR hT hη hs)).1
  have h2 := limg_le hW hW0 hL s.coe_nonneg
  have h3 : a.realDriver s = a.W s := realDriver_coe a.toDrive s
  linarith

end Gap

/-! ### The comparison -/

open Classical in
theorem lsum (u : Word) (g : ℝ → ℝ) (t : ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i => limg g (u.xL i) t = g t), u.ρL i =
      msum u.left (fun x => if limg g x t = g t then 1 else 0) :=
  sum_filter_eq_msum u.left _ (g t) (fun x => limg g x t) fun _ => rfl

theorem cmp_last {k : ℝ} (hk : 0 < k) {u : Word} (hu : u.ready) {R L : ℝ} (hR : 0 < R)
    (hRL : 5 * R < L) (hb : ∀ m ∈ u.left, |m.1| < L) :
    N8_2Cmp.Cmp k (farSet R) (u.lastLeft L) u
      ((2 + u.total .left) ^ 2 * R ^ 2 / (L - 5 * R) ^ 2 / k) := by
  have hL : 0 < L := by linarith
  have h0 : ∀ s, -2 < u.cum s 0 := N8_1Fin.cum_of_ready hu
  refine ⟨ready_last hu hL hb h0, hu, isClosed_farSet R, ⟨R / 2, by positivity, fun z hz => ?_⟩,
    by positivity, ?_, ?_⟩
  · have := pt_mem_farSet.1 hz
    linarith
  · intro a hg hW hW0 T₀ hT0 hT hU
    have hη : ∀ s : ℝ≥0, s < T₀ → ‖a.η s‖ < R := fun s hs =>
      not_le.1 fun h => hU s hs (pt_mem_farSet.2 h)
    have hgap := gap_ge hg hW hW0 hR hL.le hT hη le_rfl
    have hne : ¬ limg a.realDriver (-L) T₀ = a.realDriver T₀ := fun h => by
      rw [h] at hgap
      linarith
    unfold ForceWord.ThresholdCondition
    rw [rsum_eq, rsum_eq, lsum, lsum]
    show _ ↔ (msum (u.left ++ [(-L, -2 - u.total .left)]) _ ≤ -2 ∨ _)
    rw [msum_concat]
    simp only [hne, ite_false, mul_zero, add_zero]
    rfl
  · intro a hg hW hW0 t ht hU
    have hη : ∀ s : ℝ≥0, s ≤ t → ‖a.η s‖ < R := fun s hs =>
      not_le.1 fun h => hU s hs (pt_mem_farSet.2 h)
    have hη' : ∀ s : ℝ≥0, s < t → ‖a.η s‖ < R := fun s hs => hη s hs.le
    have htR : 2 * (t : ℝ) ≤ R ^ 2 := N5_4Fin.time_le_of_trace hg hW hW0 ht hR fun s hs => by
      rw [mem_closedBall, dist_zero_right]
      exact (hη s hs).le
    have hd : ∀ s, wdrift (u.lastLeft L) a.realDriver s - wdrift u a.realDriver s =
        (-2 - u.total .left) * (a.realDriver s - limg a.realDriver (-L) s)⁻¹ := by
      intro s
      unfold wdrift
      show msum (u.left ++ [(-L, -2 - u.total .left)]) _ + msum u.right _ - _ = _
      rw [msum_concat]
      ring
    have hle : ∀ s ∈ Ioc (0 : ℝ) t,
        ENNReal.ofReal ((wdrift (u.lastLeft L) a.realDriver s - wdrift u a.realDriver s) ^ 2) ≤
          ENNReal.ofReal ((2 + u.total .left) ^ 2 / (L - 5 * R) ^ 2) := by
      intro s hs
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hd]
      obtain ⟨s', rfl⟩ : ∃ s' : ℝ≥0, (s' : ℝ) = s := ⟨⟨s, hs.1.le⟩, rfl⟩
      have hgap := gap_ge hg hW hW0 hR hL.le ht.le hη' (s := s') (by exact_mod_cast hs.2)
      have h1 : 0 < L - 5 * R := by linarith
      rw [mul_pow, inv_pow, div_eq_mul_inv, show (-2 - u.total .left) ^ 2 =
        (2 + u.total .left) ^ 2 by ring]
      gcongr
    calc ∫⁻ s in Ioc (0 : ℝ) t,
          ENNReal.ofReal ((wdrift (u.lastLeft L) a.realDriver s - wdrift u a.realDriver s) ^ 2)
        ≤ ∫⁻ _ in Ioc (0 : ℝ) t, ENNReal.ofReal ((2 + u.total .left) ^ 2 / (L - 5 * R) ^ 2) :=
          setLIntegral_mono' measurableSet_Ioc hle
      _ = ENNReal.ofReal ((2 + u.total .left) ^ 2 / (L - 5 * R) ^ 2) * ENNReal.ofReal t := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [div_mul_cancel₀ _ hk.ne', div_mul_eq_mul_div]
          have h1 : 0 < L - 5 * R := by linarith
          gcongr
          nlinarith [t.coe_nonneg]

/-- The chord stopped on leaving the ball of radius `R`. -/
def cut (R : ℝ) (c : Curve) : Curve := c.through (farSet R)

theorem measurable_cut (R : ℝ) : Measurable (cut R) :=
  N6_1C.measurable_through (isClosed_farSet R)

/-- **The stopped chords with and without the remote change are close.** -/
theorem tv_last {k : ℝ} (hk : 0 < k) {u : Word} (hu : u.ready) {R L : ℝ} (hR : 0 < R)
    (hRL : 5 * R < L) (hb : ∀ m ∈ u.left, |m.1| < L) (A : Set Curve) (hA : MeasurableSet A) :
    chordal k u (cut R ⁻¹' A) ≤ chordal k (u.lastLeft L) (cut R ⁻¹' A) + ENNReal.ofReal
      (Real.sqrt (Real.exp ((2 + u.total .left) ^ 2 * R ^ 2 / (L - 5 * R) ^ 2 / k) - 1)) := by
  have hC := cmp_last hk hu hR hRL hb
  have h1 := N8_2Cmp.tv_stopA_le hk hC
  have : IsProbabilityMeasure (chordal k u) := StageLaw.isProbabilityMeasure_chordal hk hu.1
  have : IsProbabilityMeasure (chordal k (u.lastLeft L)) :=
    StageLaw.isProbabilityMeasure_chordal hk hC.wr.1
  have e : ∀ v, N8_2Cmp.stopA (farSet R) k v A = chordal k v (cut R ⁻¹' A) := fun v =>
    Measure.map_apply (measurable_cut R) hA
  have : IsFiniteMeasure (N8_2Cmp.stopA (farSet R) k u) := by unfold N8_2Cmp.stopA; infer_instance
  have : IsFiniteMeasure (N8_2Cmp.stopA (farSet R) k (u.lastLeft L)) := by
    unfold N8_2Cmp.stopA; infer_instance
  have h2 := (N25_2.le_tv (μ := N8_2Cmp.stopA (farSet R) k (u.lastLeft L))
    (ν := N8_2Cmp.stopA (farSet R) k u) hA).trans h1
  rw [e, e] at h2
  have h3 := (neg_abs_le _).trans' (neg_le_neg h2)
  rw [← ENNReal.ofReal_toReal (measure_ne_top (chordal k u) _),
    ← ENNReal.ofReal_toReal (measure_ne_top (chordal k (u.lastLeft L)) _),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (Real.sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end IGBlueprint.Lib.N8_3Fin
