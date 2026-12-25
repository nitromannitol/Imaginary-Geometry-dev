import IGBlueprint.Lib.PrintedP5TruncWeights
import IGBlueprint.Lib.PrintedP5PassStop
import IGBlueprint.Lib.PrintedP5Carry
import IGBlueprint.Lib.CurveRepMeasurable

/-!
# IG IV, Theorem 1.7, last part: the rule gives stopping times which exhaust a line

`truncSize_stop`: the size of a line at the first time at which the weighted sum of its truncated
variations reaches `n + 1`, or the line is not in the interior of the box `n`, is a stopping time of
the line, positive and reached. `truncSize_mono`, `truncSize_exhaust`: these sizes increase and
pass every time of the line. `exists_reachedStops`, `exists_lineStops`: so there is such a sequence.

The set of times is not empty because a line which stays in a box has no limit, and then already one
truncated variation is unbounded. The event that the stopping size is at most `s` is read from the
record up to `s` with all infima in `[0, ∞]`, so that the empty record gives the right answer.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N27_3Fin (arcRaw)
open IGBlueprint.Lib.N46_2Fin (Arcy size_lt)

attribute [-instance] IGBlueprint.curveTopology

local instance : BorelSpace Sph := ⟨rfl⟩

/-! ## The line -/

theorem size_le_size {a : OffRay} (ha : Arcy a) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    a.size s ≤ a.size t :=
  hst.eq_or_lt.elim (fun h => (congrArg a.size h).le) fun h => (size_lt ha hs h).le

/-- A size which the line has at the time `t` is recorded with the line up to `t`. -/
theorem sample_of_size {a : OffRay} (ha : Arcy a) {t : ℝ} (ht : 0 ≤ t) {r : ℚ} (h : a.size t = r) :
    a.sample r = some (a.liftedPart t) := by
  have h' : ∃ t : ℝ, 0 ≤ t ∧ a.size t = r := ⟨t, ht, h⟩
  have hm := (offTime_least ha.1 h').1
  have e : offTime a r = t := by
    rcases lt_trichotomy (offTime a r) t with hlt | heq | hlt
    · exact absurd (hm.2.trans h.symm) (size_lt ha hm.1 hlt).ne
    · exact heq
    · exact absurd (h.trans hm.2.symm) (size_lt ha ht hlt).ne
  unfold OffRay.sample
  rw [ite_eq_left h']
  exact congrArg (fun t => some (a.liftedPart t)) e

theorem sample_eq_some {a : OffRay} (ha : Continuous a.u) {r : ℚ} {c : Curve}
    (h : a.sample r = some c) : ∃ t : ℝ, 0 ≤ t ∧ a.size t = r ∧ c = a.liftedPart t := by
  unfold OffRay.sample at h
  split_ifs at h with h'
  have hm := (offTime_least ha h').1
  exact ⟨offTime a r, hm.1, hm.2, (Option.some.inj h).symm⟩

/-! ## The first time -/

/-- The times at which the line is to be stopped. -/
def stopSet (e : ℕ → ℝ) (K : ℕ → Set ℂ) (n : ℕ) (a : OffRay) : Set ℝ :=
  {t : ℝ | 0 ≤ t ∧ ((n : ℝ) + 1 ≤ variationSum e (a.liftedPart t) ∨ a.u t ∉ interior (K n))}

theorem truncTime_eq (e : ℕ → ℝ) (K : ℕ → Set ℂ) (n : ℕ) (a : OffRay) :
    truncTime e K n a = sInf (stopSet e K n a) := rfl

theorem bddBelow_stopSet (e : ℕ → ℝ) (K : ℕ → Set ℂ) (n : ℕ) (a : OffRay) :
    BddBelow (stopSet e K n a) := ⟨0, fun _ ht => ht.1⟩

section Ray

variable {a : OffRay} {U : Window} {u : ℂ} {K : ℕ → Set ℂ} {e : ℕ → ℝ}

theorem interior_box_mono (hK : OffBoxes U u K) : Monotone fun n => interior (K n) :=
  monotone_nat_of_le_succ fun n => interior_subset.trans (hK.step n)

theorem linePhi_continuousOn (ha : Continuous a.u) (he : ∀ k, 0 < e k)
    (hs : ∀ t : ℝ, 0 ≤ t → Summable fun k => e k * lineVar a k t) :
    ContinuousOn (linePhi e a) (Ici 0) := by
  intro t ht
  have h := linePhi_cont ha he hs (t + 1) t ⟨ht, by linarith⟩
  refine h.mono_of_mem_nhdsWithin ?_
  refine mem_nhdsWithin.2 ⟨Iio (t + 1), isOpen_Iio, lt_add_one t, fun y hy => ⟨hy.2, le_of_lt hy.1⟩⟩

theorem isClosed_stopSet (ha : Continuous a.u) (he : ∀ k, 0 < e k)
    (hs : ∀ t : ℝ, 0 ≤ t → Summable fun k => e k * lineVar a k t) (n : ℕ) :
    IsClosed (stopSet e K n a) := by
  have h1 : IsClosed (Ici (0 : ℝ) ∩ linePhi e a ⁻¹' Ici ((n : ℝ) + 1)) :=
    (linePhi_continuousOn ha he hs).preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
  have h2 : IsClosed (Ici (0 : ℝ) ∩ a.u ⁻¹' (interior (K n))ᶜ) :=
    isClosed_Ici.inter (isOpen_interior.isClosed_compl.preimage ha)
  have e' : stopSet e K n a = (Ici (0 : ℝ) ∩ linePhi e a ⁻¹' Ici ((n : ℝ) + 1)) ∪
      (Ici (0 : ℝ) ∩ a.u ⁻¹' (interior (K n))ᶜ) := by
    ext t
    exact and_or_left
  rw [e']
  exact h1.union h2

/-! ## A line which stays in a box has unbounded variation -/

theorem le_sdist_pt {z w : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) :
    2 * (‖z - w‖ / (1 + R ^ 2)) ≤ sdist (pt z) (pt w) := by
  set g := fun z : ℂ => Real.sqrt (1 + ‖z‖ ^ 2) with hg
  have hg0 : ∀ z, 0 < g z := fun z => Real.sqrt_pos.2 (by positivity)
  have hgg : 0 < g z * g w := mul_pos (hg0 z) (hg0 w)
  set x := ‖z - w‖ / (g z * g w) with hx
  have h0 : 0 ≤ x := div_nonneg (norm_nonneg _) hgg.le
  have h1 : x ≤ 1 := by
    rw [hx, div_le_one hgg]
    refine (norm_sub_le z w).trans ?_
    have h : (‖z‖ + ‖w‖) ^ 2 ≤ (g z * g w) ^ 2 := by
      rw [mul_pow, hg]
      dsimp only
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg (1 - ‖z‖ * ‖w‖)]
    exact (sq_le_sq₀ (by positivity) hgg.le).1 h
  have h2 : x ≤ Real.arcsin x := by
    have h := Real.sin_le (Real.arcsin_nonneg.2 h0)
    rwa [Real.sin_arcsin (by linarith) h1] at h
  have h3 : ‖z - w‖ / (1 + R ^ 2) ≤ x := by
    refine div_le_div_of_nonneg_left (norm_nonneg _) hgg ?_
    have hb : ∀ y : ℂ, ‖y‖ ≤ R → g y ≤ Real.sqrt (1 + R ^ 2) := fun y hy =>
      Real.sqrt_le_sqrt (by nlinarith [norm_nonneg y])
    refine (mul_le_mul (hb z hz) (hb w hw) (hg0 w).le (Real.sqrt_nonneg _)).trans_eq ?_
    exact Real.mul_self_sqrt (by positivity)
  show _ ≤ 2 * Real.arcsin x
  linarith

/-- The variation grows at least by the excess of the distance of two later points over the mesh. -/
theorem lineVar_add (ha : Continuous a.u) (k : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : 0 < t) :
    lineVar a k s + max (sdist (pt (a.u s)) (pt (a.u t)) - (1 / 2 : ℝ) ^ (k + 1)) 0 ≤
      lineVar a k t := by
  have h1 : s ∈ Icc 0 t := ⟨hs, hst⟩
  have h2 : t ∈ Icc 0 t := ⟨ht.le, le_rfl⟩
  rw [lineVar_frame ha k ht h1, lineVar_frame ha k ht h2]
  have hle : frac t s ≤ frac t t := by
    refine Subtype.coe_le_coe.1 ?_
    rw [frac_coe ht h1, frac_coe ht h2]
    exact div_le_div_of_nonneg_right hst ht.le
  have h := N4_3Rep.tv_add_le (arcRaw a.u 0 t ht.le ha.continuousOn) hle
    (show (0 : ℝ) < (1 / 2) ^ (k + 1) by positivity)
  have hp : ∀ r ∈ Icc 0 t, arcRaw a.u 0 t ht.le ha.continuousOn (frac t r) = pt (a.u r) := by
    intro r hr
    show pt (a.u (0 + (t - 0) * ((frac t r : unitInterval) : ℝ))) = _
    rw [frac_coe ht hr, zero_add, sub_zero, mul_div_cancel₀ _ ht.ne']
  rwa [hp s h1, hp t h2] at h

theorem stopSet_nonempty (hm : a.maximal U u) (hK : OffBoxes U u K) (he : ∀ k, 0 < e k)
    (hs : ∀ t : ℝ, 0 ≤ t → Summable fun k => e k * lineVar a k t) (n : ℕ) :
    (stopSet e K n a).Nonempty := by
  have ha : Continuous a.u := hm.1
  by_contra hne
  have hno : ∀ t : ℝ, 0 ≤ t → linePhi e a t < (n : ℝ) + 1 ∧ a.u t ∈ interior (K n) := by
    intro t ht
    refine ⟨lt_of_not_ge fun h => hne ⟨t, ht, Or.inl h⟩, ?_⟩
    by_contra h
    exact hne ⟨t, ht, Or.inr h⟩
  have hin : ∀ᶠ t in atTop, a.u t ∈ K n :=
    (eventually_ge_atTop 0).mono fun t ht => interior_subset (hno t ht).2
  obtain ⟨z, hzK, hz⟩ := (hK.compact n).exists_mapClusterPt (f := atTop) (u := a.u)
    (le_principal_iff.2 hin)
  have hzU : Complex.exp z ∈ points U \ {0} := ⟨hK.subset n hzK, Complex.exp_ne_zero z⟩
  have hnt : ¬Tendsto a.u atTop (𝓝 z) := fun h =>
    hm.2.2.2.2 _ hzU ((Complex.continuous_exp.tendsto z).comp h)
  rw [Metric.tendsto_nhds] at hnt
  push Not at hnt
  obtain ⟨ε, hε, hfar⟩ := hnt
  have hnear : ∃ᶠ t in atTop, a.u t ∈ Metric.ball z (ε / 2) :=
    mapClusterPt_iff_frequently.1 hz _ (Metric.ball_mem_nhds z (half_pos hε))
  obtain ⟨R, hR⟩ := (hK.compact n).isBounded.exists_norm_le
  set c := ε / (1 + R ^ 2) with hc
  have hc0 : 0 < c := div_pos hε (by positivity)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hc0) (show (1 / 2 : ℝ) < 1 by norm_num)
  have hkc : (1 / 2 : ℝ) ^ (k + 1) ≤ c / 2 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)).trans hk.le
  have hstep : ∀ T : ℝ, 0 ≤ T → ∃ T' : ℝ, 0 ≤ T' ∧ lineVar a k T + c / 2 ≤ lineVar a k T' := by
    intro T hT
    obtain ⟨s, hsT, hsn⟩ := (frequently_atTop.1 hnear) (T + 1)
    obtain ⟨t, hst, htf⟩ := (frequently_atTop.1 hfar) s
    have hs0 : 0 ≤ s := by linarith
    have ht0 : 0 < t := by linarith
    have hd : ε / 2 ≤ ‖a.u s - a.u t‖ := by
      rw [← dist_eq_norm]
      have h3 := dist_triangle (a.u t) (a.u s) z
      rw [dist_comm (a.u t) (a.u s)] at h3
      have h4 : dist (a.u s) z < ε / 2 := hsn
      linarith
    have hsd : c ≤ sdist (pt (a.u s)) (pt (a.u t)) := by
      refine le_trans ?_ (le_sdist_pt (hR _ (interior_subset (hno s hs0).2))
        (hR _ (interior_subset (hno t ht0.le).2)))
      have h5 : ε / 2 / (1 + R ^ 2) ≤ ‖a.u s - a.u t‖ / (1 + R ^ 2) :=
        div_le_div_of_nonneg_right hd (by positivity)
      have h6 : c = 2 * (ε / 2 / (1 + R ^ 2)) := by rw [hc]; ring
      linarith
    refine ⟨t, ht0.le, ?_⟩
    have h7 := lineVar_add ha k hs0 hst ht0
    have h8 := lineVar_mono ha k hT (show T ≤ s by linarith)
    have h9 : c / 2 ≤ max (sdist (pt (a.u s)) (pt (a.u t)) - (1 / 2 : ℝ) ^ (k + 1)) 0 :=
      le_max_of_le_left (by linarith)
    linarith
  have hN : ∀ N : ℕ, ∃ T : ℝ, 0 ≤ T ∧ N * (c / 2) ≤ lineVar a k T := by
    intro N
    induction N with
    | zero => exact ⟨0, le_rfl, by simpa using lineVar_nonneg a k 0⟩
    | succ N ih =>
      obtain ⟨T, hT, h⟩ := ih
      obtain ⟨T', hT', h'⟩ := hstep T hT
      refine ⟨T', hT', ?_⟩
      push_cast
      linarith
  obtain ⟨N, hN'⟩ := exists_nat_gt (((n : ℝ) + 1) / (e k * (c / 2)))
  obtain ⟨T, hT, h⟩ := hN N
  have h1 : (n : ℝ) + 1 < N * (e k * (c / 2)) :=
    (div_lt_iff₀ (mul_pos (he k) (half_pos hc0))).1 hN'
  have h2 : e k * lineVar a k T ≤ linePhi e a T := by
    rw [linePhi_eq]
    exact (hs T hT).le_tsum k fun j _ => mul_nonneg (he j).le (lineVar_nonneg a j T)
  have h3 := mul_le_mul_of_nonneg_left h (he k).le
  have h4 := (hno T hT).1
  nlinarith

theorem truncTime_mem (hm : a.maximal U u) (hK : OffBoxes U u K) (he : ∀ k, 0 < e k)
    (hs : ∀ t : ℝ, 0 ≤ t → Summable fun k => e k * lineVar a k t) (n : ℕ) :
    truncTime e K n a ∈ stopSet e K n a :=
  (isClosed_stopSet hm.1 he hs n).csInf_mem (stopSet_nonempty hm hK he hs n)
    (bddBelow_stopSet e K n a)

theorem truncTime_pos (hm : a.maximal U u) (hK : OffBoxes U u K) (he : ∀ k, 0 < e k)
    (hs : ∀ t : ℝ, 0 ≤ t → Summable fun k => e k * lineVar a k t) (n : ℕ) :
    0 < truncTime e K n a := by
  have h := truncTime_mem hm hK he hs n
  refine h.1.lt_of_ne fun h0 => ?_
  rw [← h0] at h
  rcases h.2 with h1 | h1
  · change (n : ℝ) + 1 ≤ linePhi e a 0 at h1
    rw [linePhi_zero hm.1] at h1
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · refine h1 (interior_box_mono hK (Nat.zero_le n) ?_)
    rw [hm.2.1 0 le_rfl]
    exact hK.start

/-- Before the first time neither condition holds. -/
theorem before_truncTime {n : ℕ} {t : ℝ} (ht : 0 ≤ t) (h : t < truncTime e K n a) :
    linePhi e a t < (n : ℝ) + 1 ∧ a.u t ∈ interior (K n) := by
  have hn : t ∉ stopSet e K n a := fun hc =>
    (not_le.2 h) (csInf_le (bddBelow_stopSet e K n a) hc)
  refine ⟨lt_of_not_ge fun h => hn ⟨ht, Or.inl h⟩, ?_⟩
  by_contra h'
  exact hn ⟨ht, Or.inr h'⟩

theorem truncSize_pos (hm : a.maximal U u) (hK : OffBoxes U u K) (he : ∀ k, 0 < e k)
    (hs : ∀ t : ℝ, 0 ≤ t → Summable fun k => e k * lineVar a k t) (n : ℕ) :
    0 < truncSize e K n a := by
  have h := size_lt (arcy_of_maximal hm) le_rfl (truncTime_pos hm hK he hs n)
  rwa [size_start hm.1] at h

theorem truncSize_le_succ (hm : a.maximal U u) (hK : OffBoxes U u K) (he : ∀ k, 0 < e k)
    (hs : ∀ t : ℝ, 0 ≤ t → Summable fun k => e k * lineVar a k t) (n : ℕ) :
    truncSize e K n a ≤ truncSize e K (n + 1) a := by
  refine size_le_size (arcy_of_maximal hm) (truncTime_mem hm hK he hs n).1 ?_
  refine csInf_le_csInf (bddBelow_stopSet e K n a) (stopSet_nonempty hm hK he hs (n + 1)) ?_
  rintro t ⟨ht, h | h⟩
  · refine ⟨ht, Or.inl (le_trans ?_ h)⟩
    push_cast
    linarith
  · exact ⟨ht, Or.inr fun hc => h (interior_box_mono hK (Nat.le_succ n) hc)⟩

theorem truncSize_passes (hm : a.maximal U u) (hK : OffBoxes U u K) (he : ∀ k, 0 < e k)
    (hs : ∀ t : ℝ, 0 ≤ t → Summable fun k => e k * lineVar a k t) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᶠ n in atTop, a.size t ≤ truncSize e K n a := by
  have hc : IsCompact (a.u '' Icc 0 t) := isCompact_Icc.image hm.1
  have hsub : a.u '' Icc 0 t ⊆ ⋃ n, interior (K n) := by
    rintro _ ⟨y, -, rfl⟩
    have h1 : Complex.exp (a.u y) ∈ points U := (hm.2.2.1 (mem_range_self y)).1
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hK.fill h1)
    exact mem_iUnion.2 ⟨n + 1, hK.step n hn⟩
  obtain ⟨N, hN⟩ := hc.elim_directed_cover _ (fun _ => isOpen_interior) hsub
    (interior_box_mono hK).directed_le
  obtain ⟨M, hM⟩ := exists_nat_gt (linePhi e a t)
  filter_upwards [eventually_ge_atTop (max N M)] with n hn
  refine size_le_size (arcy_of_maximal hm) ht ?_
  refine le_csInf (stopSet_nonempty hm hK he hs n) fun y hy => ?_
  by_contra hyt
  have hyt' : y ≤ t := (not_le.1 hyt).le
  rcases hy.2 with h | h
  · change (n : ℝ) + 1 ≤ linePhi e a y at h
    have h1 := linePhi_mono hm.1 he hs hy.1 hyt'
    have h2 : (M : ℝ) ≤ n := Nat.cast_le.2 (le_trans (le_max_right _ _) hn)
    linarith
  · exact h (interior_box_mono hK (le_trans (le_max_left _ _) hn) (hN ⟨y, ⟨hy.1, hyt'⟩, rfl⟩))

end Ray

/-! ## The event, read from the record -/

/-- The distance, in `[0, ∞]`, of a point of the sphere to the outside of the box. -/
def boxDist (K : Set ℂ) (p : Sph) : ℝ≥0∞ := p.elim 0 fun z => Metric.infEDist z (interior K)ᶜ

theorem continuous_boxDist {K : Set ℂ} (hK : IsCompact K) : Continuous (boxDist K) := by
  refine (OnePoint.continuous_iff _).2 ⟨?_, ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    rw [coclosedCompact_eq_cocompact]
    filter_upwards [hK.compl_mem_cocompact] with z hz
    exact (Metric.infEDist_zero_of_mem (s := (interior K)ᶜ) fun h => hz (interior_subset h)).symm
  · exact Metric.continuous_infEDist

/-- The distance of a stopped line to the outside of the box. -/
def recDist (K : Set ℂ) (c : Curve) : ℝ≥0∞ := ⨅ i : ℕ, boxDist K (c.rep (denseSeq unitInterval i))

theorem recDist_eq {K : Set ℂ} (hK : IsCompact K) (c : Curve) :
    recDist K c = ⨅ x : unitInterval, boxDist K (c.rep x) := by
  refine le_antisymm (le_iInf fun x => ?_) (le_iInf fun i => iInf_le _ _)
  exact (denseRange_denseSeq unitInterval).induction_on x
    (isClosed_le continuous_const ((continuous_boxDist hK).comp c.rep.continuous))
    fun i => iInf_le (fun i => boxDist K (c.rep (denseSeq unitInterval i))) i

/-- The weighted sum of a stopped line, in `[0, ∞]`. -/
def recPhi (e : ℕ → ℝ) (c : Curve) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (e k * Curve.truncatedVariation c.rep 1 ((1 / 2 : ℝ) ^ (k + 1)))

theorem measurable_recPhi (e : ℕ → ℝ) : Measurable (recPhi e) := by
  refine Measurable.tsum fun k => ENNReal.measurable_ofReal.comp (measurable_const.mul ?_)
  exact (CurveRepMeasurable.lsc_tv 1 (show (0 : ℝ) < (1 / 2) ^ (k + 1) by positivity)).measurable.comp
    CurveRepMeasurable.measurable_rep

theorem measurable_recDist {K : Set ℂ} (hK : IsCompact K) : Measurable (recDist K) := by
  refine Measurable.iInf fun i => (continuous_boxDist hK).measurable.comp ?_
  exact (continuous_eval_const (denseSeq unitInterval i)).measurable.comp
    CurveRepMeasurable.measurable_rep

theorem measurable_optionElim {F : Curve → ℝ≥0∞} (hF : Measurable F) (d : ℝ≥0∞) :
    Measurable fun o : Option Curve => o.elim d F := by
  intro S hS
  have e : (fun o : Option Curve => o.elim d F) ⁻¹' S =
      some '' (F ⁻¹' S) ∪ {o | o = none ∧ d ∈ S} := by
    ext o
    cases o <;> simp
  rw [e]
  refine MeasurableSet.union
    (MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨_, hF hS, rfl⟩)) ?_
  by_cases hd : d ∈ S
  · have h : {o : Option Curve | o = none ∧ d ∈ S} = {none} := by
      ext o
      simp [hd]
    rw [h]
    exact MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  · have h : {o : Option Curve | o = none ∧ d ∈ S} = ∅ := by
      ext o
      simp [hd]
    rw [h]
    exact MeasurableSet.empty

/-- The records which show that the line has been stopped. -/
def boxEvent (e : ℕ → ℝ) (K : ℕ → Set ℂ) (n : ℕ) : Set (ℚ → Option Curve) :=
  {R | (n : ℝ≥0∞) + 1 ≤ ⨆ r : ℚ, (R r).elim 0 (recPhi e)} ∪
    {R | ⨅ r : ℚ, (R r).elim ⊤ (recDist (K n)) = 0}

theorem measurableSet_boxEvent {K : ℕ → Set ℂ} (e : ℕ → ℝ) (n : ℕ) (hK : IsCompact (K n)) :
    MeasurableSet (boxEvent e K n) := by
  refine MeasurableSet.union (measurableSet_le measurable_const (Measurable.iSup fun r => ?_))
    (measurableSet_eq_fun (Measurable.iInf fun r => ?_) measurable_const)
  · exact (measurable_optionElim (measurable_recPhi e) 0).comp (measurable_pi_apply r)
  · exact (measurable_optionElim (measurable_recDist hK) ⊤).comp (measurable_pi_apply r)

/-! ## The values on a stopped line -/

theorem liftedPart_match {a : OffRay} (ha : Continuous a.u) {t : ℝ} (ht : 0 ≤ t) :
    matchCost (arcRaw a.u 0 t ht ha.continuousOn) (a.liftedPart t).rep = 0 := by
  have h : a.liftedPart t = Curve.ofRaw (arcRaw a.u 0 t ht ha.continuousOn) :=
    (N46_2Fin.lifted_eq a t).trans (arc_eq ht ha.continuousOn)
  rw [h]
  exact CurveBorel.matchCost_eq_zero_of_eqvGen
    (Quot.eqvGen_exact (N17_2Chart.ofRaw_rep (Curve.ofRaw (arcRaw a.u 0 t ht ha.continuousOn))).symm)

theorem recDist_le {a : OffRay} (ha : Continuous a.u) {K : Set ℂ} (hK : IsCompact K) {t y : ℝ}
    (hy : y ∈ Icc 0 t) :
    recDist K (a.liftedPart t) ≤ Metric.infEDist (a.u y) (interior K)ᶜ := by
  have ht : 0 ≤ t := hy.1.trans hy.2
  have hx : t * ((frac t y : unitInterval) : ℝ) = y := by
    rcases ht.eq_or_lt with h | h
    · rw [← h, zero_mul]
      exact (le_antisymm (hy.2.trans_eq h.symm) hy.1).symm
    · rw [frac_coe h hy, mul_div_cancel₀ _ h.ne']
  obtain ⟨s, hs, -, -⟩ :=
    CurveRepMeasurable.exists_match_point (liftedPart_match ha ht) (frac t y)
  rw [recDist_eq hK]
  refine (iInf_le _ s).trans_eq ?_
  rw [← hs]
  show Metric.infEDist (a.u (0 + (t - 0) * ((frac t y : unitInterval) : ℝ))) (interior K)ᶜ = _
  rw [zero_add, sub_zero, hx]

theorem le_recDist {a : OffRay} (ha : Continuous a.u) {K : Set ℂ} (hK : IsCompact K) {t : ℝ}
    (ht : 0 ≤ t) {m : ℝ≥0∞} (h : ∀ y ∈ Icc 0 t, m ≤ Metric.infEDist (a.u y) (interior K)ᶜ) :
    m ≤ recDist K (a.liftedPart t) := by
  rw [recDist_eq hK]
  refine le_iInf fun x => ?_
  have hm : matchCost (a.liftedPart t).rep (arcRaw a.u 0 t ht ha.continuousOn) = 0 := by
    rw [matchCost_comm]
    exact liftedPart_match ha ht
  obtain ⟨s, hs, -, -⟩ := CurveRepMeasurable.exists_match_point hm x
  rw [hs]
  show m ≤ Metric.infEDist (a.u (0 + (t - 0) * (s : ℝ))) (interior K)ᶜ
  rw [zero_add, sub_zero]
  exact h _ ⟨mul_nonneg ht s.2.1, mul_le_of_le_one_right ht s.2.2⟩

theorem recPhi_lifted {a : OffRay} {e : ℕ → ℝ} (he : ∀ k, 0 < e k) {t : ℝ}
    (hs : Summable fun k => e k * lineVar a k t) :
    recPhi e (a.liftedPart t) = ENNReal.ofReal (linePhi e a t) := by
  rw [linePhi_eq]
  exact (ENNReal.ofReal_tsum_of_nonneg
    (fun k => mul_nonneg (he k).le (lineVar_nonneg a k t)) hs).symm

/-! ## The stopping size is read from the record -/

theorem truncSize_le_iff {a : OffRay} {U : Window} {u : ℂ} {K : ℕ → Set ℂ} {e : ℕ → ℝ}
    (hm : a.maximal U u) (hK : OffBoxes U u K) (he : ∀ k, 0 < e k)
    (hs : ∀ t : ℝ, 0 ≤ t → Summable fun k => e k * lineVar a k t) (n : ℕ) (s : ℝ) :
    truncSize e K n a ≤ s ↔ offPast a s ∈ boxEvent e K n := by
  have ha : Continuous a.u := hm.1
  have harc := arcy_of_maximal hm
  set τ := truncTime e K n a with hτ
  have hτ0 : 0 < τ := truncTime_pos hm hK he hs n
  have hT : truncSize e K n a = a.size τ := rfl
  have hentry : ∀ (r : ℚ) (c : Curve), offPast a s r = some c →
      (r : ℝ) ≤ s ∧ ∃ t : ℝ, 0 ≤ t ∧ a.size t = r ∧ c = a.liftedPart t := by
    intro r c h
    unfold offPast at h
    split_ifs at h with hr
    exact ⟨hr, sample_eq_some ha h⟩
  constructor
  · intro hle
    have hdense : ∀ y ∈ Ico 0 τ, ∃ t ∈ Ico 0 τ, y < t ∧
        offPast a s ∈ {R | ∃ r : ℚ, R r = some (a.liftedPart t)} := by
      intro y hy
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (size_lt harc hy.1 hy.2)
      have h0 : a.size 0 ≤ r := by
        rw [size_start ha]
        have h := size_le_size harc le_rfl hy.1
        rw [size_start ha] at h
        linarith
      obtain ⟨t, ht, htr⟩ := intermediate_value_Icc hτ0.le (size_cont ha τ)
        (show (r : ℝ) ∈ Icc (a.size 0) (a.size τ) from ⟨h0, hr2.le⟩)
      have hyt : y < t := lt_of_not_ge fun h => by
        have := size_le_size harc ht.1 h
        linarith
      have htτ : t < τ := ht.2.lt_of_ne fun h => by
        rw [h] at htr
        exact hr2.ne htr.symm
      refine ⟨t, ⟨ht.1, htτ⟩, hyt, r, ?_⟩
      show offPast a s r = _
      unfold offPast
      rw [ite_eq_left ((hr2.le).trans (hT ▸ hle))]
      exact sample_of_size harc ht.1 htr
    have hmem : τ ∈ closure (Ico 0 τ) := by
      rw [closure_Ico hτ0.ne]
      exact ⟨hτ0.le, le_rfl⟩
    have hcl : closure (Ico 0 τ) = Icc 0 τ := closure_Ico hτ0.ne
    rcases (truncTime_mem hm hK he hs n).2 with h | h
    · refine Or.inl ?_
      change (n : ℝ) + 1 ≤ linePhi e a τ at h
      set S := ⨆ r : ℚ, (offPast a s r).elim 0 (recPhi e) with hS
      have h1 : ∀ y ∈ Ico 0 τ, ENNReal.ofReal (linePhi e a y) ≤ S := by
        intro y hy
        obtain ⟨t, ht, hyt, r, hr⟩ := hdense y hy
        refine le_trans (ENNReal.ofReal_le_ofReal (linePhi_mono ha he hs hy.1 hyt.le)) ?_
        refine le_iSup_of_le r ?_
        rw [hr]
        exact (recPhi_lifted he (hs t ht.1)).ge
      have h2 : ENNReal.ofReal (linePhi e a τ) ≤ S := by
        refine le_on_closure (f := fun y => ENNReal.ofReal (linePhi e a y)) (g := fun _ => S) h1
          ?_ continuousOn_const hmem
        rw [hcl]
        exact ENNReal.continuous_ofReal.comp_continuousOn
          ((linePhi_continuousOn ha he hs).mono Icc_subset_Ici_self)
      refine le_trans ?_ h2
      have e1 : (n : ℝ≥0∞) + 1 = ENNReal.ofReal ((n : ℝ) + 1) := by
        rw [ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast,
          ENNReal.ofReal_one]
      rw [e1]
      exact ENNReal.ofReal_le_ofReal h
    · refine Or.inr ?_
      set I := ⨅ r : ℚ, (offPast a s r).elim ⊤ (recDist (K n)) with hI
      have h1 : ∀ y ∈ Ico 0 τ, I ≤ Metric.infEDist (a.u y) (interior (K n))ᶜ := by
        intro y hy
        obtain ⟨t, -, hyt, r, hr⟩ := hdense y hy
        refine iInf_le_of_le r ?_
        rw [hr]
        exact recDist_le ha (hK.compact n) ⟨hy.1, hyt.le⟩
      have h2 : I ≤ Metric.infEDist (a.u τ) (interior (K n))ᶜ :=
        le_on_closure (f := fun _ => I)
          (g := fun y => Metric.infEDist (a.u y) (interior (K n))ᶜ) h1 continuousOn_const
          (Metric.continuous_infEDist.comp ha).continuousOn hmem
      rw [Metric.infEDist_zero_of_mem (s := (interior (K n))ᶜ) h] at h2
      exact le_antisymm h2 bot_le
  · intro hR
    by_contra hcon
    have hlt : s < a.size τ := hT ▸ not_le.1 hcon
    have hpos : 0 < a.size τ := by
      have h := size_lt harc le_rfl hτ0
      rwa [size_start ha] at h
    obtain ⟨t', ht', htm⟩ := intermediate_value_Icc hτ0.le (size_cont ha τ)
      (show max s 0 ∈ Icc (a.size 0) (a.size τ) from
        ⟨(size_start ha).trans_le (le_max_right _ _), max_le hlt.le hpos.le⟩)
    have ht'τ : t' < τ := ht'.2.lt_of_ne fun h => by
      rw [h] at htm
      exact (max_lt hlt hpos).ne' htm
    have hbefore : ∀ (r : ℚ) (c : Curve), offPast a s r = some c →
        ∃ t : ℝ, 0 ≤ t ∧ t ≤ t' ∧ c = a.liftedPart t := by
      intro r c h
      obtain ⟨hr, t, ht, htr, hc⟩ := hentry r c h
      refine ⟨t, ht, le_of_not_gt fun h' => ?_, hc⟩
      have h1 := size_lt harc ht'.1 h'
      rw [htm, htr] at h1
      exact (not_lt.2 (hr.trans (le_max_left _ _))) h1
    rcases hR with hR | hR
    · have h1 : (⨆ r : ℚ, (offPast a s r).elim 0 (recPhi e)) ≤
          ENNReal.ofReal (linePhi e a t') := by
        refine iSup_le fun r => ?_
        rcases h : offPast a s r with _ | c
        · exact bot_le
        · obtain ⟨t, ht, htt, rfl⟩ := hbefore r c h
          show recPhi e (a.liftedPart t) ≤ _
          rw [recPhi_lifted he (hs t ht)]
          exact ENNReal.ofReal_le_ofReal (linePhi_mono ha he hs ht htt)
      have h2 := (before_truncTime ht'.1 ht'τ).1
      have h3 : (n : ℝ≥0∞) + 1 ≤ ENNReal.ofReal (linePhi e a t') := le_trans hR h1
      have e1 : (n : ℝ≥0∞) + 1 = ENNReal.ofReal ((n : ℝ) + 1) := by
        rw [ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast,
          ENNReal.ofReal_one]
      rw [e1] at h3
      exact absurd h3 (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 h2))
    · obtain ⟨y0, hy0, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t')).exists_isMinOn
        (nonempty_Icc.2 ht'.1)
        (f := fun y => Metric.infEDist (a.u y) (interior (K n))ᶜ)
        (Metric.continuous_infEDist.comp ha).continuousOn
      have hy0in : a.u y0 ∈ interior (K n) :=
        (before_truncTime hy0.1 (hy0.2.trans_lt ht'τ)).2
      have hmpos : Metric.infEDist (a.u y0) (interior (K n))ᶜ ≠ 0 := fun h =>
        (Metric.mem_iff_infEDist_zero_of_closed isOpen_interior.isClosed_compl).2 h hy0in
      have h1 : Metric.infEDist (a.u y0) (interior (K n))ᶜ ≤
          ⨅ r : ℚ, (offPast a s r).elim ⊤ (recDist (K n)) := by
        refine le_iInf fun r => ?_
        rcases h : offPast a s r with _ | c
        · exact le_top
        · obtain ⟨t, ht, htt, rfl⟩ := hbefore r c h
          exact le_recDist ha (hK.compact n) ht fun y hy => hmin ⟨hy.1, hy.2.trans htt⟩
      change (⨅ r : ℚ, (offPast a s r).elim ⊤ (recDist (K n))) = 0 at hR
      rw [hR] at h1
      exact hmpos (le_antisymm h1 bot_le)

/-! ## The stopping times -/

section Trunc

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {U : Window}
  {u : ℂ} {K : ℕ → Set ℂ} {a : Ω → OffRay} {e : ℕ → ℝ}

/-- **The truncations are stopping times** of the line alone, positive and reached. -/
theorem truncSize_stop (hK : OffBoxes U u K) (ha : AEMeasurable a P)
    (hm : ∀ᵐ x ∂P, (a x).maximal U u) (he : OffWeights P a e) (n : ℕ) :
    ReachedStop P a fun x => truncSize e K n (a x) := by
  have hiff : ∀ s : ℝ, ∀ᵐ x ∂P,
      (truncSize e K n (a x) ≤ s ↔ offPast (a x) s ∈ boxEvent e K n) := by
    intro s
    filter_upwards [hm, he.fin] with x h1 h2
    exact truncSize_le_iff h1 hK he.pos h2 n s
  have hB := measurableSet_boxEvent e n (hK.compact n)
  have hT : AEMeasurable (fun x => truncSize e K n (a x)) P := by
    have h : NullMeasurable (fun x => truncSize e K n (a x)) P := by
      refine measurable_of_Iic (δ := NullMeasurableSpace Ω P) fun s => ?_
      have h1 : NullMeasurableSet ((fun x => PassStop.pastOf (a x) s) ⁻¹' boxEvent e K n) P :=
        ((PassStop.measurable_pastOf s).comp_aemeasurable ha).nullMeasurableSet_preimage hB
      refine h1.congr (Filter.eventuallyEq_set.2 ?_)
      filter_upwards [hm, hiff s] with x h2 h3
      show PassStop.pastOf (a x) s ∈ boxEvent e K n ↔ truncSize e K n (a x) ≤ s
      rw [PassStop.pastOf_eq (arcy_of_maximal h2)]
      exact h3.symm
    exact h.aemeasurable
  refine ⟨⟨hT, fun s => ?_⟩, ?_⟩
  · exact ⟨(fun x => offPast (a x) s) ⁻¹' boxEvent e K n,
      MeasurableSpace.measurableSet_comap.2 ⟨_, hB, rfl⟩, hiff s⟩
  · filter_upwards [hm, he.fin] with x h1 h2
    exact ⟨truncSize_pos h1 hK he.pos h2 n, truncTime e K n (a x),
      (truncTime_mem h1 hK he.pos h2 n).1, rfl⟩

/-- The truncations increase. -/
theorem truncSize_mono (hK : OffBoxes U u K) (hm : ∀ᵐ x ∂P, (a x).maximal U u)
    (he : OffWeights P a e) : ∀ᵐ x ∂P, Monotone fun n => truncSize e K n (a x) := by
  filter_upwards [hm, he.fin] with x h1 h2
  exact monotone_nat_of_le_succ fun n => truncSize_le_succ h1 hK he.pos h2 n

/-- **The truncations exhaust the line.** -/
theorem truncSize_exhaust (hK : OffBoxes U u K) (hm : ∀ᵐ x ∂P, (a x).maximal U u)
    (he : OffWeights P a e) :
    ∀ᵐ x ∂P, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (a x).size t ≤ truncSize e K n (a x) := by
  filter_upwards [hm, he.fin] with x h1 h2
  intro t ht
  exact truncSize_passes h1 hK he.pos h2 ht

/-- **There are stopping times which exhaust the line.** -/
theorem exists_reachedStops (ha : AEMeasurable a P) (hm : ∀ᵐ x ∂P, (a x).maximal U u) :
    ∃ T : ℕ → Ω → ℝ, (∀ n, ReachedStop P a (T n)) ∧ (∀ᵐ x ∂P, Monotone fun n => T n x) ∧
      ∀ᵐ x ∂P, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (a x).size t ≤ T n x := by
  have hu : ({u} : Set ℂ) ⊆ Complex.exp ⁻¹' points U := by
    obtain ⟨x, hx⟩ := hm.exists
    rintro _ rfl
    have h := (hx.2.2.1 (mem_range_self 0)).1
    change Complex.exp ((a x).u 0) ∈ points U at h
    rwa [hx.2.1 0 le_rfl] at h
  obtain ⟨K, hK⟩ := exists_offBoxes U isCompact_singleton hu
  obtain ⟨e, he⟩ := exists_offWeights ha hm
  have hKu := hK u (mem_singleton u)
  exact ⟨fun n x => truncSize e K n (a x), fun n => truncSize_stop hKu ha hm he n,
    truncSize_mono hKu hm he, truncSize_exhaust hKu hm he⟩

end Trunc

/-- The same for a line which is a function of the field. `ReachedStop b.law F` is `LineStop b F`,
word for word. -/
theorem exists_lineStops {b : Background} {p : Seed} (hb : offCoreFits b p) (hp : p.good)
    (hk : p.q < 4) {u : ℂ} {v : ℝ} {F : Fld b.U → OffRay} (hF : OffGraph b p u v F) :
    ∃ T : ℕ → Fld b.U → ℝ, (∀ n, ReachedStop b.law F (T n)) ∧
      (∀ᵐ f ∂b.law, Monotone fun n => T n f) ∧
      ∀ᵐ f ∂b.law, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (F f).size t ≤ T n f := by
  have : IsProbabilityMeasure b.law := Bgd.isProb (hb.imp_left And.left) hp ⟨hp.1, hk⟩
  exact exists_reachedStops hF.1.aemeasurable (hF.2.mono fun f hf => hf.1.1)

end IGBlueprint.PrintedP5
