import IGBlueprint.Lib.N27_2Lift

/-!
# Node 27.4: extension of a pair angle from a disk to the plane

The pair angle of a plane homeomorphism on a closed disk extends to all distinct pairs of the plane.
Both points of a pair are scaled into the disk by one common factor, and the angle is lifted back.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE


/-- The point `z` scaled by `c` about `p`. -/
def scalePt (p : ℂ) (c : ℝ) (z : ℂ) : ℂ := p + (c : ℂ) * (z - p)

/-- The common scale of a pair at time `t`: into the disk at time zero, no change at time one. -/
def pairScale (p : ℂ) (r t : ℝ) (z w : ℂ) : ℝ :=
  (1 - t) * (r / max r (max (dist z p) (dist w p))) + t

theorem scalePt_one (p z : ℂ) : scalePt p 1 z = z := by
  unfold scalePt
  rw [Complex.ofReal_one, one_mul, add_sub_cancel]

theorem scalePt_ne {p z w : ℂ} {c : ℝ} (hc : c ≠ 0) (h : z ≠ w) : scalePt p c z ≠ scalePt p c w := by
  unfold scalePt
  intro he
  have h1 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hc) (add_left_cancel he)
  exact h (sub_left_inj.1 h1)

theorem pairScale_pos {p : ℂ} {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (z w : ℂ) :
    0 < pairScale p r t z w := by
  have h1 : 0 < r / max r (max (dist z p) (dist w p)) := div_pos hr (lt_max_of_lt_left hr)
  unfold pairScale
  rcases ht.1.eq_or_lt with h | h
  · rw [← h, sub_zero, one_mul, add_zero]
    exact h1
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) h1.le) h

theorem pairScale_symm (p : ℂ) (r t : ℝ) (z w : ℂ) : pairScale p r t z w = pairScale p r t w z := by
  unfold pairScale
  rw [max_comm (dist z p)]

theorem pairScale_one (p : ℂ) (r : ℝ) (z w : ℂ) : pairScale p r 1 z w = 1 := by
  unfold pairScale
  rw [sub_self, zero_mul, zero_add]

theorem pairScale_of_mem {p : ℂ} {r : ℝ} (hr : 0 < r) (t : ℝ) {z w : ℂ}
    (hz : z ∈ Metric.closedBall p r) (hw : w ∈ Metric.closedBall p r) : pairScale p r t z w = 1 := by
  unfold pairScale
  rw [max_eq_left (max_le (Metric.mem_closedBall.1 hz) (Metric.mem_closedBall.1 hw)),
    div_self hr.ne', mul_one, sub_add_cancel]

theorem scalePt_zero_mem {p : ℂ} {r : ℝ} (hr : 0 < r) (z w : ℂ) :
    scalePt p (pairScale p r 0 z w) z ∈ Metric.closedBall p r := by
  have hm : 0 < max r (max (dist z p) (dist w p)) := lt_max_of_lt_left hr
  have h1 : pairScale p r 0 z w = r / max r (max (dist z p) (dist w p)) := by
    unfold pairScale
    rw [sub_zero, one_mul, add_zero]
  have h2 : 0 ≤ r / max r (max (dist z p) (dist w p)) := (div_pos hr hm).le
  rw [Metric.mem_closedBall, h1, dist_eq_norm]
  unfold scalePt
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg h2, ← dist_eq_norm,
    div_mul_eq_mul_div, div_le_iff₀ hm]
  exact mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) hr.le

theorem continuous_pairScale {X : Type*} [TopologicalSpace X] {p : ℂ} {r : ℝ} (hr : 0 < r)
    {t : X → ℝ} {z w : X → ℂ} (ht : Continuous t) (hz : Continuous z) (hw : Continuous w) :
    Continuous fun x => pairScale p r (t x) (z x) (w x) :=
  ((continuous_const.sub ht).mul (continuous_const.div
    (continuous_const.max ((hz.dist continuous_const).max (hw.dist continuous_const)))
    fun x => (lt_max_of_lt_left hr : 0 < max r (max (dist (z x) p) (dist (w x) p))).ne')).add ht

theorem continuous_scalePt {X : Type*} [TopologicalSpace X] {p : ℂ} {c : X → ℝ} {z : X → ℂ}
    (hc : Continuous c) (hz : Continuous z) : Continuous fun x => scalePt p (c x) (z x) :=
  continuous_const.add ((Complex.continuous_ofReal.comp hc).mul (hz.sub continuous_const))

theorem extend_pair {p : ℂ} {r : ℝ} (hr : 0 < r) {W : ℂ ≃ₜ ℂ} {L : ℂ → ℂ → ℝ}
    (hL : PairLift (Metric.closedBall p r) W L) :
    ∃ J : ℂ → ℂ → ℝ, PairLift univ W J ∧
      ∀ z ∈ Metric.closedBall p r, ∀ w ∈ Metric.closedBall p r, z ≠ w → J z w = L z w := by
  let D : Set (ℂ × ℂ) := {q | q.1 ∈ univ ∧ q.2 ∈ univ ∧ q.1 ≠ q.2}
  let c : unitInterval × D → ℝ := fun x => pairScale p r x.1 x.2.val.1 x.2.val.2
  let Z : unitInterval × D → ℂ := fun x => scalePt p (c x) x.2.val.1
  let T : unitInterval × D → ℂ := fun x => scalePt p (c x) x.2.val.2
  have c0 : Continuous fun x : unitInterval × D => ((x.1 : unitInterval) : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have c1 : Continuous fun x : unitInterval × D => x.2.val.1 :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have c2 : Continuous fun x : unitInterval × D => x.2.val.2 :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
  have cc : Continuous c := continuous_pairScale hr c0 c1 c2
  have cZ : Continuous Z := continuous_scalePt cc c1
  have cT : Continuous T := continuous_scalePt cc c2
  have hZT : ∀ x, Z x ≠ T x := fun x => scalePt_ne (pairScale_pos hr x.1.2 _ _).ne' x.2.property.2.2
  let q : unitInterval × D → ℂ := fun x => (W (T x) - W (Z x)) / (T x - Z x)
  have hTZ : ∀ x, T x - Z x ≠ 0 := fun x => sub_ne_zero.2 (hZT x).symm
  have cq : Continuous q :=
    ((W.continuous.comp cT).sub (W.continuous.comp cZ)).div (cT.sub cZ) hTZ
  have hne : ∀ x, q x ≠ 0 := fun x =>
    div_ne_zero (sub_ne_zero.2 (W.injective.ne (hZT x).symm)) (hTZ x)
  have cu : Continuous (fun x => N4_2.unit (q x)) := by
    refine continuous_induced_rng.mpr ?_
    exact (cq.div (Complex.continuous_ofReal.comp cq.norm) (fun x => by
      change (‖q x‖ : ℂ) ≠ 0
      exact_mod_cast norm_ne_zero_iff.mpr (hne x))).congr (fun x => (N4_2.coe_unit (hne x)).symm)
  let H₀ : C(unitInterval × D, Circle) := ⟨_, cu⟩
  have h0Z : ∀ d : D, Z (0, d) ∈ Metric.closedBall p r := fun d => scalePt_zero_mem hr _ _
  have h0T : ∀ d : D, T (0, d) ∈ Metric.closedBall p r := fun d => by
    show scalePt p (pairScale p r 0 d.val.1 d.val.2) d.val.2 ∈ Metric.closedBall p r
    rw [pairScale_symm]
    exact scalePt_zero_mem hr _ _
  have c00 : Continuous fun d : D => ((0 : unitInterval), d) := continuous_const.prodMk continuous_id
  let A : C(D, ℝ) := ⟨fun d => L (Z (0, d)) (T (0, d)),
    hL.1.comp_continuous (f := fun d : D => (Z (0, d), T (0, d)))
      ((cZ.comp c00).prodMk (cT.comp c00)) fun d => ⟨h0Z d, h0T d, hZT (0, d)⟩⟩
  have hh : ∀ d, H₀ (0, d) = Circle.exp (A d) := fun d =>
    (N4_2.exp_eq_unit (hL.2 _ (h0Z d) _ (h0T d) (hZT (0, d))).1).symm
  let R := Circle.isCoveringMap_exp.liftHomotopy H₀ A hh
  have he : ∀ (t : unitInterval) (d : D), Circle.exp (R (t, d)) = N4_2.unit (q (t, d)) := fun t d =>
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H₀ A hh) (t, d)
  have hr0 : ∀ d : D, R (0, d) = L (Z (0, d)) (T (0, d)) := fun d =>
    Circle.isCoveringMap_exp.liftHomotopy_zero H₀ A hh d
  have cR : ∀ d : D, Continuous fun t : unitInterval => R (t, d) := fun d =>
    R.continuous.comp (continuous_id.prodMk continuous_const)
  have hq1 : ∀ (t : unitInterval) (d : D), c (t, d) = 1 →
      q (t, d) = (W d.val.2 - W d.val.1) / (d.val.2 - d.val.1) := fun t d h => by
    have hz1 : Z (t, d) = d.val.1 := by
      show scalePt p (c (t, d)) d.val.1 = d.val.1
      rw [h, scalePt_one]
    have hw1 : T (t, d) = d.val.2 := by
      show scalePt p (c (t, d)) d.val.2 = d.val.2
      rw [h, scalePt_one]
    show (W (T (t, d)) - W (Z (t, d))) / (T (t, d) - Z (t, d)) = _
    rw [hz1, hw1]
  let J : ℂ → ℂ → ℝ := fun z w => if h : (z, w) ∈ D then R (1, ⟨(z, w), h⟩) else 0
  have hJ : ∀ d : D, J d.val.1 d.val.2 = R (1, d) := fun d => dif_pos d.property
  refine ⟨J, ⟨?_, fun z _ w _ hzw => ?_⟩, fun z hz w hw hzw => ?_⟩
  · change ContinuousOn (Function.uncurry J) D
    rw [continuousOn_iff_continuous_domRestrict]
    exact (R.continuous.comp (continuous_const.prodMk continuous_id)).congr fun d => (hJ d).symm
  · let d : D := ⟨(z, w), mem_univ _, mem_univ _, hzw⟩
    let d' : D := ⟨(w, z), mem_univ _, mem_univ _, hzw.symm⟩
    rw [show J z w = R (1, d) from hJ d, show J w z = R (1, d') from hJ d']
    have hZ' : ∀ t, Z (t, d') = T (t, d) := fun t => by
      show scalePt p (pairScale p r t w z) w = scalePt p (pairScale p r t z w) w
      rw [pairScale_symm]
    have hT' : ∀ t, T (t, d') = Z (t, d) := fun t => by
      show scalePt p (pairScale p r t w z) z = scalePt p (pairScale p r t z w) z
      rw [pairScale_symm]
    have hqq : ∀ t, q (t, d) = q (t, d') := fun t => by
      show (W (T (t, d)) - W (Z (t, d))) / (T (t, d) - Z (t, d)) =
        (W (T (t, d')) - W (Z (t, d'))) / (T (t, d') - Z (t, d'))
      rw [hZ' t, hT' t, ← neg_sub (W (T (t, d))), ← neg_sub (T (t, d)), neg_div_neg_eq]
    constructor
    · refine N27_2.arg_of_exp_unit (div_ne_zero (sub_ne_zero.2 (W.injective.ne hzw.symm))
        (sub_ne_zero.2 hzw.symm)) ((he 1 d).trans (congrArg _ (hq1 1 d ?_)))
      exact pairScale_one _ _ _ _
    · have h1 := N4_2.increment_eq (cR d) (cR d') fun t =>
        (he t d).trans ((congrArg N4_2.unit (hqq t)).trans (he t d').symm)
      have h2 : R (0, d) = R (0, d') := by
        rw [hr0, hr0, hZ' 0, hT' 0]
        exact (hL.2 _ (h0Z d) _ (h0T d) (hZT (0, d))).2
      change R (1, d) - R (0, d) = R (1, d') - R (0, d') at h1
      rw [h2] at h1
      exact sub_left_inj.1 h1
  · let d : D := ⟨(z, w), mem_univ _, mem_univ _, hzw⟩
    rw [show J z w = R (1, d) from hJ d]
    have hc1 : ∀ t, c (t, d) = 1 := fun t => pairScale_of_mem hr _ hz hw
    have h1 := N4_2.increment_eq (cR d) (continuous_const (y := L z w)) fun t =>
      (he t d).trans ((congrArg N4_2.unit (hq1 t d (hc1 t))).trans
        (N4_2.exp_eq_unit (hL.2 z hz w hw hzw).1).symm)
    have h2 : R (0, d) = L z w := by
      rw [hr0]
      show L (scalePt p (c (0, d)) z) (scalePt p (c (0, d)) w) = L z w
      rw [hc1 0, scalePt_one, scalePt_one]
    change R (1, d) - R (0, d) = L z w - L z w at h1
    rw [sub_self, h2, sub_eq_zero] at h1
    exact h1

end IGBlueprint.Lib.N27_4
