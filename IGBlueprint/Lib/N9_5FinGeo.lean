import IGBlueprint.Lib.N9_5FinField
import IGBlueprint.Lib.N6_5FinBranch
import IGBlueprint.Lib.N5_3FinTransfer
import IGBlueprint.Lib.N4_5ZD
import IGBlueprint.Lib.N27_1FinLaunch
import IGBlueprint.Lib.N27_1FinSecant
import IGBlueprint.Lib.N14_1PocketShift
import IGBlueprint.Lib.N15_5FinJoin

/-!
# Node 9.5, final part: the difference of the two pocket means

The two sides of a chord off the real line, read upward and downward.

* `arg_flip`: the lift of the reversed pocket chart;
* `mean_diff`: the difference of the two means is the harmonic function of the statement;
* `cover`: the points off the chord lie in the two incident pockets.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N9_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_1F (J)
open IGBlueprint.Lib.N6_5Fin (Mate)

variable {c : Curve} {p q : Pocket} {x k : ℝ}

theorem ne_zero {z : ℂ} (hz : z ∈ QuantumZipper.H) : z ≠ 0 := N7_1F.ne_zero_of_mem hz

theorem pocket_H (hp : p.ofChord c) {ζ : ℂ} (hζ : ζ ∈ QuantumZipper.H) :
    localCoord p.chart ζ ∈ QuantumZipper.H := (N4_5J.pocket_facts hp).2.1 hζ

/-- The two charts in coordinates. -/
theorem coord_flip (h : Mate c x p q) {η : ℂ} (hη : η ∈ QuantumZipper.H) :
    localCoord q.chart η = J (localCoord p.chart (J η)) := by
  have hJ := N7_1F.J_mem hη
  have h1 : pt η ∈ closure half := subset_closure (N17_2Chart.mem_half.2 hη)
  show value (q.chart (pt η)) = _
  rw [h.chart h1]
  show value (exchange (p.chart (exchange (pt η)))) = _
  rw [N6_3.exchange_pt (ne_zero hη)]
  have h2 := N17_2Chart.chart_pt (N6_5Fin.pole_dom h.fst.1) h.fst.1.2.2.2.2.1 (z := J η) hJ
  rw [show p.chart (pt (-η⁻¹)) = pt (localCoord p.chart (J η)) from h2,
    N6_3.exchange_pt (ne_zero (pocket_H h.fst.1 hJ))]
  rfl

/-- The lift of the reversed chart. -/
def turnArg (p : Pocket) (η : ℂ) : ℝ :=
  2 * π - 2 * (localCoord p.chart (J η)).arg + p.arg (J η) - 2 * η.arg

theorem argOf_J' {z : ℂ} (hz : z ≠ 0) : ArgOf (-(2 * z.arg)) (deriv J z) := by
  have hd : HasDerivAt J (-(-(z ^ 2)⁻¹)) z := (hasDerivAt_inv hz).neg
  rw [hd.deriv, neg_neg]
  refine N27_1Fin.argOf_inv' ?_
  rw [pow_two, two_mul]
  exact N4_5X.argOf_mul (N27_1Fin.argOf_arg hz) (N27_1Fin.argOf_arg hz)

theorem lift_flip (h : Mate c x p q) : Lift IGBlueprint.H (localCoord q.chart) (turnArg p) := by
  have fp := N4_5J.pocket_facts h.fst.1
  have cp := h.fst.1.2.2.2.2.2.2.2.2.2.1
  have hop : IsOpen QuantumZipper.H := QuantumZipper.isOpen_H
  have cJ := N7_1F.differentiableOn_J.continuousOn
  have hargc : ContinuousOn Complex.arg QuantumZipper.H := fun z hz =>
    (Complex.continuousAt_arg (Or.inr (ne_of_gt hz))).continuousWithinAt
  refine ⟨?_, fun z hz => ?_⟩
  · refine ContinuousOn.sub (ContinuousOn.add (continuousOn_const.sub (continuousOn_const.mul
      (hargc.comp (fp.1.continuousOn.comp cJ N7_1F.mapsTo_J) fun z hz =>
        fp.2.1 (N7_1F.J_mem hz)))) (fp.2.2.2.2.comp cJ N7_1F.mapsTo_J))
      (continuousOn_const.mul hargc)
  · have hJ := N7_1F.J_mem hz
    have hw := fp.2.1 hJ
    have h1 : HasDerivAt J (deriv J z) z :=
      (N7_1F.differentiableOn_J.differentiableAt (hop.mem_nhds hz)).hasDerivAt
    have h2 := (fp.1.differentiableAt (hop.mem_nhds hJ)).hasDerivAt
    have h3 : HasDerivAt J (deriv J (localCoord p.chart (J z))) (localCoord p.chart (J z)) :=
      (N7_1F.differentiableOn_J.differentiableAt (hop.mem_nhds hw)).hasDerivAt
    have h4 := h3.comp z (h2.comp z h1)
    have h5 : deriv (localCoord q.chart) z = _ := (h4.congr_of_eventuallyEq (by
      filter_upwards [hop.mem_nhds hz] with w hw using coord_flip h hw)).deriv
    rw [h5]
    have h6 := N4_5X.argOf_mul (argOf_J' (ne_zero hw))
      (N4_5X.argOf_mul (cp.2 _ hJ) (argOf_J' (ne_zero hz)))
    refine ⟨h6.1, h6.2.trans ?_⟩
    congr 1
    unfold cis turnArg
    rw [show ((2 * π - 2 * (localCoord p.chart (J z)).arg + p.arg (J z) - 2 * z.arg : ℝ) : ℂ) *
      Complex.I = ((-(2 * (localCoord p.chart (J z)).arg) + (p.arg (J z) + -(2 * z.arg)) : ℝ) : ℂ) *
      Complex.I + 2 * π * Complex.I by push_cast; ring, Complex.exp_periodic]

theorem tendsto_arg {t : ℝ} (ht : t ≠ 0) :
    Tendsto Complex.arg (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 (if t < 0 then π else 0)) := by
  split_ifs with h
  · have h1 := Complex.continuousWithinAt_arg_of_re_neg_of_im_zero (z := (t : ℂ)) (by simpa using h) (by simp)
    have h2 := h1.tendsto
    rw [Complex.arg_ofReal_of_neg h] at h2
    exact h2.mono_left (nhdsWithin_mono _ fun z (hz : 0 < z.im) => hz.le)
  · have h3 : 0 < t := lt_of_le_of_ne (not_lt.1 h) (Ne.symm ht)
    have h1 := (Complex.continuousAt_arg (x := (t : ℂ)) (Or.inl (by simpa using h3))).tendsto
    rw [Complex.arg_ofReal_of_nonneg h3.le] at h1
    exact h1.mono_left nhdsWithin_le_nhds

theorem coord_real (hp : p.ofChord c) {t : ℝ} (ht : t ∈ p.side.ray) :
    Tendsto (localCoord p.chart) (𝓝[QuantumZipper.H] (t : ℂ))
      (𝓝[QuantumZipper.H] ((p.atReal t : ℝ) : ℂ)) := by
  obtain ⟨r, -, hr⟩ := hp.2.2.2.2.2.1 (⟨realPt t, ⟨t, ht, rfl⟩, rfl⟩ : p.chart (realPt t) ∈ p.base)
  have e : p.atReal t = r := by unfold Pocket.atReal; rw [← hr]; rfl
  have h1 := N4_5ZD.chart_tendsto hp (x := t)
    (by rw [show p.chart (pt t) = _ from hr.symm]; exact OnePoint.coe_ne_infty _)
  rw [show p.chart (pt t) = _ from hr.symm] at h1
  rw [e]
  exact tendsto_nhdsWithin_iff.2 ⟨h1, eventually_nhdsWithin_of_forall fun z hz => pocket_H hp hz⟩

theorem lift_zero (h : Mate c x p q) {t : ℝ} (ht : t ∈ q.side.ray) :
    Tendsto (turnArg p) (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 0) := by
  have ht0 : t ≠ 0 := by rintro rfl; simp [Side.ray] at ht
  have hs := h.side
  have ht' : -t⁻¹ ∈ p.side.ray := by
    have := N6_5Fin.sym_exchange.sign t ht0 _ ht
    rw [hs, N6_6.opp_sign, neg_neg] at this
    exact this
  have hy := N14_1.pocket_atReal_mem_ray h.fst.1 ht'
  have hy0 : p.atReal (-t⁻¹) ≠ 0 := by intro e; rw [e] at hy; simp [Side.ray] at hy
  have h1 := N7_1F.tendsto_J ht0
  have h2 := (tendsto_arg hy0).comp ((coord_real h.fst.1 ht').comp h1)
  have h3 := (h.fst.1.2.2.2.2.2.2.2.2.2.2 _ ht').comp h1
  have h4 := ((((h2.const_mul 2).const_sub (2 * π)).add h3).sub ((tendsto_arg ht0).const_mul 2))
  refine (show Tendsto (turnArg p) (𝓝[QuantumZipper.H] (t : ℂ)) _ from h4).trans (le_of_eq ?_)
  congr 1
  cases hq : q.side with
  | left =>
    rw [hq] at ht hs
    have hps : p.side = .right := by cases hh : p.side <;> rw [hh] at hs <;> first | rfl | cases hs
    rw [hps] at hy
    have a : t < 0 := by simpa [Side.ray, Side.sign] using ht
    have b : 0 < p.atReal (-t⁻¹) := by simpa [Side.ray, Side.sign] using hy
    rw [ite_eq_right (not_lt.2 b.le), ite_eq_left a]; ring
  | right =>
    rw [hq] at ht hs
    have hps : p.side = .left := by cases hh : p.side <;> rw [hh] at hs <;> first | rfl | cases hs
    rw [hps] at hy
    have a : 0 < t := by simpa [Side.ray, Side.sign] using ht
    have b : p.atReal (-t⁻¹) < 0 := by simpa [Side.ray, Side.sign] using hy
    rw [ite_eq_right (not_lt.2 a.le), ite_eq_left b]; ring

/-- **The lift of the reversed pocket.** -/
theorem arg_flip (h : Mate c x p q) {η : ℂ} (hη : η ∈ QuantumZipper.H) :
    q.arg η = turnArg p η := by
  let q' : Pocket := { q with arg := turnArg p }
  have hq := h.snd.1
  have hq' : q'.ofChord (changeEnds c) :=
    ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.1,
      hq.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.1, (lift_flip h : Lift IGBlueprint.H (localCoord q.chart) (turnArg p)),
      fun t ht => lift_zero h ht⟩
  have := N5_3Fin.arg_transfer (q := q) (q' := q') hq hq' rfl (a := 1) (s := 1) one_pos one_pos
    (fun ζ _ => by simp; rfl) hη
  simpa using this.symm

/-! ### The means -/

theorem heights_left {l r y : ℝ} (hy : y ∈ Side.left.ray) :
    (Word.adjacent l r).heights k y = -(lam k * (1 + l)) := by
  have h : y < 0 := by simpa [Side.ray, Side.sign] using hy
  rw [N6_3Nest.adj_heights, ite_eq_left h, neg_mul]; rfl

theorem heights_right {l r y : ℝ} (hy : y ∈ Side.right.ray) :
    (Word.adjacent l r).heights k y = lam k * (1 + r) := by
  have h : 0 < y := by simpa [Side.ray, Side.sign] using hy
  rw [N6_3Nest.adj_heights, ite_eq_right (not_lt.2 h.le)]; rfl

/-- The mean of a pocket on the left. -/
theorem mean_left (hk : 0 < k) (hp : p.ofChord c) (hs : p.side = .left) {a r : ℝ} {m : ℂ → ℝ}
    (h : N4_5J.PointMean k (.adjacent (stripWeight k a) r) p m) {ζ : ℂ}
    (hζ : ζ ∈ QuantumZipper.H) : m (localCoord p.chart ζ) =
      two (-lam k) (-(a - π * chi k / 2)) ζ + chi k * p.arg ζ := by
  obtain ⟨u, hu, he⟩ := h
  rw [he ζ hζ, two_mean (N4_5J.changes_finite hp _) hu (fun x hx => ?_) (fun x hx => ?_) hζ]
  · have h1 : x ∉ p.side.ray := by rw [hs]; simpa [Side.ray, Side.sign] using hx.le
    rw [Pocket.pocketHeights, ite_eq_right h1, hs]; simp [Side.sign]
  · have h1 : x ∈ p.side.ray := by rw [hs]; simpa [Side.ray, Side.sign] using hx
    have h2 := N14_1.pocket_atReal_mem_ray hp h1
    rw [hs] at h2
    rw [Pocket.pocketHeights, ite_eq_left h1, heights_left h2, weight_height hk]

/-- The mean of a pocket on the right. -/
theorem mean_right (hk : 0 < k) (hp : p.ofChord c) (hs : p.side = .right) {b l : ℝ} {m : ℂ → ℝ}
    (h : N4_5J.PointMean k (.adjacent l (stripWeight k b)) p m) {ζ : ℂ}
    (hζ : ζ ∈ QuantumZipper.H) : m (localCoord p.chart ζ) =
      two (b - π * chi k / 2) (lam k) ζ + chi k * p.arg ζ := by
  obtain ⟨u, hu, he⟩ := h
  rw [he ζ hζ, two_mean (N4_5J.changes_finite hp _) hu (fun x hx => ?_) (fun x hx => ?_) hζ]
  · have h1 : x ∈ p.side.ray := by rw [hs]; simpa [Side.ray, Side.sign] using hx
    have h2 := N14_1.pocket_atReal_mem_ray hp h1
    rw [hs] at h2
    rw [Pocket.pocketHeights, ite_eq_left h1, heights_right h2, weight_height hk]
  · have h1 : x ∉ p.side.ray := by rw [hs]; simpa [Side.ray, Side.sign] using hx.le
    rw [Pocket.pocketHeights, ite_eq_right h1, hs]; simp [Side.sign]

/-- **The difference of the two means** in the coordinate of the incident pocket. -/
theorem mean_diff (hk : 0 < k) (h : Mate c x p q) {a b : ℝ} {m₁ m₂ : ℂ → ℝ}
    (h1 : N4_5J.PointMean k (.adjacent (stripWeight k a) (stripWeight k b)) p m₁)
    (h2 : N4_5J.PointMean k (.adjacent (stripWeight k b) (stripWeight k a)) q m₂) {ζ : ℂ}
    (hζ : ζ ∈ QuantumZipper.H) :
    m₁ (localCoord p.chart ζ) - 2 * lift k (localCoord p.chart ζ) -
      m₂ (J (localCoord p.chart ζ)) =
      2 * p.side.sign * (lp k + (p.side.select a b - lp k) *
        p.side.select (ζ.arg / π) (1 - ζ.arg / π)) := by
  have hJ := N7_1F.J_mem hζ
  have hJJ : J (J ζ) = ζ := N7_1F.J_J (ne_zero hζ)
  have e : J (localCoord p.chart ζ) = localCoord q.chart (J ζ) := by
    rw [coord_flip h hJ, hJJ]
  have ha : q.arg (J ζ) = p.arg ζ - 2 * (localCoord p.chart ζ).arg + 2 * ζ.arg := by
    rw [arg_flip h hJ, turnArg, hJJ, arg_J hζ]; ring
  have hl := lam_eq hk
  have hp := Real.pi_pos
  have hs := h.side
  have hsum : lam k = lp k + π * chi k / 2 := by linarith
  rw [e]
  cases hps : p.side with
  | left =>
    rw [hps] at hs
    rw [mean_left hk h.fst.1 hps h1 hζ, mean_right hk h.snd.1 hs h2 hJ, ha]
    unfold two lift
    rw [arg_J hζ, hsum]
    simp only [Side.sign, Side.select, ite_true]
    field_simp
    ring
  | right =>
    rw [hps] at hs
    rw [mean_right hk h.fst.1 hps h1 hζ, mean_left hk h.snd.1 hs h2 hJ, ha]
    unfold two lift
    rw [arg_J hζ, hsum]
    simp only [Side.sign, Side.select, reduceCtorEq, ite_false]
    field_simp
    ring

/-! ### The two sides -/

/-- A simple chord off the open rays. -/
def Fine (c : Curve) : Prop := N5_3Fin.Good c ∧ ∀ s : Side, Disjoint c.realTrace s.ray

theorem sign_ne (s : Side) : s.sign ≠ 0 := by cases s <;> norm_num [Side.sign]

theorem Fine.spec (h : Fine c) (s : Side) : N9_8.ispec c s.sign (incident c s.sign) :=
  N15_5Fin.Open.spec ⟨h.1.1, h.1.2, h.2 s⟩

theorem Fine.mate (h : Fine c) (s : Side) : ∃ q, Mate c s.sign (incident c s.sign) q := by
  obtain ⟨p, q, hp, hq⟩ := N6_5Fin.exists_mate h.1 (sign_ne s)
    fun hh => disjoint_left.1 (h.2 s) hh (N15_5Fin.sign_mem s)
  exact ⟨q, h.spec s, hq⟩

theorem dom_side (h : Fine c) (hp : p.ofChord c) : p.dom = (incident c p.side.sign).dom := by
  have hs := h.spec p.side
  have hc := h.1
  have hx : realPt p.side.sign ∉ c.trace := fun hh =>
    disjoint_left.1 (h.2 p.side) hh (N15_5Fin.sign_mem p.side)
  have hb : p.base = p.side.physicalRay :=
    N14_1.base_eq' hc.1 hc.2.1 hc.2.2.1 (h.2 _) hp rfl
  have hm : realPt p.side.sign ∈ p.base := by rw [hb]; exact ⟨_, N15_5Fin.sign_mem _, rfl⟩
  have e := N6_6Region.region_at (N6_6Region.dom_region hp) (N6_6Region.dom_region hs.1)
    (N6_6Region.dom_in hp) (N6_6Region.dom_in hs.1) (N6_6Region.dom_closed hp)
    (N6_6Region.dom_closed hs.1) hx (N6_6Region.base_closure hp hm)
    (N6_6Region.base_closure hs.1 hs.2.1)
  refine TopologicalSpace.Opens.ext (Set.ext fun z => ?_)
  have h1 := Set.ext_iff.1 e (pt z)
  have h2 : ∀ W : Window, pt z ∈ onSphere W ↔ z ∈ points W := fun W =>
    ⟨fun ⟨w, hw, he⟩ => OnePoint.coe_injective he ▸ hw, fun hz => ⟨z, hz, rfl⟩⟩
  rwa [h2, h2] at h1

/-- **The points off the chord** lie on the two sides. -/
theorem cover (h : Fine c) {y : ℂ} (hp : p.ofChord c) (hy : y ∈ points p.dom) :
    ∃ s : Side, y ∈ points (incident c s.sign).dom := ⟨p.side, dom_side h hp ▸ hy⟩

/-! ### The frozen difference -/

theorem inverse_coord (hp : p.ofChord c) {ζ : ℂ} (hζ : ζ ∈ QuantumZipper.H) :
    value (InverseOn p.chart half (pt (localCoord p.chart ζ))) = ζ := by
  have h1 : pt ζ ∈ half := N17_2Chart.mem_half.2 hζ
  have h2 := N17_2Chart.chart_pt (N6_5Fin.pole_dom hp) hp.2.2.2.2.1 (z := ζ) hζ
  have h3 : InverseOn p.chart half (pt (localCoord p.chart ζ)) ∈ half ∧
      p.chart (InverseOn p.chart half (pt (localCoord p.chart ζ))) = pt (localCoord p.chart ζ) :=
    Classical.epsilon_spec (p := fun x => x ∈ half ∧ p.chart x = pt (localCoord p.chart ζ))
      ⟨pt ζ, h1, h2⟩
  have h4 := hp.2.2.2.2.1.2 (subset_closure h3.1) (subset_closure h1) (h3.2.trans h2.symm)
  rw [h4]; rfl

theorem side_diff (hk : 0 < k) (h : Fine c) {a b : ℝ} {m₁ m₂ : ℂ → ℝ}
    (h1 : ∀ p : Pocket, p.ofChord c →
      N4_5J.PointMean k (.adjacent (stripWeight k a) (stripWeight k b)) p m₁)
    (h2 : ∀ q : Pocket, q.ofChord (changeEnds c) →
      N4_5J.PointMean k (.adjacent (stripWeight k b) (stripWeight k a)) q m₂) (s : Side) {z : ℂ}
    (hz : z ∈ stripSide c s) : m₁ (stripToH z) - 2 * lift k (stripToH z) - m₂ (J (stripToH z)) =
      differenceOnSide k a b c s z := by
  obtain ⟨q, hm⟩ := h.mate s
  have hp := hm.fst.1
  have hy : stripToH z ∈ points (incident c s.sign).dom := hz.2
  rw [← (N4_5J.pocket_facts hp).2.2.2.1] at hy
  obtain ⟨ζ, hζ, he⟩ := hy
  have hs : (incident c s.sign).side = s := N15_5Fin.spec_side hm.fst
  have hd := mean_diff hk hm (h1 _ hp) (h2 _ hm.snd.1) hζ
  rw [he, hs] at hd
  rw [hd]
  unfold differenceOnSide
  simp only [← he, inverse_coord hp hζ]

/-- **The difference of the two conditional means is the frozen difference.** -/
theorem field_diff (hk : 0 < k) (h : Fine c) {a b : ℝ} {m₁ m₂ : ℂ → ℝ}
    (h1 : ∀ p : Pocket, p.ofChord c →
      N4_5J.PointMean k (.adjacent (stripWeight k a) (stripWeight k b)) p m₁)
    (h2 : ∀ q : Pocket, q.ofChord (changeEnds c) →
      N4_5J.PointMean k (.adjacent (stripWeight k b) (stripWeight k a)) q m₂) {z : ℂ}
    (hz : z ∈ points Vstrip) (hcov : ∃ p : Pocket, p.ofChord c ∧ stripToH z ∈ points p.dom) :
    m₁ (stripToH z) - 2 * lift k (stripToH z) - m₂ (J (stripToH z)) = fieldDifference k a b c z := by
  unfold fieldDifference
  split_ifs with hl hr
  · exact side_diff hk h h1 h2 .left hl
  · exact side_diff hk h h1 h2 .right hr
  · obtain ⟨p, hp, hy⟩ := hcov
    obtain ⟨s, hs⟩ := cover h hp hy
    cases s
    · exact (hl ⟨hz, hs⟩).elim
    · exact (hr ⟨hz, hs⟩).elim

/-- A bound for the difference. -/
def bd (k a b : ℝ) : ℝ := 2 * (|lp k| + (|a - lp k| + |b - lp k|) * 2)

theorem diff_le (k a b : ℝ) (c : Curve) (z : ℂ) : |fieldDifference k a b c z| ≤ bd k a b := by
  have h0 : 0 ≤ bd k a b := by unfold bd; positivity
  have key : ∀ s, |differenceOnSide k a b c s z| ≤ bd k a b := fun s => by
    unfold differenceOnSide bd
    set ξ := value (InverseOn (incident c s.sign).chart half (pt (stripToH z)))
    have hp := Real.pi_pos
    have h1 : |ξ.arg / π| ≤ 1 := by
      rw [abs_div, abs_of_pos hp, div_le_one hp]; exact Complex.abs_arg_le_pi ξ
    have h2 : |s.select (ξ.arg / π) (1 - ξ.arg / π)| ≤ 2 := by
      rw [abs_le] at h1 ⊢
      cases s <;> simp only [Side.select, ite_true, reduceCtorEq, ite_false] <;>
        constructor <;> linarith
    have h3 : |s.select a b - lp k| ≤ |a - lp k| + |b - lp k| := by
      cases s <;> simp only [Side.select, ite_true, reduceCtorEq, ite_false]
      · linarith [abs_nonneg (b - lp k)]
      · linarith [abs_nonneg (a - lp k)]
    have h4 : |2 * s.sign| = 2 := by cases s <;> norm_num [Side.sign]
    rw [abs_mul, h4]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) zero_le_two
    rw [abs_mul]
    gcongr
  unfold fieldDifference
  split_ifs
  · exact key _
  · exact key _
  · rwa [abs_zero]

end IGBlueprint.Lib.N9_5Fin
