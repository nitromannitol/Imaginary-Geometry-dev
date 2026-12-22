import IGBlueprint.Lib.N30_4FinSMeG
import IGBlueprint.Lib.N30_4FinSMeF
import IGBlueprint.Lib.N6_4FinWords
import IGBlueprint.Lib.N27_1FinTps
import IGBlueprint.Lib.N1_1Curve

/-!
# Node 30.4, starts: small caps at a tip

For the caps of radius `2^{-j}` at the tip of a regular ray: the opening is valid and unforced for large
`j` (`ev_valid`), the cap is close to the tip (`ev_near`), the ray leaves it in a short time (`ev_time`),
and the field in the cap is read from the field on any window which contains it (`capField_restrict`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N30_4FinSMe

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.PlaneTurn N22_1Fin

/-- The radii. -/
def rad (j : ℕ) : ℝ := (1/2 : ℝ)^j

theorem rad_pos (j : ℕ) : 0 < rad j := pow_pos (by norm_num) j

theorem tendsto_rad : Tendsto rad atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem ev_rad {c : ℝ} (hc : 0 < c) : ∀ᶠ j in atTop, rad j < c := tendsto_rad.eventually (gt_mem_nhds hc)

theorem ev_eight : ∀ᶠ j in atTop, 8 * rad j < 1 := by
  filter_upwards [ev_rad (c := 1 / 8) (by norm_num)] with j hj; linarith

variable {e : PlaneRay} {s : ℝ}

/-! ### Validity -/

theorem legal_lifted {p : Seed} (hp : p.good) (hX : e.X s ∈ Icc 0 fullTurn) : (e.lifted p.ρ s).legal := by
  have hg : ∀ i : Fin 1, (CircleWord.reciprocal (-e.U s) (-e.V s) p.ρ).gap i = 2 * π - e.X s := fun i => by
    refine (gap_eq _ _ _ i).trans ?_
    unfold PlaneRay.V; ring
  unfold fullTurn at hX
  have hs : ∀ (P : Fin 1 → Prop) (_ : DecidablePred P), -2 < ∑ i : Fin 1,
      (if P i then (CircleWord.reciprocal (-e.U s) (-e.V s) p.ρ).ρ i else 0) := by
    intro P _
    rw [Fin.sum_univ_one]
    split_ifs
    · exact hp.2
    · norm_num
  refine ⟨⟨fun i j _ => ((hg i).trans (hg j).symm).le, fun i => ?_⟩, fun x _ => ⟨hs _ _, hs _ _⟩⟩
  exact (hg i).symm ▸ ⟨by linarith [hX.2], by linarith [hX.1]⟩

theorem marks_word (w v ρ : ℝ) (z : ℂ) (R x : ℝ) {y : ℝ} (hy : y ∈ (before w v ρ z R x).word.marks) :
    y = 0 ∨ y = ((before w v ρ z R x).inv (cis v)).re := by
  rw [N6_4Fin.mem_marks, word_eq] at hy
  have key : ∀ (P : Prop) [Decidable P] (m₀ : ℝ × ℝ), (∃ m ∈ (if P then [m₀] else [] : Marks), m.1 = y) → y = m₀.1 := by
    rintro P _ m₀ ⟨m, hm, rfl⟩
    split_ifs at hm
    · rw [List.mem_singleton] at hm; rw [hm]
    · simp at hm
  rcases hy with h | h | h
  · exact Or.inl h
  · exact Or.inr (key _ _ h)
  · exact Or.inr (key _ _ h)

theorem v_ne_pole (p : Seed) (R : ℝ) (i : (e.tipChart p s R).a.Idx) :
    cis ((e.tipChart p s R).a.v i) ≠ (e.tipChart p s R).poleImage := by
  have hi : (e.tipChart p s R).a.v i = -e.V s := by
    have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
    subst hi; rfl
  rw [hi]
  show cis (-e.V s) ≠ cis (-e.U s) * star (tz e s) / tz e s
  have hn : ‖cis (-e.U s)‖ = 1 := by unfold cis; exact Complex.norm_exp_ofReal_mul_I _
  unfold tz
  split_ifs with h
  · intro h'
    have h1 : cis (-e.V s) + cis (-e.U s) = 0 := by
      rw [h']; simp only [Complex.star_def, Complex.conj_I]
      rw [mul_neg, neg_div, mul_div_cancel_right₀ _ Complex.I_ne_zero, neg_add_cancel]
    rw [h1, norm_zero] at h
    linarith
  · intro h'
    apply h
    have h1 : cis (-e.V s) + cis (-e.U s) = cis (-e.U s) * (1 - Complex.I) := by
      have h2 : (1 : ℂ) + Complex.I ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this
      have h3 : star (1 + Complex.I : ℂ) = 1 - Complex.I := by simp [sub_eq_add_neg]
      rw [h', h3, div_add' _ _ _ h2, div_eq_iff h2]
      linear_combination cis (-e.U s) * Complex.I_sq
    rw [h1, norm_mul, hn, one_mul]
    have h4 := Complex.abs_re_le_norm (1 - Complex.I)
    simpa using h4

theorem ev_valid {p : Seed} (hp : p.good) (hX : e.X s ∈ Icc 0 fullTurn) :
    ∀ᶠ j in atTop, (e.tipChart p s (rad j)).valid ∧ (e.tipChart p s (rad j)).unforced := by
  set ℓ := ((e.tipChart p s 0).inv (cis (-e.V s))).re with hℓ
  have h1 : ∀ᶠ j in atTop, 7 * rad j / 4 ≠ |ℓ| := by
    by_cases h : ℓ = 0
    · refine Eventually.of_forall fun j hj => ?_
      rw [h, abs_zero] at hj
      linarith [rad_pos j]
    · filter_upwards [ev_rad (c := |ℓ| / 2) (by positivity)] with j hj hj'
      rw [← hj'] at hj
      linarith [rad_pos j]
  filter_upwards [h1, ev_eight] with j hj hj8
  have hR := rad_pos j
  have hx : |tx e p s (rad j)| = 7 * rad j / 4 := by
    rw [tx_eq]
    split_ifs
    · rw [show -7 * rad j / 4 = -(7 * rad j / 4) by ring, abs_neg, abs_of_pos (by positivity)]
    · exact abs_of_pos (by positivity)
  constructor
  · refine ⟨legal_lifted hp hX, hR, ?_, v_ne_pole p _, ?_, fun hm => ?_⟩
    · show 8 * rad j < (tz e s).im
      rw [tz_im]; exact hj8
    · show |tx e p s (rad j)| ∈ _
      rw [hx]
      show 7 * rad j / 4 ∈ Ioo (3 * rad j / 2) (2 * rad j)
      constructor <;> linarith
    · have h2 : tx e p s (rad j) = 0 ∨ tx e p s (rad j) = ℓ := marks_word _ _ _ _ _ _ hm
      rcases h2 with h2 | h2
      · rw [h2, abs_zero] at hx; linarith
      · exact hj (by rw [← hx, h2])
  · intro i
    have hg : (e.tipChart p s (rad j)).a.gap i = fullTurn - e.X s := by
      refine (gap_eq (-e.U s) (-e.V s) p.ρ i).trans ?_
      unfold PlaneRay.V fullTurn; ring
    rw [hg]
    show (_ → tx e p s (rad j) < 0) ∧ (_ → 0 < tx e p s (rad j))
    rw [tx_eq]
    constructor
    · intro h; rw [ite_eq_left h]; linarith
    · intro h; rw [ite_eq_right (not_lt.2 h.le)]; positivity

/-! ### The cap near the tip -/

theorem mem_hCap {r : ℝ} {u : ℂ} : u ∈ points (hCap r) ↔ u ∈ halfDisk r := by
  have h : IsOpen (halfDisk r) := QuantumZipper.isOpen_H.inter isOpen_ball
  show u ∈ interior (halfDisk r) ↔ _
  rw [h.interior_eq]

/-- The cap map does not depend on the radius and is continuous at the tip. -/
theorem tendsto_cap (h : Rr e s) (p : Seed) : Tendsto (e.capMap p s 0) (𝓝[QuantumZipper.H] 0) (𝓝 (e.η s)) := by
  have hz : 0 < (e.tipChart p s 0).z.im := by show 0 < (tz e s).im; rw [tz_im]; norm_num
  have h1 : Tendsto (e.tipChart p s 0).f (𝓝[QuantumZipper.H] 0) (𝓝 (cis (e.w s))) := by
    have h2 := N24_1Fin.continuousOn_f hz 0 (by simp)
    have h3 : (e.tipChart p s 0).f 0 = cis (e.w s) := (N24_1Fin.f_zero hz).trans (cis_w e s).symm
    rw [ContinuousWithinAt, h3] at h2
    exact h2.mono_left (nhdsWithin_mono _ fun u (hu : 0 < u.im) => hu.le)
  have hcl : ∀ v ∈ closure D, pt v ∈ closure disc := fun v hv =>
    image_closure_subset_closure_image OnePoint.continuous_coe ⟨v, hv, rfl⟩
  have h4 : Tendsto (fun u => pt ((e.tipChart p s 0).f u)) (𝓝[QuantumZipper.H] 0) (𝓝[closure disc] (pt (cis (e.w s)))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe (X := ℂ)).continuousAt.tendsto.comp h1, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact hcl _ (subset_closure (N24_1Fin.f_mem_D hz hu))
  have h5 : Tendsto (fun u => e.inv s (pt ((e.tipChart p s 0).f u))) (𝓝[QuantumZipper.H] 0) (𝓝 (pt (e.η s))) := by
    have h6 := h.tip.1.1.2 (pt (cis (e.w s))) (hcl _ (RadSew.mem_closure_D_cis _))
    have h7 : e.inv s (pt (cis (e.w s))) = pt (e.η s) := h.tip.2
    rw [ContinuousWithinAt, h7] at h6
    exact h6.comp h4
  exact (N1_1.continuousAt_value (e.η s)).tendsto.comp h5

/-- **The small caps are close to the tip and do not meet the past.** -/
theorem ev_near (h : Rr e s) (p : Seed) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ w ∈ halfDisk (2 * rad j),
    e.capMap p s (rad j) w ∉ e.trace s ∧ ‖e.capMap p s (rad j) w - e.η s‖ < ε := by
  have h1 := (tendsto_cap h p).eventually (ball_mem_nhds _ hε)
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  filter_upwards [ev_rad (c := δ / 2) (by positivity), ev_eight] with j hj hj8 w hw
  refine ⟨?_, ?_⟩
  · have h3 := (capMap_chart h.tip.1 p (rad_pos j) hj8 0 0).2.2.1 (mem_hCap.2 hw)
    show e.capMap p s (rad j) w ∈ e.outside s
    refine N21_3.exterior_subset_outside h.tip.1 ?_
    rw [← N21_3.exterior_eq h.tip.1]
    exact ⟨_, h3, rfl⟩
  · have h3 : w ∈ ball (0 : ℂ) δ := ball_subset_ball (by linarith) hw.2
    have h4 := h2 ⟨h3, hw.1⟩
    rw [← dist_eq_norm]
    exact h4

/-- **The ray leaves the small caps in a short time.** -/
theorem ev_time (h : Rr e s) {T : ℝ} (hg : e.geometricTo T) (hs : s < T) (p : Seed) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, (((e.tipChart p s (rad j)).time (e.inward s) : ℝ≥0) : ℝ) < δ := by
  set w : ℝ≥0 := (min (δ / 2) (T - s)).toNNReal with hw
  have hw0 : 0 < min (δ / 2) (T - s) := lt_min (by positivity) (sub_pos.2 hs)
  have hwc : (w : ℝ) = min (δ / 2) (T - s) := Real.coe_toNNReal _ hw0.le
  obtain ⟨v, hv, hne⟩ := N27_1Fin.inward_tip_move hg (s := s) (u := 0) (w := w) (Real.toNNReal_pos.2 hw0)
    (by rw [hwc]; linarith [min_le_right (δ / 2) (T - s)])
  have h0 : (e.inward s).tip 0 = cis (-e.U s) := ((reg_ow h p 0).tip_zero).trans (cis_w e s)
  rw [h0] at hne
  set o := e.tipChart p s 0
  have hz : tz e s ≠ 0 := tz_ne e s
  have hc : 0 < ‖(e.inward s).tip v * star (tz e s) - o.poleImage * tz e s‖ := by
    rw [norm_pos_iff]
    show (e.inward s).tip v * star (tz e s) - cis (-e.U s) * star (tz e s) / tz e s * tz e s ≠ 0
    rw [div_mul_cancel₀ _ hz, ← sub_mul]
    exact mul_ne_zero (sub_ne_zero.2 hne) (star_ne_zero.2 hz)
  set c := ‖(e.inward s).tip v * star (tz e s) - o.poleImage * tz e s‖
  set d := ‖(e.inward s).tip v - o.poleImage‖ + 1
  have hd : 0 < d := by positivity
  filter_upwards [ev_eight, ev_rad (c := c / d) (by positivity)] with j hj8 hj
  have h2 : (e.tipChart p s (rad j)).time (e.inward s) ≤ v := by
    refine (time_le_iff h p (rad_pos j) hj8 v).2 ⟨v, le_rfl, ?_⟩
    show 0 ≤ c - rad j * ‖(e.inward s).tip v - o.poleImage‖
    have h3 := (lt_div_iff₀ hd).1 hj
    have h4 := rad_pos j
    have h5 : rad j * d = rad j * ‖(e.inward s).tip v - o.poleImage‖ + rad j := by ring
    linarith
  have h3 : (((e.tipChart p s (rad j)).time (e.inward s) : ℝ≥0) : ℝ) ≤ w := by exact_mod_cast h2.trans hv.2
  rw [hwc] at h3
  linarith [min_le_left (δ / 2) (T - s)]

/-! ### The field in the cap -/

/-- **The field in the cap is read from any window which contains the cap.** -/
theorem capField_restrict (hf : reciprocalDisk (e.trace s) s (e.inv s)) (p : Seed) {R : ℝ} (hR : 0 < R) (hR' : 8 * R < 1)
    {U B : Window} (hB : B ≤ U) (z : ℂ) (θ : ℝ) (hm : Maps p B z R e s) (h : Fld U) :
    e.capField p s R z θ h = e.capField p s R z θ (restrictField B h) := by
  obtain ⟨h1, h2, -, h4⟩ := capMap_chart hf p hR hR' z θ
  obtain ⟨P, hP, -, hPf⟩ := N21_2Fin.pullAdd_formula_with_testValues (U := U) h1 h2 fun u hu => hB (hm u hu)
  obtain ⟨Q, hQ, -, hQf⟩ := N21_2Fin.pullAdd_formula_with_testValues (U := B) h1 h2 hm
  refine DFunLike.ext _ _ fun φ => ?_
  refine (hPf _ h4 h φ).trans (Eq.trans ?_ (hQf _ h4 (restrictField B h) φ).symm)
  rw [N21_2Fin.restrict_eval hB h (Q φ) (P φ) (funext fun y => (hP φ y).trans (hQ φ y).symm)]

theorem capField_congr {a b : PlaneRay} (h : SamePast a b s) (p : Seed) (R : ℝ) (z : ℂ) (θ : ℝ) {U : Window} (k : Fld U) :
    a.capMap p s R = b.capMap p s R ∧ a.capField p s R z θ k = b.capField p s R z θ k := by
  have h1 : a.capMap p s R = b.capMap p s R := by
    unfold PlaneRay.capMap; rw [h.inv le_rfl, tipChart_congr h]
  have h2 : a.chartTerm p s = b.chartTerm p s := by
    funext y; unfold PlaneRay.chartTerm; rw [h.jCoord le_rfl, h.extLog le_rfl, h.extLog le_rfl]
  refine ⟨h1, ?_⟩
  unfold PlaneRay.capField
  rw [h1, h2, tipChart_congr h]

end IGBlueprint.Lib.N30_4FinSMe
