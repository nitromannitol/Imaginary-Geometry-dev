import IGBlueprint.Lib.N10_9FinClo

/-!
# Node 10.9: closeness near an edge sent into the wall line
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal

namespace IGBlueprint.Lib.N10_9Fin

open IGBlueprint IGBlueprint.Lib.N10_7Fin IGBlueprint.Lib.N5_3Fin
open IGBlueprint.Lib.N9_3Fin (lg lg_spec lg_logPoint continuousOn_lg logPoint_mem logPoint_half
  continuous_logPoint isClosed_Sclosed)

variable {Φ : SphereMap}

/-- The point of the wall line `s` on the level of `z`. -/
def foot (s : Side) (z : ℂ) : ℂ := ⟨z.re, bankCoord s⟩

theorem norm_foot (s : Side) (z : ℂ) : ‖z - foot s z‖ = |z.im - bankCoord s| := by
  have e : z - foot s z = ((z.im - bankCoord s : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [foot]
  rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem norm_foot_sub (s : Side) (z w : ℂ) : ‖foot s z - foot s w‖ = |z.re - w.re| := by
  have e : foot s z - foot s w = ((z.re - w.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [foot]
  rw [e, Complex.norm_real, Real.norm_eq_abs]

/-- The half-disk cut off by a circle around a bank point. -/
def hd (x r : ℝ) : Set ℂ := {u | u ∈ H ∧ ‖u - x‖ < r}

theorem hd_sub (x r : ℝ) : hd x r ⊆ H := fun _ h => h.1

theorem isOpen_hd (x r : ℝ) : IsOpen (hd x r) :=
  N1_1.isOpen_H.inter (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)

theorem convex_hd (x r : ℝ) : Convex ℝ (hd x r) := by
  have e : hd x r = H ∩ ball (x : ℂ) r := by ext u; simp [hd, dist_eq_norm]
  rw [e]
  exact (convex_halfSpace_im_gt 0).inter (convex_ball _ _)

theorem clos_hd {x r : ℝ} {p : Sph} (hp : p ∈ closure (pt '' hd x r)) :
    ∃ u : ℂ, p = pt u ∧ 0 ≤ u.im ∧ ‖u - x‖ ≤ r := by
  have hc : IsCompact {u : ℂ | 0 ≤ u.im ∧ ‖u - x‖ ≤ r} := by
    have e : {u : ℂ | 0 ≤ u.im ∧ ‖u - x‖ ≤ r} = closedBall (x : ℂ) r ∩ {u | 0 ≤ u.im} := by
      ext u; simp [dist_eq_norm, and_comm]
    rw [e]
    exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have h1 : closure (pt '' hd x r) ⊆ pt '' {u : ℂ | 0 ≤ u.im ∧ ‖u - x‖ ≤ r} :=
    closure_minimal (image_mono fun u hu => ⟨le_of_lt hu.1, hu.2.le⟩)
      (hc.image OnePoint.continuous_coe).isClosed
  obtain ⟨u, hu, rfl⟩ := h1 hp
  exact ⟨u, rfl, hu⟩

/-- The bank images in the window lie in the wall line. -/
def Flat (Φ : SphereMap) (s : Side) (A : ℝ) : Prop :=
  ∀ y ∈ bankLog Φ s, |y.re| ≤ A → y.im = bankCoord s

/-- **The level segment from a point of the half-disk meets the image of the circle.** -/
theorem flat_foot {A ω ω₁ : ℝ} (hω : 0 ≤ ω) (hω1 : ω ≤ 1)
    (hr : ∀ z ∈ win0 (A + 1), ∀ q ∈ closure half,
      ‖toRound (logPoint z) - toRound q‖ ≤ ω₁ → q ≠ pt 0 ∧ q ≠ pole ∧ ‖z - lg q‖ ≤ ω)
    (hΦ : Zp Φ) {s : Side} {x r : ℝ} (hx : x ∈ s.ray) (hr0 : 0 < r) (hr1 : r < |x|)
    (hs : ∀ p ∈ circ x r, ∀ q ∈ circ x r, ‖toRound (Φ p) - toRound (Φ q)‖ ≤ ω₁)
    (hf : Flat Φ s (A + 2)) {u : ℂ} (hu : u ∈ hd x r) (hA : |(G Φ u).re| ≤ A + 1) :
    ‖G Φ u - foot s (G Φ u)‖ ≤ ω ∧
      ‖lg (Φ (pt ((x + r : ℝ) : ℂ))) - foot s (G Φ u)‖ ≤ 2 * ω := by
  have hray : ∀ t : ℝ, |t - x| ≤ r → t ∈ s.ray := fun t ht => by
    have h1 : 0 < s.sign * x := hx
    show 0 < s.sign * t
    rw [abs_le] at ht
    cases s
    · simp only [Side.sign] at h1 ⊢
      have : |x| = -x := abs_of_neg (by linarith)
      linarith
    · simp only [Side.sign] at h1 ⊢
      have : |x| = x := abs_of_pos (by linarith)
      linarith
  obtain ⟨g1, g2⟩ := G_spec hΦ hu.1
  set z := G Φ u with hz
  set S := G Φ '' hd x r with hS
  have hSo : S ⊆ Sopen := by rintro _ ⟨v, hv, rfl⟩; exact (G_spec hΦ hv.1).1
  set o := foot s.opp z with ho
  have hoim : o ∉ Sopen := bank_not_open (s := s.opp) rfl
  set Y := segment ℝ z o with hY
  have hYf : ∀ y ∈ Y, y ∈ Sclosed ∧ y.re = z.re ∧ |z.im - bankCoord s| ≤ |y.im - bankCoord s| := by
    intro y hy
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hy
    have e1 : (a • z + b • o).re = z.re := by
      simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul, ho, foot]
      rw [← add_mul, hab, one_mul]
    have e2 : (a • z + b • o).im = a * z.im + b * bankCoord s.opp := by
      simp only [Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul, ho, foot]
    obtain ⟨q1, q2⟩ := g1
    have hb' : a = 1 - b := by linarith
    refine ⟨?_, e1, ?_⟩
    · show 0 ≤ _ ∧ _ ≤ π
      rw [e2]
      cases s
      · show 0 ≤ a * z.im + b * 0 ∧ a * z.im + b * 0 ≤ π
        constructor <;> nlinarith [Real.pi_pos]
      · show 0 ≤ a * z.im + b * π ∧ a * z.im + b * π ≤ π
        constructor <;> nlinarith [Real.pi_pos]
    · rw [e2]
      cases s
      · show |z.im - π| ≤ |a * z.im + b * 0 - π|
        rw [abs_of_neg (by linarith), abs_of_nonpos (by nlinarith)]
        nlinarith
      · show |z.im - 0| ≤ |a * z.im + b * π - 0|
        rw [abs_of_pos (by linarith), abs_of_nonneg (by nlinarith)]
        nlinarith
  obtain ⟨y, hyY, hyc, hyn⟩ : ∃ y ∈ Y, y ∈ closure S ∧ y ∉ S := by
    by_contra hn
    push Not at hn
    have h1 : Y ⊆ S := (convex_segment z o).isPreconnected.subset_of_closure_inter_subset
      (G_open hΦ (isOpen_hd x r) (hd_sub x r)) ⟨z, left_mem_segment _ _ _, u, hu, rfl⟩
      fun y hy => hn y hy.2 hy.1
    exact hoim (hSo (h1 (right_mem_segment _ _ _)))
  obtain ⟨hyS, hyre, hyim⟩ := hYf y hyY
  obtain ⟨p, hp, hpy⟩ := limit_pt hΦ (hd_sub x r) hyc
  obtain ⟨v, rfl, hv0, hvr⟩ := clos_hd hp
  have hyim0 : y.im ≠ bankCoord s := fun h => by
    rw [h, sub_self, abs_zero] at hyim
    have h2 : z.im = bankCoord s := by linarith [abs_nonpos_iff.1 hyim]
    exact bank_not_open h2 g1
  have hvc : pt v ∈ circ x r := by
    refine mem_circ.2 ⟨hv0, ?_⟩
    rcases hvr.lt_or_eq with hlt | h
    swap
    · exact h
    exfalso
    rcases hv0.lt_or_eq with h0 | h0
    · refine hyn ⟨v, ⟨h0, hlt⟩, ?_⟩
      show lg (Φ (pt v)) = y
      rw [hpy, lg_logPoint hyS]
    · have e : v = (v.re : ℂ) := by apply Complex.ext <;> simp [← h0]
      have h1 : v.re ∈ s.ray := hray _ (by
        have := Complex.abs_re_le_norm (v - x)
        rw [Complex.sub_re, Complex.ofReal_re] at this
        linarith)
      refine hyim0 (hf y ⟨hyS, _, subset_closure ⟨v.re, h1, ?_⟩, hpy⟩ (by rw [hyre]; linarith))
      rw [e]; rfl
  have hqc : pt ((x + r : ℝ) : ℂ) ∈ circ x r := by
    refine mem_circ.2 ⟨by simp, ?_⟩
    rw [Complex.ofReal_add, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hqr : pt ((x + r : ℝ) : ℂ) ∈ closure s.physicalRay :=
    subset_closure ⟨x + r, hray _ (by rw [add_sub_cancel_left, abs_of_pos hr0]), rfl⟩
  obtain ⟨n0, n1, n2⟩ := hr y ⟨hyS, by rw [hyre]; exact hA⟩ (Φ (pt ((x + r : ℝ) : ℂ)))
    (hΦ.maps (N5_2Fin.ray_closure_half s hqr)) (by rw [← hpy]; exact hs _ hvc _ hqc)
  set q := lg (Φ (pt ((x + r : ℝ) : ℂ))) with hq
  have hqb : q ∈ bankLog Φ s := N10_4Fin.lg_bankLog hΦ hqr n0 n1
  have hqre : |y.re - q.re| ≤ ω := by
    have := (Complex.abs_re_le_norm (y - q)).trans n2
    rwa [Complex.sub_re] at this
  have hqim : q.im = bankCoord s := by
    refine hf q hqb ?_
    have h1 : |q.re| ≤ |q.re - y.re| + |y.re| := by
      have := abs_add_le (q.re - y.re) y.re
      rwa [sub_add_cancel] at this
    rw [abs_sub_comm] at h1
    rw [hyre] at h1 hqre
    linarith
  have hyim1 : |y.im - bankCoord s| ≤ ω := by
    have := (Complex.abs_im_le_norm (y - q)).trans n2
    rwa [Complex.sub_im, hqim] at this
  constructor
  · rw [norm_foot]; exact hyim.trans hyim1
  · have e : q - foot s z = ((q.re - y.re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [foot, hyre]
      · simp [foot, hqim]
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    linarith

/-- **Points close in the chart near a flat edge are physically close.** -/
theorem flat_close (A : ℝ) {ω : ℝ} (hω : 0 < ω) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
    ∀ {Φ : SphereMap} {s : Side} {x : ℝ} {v w : ℂ}, Zp Φ → x ∈ s.ray → Flat Φ s (A + 2) →
      v ∈ H → w ∈ H → ‖v - x‖ ≤ ρ * |x| → ‖w - x‖ ≤ ρ * |x| → |(G Φ v).re| ≤ A →
      ‖G Φ v - G Φ w‖ ≤ ω := by
  set ω' := min ω 1 / 10 with hω'
  have h0 : 0 < ω' := by positivity
  have h1 : 10 * ω' ≤ 1 := by rw [hω']; linarith [min_le_right ω 1]
  have h2 : 10 * ω' ≤ ω := by rw [hω']; linarith [min_le_left ω 1]
  obtain ⟨ω₁, hω₁, H1⟩ := near_round (A + 1) h0
  obtain ⟨ρ, hρ0, hρ1, H2⟩ := wolff hω₁
  refine ⟨ρ ^ 2, by positivity, by nlinarith, fun {Φ s x v w} hΦ hx hf hv hw hvx hwx hA => ?_⟩
  have hx0 : x ≠ 0 := by rintro rfl; exact absurd (show 0 < s.sign * (0 : ℝ) from hx) (by simp)
  have hxa : 0 < |x| := abs_pos.2 hx0
  obtain ⟨r, hr, hs⟩ := H2 hΦ hx0
  have hr0 : 0 < r := (pow_pos hρ0 2).trans hr.1
  have hrx : ρ ^ 2 * |x| < r * |x| := mul_lt_mul_of_pos_right hr.1 hxa
  have key : ∀ u ∈ hd x (r * |x|), |(G Φ u).re| ≤ A + 1 → _ := fun u hu hAu =>
    flat_foot h0.le (by linarith) H1 hΦ hx (by positivity)
      (by nlinarith [hr.2] : r * |x| < |x|) hs hf hu hAu
  have hvD : v ∈ hd x (r * |x|) := ⟨hv, hvx.trans_lt hrx⟩
  have hwD : w ∈ hd x (r * |x|) := ⟨hw, hwx.trans_lt hrx⟩
  obtain ⟨k1, k2⟩ := key v hvD (by linarith)
  refine le_trans ?_ h2
  by_contra hn
  push Not at hn
  have hcont : ContinuousOn (fun u => ‖G Φ v - G Φ u‖) (hd x (r * |x|)) :=
    (continuousOn_const.sub ((G_cont hΦ).mono (hd_sub _ _))).norm
  obtain ⟨u, hu, hue⟩ := (convex_hd x (r * |x|)).isPreconnected.intermediate_value hvD hwD hcont
    (show 10 * ω' ∈ Icc _ _ from ⟨by simp only [sub_self, norm_zero]; positivity, hn.le⟩)
  simp only at hue
  have hre : |(G Φ v).re - (G Φ u).re| ≤ 10 * ω' := by
    have := (Complex.abs_re_le_norm (G Φ v - G Φ u)).trans hue.le
    rwa [Complex.sub_re] at this
  have hAu : |(G Φ u).re| ≤ A + 1 := by
    have := abs_sub_abs_le_abs_sub (G Φ u).re (G Φ v).re
    rw [abs_sub_comm] at this
    linarith
  obtain ⟨k3, k4⟩ := key u hu hAu
  have hfin : ‖G Φ v - G Φ u‖ ≤ ω' + 2 * ω' + 2 * ω' + ω' := by
    set q := lg (Φ (pt ((x + r * |x| : ℝ) : ℂ)))
    calc ‖G Φ v - G Φ u‖ = ‖(G Φ v - foot s (G Φ v)) - (q - foot s (G Φ v)) + (q - foot s (G Φ u)) -
          (G Φ u - foot s (G Φ u))‖ := by congr 1; ring
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add ((norm_sub_le _ _).trans (add_le_add k1 k2)) k4)) k3)
  rw [hue] at hfin
  linarith

end IGBlueprint.Lib.N10_9Fin
