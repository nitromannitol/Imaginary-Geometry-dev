import IGBlueprint.Lib.N61_3FinMk
import IGBlueprint.Lib.N37_3MushE

/-!
# Node 61.3: the caps on the disc

`chO g β`: the chart from the half-plane to the disc, which takes the pole to the angle `β` and `0` to the angle `β - g`. `Reg p ρ`: the closed
region of the cap `p` with the radius `ρ`. `arc_avoid`: the image of the region misses the arc of the marks. `cell_in`: if the path stays in the
region and the pole is cut off, the domain lies in the region.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N61_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N33_1Fin (hd dh)
open IGBlueprint.Lib.N61_2Fin (pos ang pos_mono ang_mono ang_mem pos_ang ang_pos hd_real)
open IGBlueprint.Lib.N37_3Mu
open IGBlueprint.Lib.N49_3Fin (Free toH)
open IGBlueprint.Lib.N23_1Fin (AllGen)

/-- The parameters of a cap: the middle, the half width, the radius, the opening. -/
abbrev Prm := ℚ × ℚ × ℕ × ℕ

/-- The scale. -/
def eps (p : Prm) : ℝ := (p.2.1 : ℝ) / p.2.2.1
/-- The coordinate in which the caps are half discs. -/
def gG (p : Prm) : ℂ → ℂ := shG p.1 (eps p) p.2.2.2
/-- Its inverse. -/
def gF (p : Prm) : ℂ → ℂ := shF p.1 (eps p) p.2.2.2
/-- The closed region of the cap. -/
def Reg (p : Prm) (ρ : ℝ) : Set ℂ := {w | 0 ≤ w.im ∧ ‖gG p w‖ ≤ ρ}
/-- The interval of the line without marks: `m`, `M` are the smallest and the largest gap. -/
def Bk (g m M : ℝ) : Set ℝ := Ioo (pos (up g) (M - g)) (pos (up g) (m + 2 * π - g))
/-- The chart to the disc. -/
def chO (g β : ℝ) (w : ℂ) : ℂ := cis β * hd (up g) w

/-- A cap for the marks between the gaps `m` and `M`. -/
def Ok (g m M : ℝ) (p : Prm) : Prop := GoodM (Bk g m M) p.1 p.2.1 p.2.2.1

variable {g β m M ρ : ℝ} {p : Prm} {W : Angle}

theorem eps_pos (hp : Ok g m M p) : 0 < eps p := div_pos hp.1 (Nat.cast_pos.2 hp.2.1)

theorem gG_gF (hp : Ok g m M p) (w : ℂ) : gG p (gF p w) = w := shG_shF (eps_pos hp).ne' w
theorem gF_gG (hp : Ok g m M p) (w : ℂ) : gF p (gG p w) = w := shF_shG (eps_pos hp).ne' w
theorem gF_im (w : ℂ) : (gF p w).im = w.im := shF_im w
theorem gG_im (w : ℂ) : (gG p w).im = w.im := shG_im w
theorem gF_cont : Continuous (gF p) := (contDiff_shF (n := 0)).continuous

theorem reg_eq (hp : Ok g m M p) : Reg p ρ = gF p '' {w | 0 ≤ w.im ∧ ‖w‖ ≤ ρ} := by
  ext w
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨gG p w, ⟨by rw [gG_im]; exact h1, h2⟩, gF_gG hp w⟩
  · rintro ⟨v, ⟨h1, h2⟩, rfl⟩; exact ⟨by rw [gF_im]; exact h1, by rw [gG_gF hp]; exact h2⟩

theorem reg_compact (hp : Ok g m M p) : IsCompact (Reg p ρ) := by
  rw [reg_eq hp]
  refine IsCompact.image ?_ gF_cont
  have : {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ ρ} = Metric.closedBall 0 ρ ∩ {w | 0 ≤ w.im} := by ext w; simp [and_comm]
  rw [this]
  exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)

theorem star_ne (hg : g ∈ Ioo 0 (2 * π)) {w : ℂ} (hw : 0 ≤ w.im) : w - star (up g) ≠ 0 := fun h => by
  have h1 := congrArg Complex.im h
  have h2 : (0 : ℝ) < (up g).im := up_mem hg
  simp at h1; linarith

theorem chO_cont (hg : g ∈ Ioo 0 (2 * π)) : ContinuousOn (chO g β) {w | 0 ≤ w.im} :=
  continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).div (continuousOn_id.sub continuousOn_const) fun _ hw => star_ne hg hw)

theorem creg_compact (hg : g ∈ Ioo 0 (2 * π)) (hp : Ok g m M p) : IsCompact (chO g β '' Reg p ρ) :=
  (reg_compact hp).image_of_continuousOn ((chO_cont hg).mono fun _ h => h.1)

theorem norm_chO (hg : g ∈ Ioo 0 (2 * π)) {w : ℂ} (hw : 0 < w.im) : ‖chO g β w‖ < 1 := by
  unfold chO; rw [norm_mul, norm_cis, one_mul]; exact N47_2Fin.norm_hd_lt (up_mem hg) hw

theorem chO_real (hg : g ∈ Ioo 0 (2 * π)) (x : ℝ) : chO g β x = cis (β + ang (up g) x) := by
  unfold chO; rw [hd_real (up_mem hg), ← N36_2Fin.Rad.cis_add]

/-- Back to the half-plane. -/
theorem toH_chO (hg : g ∈ Ioo 0 (2 * π)) {w : ℂ} (hw : 0 ≤ w.im) : toH (up g) (cis (-β) * chO g β w) = pt w := by
  unfold chO
  rw [← mul_assoc, N36_2Fin.Rad.cis_neg_mul, one_mul]
  exact N47_2Fin.dth_hd (up_mem hg) hw

theorem dh_chO (hg : g ∈ Ioo 0 (2 * π)) {w : ℂ} (hw : 0 ≤ w.im) : dh (up g) (cis (-β) * chO g β w) = w := by
  unfold chO
  rw [← mul_assoc, N36_2Fin.Rad.cis_neg_mul, one_mul]
  exact N33_1Fin.dh_hd (up_mem hg) (star_ne hg hw)

theorem chO_dh (hg : g ∈ Ioo 0 (2 * π)) {z : ℂ} (hz : z ∈ D) :
    dh (up g) (cis (-β) * z) ∈ H ∧ chO g β (dh (up g) (cis (-β) * z)) = z := by
  have h1 := N36_2Fin.Rad.turn_mem (-β) hz
  refine ⟨N33_1Fin.dh_mem (up_mem hg) h1, ?_⟩
  unfold chO
  rw [N33_1Fin.hd_dh (up_mem hg) (N33_1Fin.one_sub_ne h1), ← mul_assoc, N36_2Fin.Rad.cis_mul_neg, one_mul]

/-- The real points of the region are in the interval without marks. -/
theorem reg_real (hp : Ok g m M p) (hρ : ρ ≤ p.2.2.1) {x : ℝ} (hx : (x : ℂ) ∈ Reg p ρ) : x ∈ Bk g m M := by
  have hR : (0 : ℝ) < p.2.2.1 := Nat.cast_pos.2 hp.2.1
  have hs : (0 : ℝ) < p.2.1 := hp.1
  refine hp.2.2.2 ?_
  have h1 : |(gG p x).re| ≤ p.2.2.1 := (Complex.abs_re_le_norm _).trans (hx.2.trans hρ)
  unfold gG at h1
  rw [shG_re, Complex.ofReal_im, mul_zero, Real.exp_zero, mul_one, Complex.ofReal_re, abs_div, abs_of_pos (eps_pos hp), div_le_iff₀ (eps_pos hp)] at h1
  have h2 : (p.2.2.1 : ℝ) * eps p = p.2.1 := by unfold eps; field_simp
  rw [h2, abs_le] at h1
  have h3 : (p.2.1 : ℝ) ≤ p.2.1 * (p.2.2.1 + 2) / p.2.2.1 := by rw [le_div_iff₀ hR]; nlinarith
  exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

/-- **The region misses the arc of the marks.** -/
theorem arc_avoid (hg : g ∈ Ioo m M) (hm : 0 < m) (hM : M < 2 * π) (hp : Ok g m M p) (hρ : ρ ≤ p.2.2.1) {w : ℂ} (hw : w ∈ Reg p ρ)
    {θ : ℝ} (hθ : θ ∈ Icc (β - g + m) (β - g + M)) : chO g β w ≠ cis θ := by
  have hg' : g ∈ Ioo 0 (2 * π) := ⟨hm.trans hg.1, hg.2.trans hM⟩
  intro he
  rcases hw.1.eq_or_lt with h0 | h0
  · have e : ((w.re : ℝ) : ℂ) = w := Complex.ext (by simp) (by simpa using h0)
    rw [← e] at hw he
    have h1 := reg_real hp hρ hw
    rw [chO_real hg'] at he
    have a1 := ang_mono (up_mem hg') h1.1
    have a2 := ang_mono (up_mem hg') h1.2
    rw [ang_pos (up_mem hg') ⟨by linarith [hg.2], by linarith [hg.1, hg'.1]⟩] at a1
    rw [ang_pos (up_mem hg') ⟨by linarith [hg'.2, hg.1], by linarith [hg.1]⟩] at a2
    have h2 : Real.sin ((β + ang (up g) w.re - θ) / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.2]) (by linarith [hθ.1])).ne'
    exact SW.cis_sub_ne h2 (sub_eq_zero.2 he)
  · have h1 := norm_chO (β := β) hg' h0
    rw [he, N36_2Fin.Rad.norm_cis] at h1
    exact lt_irrefl _ h1

/-- The outer part of the half-plane is connected. -/
theorem outer_conn (ρ : ℝ) (hρ : 0 ≤ ρ) : IsPreconnected {w : ℂ | 0 < w.im ∧ ρ < ‖w‖} := by
  have e : {w : ℂ | 0 < w.im ∧ ρ < ‖w‖} = (fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) '' (Ioi ρ ×ˢ Ioo 0 π) := by
    ext w
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(‖w‖, w.arg), ⟨h2, N61_2Fin.arg_mem h1⟩, Complex.norm_mul_exp_arg_mul_I w⟩
    · rintro ⟨⟨r, a⟩, ⟨h1, h2⟩, rfl⟩
      have hr : 0 < r := hρ.trans_lt h1
      refine ⟨?_, ?_⟩
      · show 0 < ((r : ℂ) * Complex.exp (a * Complex.I)).im
        rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
        exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi h2.1 h2.2)
      · show ρ < ‖(r : ℂ) * Complex.exp (a * Complex.I)‖
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]; exact h1
  rw [e]
  exact (isPreconnected_Ioi.prod isPreconnected_Ioo).image _ (by fun_prop)

/-- The chart at the far points. -/
theorem chO_far (hg : g ∈ Ioo 0 (2 * π)) : Tendsto (fun n : ℕ => chO g β (((n : ℝ) : ℂ) * Complex.I)) atTop (𝓝 (cis β)) := by
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ) : ℂ) * Complex.I - star (up g)) atTop (Bornology.cobounded ℂ) := by
    refine tendsto_norm_atTop_iff_cobounded.1 (tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ) - ‖star (up g)‖) (fun n => ?_)
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
    have := norm_sub_norm_le (((n : ℝ) : ℂ) * Complex.I) (star (up g))
    rwa [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg n)] at this
  have h2 : Tendsto (fun n : ℕ => cis β * (1 + (star (up g) - up g) * (((n : ℝ) : ℂ) * Complex.I - star (up g))⁻¹)) atTop
      (𝓝 (cis β * (1 + (star (up g) - up g) * 0))) :=
    (((Filter.tendsto_inv₀_cobounded.comp h1).const_mul _).const_add _).const_mul _
  rw [mul_zero, add_zero, mul_one] at h2
  refine h2.congr fun n => ?_
  have h3 : ((n : ℝ) : ℂ) * Complex.I - star (up g) ≠ 0 := star_ne hg (by simp)
  unfold chO hd
  congr 1
  field_simp
  ring

/-- **If the pole is cut off and the path stays in the region, the domain lies in the region.** -/
theorem cell_in (hA : AllGen W) (hg : g ∈ Ioo 0 (2 * π)) (hp : Ok g m M p) (hρ : 0 ≤ ρ) {t : ℝ≥0}
    (hin : ∀ s ≤ t, radialTip W s ∈ chO g β '' Reg p ρ) (hn : ¬ Free W t β) {z : ℂ} (hz : z ∈ radialDomain W t) :
    z ∈ chO g β '' (Reg p ρ ∩ H) := by
  have hU : radialDomain W t = connectedComponentIn (D \ radialTip W '' Icc 0 t) 0 := (hA.gen0 t).2.2.2.2.2
  have hzD : z ∈ D := by rw [hU] at hz; exact (connectedComponentIn_subset _ _ hz).1
  obtain ⟨h1, h2⟩ := chO_dh (β := β) hg hzD
  by_contra hno
  have hfar : ρ < ‖gG p (dh (up g) (cis (-β) * z))‖ := by
    by_contra h3
    exact hno ⟨_, ⟨⟨le_of_lt h1, not_lt.1 h3⟩, h1⟩, h2⟩
  set S : Set ℂ := chO g β '' (gF p '' {w : ℂ | 0 < w.im ∧ ρ < ‖w‖}) with hS
  have him : gF p '' {w : ℂ | 0 < w.im ∧ ρ < ‖w‖} ⊆ {w | 0 ≤ w.im} := by rintro _ ⟨w, hw, rfl⟩; show 0 ≤ (gF p w).im; rw [gF_im]; exact hw.1.le
  have hSc : IsPreconnected S := ((outer_conn ρ hρ).image _ gF_cont.continuousOn).image _ ((chO_cont hg).mono him)
  have hSsub : S ⊆ D \ radialTip W '' Icc 0 t := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨mem_ball_zero_iff.2 (norm_chO hg (by rw [gF_im]; exact hw.1)), ?_⟩
    rintro ⟨s, hs, he⟩
    obtain ⟨v, hv, hv'⟩ := hin s hs.2
    rw [he] at hv'
    have h4 := congrArg (fun x => dh (up g) (cis (-β) * x)) hv'
    rw [dh_chO hg hv.1, dh_chO hg (by rw [gF_im]; exact hw.1.le)] at h4
    have h5 := hv.2
    rw [h4, gG_gF hp] at h5
    exact absurd h5 (not_le.2 hw.2)
  have hzS : z ∈ S := ⟨_, ⟨gG p (dh (up g) (cis (-β) * z)), ⟨by rw [gG_im]; exact h1, hfar⟩, gF_gG hp _⟩, h2⟩
  have hsub : S ⊆ radialDomain W t := by
    rw [hU] at hz ⊢
    rw [connectedComponentIn_eq hz]
    exact hSc.subset_connectedComponentIn hzS hSsub
  refine hn ⟨fun s hs he => ?_, ?_⟩
  · obtain ⟨v, hv, hv'⟩ := hin s hs
    rw [he] at hv'
    unfold chO at hv'
    have h4 : hd (up g) v = 1 := by
      have := congrArg (fun x => cis (-β) * x) hv'
      simpa [← mul_assoc, N36_2Fin.Rad.cis_neg_mul] using this
    unfold hd at h4
    rw [div_eq_one_iff_eq (star_ne hg hv.1)] at h4
    have h5 := congrArg Complex.im h4
    have h6 : (0 : ℝ) < (up g).im := up_mem hg
    simp at h5; linarith
  · refine closure_mono hsub (mem_closure_of_tendsto (chO_far hg) ?_)
    obtain ⟨n₀, hn₀⟩ := exists_nat_gt ρ
    filter_upwards [eventually_ge_atTop (n₀ + 1)] with n hn
    have hn1 : (n₀ : ℝ) + 1 ≤ n := by exact_mod_cast hn
    have hn2 : (0 : ℝ) < n := by linarith [Nat.cast_nonneg (α := ℝ) n₀]
    refine ⟨_, ⟨gG p (((n : ℝ) : ℂ) * Complex.I), ⟨by rw [gG_im]; simpa using hn2, ?_⟩, gF_gG hp _⟩, rfl⟩
    refine lt_of_lt_of_le ?_ (Complex.abs_im_le_norm _)
    rw [gG_im]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    rw [abs_of_pos hn2]; linarith

/-- The inner edge is off the region. -/
theorem not_edge (hp : Ok g m M p) (hρ : ρ < p.2.2.1) {w : ℂ} (hw : w ∈ Reg p ρ) : pt w ∉ (pNest p).inner.edge.trace := by
  intro h
  have hε := (eps_pos hp).ne'
  have h1 : pt w ∈ shS (m := p.1) (k := p.2.2.2) hε '' (N6_3Nest.arc (p.2.2.1 : ℝ)).trace := by rw [← tCap_trace hε]; exact h
  obtain ⟨y, hy, he⟩ := h1
  obtain ⟨s, hs, rfl⟩ := N6_3Nest.mem_arc_trace hy
  rw [shS_pt] at he
  have h2 : gF p (N6_3Nest.arcF p.2.2.1 s) = w := OnePoint.coe_injective he
  have h3 := hw.2
  rw [← h2, gG_gF hp] at h3
  have hR : (0 : ℝ) < p.2.2.1 := Nat.cast_pos.2 hp.2.1
  have h4 : ‖N6_3Nest.arcF (p.2.2.1 : ℝ) s‖ = p.2.2.1 := N6_3Nest.norm_arcF hR.le s
  linarith

end IGBlueprint.Lib.N61_3Fin
