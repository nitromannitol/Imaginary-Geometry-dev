import IGBlueprint.Lib.N78_MhdSlf
import IGBlueprint.Lib.N78_MuaTxt

/-!
# Node 78.1, `means_exist`: the held mean is bounded near the closed strip off the held crossing

`held_bounded` (`IGBlueprint/QScratch/MeansFlowRoot.lean`, commit 8e0a8bb3a3db), from one value at each point. Near the place `w` the strip lies in the region
of one record (`local_form`); its formula is continuous inside, and bounded at the outer edge (`form_edge`) and at the inner edge (`form_base`), since the
argument of the chart is bounded at a straight edge (`chart_bound`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N78_Mxc

open IGBlueprint IGBlueprint.Lib.N78_Mhd
open IGBlueprint.E3 (HeldPath HeldValueAt heldValue inRegion)
open IGBlueprint.Lib.N79_1PosSta (inv inv_spec inv_diff chart_pt E)

variable {p : PairParameters} {I : AnnularCut} {A B : Curve} {second : Bool} {D : Chamber} {v : Word} {c : ℝ} {τ : ℂ → ℝ}

/-- The half disc of scale `s` at the height `y` of the inner edge. -/
def sill (s y : ℝ) (z : ℂ) : ℂ := (-Complex.I * s) * z + y * Complex.I

theorem sill_re (s y : ℝ) (z : ℂ) : (sill s y z).re = s * z.im := by simp [sill, Complex.mul_re]

theorem sill_strip {s : ℝ} (hs : 0 < s) (h : 4 * s < I.modulus) (y : ℝ) {z : ℂ} (hz : z ∈ halfDisk 4) : sill s y z ∈ I.openStrip := by
  have h1 : 0 < z.im := hz.1
  have h2 := (Complex.abs_im_le_norm z).trans_lt (mem_ball_zero_iff.1 hz.2)
  rw [abs_of_pos h1] at h2
  show _ ∈ Ioo _ _
  rw [sill_re]
  exact ⟨by positivity, by nlinarith⟩

theorem deck_sill (s y : ℝ) (n : ℤ) (z : ℂ) : deck n (sill s y z) = sill s (y + fullTurn * n) z := by
  simp only [deck, sill]; push_cast; ring

theorem sill_onto {s ε y : ℝ} (hs : 0 < s) {w : ℂ} (hw : w ∈ I.openStrip) (hb : w ∈ ball ((y : ℂ) * Complex.I) (s * ε)) :
    ∃ z ∈ halfDisk ε, sill s y z = w := by
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  set b : ℂ := (y : ℂ) * Complex.I with hc
  have hcr : b.re = 0 := by simp [hc]
  refine ⟨Complex.I * (w - b) / s, ⟨?_, ?_⟩, ?_⟩
  · show 0 < (Complex.I * (w - b) / s).im
    rw [Complex.div_ofReal_im]
    have : (Complex.I * (w - b)).im = w.re := by simp [Complex.mul_im, hcr]
    rw [this]; exact div_pos hw.1 hs
  · rw [mem_ball, dist_eq_norm] at hb
    rw [mem_ball_zero_iff, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hs.le, div_lt_iff₀ hs]
    linarith
  · show -Complex.I * s * (Complex.I * (w - b) / s) + b = w
    field_simp
    rw [Complex.I_sq]; ring

/-- **The formula of a record is bounded near a point of the inner edge** which has a half disc in its region. -/
theorem form_base (hI : I.marked) (h : Reads p I A second D v c τ) {s₀ y : ℝ}
    (hs₀ : 0 < s₀) (hin : ∀ z ∈ halfDisk 4, pt (sill s₀ y z) ∈ D.U) :
    ∃ r > 0, ∃ C, ∀ w ∈ I.openStrip ∩ ball ((y : ℂ) * Complex.I) r, |form p I D v c τ w| ≤ C := by
  set b : ℂ := (y : ℂ) * Complex.I with hc
  have hch := h.chart
  have hτ := h.lift
  have hne : D.leave ≠ D.enter := fun h' => by
    have h0 := (N79_1Rul.chart_strip h.marked)
    have h1 : D.chart pole = D.chart (pt 0) := h0.1.2.2.trans (h'.trans h0.1.2.1.symm)
    exact OnePoint.coe_ne_infty _ (h0.2 N4_5.pole_mem_closure_half (N4_5.pt_mem_closure_half (by simp)) h1).symm
  obtain ⟨r, hr, haw⟩ := away hne b
  set s : ℝ := min s₀ (r / 8) with hsd
  have hs : 0 < s := lt_min hs₀ (by positivity)
  have a1 : s ≤ s₀ := min_le_left _ _
  have a2 : s ≤ r / 8 := min_le_right _ _
  have hin' : ∀ z ∈ halfDisk 4, sill s y z ∈ pt ⁻¹' D.U := fun z hz => by
    have e : sill s y z = sill s₀ y ((s / s₀ : ℝ) * z) := by
      have : (s₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs₀.ne'
      simp only [sill]; push_cast; field_simp
    rw [e]
    have b1 : 0 < s / s₀ := div_pos hs hs₀
    have b2 : s / s₀ ≤ 1 := (div_le_one hs₀).2 a1
    refine hin _ ⟨?_, ?_⟩
    · show 0 < (((s / s₀ : ℝ) : ℂ) * z).im
      rw [Complex.im_ofReal_mul]
      exact mul_pos b1 hz.1
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg b1.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) b2).trans_lt (mem_ball_zero_iff.1 hz.2)
  have hreal : ∀ t : ℝ, |t| < 4 → sill s y t ∈ ball b r := fun t ht => by
    rw [mem_ball, dist_eq_norm, show sill s y t - b = -Complex.I * s * t by simp [sill, hc], norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hs.le, Real.norm_eq_abs]
    have := abs_nonneg t
    nlinarith
  obtain ⟨ε₁, he₁, C₁, hC₁⟩ := chart_bound hch hτ (a := -Complex.I * s) (b := b)
    (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (Complex.ofReal_ne_zero.2 hs.ne')) hin'
    (fun t _ h' => by
      have h1 : sill s y t ∈ I.openStrip := h.strip h'
      have h2 := h1.1
      rw [sill_re, Complex.ofReal_im, mul_zero] at h2
      exact lt_irrefl _ h2)
    (haw.imp (fun h t ht => h _ (hreal t ht)) fun h t ht => h _ (hreal t ht))
  obtain ⟨C₀, hC₀⟩ := mean_bdd p.q v
  obtain ⟨M, hM⟩ := N78_Mua.ext_near hI
  set ε := min ε₁ 4 with hε
  have hεp : 0 < ε := lt_min he₁ (by norm_num)
  refine ⟨min (s * ε) 1, lt_min (mul_pos hs hεp) one_pos, C₀ + |chi p.q| * C₁ + |c| + |AnnularCut.γ p| * (M + (|y| + 1)), ?_⟩
  rintro w ⟨hw, hwb⟩
  have h4 : |I.edgeExt w| ≤ M + (|y| + 1) := by
    have k1 := hM w hw.2
    have k2 := (Complex.abs_im_le_norm (w - b)).trans (mem_ball_iff_norm.1 (ball_subset_ball (min_le_right _ _) hwb)).le
    have k3 : (w - b).im = w.im - y := by simp [hc]
    rw [k3] at k2
    have k4 := abs_add_le (I.edgeExt w - w.im) w.im
    have k5 := abs_add_le (w.im - y) y
    rw [sub_add_cancel] at k4 k5
    linarith
  obtain ⟨z, hz, rfl⟩ := sill_onto hs hw (ball_subset_ball (min_le_left _ _) hwb)
  have h1 : |τ (inv D.chart (sill s y z))| ≤ C₁ := hC₁ z (half_mono (min_le_left _ _) hz)
  have h0 := hC₀ _ (inv_spec hch (hin' z (half_mono (min_le_right _ _) hz))).1
  unfold form
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h0 ?_)) le_rfl)) ?_)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left h4 (abs_nonneg _)

/-- The edges of the strip are read outside the region. -/
theorem edge_out (hI : I.marked) {z : ℂ} (hz : z.re ∈ Icc 0 I.modulus) (h : z ∉ I.openStrip) : I.logPoint z ∉ I.region := fun hr => by
  rcases hz.1.eq_or_lt with h1 | h1
  · refine hr.2 fun h2 => connectedComponentIn_subset _ _ h2 ((QGrown.strip_facts I hI).edge z h1.symm)
  rcases hz.2.eq_or_lt with h2 | h2
  · refine QGrown.outer_out I hI (Complex.exp (z - (I.modulus : ℂ))) ?_ hr.1
    rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re, h2, sub_self, Real.exp_zero]
  · exact h ⟨h1, h2⟩

/-- **Near a place of the closed strip off the lifts of the held path** the strip is off the held path in the region. On the inner edge the place is a prime
end: its point in the plane may lie on the held path. -/
theorem lifts_near (hI : I.marked) (hA : HeldPath I A second) {w₀ : ℂ} (hoff : ∀ n : ℤ, pt (deck n w₀) ∉ A.trace) :
    ∃ r > 0, ∀ w ∈ I.openStrip ∩ ball w₀ r, I.logPoint w ∉ inRegion I A := by
  obtain ⟨B, o⟩ := hA
  obtain ⟨-, -, ⟨y, P⟩, -⟩ := exists_seat hI o
  have hcl : IsClosed A.trace := N9_8.isClosed_trace A
  have hvc : ContinuousOn (fun t => value (A.run t)) (Icc 0 1) :=
    GrownStub.continuousOn_value.comp (N17_2Window.continuous_run A).continuousOn fun t ht h => P.pole (h ▸ ⟨t, ht, rfl⟩)
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 (isCompact_Icc.image_of_continuousOn hvc).isBounded
  have hRt : ∀ z : ℂ, pt z ∈ A.trace → |z.im| ≤ R := fun z ⟨t, ht, e⟩ => by
    have h1 := hR _ ⟨t, ht, rfl⟩
    have h2 : value (A.run t) = z := by rw [e]; rfl
    rw [show (fun t => value (A.run t)) t = z from h2] at h1
    exact (Complex.abs_im_le_norm z).trans h1
  have ft : 0 < fullTurn := turn_pos
  -- only finitely many turns matter
  set F : Set ℤ := {n | |w₀.im + fullTurn * n| ≤ R + 1} with hF
  have hFf : F.Finite := by
    refine (Set.finite_Icc (-⌈(|w₀.im| + (R + 1)) / fullTurn⌉) ⌈(|w₀.im| + (R + 1)) / fullTurn⌉).subset fun n hn => ?_
    have h1 : |w₀.im + fullTurn * n| ≤ R + 1 := hn
    have h2 : |(n : ℝ)| ≤ (|w₀.im| + (R + 1)) / fullTurn := by
      have := abs_sub (w₀.im + fullTurn * n) w₀.im
      rw [add_sub_cancel_left] at this
      rw [abs_mul, abs_of_pos ft] at this
      rw [le_div_iff₀ ft, mul_comm]; linarith
    have h3 := abs_le.1 (h2.trans (Int.le_ceil _))
    exact ⟨by exact_mod_cast h3.1, by exact_mod_cast h3.2⟩
  have dc : ∀ n : ℤ, Continuous (deck n) := fun n => by unfold deck; fun_prop
  have h1 : ∀ᶠ w in 𝓝 w₀, ∀ n ∈ F, pt (deck n w) ∉ A.trace := (hFf.eventually_all).2 fun n _ =>
    ((OnePoint.continuous_coe.comp (dc n)).tendsto w₀).eventually (hcl.isOpen_compl.mem_nhds (hoff n))
  obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  refine ⟨min r 1, lt_min hr one_pos, fun w hw => ?_⟩
  have key : ∀ n : ℤ, pt (deck n w) ∉ A.trace := fun n h3 => by
    refine h2 w (ball_subset_ball (min_le_left _ _) hw.2) n ?_ h3
    have h4 := hRt _ h3
    have h5 := (Complex.abs_im_le_norm (w - w₀)).trans (mem_ball_iff_norm.1 (ball_subset_ball (min_le_right _ _) hw.2)).le
    have h6 : (deck n w).im = w.im + fullTurn * n := by simp [deck, Complex.add_im, Complex.mul_im]
    rw [h6] at h4
    rw [Complex.sub_im] at h5
    show |w₀.im + fullTurn * n| ≤ R + 1
    have h7 := abs_sub (w.im + fullTurn * n) (w.im - w₀.im)
    rw [show w.im + fullTurn * n - (w.im - w₀.im) = w₀.im + fullTurn * n by ring] at h7
    linarith
  rintro ⟨x, ⟨t, ht, rfl⟩, e⟩
  -- the point of the held path is in the open strip
  have hre := P.re t ht
  have e' : I.logPoint (value (A.run t)) = I.logPoint w := e
  have hreg : I.logPoint w ∈ I.region := by
    obtain ⟨m1, -, m3⟩ := N79_1PosSta.map_facts hI
    have h3 := mem_image_of_mem (E I) hw.1
    rw [m3] at h3
    have h4 : pt (E I w) = I.logPoint w := (I.logPoint_read hI).1 w hw.1
    rw [← h4]; exact h3
  have hst : value (A.run t) ∈ I.openStrip := by
    by_contra hcon
    exact edge_out hI hre hcon (e' ▸ hreg)
  obtain ⟨j, hj⟩ := (N79_1PosSta.map_facts hI).2.1 w hw.1 _ hst (congrArg value e'.symm)
  refine key j ?_
  have h3 : deck j w = value (A.run t) := by rw [hj]; simp only [deck, fullTurn]; push_cast; ring
  rw [h3]
  have h4 : A.run t ≠ pole := fun h => P.pole (h ▸ ⟨t, ht, rfl⟩)
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 h4
  have h5 : pt (value (A.run t)) = A.run t := by rw [← hz]; rfl
  rw [h5]; exact ⟨t, ht, rfl⟩

/-- **`held_bounded` for one held path**, from one value at each point for that path. -/
theorem held_bounded_of (hU : ValueUnique p I A second) (hI : I.marked) (hA : HeldPath I A second) (w₀ : ℂ) (h0 : w₀.re ∈ Icc 0 I.modulus)
    (hoff : ∀ n : ℤ, pt (deck n w₀) ∉ A.trace) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝[I.openStrip] w₀, |heldValue p I A second (value (I.logPoint z))| ≤ C := by
  obtain ⟨r, hr, h1⟩ := lifts_near hI hA hoff
  have hm : 0 < I.modulus := hI.2.2.2.1
  have dc : ∀ n : ℤ, Continuous (deck n) := fun n => by unfold deck; fun_prop
  suffices h : ∃ r' > 0, ∃ C, ∀ w ∈ I.openStrip ∩ ball w₀ r', |heldValue p I A second (E I w)| ≤ C by
    obtain ⟨r', hr', C, hC⟩ := h
    exact ⟨C, Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds w₀ hr'))) fun z hz => hC z hz⟩
  rcases local_form hU hI hA ((strip_conv I).inter (convex_ball w₀ r)).isPreconnected inter_subset_left h1 with h2 | h2
  · exact ⟨r, hr, |none'|, fun w hw => by rw [h2 w hw]⟩
  obtain ⟨D, v, c, τ, hR, n, h3⟩ := h2
  set y : ℝ := w₀.im with hy
  -- from a bound of the formula at the turned place
  have back : ∀ b : ℂ, b = deck n w₀ → (∃ r > 0, ∃ C, ∀ w ∈ I.openStrip ∩ ball b r, |form p I D v c τ w| ≤ C) →
      ∃ r' > 0, ∃ C, ∀ w ∈ I.openStrip ∩ ball w₀ r', |heldValue p I A second (E I w)| ≤ C := by
    rintro b rfl ⟨r', hr', C, hC⟩
    refine ⟨min r r', lt_min hr hr', C, fun w hw => ?_⟩
    rw [(h3 w ⟨hw.1, ball_subset_ball (min_le_left _ _) hw.2⟩).2]
    refine hC _ ⟨deck_strip n hw.1, ?_⟩
    have h4 := ball_subset_ball (min_le_right r r') hw.2
    rw [mem_ball, dist_eq_norm] at h4 ⊢
    have e : deck n w - deck n w₀ = w - w₀ := by simp only [deck]; ring
    rwa [e]
  set s : ℝ := min (r / 8) (I.modulus / 8) with hs
  have hs0 : 0 < s := lt_min (by positivity) (by positivity)
  have s1 : s ≤ r / 8 := min_le_left _ _
  have s2 : s ≤ I.modulus / 8 := min_le_right _ _
  rcases h0.1.eq_or_lt with h5 | h5
  · -- the inner edge
    have hw₀ : w₀ = (y : ℂ) * Complex.I := by
      have := (Complex.re_add_im w₀).symm
      rwa [← h5, Complex.ofReal_zero, zero_add] at this
    have hin : ∀ z ∈ halfDisk 4, pt (sill s (y + fullTurn * n) z) ∈ D.U := fun z hz => by
      rw [← deck_sill]
      refine (h3 _ ⟨sill_strip hs0 (by linarith) y hz, ?_⟩).1
      rw [hw₀, mem_ball, dist_eq_norm, show sill s y z - (y : ℂ) * Complex.I = -Complex.I * s * z by simp [sill], norm_mul, norm_mul,
        norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
      have := mem_ball_zero_iff.1 hz.2
      have := norm_nonneg z
      nlinarith
    refine back _ ?_ (form_base hI hR hs0 hin)
    rw [hw₀]; simp only [deck]; push_cast; ring
  rcases h0.2.eq_or_lt with h6 | h6
  · -- the outer edge
    have hw₀ : w₀ = (I.modulus : ℂ) + y * Complex.I := by rw [← h6]; exact (Complex.re_add_im w₀).symm
    have hin : ∀ z ∈ halfDisk 4, pt (rim I s (y + fullTurn * n) z) ∈ D.U := fun z hz => by
      rw [← deck_rim]
      refine (h3 _ ⟨rim_strip hs0 (by linarith) y hz, ?_⟩).1
      rw [hw₀, mem_ball, dist_eq_norm, show rim I s y z - ((I.modulus : ℂ) + y * Complex.I) = Complex.I * s * z by simp [rim], norm_mul, norm_mul,
        Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
      have := mem_ball_zero_iff.1 hz.2
      have := norm_nonneg z
      nlinarith
    refine back _ ?_ (form_edge hI hR hs0 hin)
    rw [hw₀]; simp only [deck]; push_cast; ring
  · -- inside
    have h7 : pt (deck n w₀) ∈ D.U := (h3 w₀ ⟨⟨h5, h6⟩, mem_ball_self hr⟩).1
    have h8 : ContinuousAt (form p I D v c τ) (deck n w₀) := (form_harm hI hR _ h7).1.continuousAt
    have h9 : ∀ᶠ w in 𝓝 (deck n w₀), |form p I D v c τ w| < |form p I D v c τ (deck n w₀)| + 1 :=
      h8.abs.tendsto.eventually_lt_const (by linarith)
    obtain ⟨r', hr', h10⟩ := Metric.eventually_nhds_iff_ball.1 h9
    exact back _ rfl ⟨r', hr', _, fun w hw => (h10 w hw.2).le⟩

end IGBlueprint.Lib.N78_Mxc
