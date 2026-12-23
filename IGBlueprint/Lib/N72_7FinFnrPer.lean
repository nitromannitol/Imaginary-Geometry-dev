import IGBlueprint.Lib.N23_1FinFlow
import IGBlueprint.Lib.N72_3FinNulIns
import IGBlueprint.Lib.N28_1FinRadGood

/-!
# Node 72.7, `GlueStep`: a boundary point followed backwards in time

`G u = coverStep W u t θ` is the boundary point `θ` of the time `t`, read at the time `u`. `step_real`: short steps keep a point real which is away from the driver.
`run_back`: the point stays real, between the driver and its next copy, until it is the driver or this copy, that is: until the point of the boundary is the tip.
`run_order`: a point between the driver and `p` is the tip not after `p`. There is no differential equation in the proof.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_7Fin.Fnr

open IGBlueprint IGBlueprint.Lib RadSew IGBlueprint.Lib.N23_1 IGBlueprint.Lib.N23_1Fin

variable {W : Angle} (g : AllGen W)
include g

theorem cs_self (t : ℝ≥0) {z : ℂ} (hz : 0 ≤ z.im) : coverStep W t t z = z := by
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨δ, hδ, h⟩ := coverStep_near g t hε
  rw [zero_add]; exact h t t le_rfl le_rfl (by simpa using hδ) z hz

/-- **A short step keeps a point real which is away from the driver.** -/
theorem step_real {u t : ℝ≥0} (hut : u ≤ t) {ε : ℝ} (h1 : ∀ v ∈ Icc u t, ∀ z : ℂ, 0 ≤ z.im → ‖coverStep W u v z - z‖ ≤ ε) (h2 : ∀ v ∈ Icc u t, |W v - W t| ≤ ε)
    {θ : ℝ} (hθ : ∀ n : ℤ, 3 * ε < |θ - W t - 2 * π * n|) : (coverStep W u t θ).im = 0 := by
  have g' := N28_1Fin.allGen_shift g u
  have e0 := coverStep_exp g (u := u) (v := t) (z := (θ : ℂ)) (by simp)
  have h3 := N72_3Fin.bd_trace g' (t - u) θ
  rw [cis_eq_exp, ← e0] at h3
  rcases h3 with h3 | ⟨r, hr, h3⟩
  · exact exp_mem_circle_iff.1 h3
  exfalso
  have hrt : u + r ≤ t := by have := add_le_add_right hr.2 u; rwa [add_tsub_cancel_of_le hut] at this
  have hv : u + r ∈ Icc u t := ⟨le_self_add, hrt⟩
  have h4 := tip_step (W := W) u (u + r) le_self_add
  rw [add_tsub_cancel_left] at h4
  have h5 : Complex.exp (Complex.I * coverStep W u (u + r) (W (u + r))) = Complex.exp (Complex.I * coverStep W u t θ) := by
    rw [← h4, radialCoverTip_exp g'.cont (g'.gen0 r)]; exact h3
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h5
  have h6 : coverStep W u (u + r) (W (u + r)) = coverStep W u t θ + 2 * π * n := by
    refine mul_left_cancel₀ Complex.I_ne_zero (hn.trans ?_); ring
  have a1 := h1 t ⟨hut, le_rfl⟩ θ (by simp)
  have a2 := h1 _ hv (W (u + r)) (by simp)
  have a3 := h2 _ hv
  have h7 := hθ (-n)
  have e1 : ((θ - W t - 2 * π * ((-n : ℤ) : ℝ) : ℝ) : ℂ) = -(coverStep W u t θ - θ) + (coverStep W u (u + r) (W (u + r)) - W (u + r)) + ((W (u + r) - W t : ℝ) : ℂ) := by
    rw [h6]; push_cast; ring
  have h8 : |θ - W t - 2 * π * ((-n : ℤ) : ℝ)| ≤ 3 * ε := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, e1]
    refine (norm_add_le _ _).trans ?_
    have := norm_add_le (-(coverStep W u t θ - θ)) (coverStep W u (u + r) (W (u + r)) - W (u + r))
    rw [norm_neg] at this
    rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  linarith

omit g in
theorem far_lat {y c : ℝ} (h0 : c < y) (h1 : c < 2 * π - y) (hc : 0 < c) (n : ℤ) : c < |y - 2 * π * n| := by
  have hp := Real.pi_pos
  rcases le_or_gt n 0 with h | h
  · have : (n : ℝ) ≤ 0 := by exact_mod_cast h
    refine lt_of_lt_of_le ?_ (le_abs_self _); nlinarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast h
    refine lt_of_lt_of_le ?_ (neg_le_abs _); nlinarith

/-- `z` is real, strictly between the driver and its copy. -/
def Mid (W : Angle) (u : ℝ≥0) (z : ℂ) : Prop := z.im = 0 ∧ W u < z.re ∧ z.re < W u + 2 * π

theorem mid_near {t b : ℝ≥0} (hbt : b ≤ t) {θ : ℂ} (hθ : 0 ≤ θ.im) (h : Mid W b (coverStep W b t θ)) :
    ∃ δ > 0, ∀ v ≤ b, (b : ℝ) - v < δ → Mid W v (coverStep W v t θ) := by
  obtain ⟨h0, h1, h2⟩ := h
  set y := (coverStep W b t θ).re with hy
  have ey : coverStep W b t θ = (y : ℂ) := Complex.ext (by simp [hy]) (by simp [h0])
  set c := min (y - W b) (W b + 2 * π - y) with hc
  have hc0 : 0 < c := lt_min (by linarith) (by linarith)
  have c1 : c ≤ y - W b := min_le_left _ _
  have c2 : c ≤ W b + 2 * π - y := min_le_right _ _
  obtain ⟨δ₁, hδ₁, k1⟩ := coverStep_near g b (show 0 < c / 5 by positivity)
  obtain ⟨δ₂, hδ₂, k2⟩ := Metric.continuousAt_iff.1 (g.cont.continuousAt (x := b)) (c / 5) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v hv hd => ?_⟩
  have hd1 := hd.trans_le (min_le_left _ _)
  have hd2 := hd.trans_le (min_le_right _ _)
  have w1 : ∀ v' ∈ Icc v b, |W v' - W b| ≤ c / 5 := fun v' hv' => by
    have := k2 (x := v') (by
      rw [NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hv'.2))]
      have := NNReal.coe_le_coe.2 hv'.1; linarith)
    exact this.le
  have hreal := step_real g hv (ε := c / 5) (fun v' hv' z hz => k1 v v' hv'.1 hv'.2 (by have := NNReal.coe_le_coe.2 hv'.2; linarith) z hz) w1 (θ := y)
    (fun n => far_lat (by linarith) (by linarith) (by linarith) n)
  have hn := k1 v b hv le_rfl hd1 y (by simp)
  have e1 : coverStep W v t θ = coverStep W v b y := by rw [coverStep_comp g hv hbt hθ, ey]
  have h4 := abs_le.1 ((Complex.abs_re_le_norm _).trans hn)
  have h5 := abs_le.1 (w1 v ⟨le_rfl, hv⟩)
  rw [Complex.sub_re, Complex.ofReal_re] at h4
  exact ⟨by rw [e1]; exact hreal, by rw [e1]; linarith, by rw [e1]; linarith⟩

/-- **A boundary point stays between the driver and its copy until it is one of them.** -/
theorem run_back {s t : ℝ≥0} (hst : s ≤ t) {θ : ℝ} (hθ : θ ∈ Ioo (W t) (W t + 2 * π)) :
    ∃ a ∈ Icc s t, (a = s ∨ coverStep W a t θ = W a ∨ coverStep W a t θ = W a + 2 * π) ∧
      ∀ u ∈ Icc a t, (coverStep W u t θ).im = 0 ∧ W u ≤ (coverStep W u t θ).re ∧ (coverStep W u t θ).re ≤ W u + 2 * π := by
  have hθ0 : (0 : ℝ) ≤ (θ : ℂ).im := by simp
  have hc := continuousOn_coverStep g t hθ0
  set B : Set ℝ≥0 := {v | v ∈ Icc s t ∧ ¬Mid W v (coverStep W v t θ)} with hB
  have ht : Mid W t (coverStep W t t θ) := by rw [cs_self g t hθ0]; exact ⟨by simp, by simpa using hθ.1, by simpa using hθ.2⟩
  by_cases hne : B.Nonempty
  swap
  · refine ⟨s, ⟨le_rfl, hst⟩, Or.inl rfl, fun u hu => ?_⟩
    have : Mid W u (coverStep W u t θ) := by
      by_contra h; exact hne ⟨u, hu, h⟩
    exact ⟨this.1, this.2.1.le, this.2.2.le⟩
  have hbd : BddAbove B := ⟨t, fun v hv => hv.1.2⟩
  set b := sSup B with hb
  have hbt : b ≤ t := csSup_le hne fun v hv => hv.1.2
  have hsb : s ≤ b := by obtain ⟨v, hv⟩ := hne; exact hv.1.1.trans (le_csSup hbd hv)
  have habove : ∀ v, b < v → v ≤ t → Mid W v (coverStep W v t θ) := fun v h1 h2 => by
    by_contra h; exact (le_csSup hbd ⟨⟨hsb.trans h1.le, h2⟩, h⟩).not_gt h1
  have hnb : ¬Mid W b (coverStep W b t θ) := fun h => by
    obtain ⟨δ, hδ, k⟩ := mid_near g hbt hθ0 h
    obtain ⟨v, hv, h1⟩ := Metric.mem_closure_iff.1 (csSup_mem_closure hne hbd) δ hδ
    have h2 := le_csSup hbd hv
    rw [NNReal.dist_eq] at h1
    exact hv.2 (k v h2 ((le_abs_self _).trans_lt h1))
  have hbt' : b < t := lt_of_le_of_ne hbt fun h => hnb (by rw [h]; exact ht)
  have hcl : (coverStep W b t θ).im = 0 ∧ W b ≤ (coverStep W b t θ).re ∧ (coverStep W b t θ).re ≤ W b + 2 * π := by
    have hl : Tendsto (fun u => coverStep W u t θ) (𝓝[Ioo b t] b) (𝓝 (coverStep W b t θ)) := (hc b hbt).mono_left (nhdsWithin_mono _ fun v hv => hv.2.le)
    have : (𝓝[Ioo b t] b).NeBot := left_nhdsWithin_Ioo_neBot hbt'
    have hw : Tendsto W (𝓝[Ioo b t] b) (𝓝 (W b)) := g.cont.continuousAt.continuousWithinAt
    have hm : ∀ᶠ v in 𝓝[Ioo b t] b, Mid W v (coverStep W v t θ) := by filter_upwards [self_mem_nhdsWithin] with v hv using habove v hv.1 hv.2.le
    refine ⟨tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp hl) (tendsto_const_nhds.congr' (hm.mono fun v hv => hv.1.symm)),
      le_of_tendsto_of_tendsto hw ((Complex.continuous_re.tendsto _).comp hl) (hm.mono fun v hv => hv.2.1.le),
      le_of_tendsto_of_tendsto ((Complex.continuous_re.tendsto _).comp hl) (hw.add_const _) (hm.mono fun v hv => hv.2.2.le)⟩
  refine ⟨b, ⟨hsb, hbt⟩, Or.inr ?_, fun u hu => ?_⟩
  · rcases hcl.2.1.eq_or_lt with h1 | h1
    · left; exact Complex.ext (by simp [h1]) (by simp [hcl.1])
    rcases hcl.2.2.eq_or_lt with h2 | h2
    · right; exact Complex.ext (by simp [h2]) (by simp [hcl.1])
    exact absurd ⟨hcl.1, h1, h2⟩ hnb
  · rcases hu.1.eq_or_lt with h | h
    · rw [← h]; exact hcl
    · have := habove u h hu.2; exact ⟨this.1, this.2.1.le, this.2.2.le⟩

/-- **The order of the boundary points**: if `p` is the driver at `a`, then a point between the driver and `p` is the driver at a time in `[a, t]`. -/
theorem run_order {s t : ℝ≥0} (hst : s ≤ t) {θ p : ℝ} (hθ : W t < θ) (hθp : θ < p) (hp : p < W t + 2 * π)
    (h1 : ∀ u ∈ Icc s t, coverStep W u t p ≠ W u + 2 * π) (h2 : ¬((coverStep W s t p).im = 0 ∧ W s ≤ (coverStep W s t p).re ∧ (coverStep W s t p).re ≤ W s + 2 * π)) :
    ∃ v ∈ Icc s t, coverStep W v t θ = W v := by
  have hθ0 : (0 : ℝ) ≤ (θ : ℂ).im := by simp
  have hp0 : (0 : ℝ) ≤ (p : ℂ).im := by simp
  obtain ⟨a, ha, a1, a2⟩ := run_back g hst (θ := p) ⟨hθ.trans hθp, hp⟩
  have ha' : coverStep W a t p = W a := by
    rcases a1 with a1 | a1 | a1
    · exact absurd (a2 s (by rw [a1]; exact ⟨le_rfl, hst⟩)) h2
    · exact a1
    · exact absurd a1 (h1 a ha)
  obtain ⟨b, hb, b1, b2⟩ := run_back g ha.2 (θ := θ) ⟨hθ, hθp.trans hp⟩
  by_cases hW : coverStep W b t θ = W b
  · exact ⟨b, ⟨ha.1.trans hb.1, hb.2⟩, hW⟩
  have hb' : (coverStep W b t p).re - (coverStep W b t θ).re ≤ 0 := by
    rcases b1 with b1 | b1 | b1
    · rw [b1, ha']; have := (b2 b ⟨le_rfl, hb.2⟩).2.1; rw [b1] at this; simpa using this
    · exact absurd b1 hW
    · have h3 := (a2 b hb).2.2
      rw [b1]; simpa using h3
  have ht : 0 ≤ (coverStep W t t p).re - (coverStep W t t θ).re := by
    rw [cs_self g t hθ0, cs_self g t hp0]; simp only [Complex.ofReal_re]; linarith
  have hc : ContinuousOn (fun u => (coverStep W u t p).re - (coverStep W u t θ).re) (Icc b t) :=
    ((Complex.continuous_re.comp_continuousOn (continuousOn_coverStep g t hp0)).sub (Complex.continuous_re.comp_continuousOn (continuousOn_coverStep g t hθ0))).mono fun v hv => hv.2
  obtain ⟨v, hv, h0⟩ := intermediate_value_Icc hb.2 hc ⟨hb', ht⟩
  have e : coverStep W v t θ = coverStep W v t p :=
    Complex.ext (sub_eq_zero.1 h0).symm (by rw [(b2 v hv).1, (a2 v ⟨hb.1.trans hv.1, hv.2⟩).1])
  have hav := hb.1.trans hv.1
  exact ⟨a, ha, by rw [coverStep_comp g hav hv.2 hθ0, e, ← coverStep_comp g hav hv.2 hp0, ha']⟩

end IGBlueprint.Lib.N72_7Fin.Fnr
