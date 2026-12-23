import IGBlueprint.Lib.N27_3FinNest
import InteractingSLE.Foundations.Harmonic.MaxPrinciple

/-!
# Node 37.4: two facts about charts

`chart_small`: if a chart sends the base `(-1, 1)` into `(-L, L)`, it sends the unit half-disc into the disc of radius `L` (the angle under which
the base is seen is harmonic; a holomorphic map of the half-plane does not decrease it).
`set_sub`: a connected set in the closed half-plane which contains `0` and does not meet the image of the edge of a cap is in the image of the cap.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N37_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (CapChart hat kcap closure_kcap kcap_region hat_up isOpen_H convex_H ball_zero_cast)
open IGBlueprint.Lib.N27_3Fin (edgeS nhd_cap zero_mem_cap)

variable {g k : ℂ → ℂ} {δ : ℝ}

/-- The quotient whose argument is the angle under which `(-a, a)` is seen. -/
def ang (a : ℝ) (z : ℂ) : ℂ := (z - a) / (z + a)

theorem ang_den {a : ℝ} {z : ℂ} (hz : 0 < z.im) : z + a ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp at this; linarith

theorem ang_mul {a : ℝ} {z : ℂ} (hz : 0 < z.im) :
    ang a z * (Complex.normSq (z + a) : ℂ) = ⟨z.re ^ 2 + z.im ^ 2 - a ^ 2, 2 * a * z.im⟩ := by
  have h1 := ang_den (a := a) hz
  rw [Complex.normSq_eq_conj_mul_self]
  unfold ang
  rw [show (z - a) / (z + a) * ((starRingEnd ℂ) (z + a) * (z + a)) = (z - a) * (starRingEnd ℂ) (z + a) by field_simp]
  apply Complex.ext <;> simp <;> ring

theorem ang_normSq {a : ℝ} {z : ℂ} (hz : 0 < z.im) : 0 < Complex.normSq (z + a) := Complex.normSq_pos.2 (ang_den hz)

theorem ang_im {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 0 < z.im) : 0 < (ang a z).im := by
  have h1 := congrArg Complex.im (ang_mul (a := a) hz)
  rw [Complex.im_mul_ofReal] at h1
  have h2 : (0 : ℝ) < 2 * a * z.im := by positivity
  have h3 := ang_normSq (a := a) hz
  by_contra! h4
  have : (ang a z).im * Complex.normSq (z + a) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h4 h3.le
  rw [h1] at this
  exact absurd h2 (not_lt.2 this)

theorem ang_re {a : ℝ} {z : ℂ} (hz : 0 < z.im) : (ang a z).re * Complex.normSq (z + a) = ‖z‖ ^ 2 - a ^ 2 := by
  have h1 := congrArg Complex.re (ang_mul (a := a) hz)
  rw [Complex.re_mul_ofReal] at h1
  rw [h1, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  show z.re ^ 2 + z.im ^ 2 - a ^ 2 = _
  ring

theorem ang_slit {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 0 < z.im) : ang a z ∈ Complex.slitPlane :=
  Or.inr (ang_im ha hz).ne'

theorem ang_lt {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 0 < z.im) (h : ‖z‖ < a) : π / 2 < (ang a z).arg := by
  have h1 : (ang a z).re < 0 := by
    have h2 := ang_re (a := a) hz
    have h3 := ang_normSq (a := a) hz
    by_contra! h4
    have h5 := mul_nonneg h4 h3.le
    rw [h2] at h5
    nlinarith [norm_nonneg z]
  by_contra! h2
  rcases Complex.arg_le_pi_div_two_iff.1 h2 with h3 | h3
  · linarith
  · linarith [ang_im ha hz]

theorem lt_of_ang {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 0 < z.im) (h : π / 2 < (ang a z).arg) : ‖z‖ < a := by
  have h1 : (ang a z).re < 0 := by
    by_contra! h2
    exact absurd (Complex.arg_le_pi_div_two_iff.2 (Or.inl h2)) (not_le.2 h)
  have h2 := ang_re (a := a) hz
  have h3 := ang_normSq (a := a) hz
  have h4 := mul_neg_of_neg_of_pos h1 h3
  rw [h2] at h4
  exact lt_of_pow_lt_pow_left₀ 2 ha.le (by linarith)

theorem ang_harm {a : ℝ} (ha : 0 < a) {m : ℂ → ℂ} (hd : DifferentiableOn ℂ m H) (hm : MapsTo m H H) :
    InnerProductSpace.HarmonicOnNhd (fun z => (ang a (m z)).arg) H := by
  intro z hz
  have h1 : AnalyticAt ℂ m z := hd.analyticAt (isOpen_H.mem_nhds hz)
  have h2 : AnalyticAt ℂ (fun z => Complex.log (ang a (m z))) z := by
    refine AnalyticAt.clog ?_ (ang_slit ha (hm hz))
    exact (h1.sub analyticAt_const).div (h1.add analyticAt_const) (ang_den (hm hz))
  have h3 := h2.harmonicAt_im
  simpa only [Complex.log_im] using h3

theorem ang_cont {a : ℝ} {z : ℂ} (h : z + a ≠ 0) : ContinuousAt (ang a) z := by
  unfold ang
  exact ContinuousAt.div (by fun_prop) (by fun_prop) h

/-- **A chart with a small base is small.** -/
theorem chart_small (h : CapChart g δ k) (hδ : 1 ≤ δ) {L : ℝ} (hL : ∀ x : ℝ, |x| < 1 → |(k x).re| < L) {z : ℂ}
    (hz : 0 < z.im) (hz1 : ‖z‖ < 1) : ‖k z‖ < L := by
  have hL0 : 0 < L := (abs_nonneg _).trans_lt (hL 0 (by simp))
  have key := InteractingSLE.le_zero_of_harmonicOnNhd_H (f := fun z => (ang 1 z).arg - (ang L (g z)).arg) {-1, 1}
    ((ang_harm one_pos (m := id) differentiableOn_id (mapsTo_id _)).sub (ang_harm hL0 h.diff h.maps)) ?_ ?_ z hz
  · have h1 : π / 2 < (ang 1 z).arg := ang_lt one_pos hz hz1
    have h2 : g z = k z := (h.eq ⟨hz, by simpa using hz1.trans_le hδ⟩)
    rw [← h2]
    exact lt_of_ang hL0 (h.maps hz) (by linarith)
  · refine ⟨π, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have h1 := Complex.arg_le_pi (ang 1 w)
    have h2 := Complex.arg_nonneg_iff.2 (ang_im hL0 (h.maps hw)).le
    show (ang 1 w).arg - (ang L (g w)).arg ≤ π
    linarith
  · intro t ht ε hε
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    rcases lt_or_gt_of_ne (show |t| ≠ 1 from fun h1 => by
      rcases abs_eq (zero_le_one (α := ℝ)) |>.1 h1 with h2 | h2
      exacts [ht.2 h2, ht.1 h2]) with h1 | h1
    · -- the image is on the base
      have htb : (t : ℂ) ∈ ball (0 : ℂ) δ := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith
      have hkt : k t = ((k t).re : ℂ) := by
        refine Complex.ext rfl ?_
        rw [h.flat.real t (by rwa [ball_zero_cast]) (Complex.ofReal_im t), Complex.ofReal_im]
      have hb := hL t h1
      rw [abs_lt] at hb
      have hkc : ContinuousAt k t := by
        have := h.flat.diff
        rw [ball_zero_cast] at this
        exact this.continuousOn.continuousAt (isOpen_ball.mem_nhds htb)
      have hne : k t + L ≠ 0 := by
        rw [hkt, ← Complex.ofReal_add]
        exact_mod_cast (by linarith : (0 : ℝ) < (k t).re + L).ne'
      have hval : ang L (k t) = (((k t).re - L) / ((k t).re + L) : ℝ) := by
        unfold ang; rw [hkt]; push_cast; simp
      have hneg : ((k t).re - L) / ((k t).re + L) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
      have h3 : Tendsto (fun w => (ang L (k w)).arg) (𝓝[H] (t : ℂ)) (𝓝 π) := by
        have h4 : Tendsto (fun w => ang L (k w)) (𝓝[H] (t : ℂ)) (𝓝[{z : ℂ | 0 ≤ z.im}] (ang L (k t))) := by
          refine tendsto_nhdsWithin_iff.2 ⟨((ang_cont hne).comp hkc).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
          filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds htb)] with w hw hwb
          refine (ang_im hL0 (?_ : 0 < (k w).im)).le
          exact h.flat.up w (by rwa [ball_zero_cast]) hw
        refine (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero ?_ ?_).comp h4
        · rw [hval, Complex.ofReal_re]; exact hneg
        · rw [hval, Complex.ofReal_im]
      filter_upwards [h3.eventually (lt_mem_nhds (show π - ε < π by linarith)), self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds htb)] with w h4 hw hwb
      have h5 : g w = k w := h.eq ⟨hw, hwb⟩
      rw [h5]
      linarith [Complex.arg_le_pi (ang 1 w)]
    · -- the angle of the base is small
      have hne : (t : ℂ) + (1 : ℝ) ≠ 0 := by
        rw [← Complex.ofReal_add]
        intro h2
        have h3 : t + 1 = 0 := by exact_mod_cast h2
        exact ht.1 (by linarith)
      have hval : ang 1 (t : ℂ) = ((t - 1) / (t + 1) : ℝ) := by unfold ang; push_cast; rfl
      have hpos : 0 < (t - 1) / (t + 1) := by
        rcases lt_abs.1 h1 with h2 | h2
        · exact div_pos (by linarith) (by linarith)
        · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
      have h3 : Tendsto (fun w => (ang 1 w).arg) (𝓝[H] (t : ℂ)) (𝓝 0) := by
        have h4 : ContinuousAt (fun w => (ang 1 w).arg) (t : ℂ) := by
          refine ContinuousAt.comp (g := Complex.arg) ?_ (ang_cont hne)
          rw [hval]
          exact Complex.continuousAt_arg (Complex.ofReal_mem_slitPlane.2 hpos)
        have h5 := h4.tendsto
        rw [hval, Complex.arg_ofReal_of_nonneg hpos.le] at h5
        exact h5.mono_left nhdsWithin_le_nhds
      filter_upwards [h3.eventually (gt_mem_nhds hε), self_mem_nhdsWithin] with w h4 hw
      linarith [Complex.arg_nonneg_iff.2 (ang_im hL0 (h.maps hw)).le]

/-- The real part of a chart is symmetric. -/
theorem chart_conj (h : CapChart g δ k) {z : ℂ} (hz : z ∈ ball (0 : ℂ) δ) : k ((starRingEnd ℂ) z) = (starRingEnd ℂ) (k z) := by
  have hd : DifferentiableOn ℂ k (ball 0 δ) := by have := h.flat.diff; rwa [ball_zero_cast] at this
  have hc : ∀ z ∈ ball (0 : ℂ) δ, (starRingEnd ℂ) z ∈ ball (0 : ℂ) δ := fun z hz => by
    rw [mem_ball_zero_iff] at *; rwa [RCLike.norm_conj]
  have h1 : DifferentiableOn ℂ (fun z => (starRingEnd ℂ) (k ((starRingEnd ℂ) z))) (ball 0 δ) := fun z hz => by
    have h3 := (hd.differentiableAt (isOpen_ball.mem_nhds (hc z hz))).conj_conj
    rw [Complex.conj_conj] at h3
    exact h3.differentiableWithinAt
  have h2 := (h1.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq (hd.analyticOnNhd isOpen_ball)
    (convex_ball _ _).isPreconnected (mem_ball_self h.pos) ?_
  · have := h2 hz
    simp only at this
    rw [← this, Complex.conj_conj]
  · have h3 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := Complex.continuous_ofReal.tendsto 0
        rw [Complex.ofReal_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact Complex.ofReal_ne_zero.2 hx
    refine h3.frequently (Eventually.frequently ?_)
    have h4 : ∀ᶠ x : ℝ in 𝓝[≠] 0, x ∈ Ioo (-δ) δ :=
      mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (neg_lt_zero.2 h.pos) h.pos)
    filter_upwards [h4] with x hx
    have h5 := h.flat.real x (by rw [ball_zero_cast]; exact h.real_mem hx) (Complex.ofReal_im x)
    rw [Complex.conj_ofReal]
    exact Complex.conj_eq_iff_im.2 h5

theorem chart_small' (h : CapChart g 1 k) {L : ℝ} (hL : ∀ x : ℝ, |x| < 1 → |(k x).re| < L) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖k z‖ < L := by
  have hz1 := mem_ball_zero_iff.1 hz
  rcases lt_trichotomy z.im 0 with h1 | h1 | h1
  · have h2 := chart_small h le_rfl hL (z := (starRingEnd ℂ) z) (by simpa using h1) (by rwa [RCLike.norm_conj])
    rwa [chart_conj h hz, RCLike.norm_conj] at h2
  · have h2 : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h1)
    have h3 : |z.re| < 1 := (Complex.abs_re_le_norm z).trans_lt hz1
    have h4 := h.flat.real z (by rwa [ball_zero_cast]) h1
    have h5 : k z = ((k z).re : ℂ) := Complex.ext rfl (by simpa using h4)
    rw [h5, Complex.norm_real, Real.norm_eq_abs, h2]
    exact hL _ h3
  · exact chart_small h le_rfl hL h1 hz1

/-- **A connected set off the image of an edge.** -/
theorem set_sub (h : CapChart g δ k) {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (hdδ : d < δ) {S : Set ℂ} (hS : IsPreconnected S)
    (h0 : (0 : ℂ) ∈ S) (him : ∀ w ∈ S, 0 ≤ w.im) (hoff : ∀ w ∈ edgeS a d, hat g k w ∉ S) :
    S ⊆ hat g k '' (closure (kcap a d) \ edgeS a d) := by
  have hR := kcap_region ha hd
  set C := hat g k '' closure (kcap a d) with hC
  set C' := hat g k '' (closure (kcap a d) \ edgeS a d) with hC'
  have hCc : IsClosed C := (hR.cpt.image_of_continuousOn (h.contOn hR (by linarith) hdδ)).isClosed
  let U : Set ℂ := {w | ∃ ρ > 0, ∀ w', dist w' w < ρ → 0 ≤ w'.im → w' ∈ C'}
  have hUo : IsOpen U := by
    rw [Metric.isOpen_iff]
    rintro w ⟨ρ, hρ, hw⟩
    refine ⟨ρ / 2, half_pos hρ, fun v hv => ⟨ρ / 2, half_pos hρ, fun w' hw' him => hw w' ?_ him⟩⟩
    have := dist_triangle w' v w
    rw [mem_ball] at hv
    linarith
  have hUC : ∀ w ∈ S, w ∈ U → w ∈ C' := fun w hw ⟨ρ, hρ, h1⟩ => h1 w (by rwa [dist_self]) (him w hw)
  have hsub : S ⊆ U ∪ Cᶜ := by
    intro w hw
    by_cases h1 : w ∈ C
    · obtain ⟨ζ, hζ, he⟩ := h1
      obtain ⟨ρ, hρ, h2⟩ := nhd_cap h ha hd hdδ hζ fun h3 => hoff ζ h3 (he.symm ▸ hw)
      exact Or.inl ⟨ρ, hρ, by rw [← he]; exact h2⟩
    · exact Or.inr h1
  have hdis : S ∩ (U ∩ Cᶜ) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro w ⟨h1, h2, h3⟩
    exact h3 (image_mono sdiff_subset (hUC w h1 h2))
  rcases isPreconnected_iff_subset_of_disjoint.1 hS U Cᶜ hUo hCc.isOpen_compl hsub hdis with h1 | h1
  · exact fun w hw => hUC w hw (h1 hw)
  · exfalso
    refine h1 h0 ?_
    rw [← h.hat_zero]
    exact mem_image_of_mem _ (zero_mem_cap ha hd)

end IGBlueprint.Lib.N37_4Fin
