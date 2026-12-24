import IGBlueprint.Lib.N77_4FinChtDefs

/-!
# Node 77.4, chart: `StepCover`

The logarithmic cover `cov M = {w | 0 < Re w, exp (-w) ∉ M}` of the disc without a full continuum `M ∋ 0` is
open, connected and simply connected.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open scoped Real

namespace IGBlueprint.Lib.N77_4Cht

theorem norm_exp_neg (w : ℂ) : ‖exp (-w)‖ = Real.exp (-w.re) := by rw [norm_exp, neg_re]

theorem exp_neg_mem_ball {w : ℂ} : exp (-w) ∈ ball (0 : ℂ) 1 ↔ 0 < w.re := by
  rw [mem_ball_zero_iff, norm_exp_neg, Real.exp_lt_one_iff]
  constructor <;> intro h <;> linarith

theorem mem_cov {M : Set ℂ} {w : ℂ} : w ∈ cov M ↔ exp (-w) ∈ ball (0 : ℂ) 1 \ M := by
  rw [Set.mem_sdiff, exp_neg_mem_ball]; rfl

theorem exp_neg_add_period (w : ℂ) : exp (-(w + period)) = exp (-w) := by
  rw [neg_add, exp_add, exp_neg period, exp_period]; simp

theorem cov_period (M : Set ℂ) (w : ℂ) : w + period ∈ cov M ↔ w ∈ cov M := by
  rw [mem_cov, mem_cov, exp_neg_add_period]

theorem isOpen_cov {M : Set ℂ} (hM : IsClosed M) : IsOpen (cov M) :=
  (isOpen_lt continuous_const continuous_re).inter
    (hM.isOpen_compl.preimage (by fun_prop : Continuous fun w : ℂ => exp (-w)))

theorem isOpenMap_exp_neg : IsOpenMap (fun w : ℂ => exp (-w)) :=
  isOpenMap_exp.comp (Homeomorph.neg ℂ).isOpenMap

/-- `M` stays away from the circle. -/
theorem Good.radius {M : Set ℂ} (h : Good M) : ∃ r ∈ Ioo (0 : ℝ) 1, ∀ z ∈ M, ‖z‖ < r := by
  obtain ⟨z, hz, hmax⟩ := h.cpt.exists_isMaxOn ⟨0, h.zero⟩ continuous_norm.continuousOn
  have h1 : ‖z‖ < 1 := mem_ball_zero_iff.1 (h.sub hz)
  have h0 := norm_nonneg z
  refine ⟨(‖z‖ + 1) / 2, ⟨by linarith, by linarith⟩, fun w hw => ?_⟩
  have : ‖w‖ ≤ ‖z‖ := hmax hw
  linarith

/-- Small balls are evenly covered. -/
theorem even {M : Set ℂ} (hM : IsClosed M) (h0 : (0 : ℂ) ∈ M) {q : ℂ} (hq : q ∈ ball (0 : ℂ) 1 \ M) :
    ∃ ε > 0, ∀ c, exp (-c) ∈ ball q ε →
      ball q ε ⊆ (fun w => exp (-w)) '' connectedComponentIn (cov M) c := by
  have hq0 : q ≠ 0 := fun h => hq.2 (h ▸ h0)
  have hqn := norm_pos_iff.2 hq0
  obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.1 (isOpen_ball.sdiff hM) q hq
  refine ⟨min ε (‖q‖ / 3), by positivity, fun c hc => ?_⟩
  set B := ball q (min ε (‖q‖ / 3)) with hBd
  have hBV : B ⊆ ball (0 : ℂ) 1 \ M := (ball_subset_ball (min_le_left _ _)).trans hB
  have hslit : ∀ v ∈ B, v / exp (-c) ∈ slitPlane := by
    intro v hv
    have h1 : ‖v - q‖ < ‖q‖ / 3 := (mem_ball_iff_norm.1 hv).trans_le (min_le_right _ _)
    have h2 : ‖exp (-c) - q‖ < ‖q‖ / 3 := (mem_ball_iff_norm.1 hc).trans_le (min_le_right _ _)
    have h3 : ‖q‖ * (2 / 3) < ‖exp (-c)‖ := by
      have := norm_sub_norm_le q (exp (-c))
      rw [norm_sub_rev] at this
      linarith
    have e : v / exp (-c) = 1 + (v - exp (-c)) / exp (-c) := by
      have := exp_ne_zero (-c); field_simp; ring
    rw [e]
    apply mem_slitPlane_of_norm_lt_one
    rw [norm_div, div_lt_one (by linarith)]
    calc ‖v - exp (-c)‖ = ‖(v - q) - (exp (-c) - q)‖ := by ring_nf
      _ ≤ ‖v - q‖ + ‖exp (-c) - q‖ := norm_sub_le _ _
      _ < _ := by linarith
  set s : ℂ → ℂ := fun v => c - log (v / exp (-c)) with hs
  have hsc : ContinuousOn s B :=
    continuousOn_const.sub (ContinuousOn.clog (by fun_prop) hslit)
  have hse : ∀ v ∈ B, exp (-s v) = v := by
    intro v hv
    have := exp_ne_zero (-c)
    rw [hs]
    simp only
    rw [show -(c - log (v / exp (-c))) = -c + log (v / exp (-c)) by ring, exp_add,
      exp_log (slitPlane_ne_zero (hslit v hv))]
    field_simp
  have hsm : MapsTo s B (cov M) := fun v hv => by rw [mem_cov, hse v hv]; exact hBV hv
  have hsub : s '' B ⊆ connectedComponentIn (cov M) c := by
    refine ((convex_ball _ _).isPreconnected.image s hsc).subset_connectedComponentIn ⟨exp (-c), hc, ?_⟩ hsm.image_subset
    simp [hs]
  exact fun v hv => ⟨s v, hsub ⟨v, hv, rfl⟩, hse v hv⟩

theorem cov_connected {M : Set ℂ} (h : Good M) : IsConnected (cov M) := by
  obtain ⟨r, ⟨hr0, hr1⟩, hr⟩ := h.radius
  have hlog : 0 < -Real.log r := by linarith [Real.log_neg hr0 hr1]
  set T : Set ℂ := {w | 0 < w.re} ∩ {w | w.re < -Real.log r} with hT
  have hTc : IsPreconnected T := ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt _)).isPreconnected
  have hTs : T ⊆ cov M := by
    rintro w ⟨h1, h2⟩
    refine ⟨h1, fun hm => ?_⟩
    have h3 := hr _ hm
    rw [norm_exp_neg, ← Real.lt_log_iff_exp_lt hr0] at h3
    have : w.re < -Real.log r := h2
    linarith
  set t₀ : ℂ := ((-Real.log r / 2 : ℝ) : ℂ) with ht₀
  have ht₀T : t₀ ∈ T := ⟨by show 0 < t₀.re; rw [ht₀, ofReal_re]; linarith, by show t₀.re < _; rw [ht₀, ofReal_re]; linarith⟩
  refine ⟨⟨t₀, hTs ht₀T⟩, isPreconnected_of_forall t₀ fun y hy => ?_⟩
  refine ⟨connectedComponentIn (cov M) y, connectedComponentIn_subset _ _, ?_, mem_connectedComponentIn hy,
    isPreconnected_connectedComponentIn⟩
  set O := (fun w : ℂ => exp (-w)) '' connectedComponentIn (cov M) y with hO
  have key : ∀ q ∈ ball (0 : ℂ) 1 \ M, q ∈ closure O → O ∈ 𝓝 q := by
    intro q hq hqO
    obtain ⟨ε, hε, hB⟩ := even h.cpt.isClosed h.zero hq
    obtain ⟨_, hv, ⟨c, hc, rfl⟩⟩ := mem_closure_iff_nhds.1 hqO _ (ball_mem_nhds q hε)
    have := hB c hv
    rw [← connectedComponentIn_eq hc] at this
    exact mem_of_superset (ball_mem_nhds q hε) this
  have hOV : O ⊆ ball (0 : ℂ) 1 \ M := by
    rintro _ ⟨c, hc, rfl⟩
    exact mem_cov.1 (connectedComponentIn_subset _ _ hc)
  have hOo : IsOpen O := isOpen_iff_mem_nhds.2 fun q hq => key q (hOV hq) (subset_closure hq)
  have hyO : exp (-y) ∈ O := ⟨y, mem_connectedComponentIn hy, rfl⟩
  have hVO : ball (0 : ℂ) 1 \ M ⊆ O := h.compl.subset_of_closure_inter_subset hOo ⟨_, hOV hyO, hyO⟩
    fun q hq => mem_of_mem_nhds (key q hq.2 hq.1)
  obtain ⟨c, hc, hce⟩ := hVO (mem_cov.1 (hTs ht₀T))
  have hcT : c ∈ T := by
    have h1 := congrArg norm hce
    simp only [norm_exp_neg] at h1
    have h2 : c.re = t₀.re := by have := Real.exp_injective h1; linarith
    exact ⟨by show 0 < c.re; rw [h2]; exact ht₀T.1, by show c.re < _; rw [h2]; exact ht₀T.2⟩
  rw [connectedComponentIn_eq hc]
  exact hTc.subset_connectedComponentIn hcT hTs ht₀T

theorem cov_simply {M : Set ℂ} (h : Good M) : IsSimplyConnected (cov M) := by
  refine InteractingSLE.isSimplyConnected_of_forall_not_isBounded (isOpen_cov h.cpt.isClosed) (cov_connected h) ?_
  intro a ha hb
  set E : Set ℂ := {w | exp (-w) ∈ M} with hE
  have hEcl : IsClosed E := h.cpt.isClosed.preimage (by fun_prop : Continuous fun w : ℂ => exp (-w))
  have hEF : E ⊆ (cov M)ᶜ := fun w hw hc => hc.2 hw
  by_cases haE : a ∈ E
  · obtain ⟨K, hKF, hK, haK, hFK⟩ := InteractingSLE.exists_isCompact_isClosed_diff_of_isBounded_connectedComponentIn
      (isOpen_cov h.cpt.isClosed).isClosed_compl ha hb
    have hK' : IsCompact (K ∩ E) := hK.inter_right hEcl
    set M1 := (fun w : ℂ => exp (-w)) '' (K ∩ E) with hM1
    have hM1c : IsClosed M1 := (hK'.image (by fun_prop)).isClosed
    set O1 := (fun w : ℂ => exp (-w)) '' (E ∩ ((cov M)ᶜ \ K))ᶜ with hO1
    have hO1o : IsOpen O1 := isOpenMap_exp_neg _ (hEcl.inter hFK).isOpen_compl
    have hsub : ∀ v ∈ M, v ∈ O1 → v ∈ M1 := by
      rintro _ hv ⟨w, hw, rfl⟩
      have hwE : w ∈ E := hv
      by_cases hwK : w ∈ K
      · exact ⟨w, ⟨hwK, hwE⟩, rfl⟩
      · exact absurd ⟨hwE, hEF hwE, hwK⟩ hw
    have h1O : M1 ⊆ O1 := by
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨w, fun h' => h'.2.2 hw.1, rfl⟩
    rcases isPreconnected_iff_subset_of_disjoint.1 h.conn O1 M1ᶜ hO1o hM1c.isOpen_compl
      (fun v _ => by by_cases hv : v ∈ M1 <;> [exact Or.inl (h1O hv); exact Or.inr hv])
      (eq_empty_of_forall_notMem fun v hv => hv.2.2 (hsub v hv.1 hv.2.1)) with h2 | h2
    · obtain ⟨w, -, hw⟩ := hsub 0 h.zero (h2 h.zero)
      exact exp_ne_zero _ hw
    · exact h2 (show exp (-a) ∈ M from haE) ⟨a, ⟨haK, haE⟩, rfl⟩
  · have hre : a.re ≤ 0 := by by_contra hc; exact ha ⟨not_le.1 hc, haE⟩
    have hsub : {w : ℂ | w.re ≤ 0} ⊆ connectedComponentIn (cov M)ᶜ a :=
      (convex_halfSpace_re_le 0).isPreconnected.subset_connectedComponentIn hre
        fun w hw hc => absurd hc.1 (not_lt.2 hw)
    obtain ⟨R, hR⟩ := (hb.subset hsub).subset_ball 0
    have h1 : ((-|R| : ℝ) : ℂ) ∈ ball (0 : ℂ) R := hR (by show (((-|R| : ℝ) : ℂ)).re ≤ 0; simp)
    rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_neg, abs_abs] at h1
    exact absurd h1 (not_lt.2 (le_abs_self R))

theorem stepCover : StepCover := fun _ h => ⟨isOpen_cov h.cpt.isClosed, cov_connected h, cov_simply h⟩

end IGBlueprint.Lib.N77_4Cht
