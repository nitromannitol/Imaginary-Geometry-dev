import IGBlueprint.Lib.N27_5FinTipB
import IGBlueprint.Lib.N27_1FinOpn

/-!
# Node 43.1: every cap fits at the tip of a stopped ray

`lgc ε M u = ε log (1 + u/M)` maps the half-plane into a thin strip. With it the tests at the tip of a
stopped ray reach the caps of every height `a` and every width `D` (`exists_tip`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N43_1Fin

open IGBlueprint IGBlueprint.Lib.N27_1Fin IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N24_3Fin (F Hull hull_trace)

/-- A chart of the half-plane onto a part of a strip. -/
def lgc (ε M : ℝ) (u : ℂ) : ℂ := ε * Complex.log (1 + u / M)

theorem arg_Ioo {z : ℂ} (h : 0 < z.im) : Complex.arg z ∈ Ioo 0 π :=
  ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h.le) fun h0 => h.ne' (Complex.arg_eq_zero_iff.1 h0.symm).2,
    Complex.arg_lt_pi_iff.2 (Or.inr h.ne')⟩

theorem lgc_im_eq {ε M : ℝ} (u : ℂ) : (lgc ε M u).im = ε * Complex.arg (1 + u / M) := by
  simp [lgc, Complex.log_im]

theorem lgc_hat {ε M : ℝ} (u : ℂ) : hat (lgc ε M) (lgc ε M) u = lgc ε M u := by
  unfold hat; split_ifs <;> rfl

section Lgc

variable {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
include hM

theorem lgc_slit {u : ℂ} (hu : 0 < u.im ∨ ‖u‖ < M) : 1 + u / M ∈ Complex.slitPlane := by
  have him : (1 + u / M : ℂ).im = u.im / M := by simp [Complex.add_im, Complex.div_ofReal_im]
  have hre : (1 + u / M : ℂ).re = 1 + u.re / M := by simp [Complex.add_re, Complex.div_ofReal_re]
  rcases hu with h | h
  · right; rw [him]; exact (div_pos h hM).ne'
  · left; rw [hre]
    have h1 := neg_lt_of_abs_lt ((Complex.abs_re_le_norm u).trans_lt h)
    have h2 : -1 < u.re / M := by rw [lt_div_iff₀ hM]; linarith
    linarith

theorem lgc_deriv {u : ℂ} (hu : 0 < u.im ∨ ‖u‖ < M) :
    HasDerivAt (lgc ε M) (ε * ((1 / M) / (1 + u / M))) u := by
  have h1 : HasDerivAt (fun u : ℂ => 1 + u / M) (1 / M) u :=
    ((hasDerivAt_id u).div_const (M : ℂ)).const_add 1
  exact ((h1.clog (lgc_slit hM hu)).const_mul (ε : ℂ))

include hε

theorem lgc_inj {u v : ℂ} (hu : 0 < u.im ∨ ‖u‖ < M) (hv : 0 < v.im ∨ ‖v‖ < M)
    (h : lgc ε M u = lgc ε M v) : u = v := by
  have hMc : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hM.ne'
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
  have h1 := mul_left_cancel₀ hεc h
  have h2 := congrArg Complex.exp h1
  rw [Complex.exp_log (Complex.slitPlane_ne_zero (lgc_slit hM hu)),
    Complex.exp_log (Complex.slitPlane_ne_zero (lgc_slit hM hv))] at h2
  have h3 := add_left_cancel h2
  exact (div_left_inj' hMc).1 h3

theorem lgc_strip {u : ℂ} (hu : 0 < u.im) : 0 < (lgc ε M u).im ∧ (lgc ε M u).im < ε * π := by
  have him : (1 + u / M : ℂ).im = u.im / M := by simp [Complex.add_im, Complex.div_ofReal_im]
  have h1 : 0 < (1 + u / M : ℂ).im := by rw [him]; exact div_pos hu hM
  rw [lgc_im_eq]
  exact ⟨mul_pos hε (arg_Ioo h1).1,
    mul_lt_mul_of_pos_left (arg_Ioo h1).2 hε⟩

theorem lgc_flat {δ : ℝ} (hδ : δ ≤ M) : FlatAt (lgc ε M) 0 δ := by
  have hb : ∀ {z : ℂ}, z ∈ ball ((0 : ℝ) : ℂ) δ → ‖z‖ < M := fun {z} hz => by
    rw [Complex.ofReal_zero, mem_ball_zero_iff] at hz; exact hz.trans_le hδ
  have him : ∀ u : ℂ, (1 + u / M : ℂ).im = u.im / M := fun u => by
    simp [Complex.add_im, Complex.div_ofReal_im]
  have hre : ∀ u : ℂ, ‖u‖ < M → 0 < (1 + u / M : ℂ).re := fun u hu => by
    have hre : (1 + u / M : ℂ).re = 1 + u.re / M := by simp [Complex.add_re, Complex.div_ofReal_re]
    rw [hre]
    have h1 := neg_lt_of_abs_lt ((Complex.abs_re_le_norm u).trans_lt hu)
    have h2 : -1 < u.re / M := by rw [lt_div_iff₀ hM]; linarith
    linarith
  refine ⟨fun z hz => (lgc_deriv hM (Or.inr (hb hz))).differentiableAt.differentiableWithinAt,
    fun z hz w hw h => lgc_inj hε hM (Or.inr (hb hz)) (Or.inr (hb hw)) h,
    fun z _ h0 => (lgc_strip hε hM h0).1, fun z hz h0 => ?_, fun z hz h0 => ?_, fun t ht => ?_⟩
  · rw [lgc_im_eq, Complex.arg_eq_zero_iff.2 ⟨(hre z (hb hz)).le, by rw [him, h0, zero_div]⟩, mul_zero]
  · rw [lgc_im_eq]
    exact mul_neg_of_pos_of_neg hε (Complex.arg_neg_iff.2 (by rw [him]; exact div_neg_of_neg_of_pos h0 hM))
  · have ht' := hb ht
    rw [(lgc_deriv hM (Or.inr ht')).deriv]
    have h1 : (ε : ℂ) * ((1 / M) / (1 + (t : ℂ) / M)) = ((ε * ((1 / M) / (1 + t / M)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [h1]
    have h2 := hre t ht'
    have h3 : (1 + (t : ℂ) / M : ℂ).re = 1 + t / M := by simp [Complex.add_re, Complex.div_ofReal_re]
    rw [h3] at h2
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; positivity⟩

theorem lgc_chart {δ : ℝ} (h0 : 0 < δ) (hδ : δ ≤ M) : CapChart (lgc ε M) δ (lgc ε M) :=
  ⟨h0, fun u hu => (lgc_deriv hM (Or.inl hu)).differentiableAt.differentiableWithinAt,
    fun u hu v hv h => lgc_inj hε hM (Or.inl hu) (Or.inl hv) h, fun u hu => (lgc_strip hε hM hu).1,
    lgc_flat hε hM hδ, by simp [lgc], fun _ _ => rfl⟩

end Lgc

theorem lgc_smul (ε M : ℝ) (u : ℂ) : lgc ε M u = ε * lgc 1 M u := by simp [lgc]

/-- The physical chart is continuous at the tip. -/
theorem phys_near {K : Set ℂ} (hK : Hull K) {o : Opening} (hz : 0 < o.z.im) {S : Set ℂ} (hS : IsOpen S)
    (h : F K (o.f 0) ∈ S) : ∃ r > 0, ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < r → phys K o z ∈ S := by
  have hn : ‖o.f 0‖ = 1 := by
    rw [N24_1Fin.f_zero hz]; exact N24_3Fin.norm_cis' _
  have hc : ContinuousWithinAt o.f {z : ℂ | 0 ≤ z.im} 0 := N24_1Fin.continuousOn_f hz 0 (by simp)
  have h0 : o.f 0 ≠ 0 := fun h => by rw [h, norm_zero] at hn; norm_num at hn
  have h1 : ∀ᶠ z in 𝓝[{z : ℂ | 0 ≤ z.im}] 0, o.f z ∈ closedBall (0 : ℂ) 1 \ {0} := by
    have h2 : ∀ᶠ z in 𝓝[{z : ℂ | 0 ≤ z.im}] 0, o.f z ≠ 0 := hc.tendsto.eventually_ne h0
    filter_upwards [h2, self_mem_nhdsWithin] with z hz1 hz2
    refine ⟨?_, hz1⟩
    rcases (show 0 ≤ z.im from hz2).eq_or_lt with h3 | h3
    · have h4 : z ∈ closure H := by
        rw [show H = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOfPred_lt_im]; exact hz2
      have h5 : MapsTo o.f H (closedBall 0 1) := fun w hw => ball_subset_closedBall (N24_1Fin.f_mem_D hz hw)
      have h6 : ContinuousWithinAt o.f H z := (N24_1Fin.continuousOn_f hz z hz2).mono fun w hw =>
        le_of_lt (show 0 < w.im from hw)
      have h7 := h6.mem_closure h4 h5
      rwa [isClosed_closedBall.closure_eq] at h7
    · exact ball_subset_closedBall (N24_1Fin.f_mem_D hz h3)
  have h2 : Tendsto (phys K o) (𝓝[{z : ℂ | 0 ≤ z.im}] 0) (𝓝 (F K (o.f 0))) :=
    (hK.F_cont (o.f 0) ⟨mem_closedBall_zero_iff.2 hn.le, h0⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hc.tendsto, h1⟩)
  obtain ⟨r, hr, h3⟩ := Metric.mem_nhdsWithin_iff.1 (h2 (hS.mem_nhds h))
  exact ⟨r, hr, fun z h4 h5 => h3 ⟨mem_ball_zero_iff.2 h5, h4⟩⟩

theorem tip_eq {e : PlaneRay} {τ T : ℝ} (hg : e.geometricTo T) (hτ : τ ≤ T) {o : Opening} (hz : 0 < o.z.im)
    (ho : o.a.w = -e.U τ) : F (e.trace τ) (o.f 0) = e.η τ := by
  have h2 : (e.inward τ).tip 0 = o.f 0 := by
    have h1 := N28_1Fin.inward_W0 e τ
    have h2 : radialTip (e.inward τ).W 0 = cis ((e.inward τ).W 0) :=
      N23_1.radialTip_at_zero ((hg.2.2.2 τ hτ).2.2.2 0 (by simpa using hτ)).1
    show radialTip _ 0 = _
    rw [h2, N24_3Fin.cis_inward, N24_1Fin.f_zero hz, ho]
    simp
  have h3 := (N27_1Fin.inward_tip_spec (t := 0) hg (by simpa using hτ)).2.2
  rw [h2, NNReal.coe_zero, add_zero] at h3
  exact h3

/-- **Every cap fits at the tip.** -/
theorem exists_tip {e : PlaneRay} {τ T : ℝ} (hg : e.geometricTo T) (hτ : τ ≤ T) {p : Seed} (hρ : -2 < p.ρ)
    (hX : e.X τ ∈ Ioo 0 (2 * π)) {V : Window} (hV : e.η τ ∈ points V) {a D : ℝ} (ha : 0 < a) (hD : 0 < D) :
    ∃ o G k₀ δ ℓ₁ ℓ₂ ℓ₃, N27_5Fin.TipX e τ p V o G k₀ δ ℓ₁ ℓ₂ ℓ₃ a D := by
  obtain ⟨o, ho, hval, hunf, c, hc0, hcl⟩ := exists_opening (w := -e.U τ) hX hρ
  have ho' : o.a = e.lifted p.ρ τ := by
    rw [ho]; unfold PlaneRay.lifted PlaneRay.V; congr 1; ring
  have how : o.a.w = -e.U τ := by rw [ho]; rfl
  have hz : 0 < o.z.im := (N24_1Fin.geo_of_valid hval).z_pos
  have hK := hull_trace hg hτ
  obtain ⟨r, hr0, hr⟩ := phys_near hK hz V.isOpen (by rw [tip_eq hg hτ hz how]; exact hV)
  set M := D + 2 with hM
  have hM0 : 0 < M := by rw [hM]; linarith
  set δ := D + 1 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hδM : δ ≤ M := by rw [hδ, hM]; linarith
  -- a bound of the unscaled chart
  set S : Set ℂ := closure (kcap (a + 2) (D / 2)) ∪ closedBall 0 δ with hS
  have hSc : IsCompact S := by
    refine IsCompact.union ?_ (isCompact_closedBall _ _)
    refine Metric.isCompact_of_isClosed_isBounded isClosed_closure (Bornology.IsBounded.closure ?_)
    rw [kcap_eq]; exact isBounded_ball.subset inter_subset_right
  have hSd : ∀ u ∈ S, 0 < u.im ∨ ‖u‖ < M := by
    rintro u (hu | hu)
    · have h1 := (lgc_chart one_pos hM0 hδ0 hδM).dom' (kcap_region (h := a + 2) (d := D / 2) (by linarith)
        (by linarith)) (by linarith) (by linarith) hu
      exact h1.imp_right fun h2 => (mem_ball_zero_iff.1 h2).trans_le hδM
    · exact Or.inr ((mem_closedBall_zero_iff.1 hu).trans_lt (by rw [hδ, hM]; linarith))
  have hcont : ContinuousOn (lgc 1 M) S := fun u hu =>
    (lgc_deriv hM0 (hSd u hu)).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := hSc.exists_bound_of_continuousOn hcont
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Or.inr (mem_closedBall_self hδ0.le)))
  set ε := min (min r c) o.z.im / (2 * (B + π + 1)) with hε
  have hden : 0 < 2 * (B + π + 1) := by linarith [Real.pi_pos]
  have hmin : 0 < min (min r c) o.z.im := lt_min (lt_min hr0 hc0) hz
  have hε0 : 0 < ε := div_pos hmin hden
  have hεe : ε * (2 * (B + π + 1)) = min (min r c) o.z.im := div_mul_cancel₀ _ hden.ne'
  have hsm : ∀ u ∈ S, ‖lgc ε M u‖ < min (min r c) o.z.im := fun u hu => by
    rw [lgc_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε0.le, ← hεe]
    refine mul_lt_mul_of_pos_left ((hB u hu).trans_lt ?_) hε0
    linarith [Real.pi_pos]
  have hstrip : ∀ u : ℂ, 0 < u.im → (lgc ε M u).im < o.z.im := fun u hu => by
    refine ((lgc_strip hε0 hM0 hu).2.trans ?_).trans_le ((hεe.le).trans (min_le_right _ _))
    exact mul_lt_mul_of_pos_left (by linarith [Real.pi_pos]) hε0
  have hch := lgc_chart hε0 hM0 hδ0 hδM
  have C : Tip (e.trace τ) o (lgc ε M) (lgc ε M) δ := by
    refine ⟨hK, hz, hch, fun u hu h0 => ?_, fun u hu =>
      (hsm u (Or.inr (ball_subset_closedBall hu))).trans_le (min_le_right _ _)⟩
    have h1 := (lgc_strip hε0 hM0 hu).1
    have h2 : lgc ε M u = o.z := by
      rw [← N24_1Fin.inv_f hz h1.le, h0, ← N24_1Fin.f_center (o := o), N24_1Fin.inv_f hz hz.le]
    exact (hstrip u hu).ne (by rw [h2])
  obtain ⟨ℓ₁, ℓ₂, ℓ₃, Lo⟩ := C.logs
  have hout : ∀ v ∈ closure (points (inest (lgc ε M) (lgc ε M) a D).outer.inside),
      ∃ u ∈ closure (kcap (a + 2) (D / 2)), v = lgc ε M u := fun v hv => by
    have hreg := kcap_region (h := a + 2) (d := D / 2) (by linarith) (by linarith)
    have h1 : points (inest (lgc ε M) (lgc ε M) a D).outer.inside = lgc ε M '' kcap (a + 2) (D / 2) :=
      points_win (hch.icap_region (a := a + 2) (d := D / 2) (by linarith) (by linarith) (by linarith)).op
    rw [h1, hch.closure_image hreg (by linarith) (by linarith)] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    exact ⟨u, hu, lgc_hat u⟩
  refine ⟨o, lgc ε M, lgc ε M, δ, ℓ₁, ℓ₂, ℓ₃, C, Lo, ha, hD, by rw [hδ]; linarith, ho', hval, hunf,
    fun hv => ?_, ⟨c, hc0, hcl, fun z hz' => ?_⟩, fun v hv => ?_⟩
  · obtain ⟨u, hu, h1⟩ := hout _ hv
    have h2 := (hsm u (Or.inl hu)).trans_le (min_le_right _ _)
    rw [← h1] at h2
    exact absurd ((Complex.abs_im_le_norm o.z).trans_lt h2) (not_lt.2 (le_abs_self _))
  · refine (hsm z (Or.inr ?_)).trans_le ((min_le_left _ _).trans (min_le_right _ _))
    rw [mem_ball_zero_iff] at hz'
    rw [mem_closedBall_zero_iff, hδ]; linarith
  · obtain ⟨u, hu, rfl⟩ := hout _ hv
    refine hr _ ?_ ((hsm u (Or.inl hu)).trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have h1 : 0 ≤ u.im := by
      have h2 : closure (kcap (a + 2) (D / 2)) ⊆ {z : ℂ | 0 ≤ z.im} :=
        closure_minimal (fun z hz => le_of_lt (show 0 < z.im from hz.1))
          (isClosed_le continuous_const Complex.continuous_im)
      exact h2 hu
    rcases h1.eq_or_lt with h2 | h2
    · have h3 := (hSd u (Or.inl hu)).resolve_left (by rw [← h2]; exact lt_irrefl _)
      exact ((lgc_flat hε0 hM0 le_rfl).real u (by rwa [Complex.ofReal_zero, mem_ball_zero_iff]) h2.symm).ge
    · exact (lgc_strip hε0 hM0 h2).1.le

end IGBlueprint.Lib.N43_1Fin
