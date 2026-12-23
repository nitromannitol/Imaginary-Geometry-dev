import IGBlueprint.Lib.N11_1RepConvCalm

/-! # Node 11.1, `Conv`, part (3): the free boundary of a component -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal ComplexConjugate Classical
open InteractingSLE InteractingSLE.MartChar.RealFlow
open QuantumZipper (fwdHull fwdMap logDerivFwd)

namespace IGBlueprint.Lib.N11_1Rep

open IGBlueprint
open IGBlueprint.Lib.N11_1FinDefs (Fine)
open IGBlueprint.Lib.N11_1FinCur (cutE)

/-- Maps which are uniformly bi-Lipschitz and symmetric converge on the whole ball as soon as they do on its upper half. -/
theorem refl_lim {ι : Type*} {F : Filter ι} [F.NeBot] {N : ι → ℂ → ℂ} {Y : ℂ → ℂ} {x ρ m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (hd : ∀ᶠ s in F, DifferentiableOn ℂ (N s) (ball (x : ℂ) ρ))
    (hlo : ∀ᶠ s in F, ∀ z ∈ ball (x : ℂ) ρ, ∀ z' ∈ ball (x : ℂ) ρ, m * ‖z - z'‖ ≤ ‖N s z - N s z'‖)
    (hup : ∀ᶠ s in F, ∀ z ∈ ball (x : ℂ) ρ, ∀ z' ∈ ball (x : ℂ) ρ, ‖N s z - N s z'‖ ≤ L * ‖z - z'‖)
    (hc : ∀ᶠ s in F, ∀ z ∈ ball (x : ℂ) ρ, N s (conj z) = conj (N s z))
    (hY : ∀ z ∈ ball (x : ℂ) ρ, 0 < z.im → Tendsto (fun s => N s z) F (𝓝 (Y z))) :
    ∃ Yh : ℂ → ℂ, DifferentiableOn ℂ Yh (ball (x : ℂ) ρ) ∧ InjOn Yh (ball (x : ℂ) ρ) ∧
      EqOn Yh Y (ball (x : ℂ) ρ ∩ QuantumZipper.H) ∧ ∀ t : ℝ, (t : ℂ) ∈ ball (x : ℂ) ρ → (Yh t).im = 0 := by
  have hcm : ∀ z ∈ ball (x : ℂ) ρ, conj z ∈ ball (x : ℂ) ρ := fun z hz => FiniteEndpoint.conj_mem_ball_ofReal hz
  have hex : ∀ z ∈ ball (x : ℂ) ρ, ∃ y, Tendsto (fun s => N s z) F (𝓝 y) := fun z hz => by
    rcases lt_trichotomy z.im 0 with h | h | h
    · have h1 := (Complex.continuous_conj.tendsto _).comp (hY (conj z) (hcm z hz) (by simpa using h))
      refine ⟨_, h1.congr' ?_⟩
      filter_upwards [hc] with s hs
      rw [Function.comp, hs z hz, Complex.conj_conj]
    · refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
      have hzc : z ∈ closure QuantumZipper.H := by
        rw [QuantumZipper.H, show {z : ℂ | 0 < z.im} = {z : ℂ | (0 : ℝ) < z.im} from rfl, Complex.closure_setOfPred_lt_im]
        exact h.ge
      obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ := mem_closure_iff.1 hzc (ball (x : ℂ) ρ ∩ ball z (ε / (4 * L))) (isOpen_ball.inter isOpen_ball)
        ⟨hz, mem_ball_self (by positivity)⟩
      refine ⟨ball (Y y) (ε / 2), ?_, fun a ha b hb => by
        have := dist_triangle_right a b (Y y); rw [mem_ball] at ha hb; linarith⟩
      rw [mem_map]
      filter_upwards [hup, (hY y hy1 hy3).eventually (ball_mem_nhds _ (show 0 < ε / 4 by positivity))] with s hs hs2
      have h1 := hs z hz y hy1
      rw [mem_ball, dist_comm, dist_eq_norm] at hy2
      have h2 : L * ‖z - y‖ < ε / 4 := by
        rw [lt_div_iff₀ (by positivity)] at hy2; linarith
      rw [mem_preimage, mem_ball]
      have h3 := dist_triangle (N s z) (N s y) (Y y)
      rw [dist_eq_norm (N s z) (N s y)] at h3
      linarith
    · exact ⟨_, hY z hz h⟩
  choose! Yh hYh using hex
  have hlip : ∀ z ∈ ball (x : ℂ) ρ, ∀ z' ∈ ball (x : ℂ) ρ, ‖Yh z - Yh z'‖ ≤ L * ‖z - z'‖ := fun z hz z' hz' =>
    le_of_tendsto ((hYh z hz).sub (hYh z' hz')).norm (hup.mono fun s hs => hs z hz z' hz')
  have hcont : ContinuousOn Yh (ball (x : ℂ) ρ) :=
    (LipschitzOnWith.of_dist_le_mul (K := L.toNNReal) fun z hz z' hz' => by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL.le]; exact hlip z hz z' hz').continuousOn
  have hT : TendstoLocallyUniformlyOn N Yh F (ball (x : ℂ) ρ) := of_cc hcont fun z hz => by
    have h1 : Tendsto (fun p : ι × ℂ => N p.1 p.2 - N p.1 z) (F ×ˢ 𝓝[ball (x : ℂ) ρ] z) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun p : ι × ℂ => L * ‖p.2 - z‖) ?_ ?_
      · filter_upwards [prod_mem_prod hup self_mem_nhdsWithin] with p hp using hp.1 p.2 hp.2 z hz
      · have h2 : Tendsto (fun y : ℂ => L * ‖y - z‖) (𝓝[ball (x : ℂ) ρ] z) (𝓝 (L * ‖z - z‖)) :=
          ((continuous_const.mul (continuous_id.sub continuous_const).norm).tendsto z).mono_left nhdsWithin_le_nhds
        rw [sub_self, norm_zero, mul_zero] at h2
        exact h2.comp tendsto_snd
    have h3 := h1.add ((hYh z hz).comp tendsto_fst)
    rw [zero_add] at h3
    exact h3.congr fun p => by simp [Function.comp]
  refine ⟨Yh, hT.differentiableOn hd isOpen_ball, fun z hz z' hz' e => ?_, fun z hz => ?_, fun t ht => ?_⟩
  · have h1 : m * ‖z - z'‖ ≤ ‖Yh z - Yh z'‖ :=
      ge_of_tendsto ((hYh z hz).sub (hYh z' hz')).norm (hlo.mono fun s hs => hs z hz z' hz')
    rw [e, sub_self, norm_zero] at h1
    have h2 : ‖z - z'‖ ≤ 0 := by
      by_contra h3
      exact absurd h1 (not_le.2 (mul_pos hm (not_le.1 h3)))
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)
  · exact tendsto_nhds_unique (hYh z hz.1) (hY z hz.1 hz.2)
  · have h1 := (Complex.continuous_im.tendsto _).comp (hYh t ht)
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [hc] with s hs
    have h2 := hs t ht
    rw [Complex.conj_ofReal] at h2
    exact (Complex.conj_eq_iff_im.1 h2.symm).symm

theorem free : Free := by
  intro w a T τ O Y l v c ha hT hTl hO hL hF x hxO hx
  obtain ⟨r, hr, h00, hsub, hf⟩ := free_ball ha hTl hx
  have := tail_neBot hL.pos
  obtain ⟨z₀, hz₀, hO⟩ := hO
  have hOo : IsOpen O := hO ▸ (isOpen_off _).connectedComponentIn
  obtain ⟨y, hyb, hyO⟩ := mem_closure_iff.1 hxO _ isOpen_ball (mem_ball_self hr)
  have hyH : y ∈ H := by rw [hO] at hyO; exact (connectedComponentIn_subset _ _ hyO).1
  have hK : IsPreconnected (ball (x : ℂ) r ∩ H) := ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hsO : ball (x : ℂ) r ∩ H ⊆ O := by
    have h1 := hK.subset_connectedComponentIn ⟨hyb, hyH⟩ hsub
    rw [hO] at hyO ⊢
    rwa [connectedComponentIn_eq hyO]
  have hfr : ∀ s : ℝ≥0, (s : ℝ≥0∞) < τ → Free₀ a.toDrive.realDriver s x r := fun s hs =>
    hf s (hs.trans_le hL.le) y ⟨hyb, hyH⟩ fun h => Set.disjoint_left.1 (hL.off s hs) hyO h
  have hOH : O ⊆ QuantumZipper.H := by rw [hO]; exact fun z hz => (connectedComponentIn_subset _ _ hz).1
  constructor
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    set θ := min (1 / 2) (ε / 2)
    have hθ : 0 < θ := lt_min (by norm_num) (half_pos hε)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (x : ℂ) (rad_pos (half_pos hr) hθ))] with z hz hzb
    have h1 : |l z| ≤ 3 / 2 * θ := le_of_tendsto (hF.arg.tendsto_at hz).abs (by
      filter_upwards [tail_lt τ] with s hs
      exact near_log hr h00 hθ (min_le_left _ _) (hfr s hs) hzb (hOH hz))
    rw [Real.dist_eq, sub_zero]
    have : θ ≤ ε / 2 := min_le_right _ _
    linarith
  · have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
    set ρ := rad (r / 2) (1 / 2)
    have hρ : 0 < ρ := rad_pos (half_pos hr) hhalf
    have hρr : ρ < r := rad_lt hr
    have hex : ∀ s : ℝ≥0, ∃ (f : ℂ → ℂ) (A : ℝ), (s : ℝ≥0∞) < τ → NearLin f x ρ (1 / 2) A ∧
        EqOn f (fwdMap a.toDrive.realDriver s) (ball (x : ℂ) ρ ∩ QuantumZipper.H) := fun s => by
      by_cases hs : (s : ℝ≥0∞) < τ
      · have h := hfr s hs
        obtain ⟨f, A, h1, h2, -⟩ := flow_nearLin h.cont h.zero h.nonneg hr hhalf (by norm_num) h.dis h00
        exact ⟨f, A, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨0, 0, fun h => absurd h hs⟩
    choose f A hfA using hex
    set N : ℝ≥0 → ℂ → ℂ := fun s z => (f s z - (v s : ℝ)) / (c s : ℝ) with hN
    set z₁ : ℂ := x + (ρ / 2 : ℝ) * Complex.I with hz₁
    have hz₁b : z₁ ∈ ball (x : ℂ) ρ := ball_up (by rw [abs_of_pos (half_pos hρ)]; linarith)
    have hz₁i : 0 < z₁.im := by simpa [hz₁] using half_pos hρ
    have hb1 : ball (x : ℂ) ρ ∩ QuantumZipper.H ⊆ O := fun z hz => hsO ⟨ball_subset_ball hρr.le hz.1, hz.2⟩
    have hgood : ∀ᶠ s : ℝ≥0 in tail τ, (s : ℝ≥0∞) < τ ∧ 0 < c s := (tail_lt τ).and hF.pos
    have hNe : ∀ s : ℝ≥0, (s : ℝ≥0∞) < τ → EqOn (N s) (fun z => (a.toDrive.centered s z - (v s : ℝ)) / (c s : ℝ))
        (ball (x : ℂ) ρ ∩ QuantumZipper.H) := fun s hs z hz => by
      show (f s z - (v s : ℝ)) / (c s : ℝ) = _
      rw [(hfA s hs).2 hz]; rfl
    have hopen : IsOpen (ball (x : ℂ) ρ ∩ QuantumZipper.H) := isOpen_ball.inter QuantumZipper.isOpen_H
    have hdl : Tendsto (fun s => deriv (N s) z₁) (tail τ) (𝓝 (deriv Y z₁)) := by
      have h1 := (hF.conv.deriv (by
        filter_upwards [tail_lt τ] with s hs
        exact (((QuantumZipper.FwdHolo.differentiableOn_fwdMap (driver_cont ha) s.coe_nonneg).mono fun y hy =>
          ⟨hOH hy, fun h => Set.disjoint_left.1 (hL.off s hs) hy h⟩).sub_const _).div_const _) hOo).tendsto_at (hb1 ⟨hz₁b, hz₁i⟩)
      refine h1.congr' ?_
      filter_upwards [tail_lt τ] with s hs
      exact (((hNe s hs).eventuallyEq_of_mem (hopen.mem_nhds ⟨hz₁b, hz₁i⟩)).deriv_eq).symm
    have hD : 0 < ‖deriv Y z₁‖ := norm_pos_iff.2 (hF.lift.2 z₁ (hb1 ⟨hz₁b, hz₁i⟩)).1
    set D := ‖deriv Y z₁‖
    have hB : ∀ᶠ s : ℝ≥0 in tail τ, (s : ℝ≥0∞) < τ ∧ 0 < c s ∧ D / 3 < A s / c s ∧ A s / c s < 4 * D := by
      filter_upwards [hgood, hdl.norm.eventually (Ioo_mem_nhds (half_lt_self hD) (show D < 2 * D by linarith))] with s hs hs2
      obtain ⟨h1, h2⟩ := hs
      have h3 := (hfA s h1).1
      have h4 : deriv (N s) z₁ = deriv (f s) z₁ / (c s : ℝ) := by
        rw [hN]; simp only [deriv_div_const, deriv_sub_const]
      have h5 := h3.slope z₁ hz₁b
      have h6 : |‖deriv (f s) z₁‖ - A s| ≤ 1 / 2 * A s := by
        have := (abs_norm_sub_norm_le (deriv (f s) z₁) (A s : ℂ)).trans h5
        rwa [Complex.norm_real, Real.norm_of_nonneg h3.pos.le] at this
      rw [h4, norm_div, Complex.norm_real, Real.norm_of_nonneg h2.le] at hs2
      obtain ⟨h7, h8⟩ := hs2
      rw [lt_div_iff₀ h2] at h7
      rw [div_lt_iff₀ h2] at h8
      obtain ⟨h9, h10⟩ := abs_le.1 h6
      refine ⟨h1, h2, ?_, ?_⟩
      · rw [lt_div_iff₀ h2]; linarith
      · rw [div_lt_iff₀ h2]; linarith
    have hNs : ∀ s z z', N s z - N s z' = (f s z - f s z') / (c s : ℝ) := fun s z z' => by
      rw [hN]; ring
    obtain ⟨Yh, h1, h2, h3, h4⟩ := refl_lim (F := tail τ) (N := N) (Y := Y) (x := x) (ρ := ρ) (m := D / 6) (L := 6 * D)
      (by positivity) (by positivity) (hgood.mono fun s hs => ((hfA s hs.1).1.diff.sub_const _).div_const _)
      (by
        filter_upwards [hB] with s hs z hz z' hz'
        have h1 := (hfA s hs.1).1
        have h2 := (norm_sub_norm_le _ _).trans ((norm_sub_rev _ _).trans_le (h1.lin z hz z' hz'))
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1.pos.le] at h2
        rw [hNs, norm_div, Complex.norm_real, Real.norm_of_nonneg hs.2.1.le, le_div_iff₀ hs.2.1]
        have h3 := (lt_div_iff₀ hs.2.1).1 hs.2.2.1
        have h4 := mul_le_mul_of_nonneg_right h3.le (norm_nonneg (z - z'))
        linarith)
      (by
        filter_upwards [hB] with s hs z hz z' hz'
        have h1 := (hfA s hs.1).1
        have h2 := (norm_sub_norm_le _ _).trans (h1.lin z hz z' hz')
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1.pos.le] at h2
        rw [hNs, norm_div, Complex.norm_real, Real.norm_of_nonneg hs.2.1.le, div_le_iff₀ hs.2.1]
        have h3 := (div_lt_iff₀ hs.2.1).1 hs.2.2.2
        have h4 := mul_le_mul_of_nonneg_right h3.le (norm_nonneg (z - z'))
        linarith)
      (by
        filter_upwards [hgood] with s hs z hz
        show (f s (conj z) - (v s : ℝ)) / (c s : ℝ) = conj ((f s z - (v s : ℝ)) / (c s : ℝ))
        rw [(hfA s hs.1).1.refl z hz, map_div₀, map_sub, Complex.conj_ofReal, Complex.conj_ofReal])
      (fun z hz hzi => by
        refine (hF.conv.tendsto_at (hb1 ⟨hz, hzi⟩)).congr' ?_
        filter_upwards [tail_lt τ] with s hs
        exact (hNe s hs ⟨hz, hzi⟩).symm)
    exact ⟨ρ, hρ, fun z hz => hb1 hz, Yh, h1, h2, h3, h4⟩

end IGBlueprint.Lib.N11_1Rep
