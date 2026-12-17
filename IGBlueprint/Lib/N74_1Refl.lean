import IGBlueprint.Lib.N74_1Seed
import QuantumZipper.Proofs.Complex.KoebeBasic
import InteractingSLE.Spec.Sec7.R5LiftOrder

/-!
# Node 74.1: reflection at the seed

The qualitative part (D2) of the derivative comparison: for `s ≤ t`, the transition map
`localCoord (e.j t ∘ e.inv s)` extends analytically across the circle at the seed `seed e s`
(`exists_analytic_ext`).

* `tendsto_of_fiber`: boundary continuity. Let `F` be continuous on the closed disc and constant
  on no arc of the circle, and let `F ∘ ψ = G` near a circle point `z₀`, with `G → b` there and
  `b` taken by `F` on the circle only. Then `ψ` has a limit at `z₀`. Two cluster values would cut
  the circle into two arcs, each holding a point where `F ≠ b`; the image of a small convex
  neighbourhood is connected, lies near the circle and joins the two cluster values, so it
  crosses one of the two radii (`cross`). This is impossible.
* The extension to the circle is real after the Cayley maps `M`, `N` at both seeds, and Leo's
  `exists_reflection_extension` reflects it.
-/

noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N74_1Refl

open IGBlueprint IGBlueprint.Lib.N74_1Full IGBlueprint.Lib.N74_1Access

local notation "D" => ball (0 : ℂ) 1

/-! ### Angles seen from a direction -/

/-- The angle of `v` measured from the direction opposite to `ω`. -/
def ang (ω v : ℂ) : ℝ := Complex.arg (-(v / ω))

theorem neg_cis_div (θ β : ℝ) : -(cis θ / cis β) = cis (θ - β + π) := by
  rw [cis, cis, cis, ← Complex.exp_sub,
    show ((θ - β + π : ℝ) : ℂ) * Complex.I = ((θ : ℂ) * Complex.I - (β : ℂ) * Complex.I) +
      π * Complex.I by push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

theorem arg_cis {x : ℝ} (hx : x ∈ Ioc (-π) π) : Complex.arg (cis x) = x := by
  rw [cis, Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I hx]

theorem ang_cis {θ β : ℝ} (h1 : β - 2 * π < θ) (h2 : θ < β) : ang (cis β) (cis θ) = θ - β + π := by
  rw [ang, neg_cis_div, arg_cis ⟨by linarith, by linarith⟩]

theorem continuousAt_ang {θ β : ℝ} (h1 : β - 2 * π < θ) (h2 : θ < β) :
    ContinuousAt (ang (cis β)) (cis θ) := by
  have hs : -(cis θ / cis β) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff_arg, neg_cis_div, arg_cis ⟨by linarith, by linarith⟩]
    refine ⟨by linarith, ?_⟩
    intro h; have := norm_cis' (θ - β + π); rw [h, norm_zero] at this; exact zero_ne_one this
  exact ContinuousAt.comp (g := Complex.arg) (f := fun v : ℂ => -(v / cis β))
    (Complex.continuousAt_arg hs) (by fun_prop)

theorem eq_of_ang_eq {ω v : ℂ} (hω : ‖ω‖ = 1) {β : ℝ} (h : ang ω v = ang ω (cis β)) :
    v = ‖v‖ * cis β := by
  have hω0 : ω ≠ 0 := by rintro rfl; simp at hω
  have h1 := Complex.norm_mul_exp_arg_mul_I (-(v / ω))
  have h2 := Complex.norm_mul_exp_arg_mul_I (-(cis β / ω))
  rw [norm_neg, norm_div, hω, div_one] at h1
  rw [norm_neg, norm_div, hω, div_one, norm_cis', Complex.ofReal_one, one_mul] at h2
  unfold ang at h
  rw [h, h2] at h1
  calc v = -(-(v / ω)) * ω := by field_simp
    _ = -((‖v‖ : ℂ) * -(cis β / ω)) * ω := by rw [h1]
    _ = ‖v‖ * cis β := by field_simp

theorem eq_of_notMem_slitPlane {ω v : ℂ} (hω : ‖ω‖ = 1) (h : -(v / ω) ∉ Complex.slitPlane) :
    v = ‖v‖ * ω := by
  have hω0 : ω ≠ 0 := by rintro rfl; simp at hω
  rw [Complex.mem_slitPlane_iff] at h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  rw [Complex.neg_re] at h1
  rw [Complex.neg_im, neg_eq_zero] at h2
  have hq : v / ω = ((v / ω).re : ℂ) := Complex.ext (by simp) (by simp [h2])
  have hn : ‖v‖ = (v / ω).re := by
    have e1 : ‖v / ω‖ = ‖v‖ := by rw [norm_div, hω, div_one]
    rw [← e1, hq, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re,
      abs_of_nonneg (by linarith)]
  calc v = v / ω * ω := by field_simp
    _ = ‖v‖ * ω := by rw [hn, ← hq]

/-- **Crossing**: a connected set avoiding `0` whose angles from `-ω` reach both sides of `c`
meets the radius through `ω` or the radius at angle `c`. -/
theorem cross {S : Set ℂ} (hS : IsPreconnected S) {ω : ℂ} (hω : ‖ω‖ = 1)
    {p₁ p₂ : ℂ} (h₁ : p₁ ∈ S) (h₂ : p₂ ∈ S) {c : ℝ} (hc : c ∈ Icc (ang ω p₁) (ang ω p₂)) :
    ∃ v ∈ S, v = ‖v‖ * ω ∨ ang ω v = c := by
  by_cases hray : ∃ v ∈ S, -(v / ω) ∉ Complex.slitPlane
  · obtain ⟨v, hv, hvs⟩ := hray
    exact ⟨v, hv, Or.inl (eq_of_notMem_slitPlane hω hvs)⟩
  push Not at hray
  have hcont : ContinuousOn (ang ω) S := fun v hv =>
    (ContinuousAt.comp (g := Complex.arg) (f := fun v : ℂ => -(v / ω))
      (Complex.continuousAt_arg (hray v hv)) (by fun_prop)).continuousWithinAt
  obtain ⟨v, hv, hvc⟩ := (hS.image _ hcont).Icc_subset (mem_image_of_mem _ h₁)
    (mem_image_of_mem _ h₂) hc
  exact ⟨v, hv, Or.inr hvc⟩

/-! ### Boundary continuity from a fibre without arcs -/

/-- **Boundary continuity.** -/
theorem tendsto_of_fiber {F : ℂ → Sph} (hF : ContinuousOn F (closedBall 0 1))
    {b : Sph} (hnc : ∀ (a a' : ℝ), a < a' → ∃ β ∈ Ioo a a', F (cis β) ≠ b)
    {U : Set ℂ} (hUc : Convex ℝ U) {z₀ : ℂ} (hz₀ : z₀ ∈ closure U)
    {ψ : ℂ → ℂ} (hψ : ContinuousOn ψ U) (hψD : MapsTo ψ U D)
    {G : ℂ → Sph} (hG : Tendsto G (𝓝[U] z₀) (𝓝 b)) (hFG : ∀ z ∈ U, F (ψ z) = G z)
    (hb : ∀ q ∈ D, F q ≠ b) :
    ∃ L, ‖L‖ = 1 ∧ F L = b ∧ Tendsto ψ (𝓝[U] z₀) (𝓝 L) := by
  set l := 𝓝[U] z₀ with hl
  have : l.NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz₀
  set K := closedBall (0 : ℂ) 1 with hK
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hev : ∀ᶠ z in l, ψ z ∈ K :=
    mem_of_superset self_mem_nhdsWithin fun z hz => ball_subset_closedBall (hψD hz)
  -- cluster values lie in the fibre over `b`, on the circle
  have hclus : ∀ q, MapClusterPt q l ψ → F q = b ∧ ‖q‖ = 1 := by
    intro q hq
    have hqK : q ∈ K := isClosed_closedBall.closure_subset (ClusterPt.mem_closure_of_mem hq _ (show K ∈ map ψ l from hev))
    set 𝓕 := 𝓝 q ⊓ map ψ l with h𝓕
    have : 𝓕.NeBot := hq
    have h1 : Tendsto F 𝓕 (𝓝 (F q)) :=
      (hF q hqK).mono_left (inf_le_inf_left _ (le_principal_iff.2 hev))
    have h2 : Tendsto F 𝓕 (𝓝 b) := by
      have hm : Tendsto (F ∘ ψ) l (𝓝 b) :=
        hG.congr' (mem_of_superset self_mem_nhdsWithin fun z hz => (hFG z hz).symm)
      exact (tendsto_map'_iff.2 hm).mono_left inf_le_right
    have hFq := tendsto_nhds_unique h1 h2
    refine ⟨hFq, ?_⟩
    rcases (mem_closedBall_zero_iff.1 hqK).lt_or_eq with hlt | heq
    · exact absurd hFq (hb q (mem_ball_zero_iff.2 hlt))
    · exact heq
  -- values tend to the circle
  have hnorm : ∀ ε > 0, ∀ᶠ z in l, 1 - ε < ‖ψ z‖ := by
    intro ε hε
    by_contra h
    rw [not_eventually] at h
    obtain ⟨q, hq, hqc⟩ := (isCompact_closedBall (0 : ℂ) (1 - ε)).exists_mapClusterPt_of_frequently
      (h.mono fun z hz => mem_closedBall_zero_iff.2 (not_lt.1 hz))
    have := (hclus q hqc).2
    rw [mem_closedBall_zero_iff] at hq
    linarith
  -- two cluster values coincide
  have huniq : ∀ q₁ q₂, MapClusterPt q₁ l ψ → MapClusterPt q₂ l ψ → q₁ = q₂ := by
    intro q₁ q₂ hq₁ hq₂
    by_contra hne
    obtain ⟨hF₁, hn₁⟩ := hclus q₁ hq₁
    obtain ⟨hF₂, hn₂⟩ := hclus q₂ hq₂
    set α₁ := Complex.arg q₁ with hα₁
    have hc1 : cis α₁ = q₁ := cis_arg hn₁
    obtain ⟨α₂, hα₂, hc2⟩ := exists_cis_Ioo' α₁ hn₂ (by rw [hc1]; exact fun h => hne h.symm)
    obtain ⟨β, hβ, hFβ⟩ := hnc α₁ α₂ hα₂.1
    obtain ⟨β', hβ', hFβ'⟩ := hnc α₂ (α₁ + 2 * π) hα₂.2
    -- neighbourhoods separating the two radii from `b`
    have hsep : ∀ x : ℂ, x ∈ K → F x ≠ b → ∃ ρ > 0, ∃ V ∈ 𝓝 b, ∀ y ∈ K, dist y x < ρ → F y ∉ V := by
      intro x hx hFx
      obtain ⟨u, v, hu, hv, hxu, hbv, huv⟩ := t2_separation hFx
      obtain ⟨ρ, hρ, hρs⟩ := Metric.mem_nhdsWithin_iff.1 ((hF x hx) (hu.mem_nhds hxu))
      exact ⟨ρ, hρ, v, hv.mem_nhds hbv, fun y hy hyx hyv =>
        huv.le_bot ⟨hρs ⟨mem_ball.2 hyx, hy⟩, hyv⟩⟩
    have hK1 : ∀ θ : ℝ, cis θ ∈ K := fun θ => mem_closedBall_zero_iff.2 (norm_cis' θ).le
    obtain ⟨ρ, hρ, V, hV, hρV⟩ := hsep _ (hK1 β) hFβ
    obtain ⟨ρ', hρ', V', hV', hρV'⟩ := hsep _ (hK1 β') hFβ'
    set ρ₀ := min (min ρ ρ') (1 / 2) with hρ₀
    have hρ₀p : 0 < ρ₀ := lt_min (lt_min hρ hρ') (by norm_num)
    have hev2 : ∀ᶠ z in l, (G z ∈ V ∩ V' ∧ 1 - ρ₀ < ‖ψ z‖) ∧ z ∈ U :=
      ((hG.eventually (inter_mem hV hV')).and (hnorm ρ₀ hρ₀p)).and self_mem_nhdsWithin
    obtain ⟨r, hr, hrs⟩ := Metric.mem_nhdsWithin_iff.1 hev2
    set S' := ball z₀ r ∩ U with hS'
    have hS'l : S' ∈ l := by
      rw [hS', inter_comm]; exact inter_mem_nhdsWithin U (ball_mem_nhds z₀ hr)
    have hS'c : IsPreconnected (ψ '' S') :=
      ((convex_ball z₀ r).inter hUc).isPreconnected.image _ (hψ.mono inter_subset_right)
    set ω := cis β' with hω
    have hωn : ‖ω‖ = 1 := norm_cis' β'
    set c := β - β' + π with hc
    have hb1 : β' - 2 * π < α₁ := by linarith [hβ'.2]
    have hlt1 : ang ω q₁ < c := by
      rw [← hc1, hω, ang_cis hb1 (by linarith [hα₂.1, hα₂.2, hβ'.1])]; linarith [hβ.1]
    have hlt2 : c < ang ω q₂ := by
      rw [← hc2, hω, ang_cis (by linarith [hα₂.1]) hβ'.1]; linarith [hβ.2]
    have hca1 : ContinuousAt (ang ω) q₁ := by
      rw [← hc1]; exact continuousAt_ang hb1 (by linarith [hα₂.1, hα₂.2, hβ'.1])
    have hca2 : ContinuousAt (ang ω) q₂ := by
      rw [← hc2]; exact continuousAt_ang (by linarith [hα₂.1]) hβ'.1
    obtain ⟨z₁, hz₁, hzS₁⟩ := ((mapClusterPt_iff_frequently.1 hq₁ _
      (hca1.preimage_mem_nhds (Iio_mem_nhds hlt1))).and_eventually hS'l).exists
    obtain ⟨z₂, hz₂, hzS₂⟩ := ((mapClusterPt_iff_frequently.1 hq₂ _
      (hca2.preimage_mem_nhds (Ioi_mem_nhds hlt2))).and_eventually hS'l).exists
    obtain ⟨_, ⟨z, hzS, rfl⟩, hv⟩ := cross hS'c hωn (mem_image_of_mem ψ hzS₁)
      (mem_image_of_mem ψ hzS₂) ⟨(mem_Iio.1 hz₁).le, (mem_Ioi.1 hz₂).le⟩
    obtain ⟨⟨hGV, hn⟩, hzU⟩ := hrs hzS
    have hn1 : ‖ψ z‖ < 1 := mem_ball_zero_iff.1 (hψD hzU)
    have hzK : ψ z ∈ K := mem_closedBall_zero_iff.2 hn1.le
    have hdist : ∀ x : ℂ, ‖x‖ = 1 → ψ z = ‖ψ z‖ * x → dist (ψ z) x < ρ₀ := by
      intro x hx he
      rw [dist_eq_norm, he, show (‖ψ z‖ : ℂ) * x - x = ((‖ψ z‖ - 1 : ℝ) : ℂ) * x by push_cast; ring,
        norm_mul, hx, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      linarith
    rcases hv with he | he
    · refine hρV' _ hzK ((hdist ω hωn he).trans_le ((min_le_left _ _).trans (min_le_right _ _))) ?_
      rw [hFG z hzU]; exact hGV.2
    · have he' : ψ z = ‖ψ z‖ * cis β :=
        eq_of_ang_eq hωn (by rw [he, hω, ang_cis (by linarith [hβ.1]) (by linarith [hβ.2, hβ'.1])])
      refine hρV _ hzK ((hdist _ (norm_cis' β) he').trans_le ((min_le_left _ _).trans (min_le_left _ _))) ?_
      rw [hFG z hzU]; exact hGV.1
  obtain ⟨L, hLK, hL⟩ := hKc.exists_mapClusterPt_of_frequently hev.frequently
  obtain ⟨hFL, hLn⟩ := hclus L hL
  exact ⟨L, hLn, hFL, hKc.tendsto_nhds_of_unique_mapClusterPt hev fun q _ hq => huniq q L hq hL⟩


/-! ### Cayley maps -/

/-- The inverse of the Cayley map `N74_1Bdry.M ω`. -/
def N (ω m : ℂ) : ℂ := Complex.I * (ω - m) / (ω + m)

theorem M_N {ω m : ℂ} (hω : ω ≠ 0) (h : ω + m ≠ 0) : N74_1Bdry.M ω (N ω m) = m := by
  have hI := Complex.I_ne_zero
  unfold N74_1Bdry.M N
  rw [show Complex.I + Complex.I * (ω - m) / (ω + m) = 2 * Complex.I * ω / (ω + m) by
      field_simp; ring,
    show Complex.I - Complex.I * (ω - m) / (ω + m) = 2 * Complex.I * m / (ω + m) by
      field_simp; ring]
  field_simp

theorem N_self {ω : ℂ} : N ω ω = 0 := by simp [N]

theorem N_real {ω m : ℂ} (hω : ‖ω‖ = 1) (hm : ‖m‖ = 1) (h : ω + m ≠ 0) : (N ω m).im = 0 := by
  have hω0 : ω ≠ 0 := by rintro rfl; simp at hω
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hcω : (starRingEnd ℂ) ω = ω⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hω]; simp
  have hcm : (starRingEnd ℂ) m = m⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hm]; simp
  have h' : m + ω ≠ 0 := by rw [add_comm]; exact h
  rw [← Complex.conj_eq_iff_im]
  unfold N
  simp only [map_div₀, map_mul, map_sub, map_add, Complex.conj_I, hcω, hcm]
  field_simp
  ring

theorem im_pos_of_M {ζ w : ℂ} (hζ : ‖ζ‖ = 1) (hw : Complex.I + w ≠ 0)
    (h : ‖N74_1Bdry.M ζ w‖ < 1) : 0 < w.im := by
  rw [N74_1Bdry.M, norm_div, norm_mul, hζ, one_mul, div_lt_one (norm_pos_iff.2 hw)] at h
  have h4 := N74_1Bdry.normSq_sub_add w
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h4
  nlinarith [norm_nonneg (Complex.I - w), norm_nonneg (Complex.I + w)]

theorem analyticAt_M (ζ : ℂ) {w : ℂ} (hw : Complex.I + w ≠ 0) :
    AnalyticAt ℂ (N74_1Bdry.M ζ) w := by
  unfold N74_1Bdry.M
  exact (analyticAt_const.mul (analyticAt_const.sub analyticAt_id)).div
    (analyticAt_const.add analyticAt_id) hw

theorem analyticAt_N (ω : ℂ) {m : ℂ} (h : ω + m ≠ 0) : AnalyticAt ℂ (N ω) m := by
  unfold N
  exact (analyticAt_const.mul (analyticAt_const.sub analyticAt_id)).div
    (analyticAt_const.add analyticAt_id) h

theorem add_ne_of_dist {ω m : ℂ} (hω : ‖ω‖ = 1) (h : dist m ω < 1) : ω + m ≠ 0 := by
  intro h0
  have : m = -ω := by linear_combination h0
  rw [this, dist_eq_norm, show -ω - ω = -(2 * ω) by ring, norm_neg, norm_mul, hω] at h
  norm_num at h

theorem N_M {ω w : ℂ} (hω : ω ≠ 0) (hw : Complex.I + w ≠ 0) : N ω (N74_1Bdry.M ω w) = w := by
  have hI := Complex.I_ne_zero
  unfold N74_1Bdry.M N
  rw [show ω + ω * (Complex.I - w) / (Complex.I + w) = 2 * Complex.I * ω / (Complex.I + w) by
      field_simp; ring,
    show ω - ω * (Complex.I - w) / (Complex.I + w) = 2 * ω * w / (Complex.I + w) by
      field_simp; ring]
  field_simp

theorem I_add_N {ω m : ℂ} (hω : ω ≠ 0) (h : ω + m ≠ 0) : Complex.I + N ω m ≠ 0 := by
  have hI := Complex.I_ne_zero
  rw [show Complex.I + N ω m = 2 * Complex.I * ω / (ω + m) by unfold N; field_simp; ring]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hI) hω) h

theorem N_im_pos {ω m : ℂ} (hω : ‖ω‖ = 1) (hm : ‖m‖ < 1) : 0 < (N ω m).im := by
  have hω0 : ω ≠ 0 := by rintro rfl; simp at hω
  have h : ω + m ≠ 0 := fun h0 => by
    rw [show m = -ω by linear_combination h0, norm_neg, hω] at hm
    exact lt_irrefl _ hm
  exact im_pos_of_M hω (I_add_N hω0 h) (by rw [M_N hω0 h]; exact hm)

theorem deriv_M_ne {ω : ℂ} (hω : ω ≠ 0) : deriv (N74_1Bdry.M ω) 0 ≠ 0 :=
  QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball
    (fun w hw => (N74_1Bdry.differentiableAt_M ω (mem_ball_zero_iff.1 hw)).differentiableWithinAt)
    (fun w hw w' hw' h => by
      rw [← N_M hω (N74_1Bdry.I_add_ne (mem_ball_zero_iff.1 hw)),
        ← N_M hω (N74_1Bdry.I_add_ne (mem_ball_zero_iff.1 hw')), h])
    (mem_ball_self one_pos)

theorem deriv_N_ne {ζ : ℂ} (hζ : ‖ζ‖ = 1) : deriv (N ζ) ζ ≠ 0 := by
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζ
  exact QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball
    (fun m hm => (analyticAt_N ζ (add_ne_of_dist hζ hm)).differentiableAt.differentiableWithinAt)
    (fun m hm m' hm' h => by
      rw [← M_N hζ0 (add_ne_of_dist hζ hm), ← M_N hζ0 (add_ne_of_dist hζ hm'), h])
    (mem_ball_self one_pos)

/-! ### The ray -/

/-! ### The reflection step -/

/-- **Reflection at a circle point.** A holomorphic map of a half disc at `ζ` into `D` whose
continuous extension sends the circle to the circle is analytic at `ζ` with nonzero derivative. -/
theorem refl_core {ζ : ℂ} (hζn : ‖ζ‖ = 1) {δ : ℝ} (hδ : 0 < δ) {ψ Ψ : ℂ → ℂ}
    (hψd : DifferentiableOn ℂ ψ (D ∩ ball ζ δ)) (hψD : ∀ z ∈ D ∩ ball ζ δ, ψ z ∈ D)
    (hΨc : ContinuousOn Ψ (closedBall 0 1 ∩ ball ζ δ)) (hΨU : ∀ z ∈ D ∩ ball ζ δ, Ψ z = ψ z)
    (hΨ1 : ∀ z ∈ closedBall 0 1 ∩ ball ζ δ, ‖z‖ = 1 → ‖Ψ z‖ = 1) :
    ∃ φ₀ : ℂ → ℂ, ∃ ε > 0, AnalyticAt ℂ φ₀ ζ ∧ (∀ z ∈ D ∩ ball ζ ε, φ₀ z = ψ z) ∧
      φ₀ ζ = Ψ ζ ∧ deriv φ₀ ζ ≠ 0 := by
  have hζ0 : ζ ≠ 0 := by rintro h; rw [h, norm_zero] at hζn; exact zero_ne_one hζn
  set U := D ∩ ball ζ δ with hU
  have hUo : IsOpen U := isOpen_ball.inter isOpen_ball
  set B := closedBall (0 : ℂ) 1 ∩ ball ζ δ with hB
  have hψU : ∀ z ∈ U, ψ z ∈ D := hψD
  have hζB : ζ ∈ B := ⟨mem_closedBall_zero_iff.2 hζn.le, mem_ball_self hδ⟩
  set ω := Ψ ζ with hω
  have hωn : ‖ω‖ = 1 := hΨ1 ζ hζB hζn
  have hω0 : ω ≠ 0 := by rintro h; rw [h, norm_zero] at hωn; exact zero_ne_one hωn
  -- a small half disc carried into `B`, near `ω`
  obtain ⟨δ₂, hδ₂, hδ₂s⟩ := Metric.mem_nhdsWithin_iff.1 ((hΨc ζ hζB) (ball_mem_nhds ω one_pos))
  obtain ⟨r₁, hr₁, hr₁s⟩ := Metric.continuousAt_iff.1
    (N74_1Bdry.differentiableAt_M ζ (show ‖(0 : ℂ)‖ < 1 by simp)).continuousAt
    (min δ δ₂) (lt_min hδ hδ₂)
  set r := min r₁ (1 / 2) with hr
  have hr0 : 0 < r := lt_min hr₁ (by norm_num)
  have hrw : ∀ {w : ℂ}, ‖w‖ < r → ‖w‖ < 1 ∧ dist (N74_1Bdry.M ζ w) ζ < min δ δ₂ := by
    intro w hw
    refine ⟨hw.trans_le ((min_le_right _ _).trans (by norm_num)), ?_⟩
    have := hr₁s (show dist w 0 < r₁ by rw [dist_zero_right]; exact hw.trans_le (min_le_left _ _))
    rwa [N74_1Bdry.M_zero] at this
  have hmemB : ∀ {w : ℂ}, ‖w‖ < r → 0 ≤ w.im →
      N74_1Bdry.M ζ w ∈ B ∧ dist (Ψ (N74_1Bdry.M ζ w)) ω < 1 := by
    intro w hw him
    obtain ⟨h1, h2⟩ := hrw hw
    have hB' : N74_1Bdry.M ζ w ∈ B := ⟨mem_closedBall_zero_iff.2 (N74_1Bdry.norm_M_le hζn h1 him),
      mem_ball.2 (h2.trans_le (min_le_left _ _))⟩
    exact ⟨hB', hδ₂s ⟨mem_ball.2 (h2.trans_le (min_le_right _ _)), hB'⟩⟩
  -- the map read in half-plane coordinates is real on the real segment
  set G := fun w => N ω (Ψ (N74_1Bdry.M ζ w)) with hG
  have hB0 : ball ((0 : ℝ) : ℂ) r = ball (0 : ℂ) r := by simp
  have hGd : DifferentiableOn ℂ G (QuantumZipper.H ∩ ball ((0 : ℝ) : ℂ) r) := by
    rw [hB0]
    intro w hw
    have hwr : ‖w‖ < r := mem_ball_zero_iff.1 hw.2
    have him : 0 < w.im := hw.1
    obtain ⟨hB', hd1⟩ := hmemB hwr him.le
    have h1 := (hrw hwr).1
    have hMU : N74_1Bdry.M ζ w ∈ U :=
      ⟨mem_ball_zero_iff.2 (N74_1Bdry.norm_M_lt hζn h1 him), hB'.2⟩
    have hΨd : DifferentiableAt ℂ Ψ (N74_1Bdry.M ζ w) :=
      (hψd.differentiableAt (hUo.mem_nhds hMU)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hUo.mem_nhds hMU) hΨU)
    exact ((analyticAt_N ω (add_ne_of_dist hωn hd1)).differentiableAt.comp w
      (hΨd.comp w (N74_1Bdry.differentiableAt_M ζ h1))).differentiableWithinAt
  have hGc : ContinuousOn G (QuantumZipper.Hbar ∩ ball ((0 : ℝ) : ℂ) r) := by
    rw [hB0]
    intro w hw
    have hwr := mem_ball_zero_iff.1 hw.2
    obtain ⟨hB', hd1⟩ := hmemB hwr hw.1
    refine ContinuousAt.comp_continuousWithinAt (g := N ω) (f := fun v => Ψ (N74_1Bdry.M ζ v))
      (analyticAt_N ω (add_ne_of_dist hωn hd1)).continuousAt ?_
    exact (hΨc _ hB').comp
      (N74_1Bdry.differentiableAt_M ζ (hrw hwr).1).continuousAt.continuousWithinAt
      fun v hv => (hmemB (mem_ball_zero_iff.1 hv.2) hv.1).1
  have hGr : ∀ z ∈ ball ((0 : ℝ) : ℂ) r, z.im = 0 → (G z).im = 0 := by
    rw [hB0]
    intro w hw him
    have hwr := mem_ball_zero_iff.1 hw
    obtain ⟨hB', hd1⟩ := hmemB hwr him.ge
    exact N_real hωn (hΨ1 _ hB' (N74_1Bdry.norm_M_eq hζn (hrw hwr).1 him))
      (add_ne_of_dist hωn hd1)
  obtain ⟨G', hG'd, hG'G, -⟩ := QuantumZipper.CA.exists_reflection_extension hGd hGc hGr
  rw [hB0] at hG'd hG'G
  -- back to the disc
  have hG'0 : G' 0 = 0 := by
    rw [hG'G ⟨show (0 : ℝ) ≤ (0 : ℂ).im by simp, mem_ball_self hr0⟩]
    show N ω (Ψ (N74_1Bdry.M ζ 0)) = 0
    rw [N74_1Bdry.M_zero]; exact N_self
  have hNa : AnalyticAt ℂ (N ζ) ζ := analyticAt_N ζ (add_ne_of_dist hζn (by simp))
  obtain ⟨ε₀, hε₀, hε₀s⟩ := Metric.continuousAt_iff.1 hNa.continuousAt r hr0
  set ε := min ε₀ (min δ 1) with hε
  have hεp : 0 < ε := lt_min hε₀ (lt_min hδ one_pos)
  set φ₀ := N74_1Bdry.M ω ∘ G' ∘ N ζ with hφ₀
  have hφ₀a : AnalyticAt ℂ φ₀ ζ := by
    have hG'a : AnalyticAt ℂ G' (N ζ ζ) := by
      rw [N_self]; exact hG'd.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hr0))
    have hMa : AnalyticAt ℂ (N74_1Bdry.M ω) (G' (N ζ ζ)) := by
      rw [N_self, hG'0]; exact analyticAt_M ω (by simp)
    exact AnalyticAt.comp (g := N74_1Bdry.M ω) (f := G' ∘ N ζ) hMa (hG'a.comp hNa)
  have hφ₀eq : ∀ z ∈ D ∩ ball ζ ε, φ₀ z = ψ z := by
    intro z hz
    have hzd : dist z ζ < ε₀ := (mem_ball.1 hz.2).trans_le (min_le_left _ _)
    have hzU : z ∈ U := ⟨hz.1, mem_ball.2 ((mem_ball.1 hz.2).trans_le
      ((min_le_right _ _).trans (min_le_left _ _)))⟩
    have hz1 : dist z ζ < 1 :=
      (mem_ball.1 hz.2).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    set w := N ζ z with hw
    have hwr : ‖w‖ < r := by have := hε₀s hzd; rwa [N_self, dist_zero_right] at this
    have hMw : N74_1Bdry.M ζ w = z := M_N hζ0 (add_ne_of_dist hζn hz1)
    have him : 0 < w.im := im_pos_of_M hζn (N74_1Bdry.I_add_ne (hrw hwr).1)
      (by rw [hMw]; exact mem_ball_zero_iff.1 hz.1)
    obtain ⟨-, hd1⟩ := hmemB hwr him.le
    rw [hMw] at hd1
    show N74_1Bdry.M ω (G' w) = ψ z
    rw [hG'G ⟨him.le, mem_ball_zero_iff.2 hwr⟩]
    show N74_1Bdry.M ω (N ω (Ψ (N74_1Bdry.M ζ w))) = ψ z
    rw [hMw, M_N hω0 (add_ne_of_dist hωn hd1), hΨU z hzU]
  -- the derivative at the seed
  have hG'pos : ∀ z ∈ QuantumZipper.H ∩ ball (0 : ℂ) r, 0 < (G' z).im := by
    intro w hw
    have hwr : ‖w‖ < r := mem_ball_zero_iff.1 hw.2
    have him : 0 < w.im := hw.1
    obtain ⟨hB', -⟩ := hmemB hwr him.le
    have hMU : N74_1Bdry.M ζ w ∈ U :=
      ⟨mem_ball_zero_iff.2 (N74_1Bdry.norm_M_lt hζn (hrw hwr).1 him), hB'.2⟩
    rw [hG'G ⟨him.le, hw.2⟩]
    show 0 < (N ω (Ψ (N74_1Bdry.M ζ w))).im
    rw [hΨU _ hMU]
    exact N_im_pos hωn (mem_ball_zero_iff.1 (hψU _ hMU))
  have hG'nc : ¬ ∀ᶠ z in 𝓝 ((0 : ℝ) : ℂ), G' z = G' ((0 : ℝ) : ℂ) := by
    intro hev
    obtain ⟨ε₁, hε₁, hε₁s⟩ := Metric.eventually_nhds_iff.1 hev
    set a := min ε₁ r / 2 with ha
    have ha0 : 0 < a := by positivity
    have haε : a < ε₁ := by have := min_le_left ε₁ r; rw [ha]; linarith
    have har : a < r := by have := min_le_right ε₁ r; rw [ha]; linarith
    have hy : ‖(a : ℂ) * Complex.I‖ = a := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
    have h1 := hε₁s (show dist ((a : ℂ) * Complex.I) ((0 : ℝ) : ℂ) < ε₁ by
      rw [Complex.ofReal_zero, dist_zero_right, hy]; exact haε)
    have h2 := hG'pos ((a : ℂ) * Complex.I) ⟨show 0 < ((a : ℂ) * Complex.I).im by simpa using ha0,
      mem_ball_zero_iff.2 (by rw [hy]; exact har)⟩
    rw [h1, Complex.ofReal_zero, hG'0, Complex.zero_im] at h2
    exact lt_irrefl _ h2
  have hG'der : deriv G' 0 ≠ 0 := by
    have := InteractingSLE.Sec7.R5Lift.deriv_ne_zero_of_real_of_im_pos (G := G') (x := 0) hr0
      (by rw [hB0]; exact hG'd)
      (by
        rw [hB0]
        intro z hz him
        rw [hG'G ⟨him.ge, hz⟩]
        exact hGr z (hB0 ▸ hz) him)
      (by rw [hB0]; exact hG'pos) hG'nc
    rwa [Complex.ofReal_zero] at this
  have hφ₀ζ : φ₀ ζ = ω := by
    show N74_1Bdry.M ω (G' (N ζ ζ)) = ω
    rw [N_self, hG'0, N74_1Bdry.M_zero]
  have hφ₀d : deriv φ₀ ζ ≠ 0 := by
    have hG'a : DifferentiableAt ℂ G' (N ζ ζ) := by
      rw [N_self]; exact hG'd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr0))
    have hMa : DifferentiableAt ℂ (N74_1Bdry.M ω) (G' (N ζ ζ)) := by
      rw [N_self, hG'0]; exact N74_1Bdry.differentiableAt_M ω (by simp)
    rw [hφ₀, deriv_comp ζ hMa (hG'a.comp ζ hNa.differentiableAt),
      deriv_comp ζ hG'a hNa.differentiableAt]
    simp only [Function.comp_apply]
    rw [N_self, hG'0]
    exact mul_ne_zero (deriv_M_ne hω0) (mul_ne_zero hG'der (deriv_N_ne hζn))
  exact ⟨φ₀, ε, hεp, hφ₀a, hφ₀eq, hφ₀ζ, hφ₀d⟩

/-- Patch a map analytic at `ζ` into a given map on a part of `D`. -/
theorem patch {ζ : ℂ} {ε : ℝ} (hε : 0 < ε) {φ₀ ψ : ℂ → ℂ} (ha : AnalyticAt ℂ φ₀ ζ)
    (heq : ∀ z ∈ D ∩ ball ζ ε, φ₀ z = ψ z) {S : Set ℂ} (hS : S ⊆ D) :
    ∃ φ : ℂ → ℂ, EqOn φ ψ S ∧ AnalyticAt ℂ φ ζ ∧ φ ζ = φ₀ ζ ∧ deriv φ ζ = deriv φ₀ ζ := by
  classical
  have hφeq : (fun z => if z ∈ ball ζ ε then φ₀ z else ψ z) =ᶠ[𝓝 ζ] φ₀ :=
    Filter.eventuallyEq_of_mem (ball_mem_nhds ζ hε) fun z hz => by simp only [hz, ↓reduceIte]
  refine ⟨fun z => if z ∈ ball ζ ε then φ₀ z else ψ z, fun z hz => ?_, ha.congr hφeq.symm,
    by simp only [mem_ball_self hε, ↓reduceIte], hφeq.deriv_eq⟩
  show (if z ∈ ball ζ ε then φ₀ z else ψ z) = ψ z
  split_ifs with h1
  · exact heq z ⟨hS hz, h1⟩
  · rfl

theorem trace_mono {e : PlaneRay} {s t : ℝ} (hst : s ≤ t) : e.trace s ⊆ e.trace t :=
  insert_subset_insert (image_mono (Iic_subset_Iic.2 hst))

section Ray

variable {e : PlaneRay} (hg : e.generated) (ht : Tendsto e.η atTop (Bornology.cobounded ℂ))
  (hs : e.path.Simple)
include hg ht hs

theorem dom (u : ℝ) : e.domain u = (pt '' e.trace u)ᶜ := N74_1Kernel.unboundedComp_trace hg ht hs u

theorem bij (u : ℝ) : BijOn (e.inv u) disc (pt '' e.trace u)ᶜ := by
  rw [← dom hg ht hs u]; exact (N74_1Scale.inv_spec hg u).1.1.1.2.2.1

theorem circle_mem (u : ℝ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) : e.inv u (pt ζ) ∈ pt '' e.trace u :=
  N74_1Kernel.mem_of_norm_eq_one (N74_1Scale.inv_spec hg u).1 (N74_1Ray.zero_mem_trace e u)
    (N74_1Kernel.unboundedComp_trace hg ht hs u) hζ

omit ht hs in
theorem contOn (u : ℝ) : ContinuousOn (fun q : ℂ => e.inv u (pt q)) (closedBall 0 1) :=
  (N74_1Scale.inv_spec hg u).1.1.2.comp OnePoint.continuous_coe.continuousOn fun q hq =>
    image_closure_subset_closure_image OnePoint.continuous_coe ⟨q, by rw [closure_D]; exact hq, rfl⟩

theorem ne_pole (u : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) (hz0 : z ≠ 0) : e.inv u (pt z) ≠ pole := by
  intro h
  rcases hz.lt_or_eq with hlt | heq
  · have := (bij hg ht hs u).injOn (mem_disc (mem_ball_zero_iff.2 hlt)) (mem_disc (mem_ball_self one_pos))
      (h.trans (N74_1Scale.inv_spec hg u).1.2.1.symm)
    exact hz0 (OnePoint.coe_injective this)
  · obtain ⟨w, -, hw⟩ := circle_mem hg ht hs u heq
    rw [h] at hw
    exact OnePoint.coe_ne_infty w hw

/-- The boundary values of `e.inv u` are constant on no arc. -/
theorem not_const (u : ℝ) (c : Sph) {a a' : ℝ} (haa : a < a') :
    ∃ β ∈ Ioo a a', e.inv u (pt (cis β)) ≠ c := by
  by_contra hno
  push Not at hno
  have hext := (N74_1Scale.inv_spec hg u).1.1
  have hmid : (a + a') / 2 ∈ Ioo a a' := ⟨by linarith, by linarith⟩
  obtain ⟨c', -, hc'⟩ := circle_mem hg ht hs u (norm_cis' ((a + a') / 2))
  rw [show e.inv u (pt (cis ((a + a') / 2))) = c from hno _ hmid] at hc'
  set F : ℂ → ℂ := fun z => value (e.inv u (pt z)) with hF
  have hc : ∀ β ∈ Ioo a a', F (cis β) = c' := fun β hβ => by
    simp only [F]; rw [hno β hβ, ← hc']; rfl
  have hcont : ∀ {w : ℂ}, ‖w‖ ≤ 1 → w ≠ 0 → ContinuousWithinAt F (closedBall 0 1) w := by
    intro w hw hw0
    have h0 : ContinuousAt value (e.inv u (pt w)) := by
      rw [← pt_value (ne_pole hg ht hs u hw hw0)]; exact continuousAt_value' _
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun w => e.inv u (pt w)) h0
      (contOn hg u w (mem_closedBall_zero_iff.2 hw))
  obtain ⟨δ, hδ, hδ2, hδθ⟩ := N74_1Seed.exists_near_angle ((a + a') / 2)
    (show 0 < (a' - a) / 2 by linarith)
  set ζ := cis ((a + a') / 2) with hζ
  have hζn : ‖ζ‖ = 1 := norm_cis' _
  have hnz : ∀ {z : ℂ}, z ∈ ball ζ δ → z ≠ 0 := fun {z} hz h => by
    rw [h, mem_ball, dist_eq_norm, zero_sub, norm_neg, hζn] at hz; linarith
  refine N74_1Bdry.not_const_on_arc (F := F) (ζ := ζ) (δ := δ) ?_ ?_ hζn hδ ?_ c' ?_
  · intro z hz
    exact (hext.1.2.2.2.2 z (mem_disc hz.1) (ne_pole hg ht hs u (mem_ball_zero_iff.1 hz.1).le
      (hnz hz.2))).differentiableWithinAt
  · intro z hz z' hz' h
    have hn := ne_pole hg ht hs u (mem_ball_zero_iff.1 hz.1).le (hnz hz.2)
    have hn' := ne_pole hg ht hs u (mem_ball_zero_iff.1 hz'.1).le (hnz hz'.2)
    have h' : e.inv u (pt z) = e.inv u (pt z') := by rw [← pt_value hn, ← pt_value hn']; exact congrArg pt h
    exact OnePoint.coe_injective ((bij hg ht hs u).injOn (mem_disc hz.1) (mem_disc hz'.1) h')
  · intro z hz
    exact (hcont (mem_closedBall_zero_iff.1 hz.1) (hnz hz.2)).mono inter_subset_left
  · intro z hz hzb
    obtain ⟨θ, hθ, rfl⟩ := hδθ z hz (by rw [← dist_eq_norm]; exact hzb)
    refine hc θ ⟨?_, ?_⟩ <;> linarith [(abs_lt.1 hθ).1, (abs_lt.1 hθ).2]

/-- The transition map at a point sent into the later domain. -/
theorem psi_spec {s t : ℝ} {z w : ℂ} (hw : e.inv s (pt z) = pt w) (hwt : pt w ∈ e.domain t) :
    localCoord (e.j t ∘ e.inv s) z ∈ D ∧
      e.inv t (pt (localCoord (e.j t ∘ e.inv s) z)) = pt w := by
  rw [dom hg ht hs t] at hwt
  obtain ⟨x, hx, hxw⟩ := (bij hg ht hs t).surjOn hwt
  have hspec : e.j t (pt w) ∈ disc ∧ e.inv t (e.j t (pt w)) = pt w :=
    Classical.epsilon_spec (p := fun x => x ∈ disc ∧ e.inv t x = pt w) ⟨x, hx, hxw⟩
  obtain ⟨q, hq, hqe⟩ := hspec.1
  have hl : localCoord (e.j t ∘ e.inv s) z = q := by
    show value (e.j t (e.inv s (pt z))) = q
    rw [hw, ← hqe]; rfl
  rw [hl]
  exact ⟨hq, hqe ▸ hspec.2⟩

theorem norm_seed (u : ℝ) : ‖N74_1Ray.seed e u‖ = 1 := by
  have h := (N74_1Ray.seed_spec hg ht hs u).1
  change _ ∈ frontier (ball (0 : ℂ) 1) at h
  rwa [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at h

/-- **Clearance at the seed**, in the disc: near `seed e s`, `e.inv s` lands in the domain at `t`. -/
theorem clear {s t : ℝ} (hst : s ≤ t) : ∃ δ > 0, δ < 1 ∧ ∀ z ∈ D ∩ ball (N74_1Ray.seed e s) δ,
    ∃ w : ℂ, e.inv s (pt z) = pt w ∧ pt w ∈ e.domain t := by
  obtain ⟨r, hr, hrt⟩ := N74_1Prop.domain_eq_near_zero hg ht hs hst
  set ζ := N74_1Ray.seed e s
  have hζn := norm_seed hg ht hs s
  have hc := contOn hg s ζ (mem_closedBall_zero_iff.2 hζn.le)
  have h0 : e.inv s (pt ζ) = pt 0 := (N74_1Ray.seed_spec hg ht hs s).2
  have hO : pt '' ball (0 : ℂ) r ∈ 𝓝 (e.inv s (pt ζ)) := by
    rw [h0]; exact (OnePoint.isOpenMap_coe _ isOpen_ball).mem_nhds ⟨0, mem_ball_self hr, rfl⟩
  obtain ⟨δ₀, hδ₀, hδ₀s⟩ := Metric.mem_nhdsWithin_iff.1 (hc hO)
  refine ⟨min δ₀ (1 / 2), lt_min hδ₀ (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    fun z hz => ?_⟩
  obtain ⟨w, hw, hwz⟩ := hδ₀s ⟨mem_ball.2 ((mem_ball.1 hz.2).trans_le (min_le_left _ _)),
    ball_subset_closedBall hz.1⟩
  refine ⟨w, hwz.symm, ?_⟩
  have hds : pt w ∈ e.domain s := by
    rw [dom hg ht hs s, show pt w = e.inv s (pt z) from hwz]; exact (bij hg ht hs s).mapsTo (mem_disc hz.1)
  exact (hrt w (mem_ball_zero_iff.1 hw)).1 hds

/-- **Reflection at the seed** (D2): for `s ≤ t`, the transition map `localCoord (e.j t ∘ e.inv s)`
agrees near the seed of `s` with a map analytic at that seed. -/
theorem exists_analytic_ext {s t : ℝ} (hst : s ≤ t) :
    ∃ φ : ℂ → ℂ, EqOn φ (localCoord (e.j t ∘ e.inv s)) (pt ⁻¹' (e.inv s ⁻¹' e.domain t) ∩ D) ∧
      AnalyticAt ℂ φ (N74_1Ray.seed e s) ∧ φ (N74_1Ray.seed e s) = N74_1Ray.seed e t ∧
      deriv φ (N74_1Ray.seed e s) ≠ 0 := by
  classical
  set ζ := N74_1Ray.seed e s with hζdef
  have hζn : ‖ζ‖ = 1 := norm_seed hg ht hs s
  have hζ0 : ζ ≠ 0 := by rintro h; rw [h, norm_zero] at hζn; exact zero_ne_one hζn
  set ψ := localCoord (e.j t ∘ e.inv s) with hψdef
  obtain ⟨δ, hδ, hδ1, hclr⟩ := clear hg ht hs hst
  set U := D ∩ ball ζ δ with hU
  have hUo : IsOpen U := isOpen_ball.inter isOpen_ball
  have hz0 : ∀ z ∈ ball ζ δ, z ≠ 0 := fun z hz h => by
    rw [h, mem_ball, dist_eq_norm, zero_sub, norm_neg, hζn] at hz; linarith
  have hψU : ∀ z ∈ U, ψ z ∈ D ∧ e.inv t (pt (ψ z)) = e.inv s (pt z) := fun z hz => by
    obtain ⟨w, hw, hwt⟩ := hclr z hz
    obtain ⟨h1, h2⟩ := psi_spec hg ht hs hw hwt
    exact ⟨h1, h2.trans hw.symm⟩
  -- holomorphy of `ψ` on `U`, through the inverse of `localCoord (e.inv t)` on `D \ {0}`
  set W := D \ {(0 : ℂ)} with hW
  have hWo : IsOpen W := isOpen_ball.sdiff isClosed_singleton
  set h := localCoord (e.inv t) with hh
  have hext_t := (N74_1Scale.inv_spec hg t).1.1
  have hext_s := (N74_1Scale.inv_spec hg s).1.1
  have hWne : ∀ {q}, q ∈ W → e.inv t (pt q) ≠ pole := fun {q} hq =>
    ne_pole hg ht hs t (mem_ball_zero_iff.1 hq.1).le hq.2
  have hhd : DifferentiableOn ℂ h W := fun q hq =>
    (hext_t.1.2.2.2.2 q (mem_disc hq.1) (hWne hq)).differentiableWithinAt
  have hhi : InjOn h W := by
    intro z hz z' hz' heq
    have h' : e.inv t (pt z) = e.inv t (pt z') := by
      rw [← pt_value (hWne hz), ← pt_value (hWne hz')]; exact congrArg pt heq
    exact OnePoint.coe_injective ((bij hg ht hs t).injOn (mem_disc hz.1) (mem_disc hz'.1) h')
  have hψW : ∀ z ∈ U, ψ z ∈ W ∧ h (ψ z) = localCoord (e.inv s) z := by
    intro z hz
    obtain ⟨h1, h2⟩ := hψU z hz
    have hne : e.inv s (pt z) ≠ pole :=
      ne_pole hg ht hs s (mem_ball_zero_iff.1 hz.1).le (hz0 z hz.2)
    refine ⟨⟨h1, fun h0 => ?_⟩, ?_⟩
    · rw [mem_singleton_iff] at h0
      rw [h0, (N74_1Scale.inv_spec hg t).1.2.1] at h2
      exact hne h2.symm
    · show value (e.inv t (pt (ψ z))) = value (e.inv s (pt z))
      rw [h2]
  have hψd : DifferentiableOn ℂ ψ U := by
    intro z hz
    obtain ⟨hzW, hhz⟩ := hψW z hz
    have hk : DifferentiableAt ℂ (localCoord (e.inv s)) z := hext_s.1.2.2.2.2 z (mem_disc hz.1)
      (ne_pole hg ht hs s (mem_ball_zero_iff.1 hz.1).le (hz0 z hz.2))
    have hinv := QuantumZipper.CA.Koebe.hasDerivAt_invFunOn_of_injOn hWo hhd hhi hzW
    rw [hhz] at hinv
    have heq : (Function.invFunOn h W ∘ localCoord (e.inv s)) =ᶠ[𝓝 z] ψ := by
      filter_upwards [hUo.mem_nhds hz] with z' hz'
      obtain ⟨hW', hh'⟩ := hψW z' hz'
      show Function.invFunOn h W (localCoord (e.inv s) z') = ψ z'
      rw [← hh']; exact hhi.leftInvOn_invFunOn hW'
    exact ((hinv.comp z hk.hasDerivAt).differentiableAt.congr_of_eventuallyEq
      heq.symm).differentiableWithinAt
  -- boundary limits
  set B := closedBall (0 : ℂ) 1 ∩ ball ζ δ with hB
  have hcl : B ⊆ closure U := by
    intro z hz
    have := (isOpen_ball (x := ζ) (ε := δ)).inter_closure (t := D)
      ⟨hz.2, by rw [closure_ball _ one_ne_zero]; exact hz.1⟩
    rwa [inter_comm] at this
  have hUB : U ⊆ closedBall 0 1 := fun z hz => ball_subset_closedBall hz.1
  have hlim : ∀ z₀ ∈ B, ∃ L, Tendsto ψ (𝓝[U] z₀) (𝓝 L) ∧
      (‖z₀‖ = 1 → ‖L‖ = 1 ∧ e.inv t (pt L) = e.inv s (pt z₀)) := by
    intro z₀ hz₀
    rcases (mem_closedBall_zero_iff.1 hz₀.1).lt_or_eq with hlt | heq
    · exact ⟨ψ z₀, hψd.continuousOn z₀ ⟨mem_ball_zero_iff.2 hlt, hz₀.2⟩,
        fun h1 => absurd h1 hlt.ne⟩
    · have hb : ∀ q ∈ D, e.inv t (pt q) ≠ e.inv s (pt z₀) := by
        intro q hq hqb
        have h1 : e.inv t (pt q) ∈ (pt '' e.trace t)ᶜ := (bij hg ht hs t).mapsTo (mem_disc hq)
        apply h1
        rw [hqb]
        exact image_mono (trace_mono hst) (circle_mem hg ht hs s heq)
      obtain ⟨L, hL1, hFL, hL⟩ := tendsto_of_fiber (contOn hg t)
        (fun a a' h => not_const hg ht hs t _ h) ((convex_ball _ _).inter (convex_ball _ _))
        (hcl hz₀) hψd.continuousOn (fun z hz => (hψU z hz).1) (G := fun z => e.inv s (pt z))
        ((contOn hg s z₀ hz₀.1).mono_left (nhdsWithin_mono _ hUB)) (fun z hz => (hψU z hz).2) hb
      exact ⟨L, hL, fun _ => ⟨hL1, hFL⟩⟩
  set Ψ := extendFrom U ψ with hΨ
  have hΨc : ContinuousOn Ψ B :=
    continuousOn_extendFrom hcl fun x hx => (hlim x hx).imp fun L h => h.1
  have hΨU : ∀ z ∈ U, Ψ z = ψ z := extendFrom_extends hψd.continuousOn
  have hΨ1 : ∀ z ∈ B, ‖z‖ = 1 → ‖Ψ z‖ = 1 ∧ e.inv t (pt (Ψ z)) = e.inv s (pt z) := by
    intro z hz hz1
    obtain ⟨L, hL, hL1⟩ := hlim z hz
    rw [hΨ, extendFrom_eq (hcl hz) hL]; exact hL1 hz1
  have hζB : ζ ∈ B := ⟨mem_closedBall_zero_iff.2 hζn.le, mem_ball_self hδ⟩
  have hωs : Ψ ζ = N74_1Ray.seed e t := N74_1Seed.eq_seed hg ht hs t (hΨ1 ζ hζB hζn).1
    (by rw [(hΨ1 ζ hζB hζn).2]; exact (N74_1Ray.seed_spec hg ht hs s).2)
  obtain ⟨φ₀, ε, hεp, hφ₀a, hφ₀eq, hφ₀ζ, hφ₀d⟩ := refl_core hζn hδ hψd
    (fun z hz => (hψU z hz).1) hΨc hΨU (fun z hz hz1 => (hΨ1 z hz hz1).1)
  obtain ⟨φ, hφ1, hφ2, hφ3, hφ4⟩ := patch hεp hφ₀a hφ₀eq (S := pt ⁻¹' (e.inv s ⁻¹' e.domain t) ∩ D)
    inter_subset_right
  exact ⟨φ, hφ1, hφ2, by rw [hφ3, hφ₀ζ, hωs], by rw [hφ4]; exact hφ₀d⟩

end Ray

end IGBlueprint.Lib.N74_1Refl
