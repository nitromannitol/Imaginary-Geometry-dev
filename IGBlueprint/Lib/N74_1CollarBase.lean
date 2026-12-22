import IGBlueprint.Lib.N37_3G1
import QuantumZipper.Proofs.Complex.KoebeDistortion
import QuantumZipper.Proofs.Complex.KoebeBasic
import InteractingSLE.Spec.Sec7.R5LiftOrder
import IGBlueprint.Lib.N74_1Bdry
import IGBlueprint.Lib.N5_2G
import IGBlueprint.Lib.N1_1DilStage
import IGBlueprint.Lib.N74_1InvValue
import QuantumZipper.Proofs.Complex.KernelTheorem
import QuantumZipper.Proofs.Complex.KoebeCovering
import IGBlueprint.Lib.KoebeChartUnique
import IGBlueprint.Lib.ArcNonconstancy
import IGBlueprint.S23
import IGBlueprint.LogDriving
import IGBlueprint.Lib.KoebeReciprocal
import IGBlueprint.Lib.SectorSeparation
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.N17_2Rev
import QuantumZipper.Proofs.Complex.TopoEilenberg
import QuantumZipper.Proofs.Complex.TopoDegree
import QuantumZipper.Proofs.Complex.BasicsUnivalent
import IGBlueprint.Lib.N74_1Full
import IGBlueprint.Lib.N74_1Cross
import InteractingSLE.Spec.Sec7.InteractionLens
import IGBlueprint.Lib.N74_1Norm

/-!
# The generic part of the collar argument of node 74.1

Declarations moved verbatim from `N74_1Access`, `N74_1Refl`, `N74_1Chart` and `N74_1Collar`,
with their names and namespaces unchanged. None of them concerns a curve or a ray, and this
file does not import `IGBlueprint.S73Changes`, so node 24.3 can use the collar extension.
-/

noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N74_1Access

open Bornology
open IGBlueprint IGBlueprint.Lib.N74_1Full

/-! ### Angles -/

theorem cis_add_int_mul (x : ℝ) (k : ℤ) : cis (x + k • (2 * π)) = cis x := by
  rw [cis, cis, zsmul_eq_mul]
  push_cast
  rw [add_mul, Complex.exp_add,
    show (k : ℂ) * (2 * π) * Complex.I = k * (2 * π * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Every circle point other than `cis α` is `cis s` for one `s` in the next open turn. -/
theorem exists_cis_Ioo' (α : ℝ) {w : ℂ} (hw : ‖w‖ = 1) (hne : w ≠ cis α) :
    ∃ s ∈ Ioo α (α + 2 * π), cis s = w := by
  set s := toIcoMod Real.two_pi_pos α (Complex.arg w)
  have hs := toIcoMod_mem_Ico Real.two_pi_pos α (Complex.arg w)
  have hsw : cis s = w := by
    have h := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos α (Complex.arg w)
    rw [← cis_add_int_mul s (toIcoDiv Real.two_pi_pos α (Complex.arg w)), h, cis_arg hw]
  refine ⟨s, ⟨lt_of_le_of_ne hs.1 fun h => hne ?_, hs.2⟩, hsw⟩
  rw [← hsw, h]

end IGBlueprint.Lib.N74_1Access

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

end IGBlueprint.Lib.N74_1Refl

namespace IGBlueprint.Lib.N74_1Chart

open IGBlueprint IGBlueprint.Lib.N74_1Full IGBlueprint.Lib.N74_1Access IGBlueprint.Lib.N74_1Refl

section KArc

open QuantumZipper.CA.Koebe

theorem norm_cis_sub_le (a b : ℝ) : ‖cis a - cis b‖ ≤ |a - b| := by
  have h : cis a - cis b = cis b * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    unfold cis
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, norm_cis', one_mul, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- **Koebe's lower bound** at the centre of a disc of univalence, against a point outside it. -/
theorem le_dist_image {f : ℂ → ℂ} {U : Set ℂ} (hd : DifferentiableOn ℂ f U) (hinj : InjOn f U)
    {δ : ℝ} (hδ : 0 < δ) {z w : ℂ} (hz : ball z δ ⊆ U) (hw : w ∈ U) (hwz : δ ≤ dist w z) :
    koebeCovConst * δ * ‖deriv f z‖ ≤ ‖f w - f z‖ := by
  have h := koebeCovConst_mul_le_infDist_of_mem (hd.mono hz) (hinj.mono hz) (mem_ball_self hδ)
  rw [dist_self, sub_zero] at h
  have hnot : f w ∈ (f '' ball z δ)ᶜ := by
    rintro ⟨x, hx, hfx⟩
    have := hinj (hz hx) hw hfx
    rw [this] at hx
    exact absurd (mem_ball.1 hx) (not_lt.2 hwz)
  calc _ ≤ infDist (f z) (f '' ball z δ)ᶜ := h
    _ ≤ dist (f z) (f w) := infDist_le_dist_of_mem hnot
    _ = ‖f w - f z‖ := by rw [dist_comm, dist_eq_norm]

variable {f : ℂ → ℂ} {U : Set ℂ} (hd : DifferentiableOn ℂ f U) (hinj : InjOn f U)
  {α β δ : ℝ} (hδ : 0 < δ) (hU : ∀ θ ∈ Icc α β, ball (cis θ) δ ⊆ U)
include hd hinj hδ hU

theorem deriv_step {θ θ' : ℝ} (hθ : θ ∈ Icc α β) (hθθ : |θ' - θ| ≤ δ / 2) :
    ‖deriv f (cis θ')‖ ≤ 8 * koebeGrowthConst * ‖deriv f (cis θ)‖ :=
  norm_deriv_le_of_dist_le_half (hd.mono (hU θ hθ)) (hinj.mono (hU θ hθ)) hδ
    (by rw [dist_eq_norm]; exact (norm_cis_sub_le θ' θ).trans hθθ)

/-- **Distortion along an arc**, through a chain of `k` discs. -/
theorem deriv_arc (k : ℕ) {θ θ' : ℝ} (hθ : θ ∈ Icc α β) (hθ' : θ' ∈ Icc α β)
    (hk : |θ' - θ| ≤ k * (δ / 2)) :
    ‖deriv f (cis θ')‖ ≤ (8 * koebeGrowthConst) ^ k * ‖deriv f (cis θ)‖ := by
  induction k generalizing θ' with
  | zero =>
    have h0 : |θ' - θ| ≤ 0 := by simpa using hk
    have : θ' = θ := by have := abs_nonneg (θ' - θ); rw [abs_le] at h0; linarith [h0.1, h0.2]
    rw [this, pow_zero, one_mul]
  | succ k ih =>
    have hk1 : (0 : ℝ) < k + 1 := by positivity
    set l := (k : ℝ) / (k + 1) with hl
    have hl0 : 0 ≤ l := by positivity
    have hl1 : l ≤ 1 := by rw [hl, div_le_one hk1]; linarith
    set θ'' := θ + (θ' - θ) * l with h''
    have hθ''mem : θ'' ∈ Icc α β := by
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.2 hθ.1) (sub_nonneg.2 hl1),
          mul_nonneg (sub_nonneg.2 hθ'.1) hl0]
      · nlinarith [mul_nonneg (sub_nonneg.2 hθ.2) (sub_nonneg.2 hl1),
          mul_nonneg (sub_nonneg.2 hθ'.2) hl0]
    have hk' : |θ' - θ| ≤ (k + 1) * (δ / 2) := by exact_mod_cast hk
    have h1 : |θ'' - θ| ≤ k * (δ / 2) := by
      rw [h'', add_sub_cancel_left, abs_mul, abs_of_nonneg hl0]
      calc |θ' - θ| * l ≤ ((k + 1) * (δ / 2)) * l := mul_le_mul_of_nonneg_right hk' hl0
        _ = k * (δ / 2) := by rw [hl]; field_simp
    have h2 : |θ' - θ''| ≤ δ / 2 := by
      have : θ' - θ'' = (θ' - θ) * (1 / (k + 1)) := by rw [h'', hl]; field_simp; ring
      rw [this, abs_mul, abs_of_pos (show (0 : ℝ) < 1 / (k + 1) by positivity)]
      calc |θ' - θ| * (1 / (k + 1)) ≤ ((k + 1) * (δ / 2)) * (1 / (k + 1)) :=
            mul_le_mul_of_nonneg_right hk' (by positivity)
        _ = δ / 2 := by field_simp
    have hK : 0 ≤ 8 * koebeGrowthConst := by have := koebeGrowthConst_pos; positivity
    calc ‖deriv f (cis θ')‖ ≤ 8 * koebeGrowthConst * ‖deriv f (cis θ'')‖ :=
          deriv_step hd hinj hδ hU hθ''mem h2
      _ ≤ 8 * koebeGrowthConst * ((8 * koebeGrowthConst) ^ k * ‖deriv f (cis θ)‖) :=
          mul_le_mul_of_nonneg_left (ih hθ''mem h1) hK
      _ = _ := by ring

/-- **The image of an arc is short**: its chord is at most the length of the arc times the
derivative at any of its points, up to the distortion of the chain. -/
theorem chord_le (k : ℕ) (hab : α ≤ β) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Icc α β)
    (hk : β - α ≤ k * (δ / 2)) :
    ‖f (cis β) - f (cis α)‖ ≤ (8 * koebeGrowthConst) ^ k * ‖deriv f (cis θ₀)‖ * (β - α) := by
  have hder : ∀ x ∈ Icc α β, HasDerivWithinAt (fun θ : ℝ => f (cis θ))
      (deriv f (cis x) * (cis x * Complex.I)) (Icc α β) x := by
    intro x hx
    have hfx : DifferentiableAt ℂ f (cis x) :=
      hd.differentiableAt (Filter.mem_of_superset (ball_mem_nhds _ hδ) (hU x hx))
    have hcis : HasDerivAt (fun θ : ℝ => cis θ) (cis x * Complex.I) x := by
      have := ((hasDerivAt_id x).ofReal_comp.mul_const Complex.I).cexp
      simpa [cis] using this
    exact (hfx.hasDerivAt.comp x hcis).hasDerivWithinAt
  have hbd : ∀ x ∈ Ico α β, ‖deriv f (cis x) * (cis x * Complex.I)‖ ≤
      (8 * koebeGrowthConst) ^ k * ‖deriv f (cis θ₀)‖ := by
    intro x hx
    rw [norm_mul, norm_mul, norm_cis', Complex.norm_I, mul_one, mul_one]
    refine deriv_arc hd hinj hδ hU k hθ₀ (Ico_subset_Icc_self hx) ?_
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hθ₀.1, hθ₀.2]
  exact norm_image_sub_le_of_norm_deriv_le_segment' hder hbd β ⟨hab, le_rfl⟩

end KArc

end IGBlueprint.Lib.N74_1Chart

namespace IGBlueprint.Lib.N74_1Collar

open ComplexConjugate
open IGBlueprint IGBlueprint.Lib.N74_1Full IGBlueprint.Lib.N74_1Refl IGBlueprint.Lib.N74_1Chart

local notation "D" => ball (0 : ℂ) 1

/-! ### The reflection in the circle -/

/-- The reflection in the unit circle. -/
noncomputable def rf (z : ℂ) : ℂ := (conj z)⁻¹

theorem norm_rf (z : ℂ) : ‖rf z‖ = ‖z‖⁻¹ := by
  rw [rf, norm_inv, Complex.norm_conj]

theorem rf_rf (z : ℂ) : rf (rf z) = z := by
  rw [rf, rf, map_inv₀, Complex.conj_conj, inv_inv]

theorem conj_mul_self {ζ : ℂ} (hζ : ‖ζ‖ = 1) : conj ζ * ζ = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]; norm_num

theorem rf_of_norm_one {ζ : ℂ} (hζ : ‖ζ‖ = 1) : rf ζ = ζ := by
  rw [rf, eq_inv_of_mul_eq_one_left (conj_mul_self hζ), inv_inv]

theorem dist_rf_le {ζ z : ℂ} (hζ : ‖ζ‖ = 1) (hz : 1 ≤ ‖z‖) : dist (rf z) ζ ≤ dist z ζ := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz; linarith
  have hc0 : conj z ≠ 0 := (map_ne_zero _).2 hz0
  have h : rf z - ζ = (conj ζ - conj z) * ζ / conj z := by
    rw [rf, eq_div_iff hc0, sub_mul, inv_mul_cancel₀ hc0, sub_mul, conj_mul_self hζ]; ring
  rw [dist_eq_norm, dist_eq_norm, h, norm_div, norm_mul, hζ, mul_one, Complex.norm_conj, ← map_sub,
    Complex.norm_conj, norm_sub_rev]
  exact div_le_self (norm_nonneg _) hz

theorem differentiableAt_rf_comp {f : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0) (hf : DifferentiableAt ℂ f (rf z))
    (hf0 : f (rf z) ≠ 0) : DifferentiableAt ℂ (fun w => rf (f (rf w))) z := by
  have hk : DifferentiableAt ℂ (fun u => (f u)⁻¹) (conj (z⁻¹)) := by
    have : rf z = conj (z⁻¹) := by rw [rf, map_inv₀]
    rw [← this]; exact hf.inv hf0
  have h1 := hk.conj_conj
  rw [Complex.conj_conj] at h1
  have h2 : DifferentiableAt ℂ (fun w => (conj ∘ (fun u => (f u)⁻¹) ∘ conj) (w⁻¹)) z :=
    h1.comp z (differentiableAt_inv hz)
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
  simp only [Function.comp, rf, map_inv₀]

/-! ### The collar -/

/-- The collar of width `r` about the arc `cis '' [α, β]`. -/
def V (α β r : ℝ) : Set ℂ := ⋃ θ ∈ Icc α β, ball (cis θ) r

theorem isOpen_V (α β r : ℝ) : IsOpen (V α β r) := isOpen_biUnion fun _ _ => isOpen_ball

theorem ball_subset_V {α β r θ : ℝ} (hθ : θ ∈ Icc α β) : ball (cis θ) r ⊆ V α β r :=
  subset_biUnion_of_mem (u := fun θ => ball (cis θ) r) hθ

theorem ball_subset_V2 {α β δ : ℝ} {z : ℂ} (hz : z ∈ V α β δ) : ball z δ ⊆ V α β (2 * δ) := by
  obtain ⟨θ, hθ, hzθ⟩ := mem_iUnion₂.1 hz
  refine fun w hw => mem_iUnion₂.2 ⟨θ, hθ, ?_⟩
  rw [mem_ball] at *
  linarith [dist_triangle w z (cis θ)]

theorem rf_mem_V {α β δ : ℝ} {z : ℂ} (hz : z ∈ V α β δ) (hz1 : 1 ≤ ‖z‖) : rf z ∈ V α β δ := by
  obtain ⟨θ, hθ, hzθ⟩ := mem_iUnion₂.1 hz
  exact mem_iUnion₂.2 ⟨θ, hθ, (dist_rf_le (norm_cis' θ) hz1).trans_lt hzθ⟩

theorem rf_mem_ball {ζ z : ℂ} (hζ : ‖ζ‖ = 1) {r : ℝ} (hz : z ∈ ball ζ r) (hz1 : 1 < ‖z‖) :
    rf z ∈ D ∩ ball ζ r := by
  refine ⟨mem_ball_zero_iff.2 ?_, (dist_rf_le hζ hz1.le).trans_lt hz⟩
  rw [norm_rf]; exact inv_lt_one_of_one_lt₀ hz1

/-- Points of the circle near a circle point, other than it. -/
theorem tendsto_rot {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    Tendsto (fun t : ℝ => ζ * cis t) (𝓝[≠] 0) (𝓝[≠] ζ) := by
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζ
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have hc : Continuous fun t : ℝ => ζ * cis t := continuous_const.mul
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
    have := hc.tendsto 0
    simp only [cis, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  · obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 (Ioo_mem_nhds (show -(2 * π) < 0 by
      linarith [Real.pi_pos]) (show (0 : ℝ) < 2 * π by linarith [Real.pi_pos]))
    filter_upwards [inter_mem_nhdsWithin _ (ball_mem_nhds 0 hr), self_mem_nhdsWithin]
      with t ht ht0 h
    have h1 : cis t = cis 0 := by
      have := mul_left_cancel₀ hζ0 (h.trans (mul_one ζ).symm)
      rw [this, cis, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    have ht' := hrs ht.2
    rcases lt_or_gt_of_ne (show t ≠ 0 from ht0) with hneg | hpos
    · exact eq_of_cis_eq (s := t + 2 * π) (θ := 0) ⟨by linarith [ht'.1], by linarith⟩
        (by rw [cis_add_two_pi, h1])
    · exact eq_of_cis_eq (s := t) (θ := 0) ⟨hpos, by linarith [ht'.2]⟩ h1

theorem norm_mul_cis {ζ : ℂ} (hζ : ‖ζ‖ = 1) (t : ℝ) : ‖ζ * cis t‖ = 1 := by
  rw [norm_mul, hζ, norm_cis', one_mul]

theorem V_mono {α β r r' : ℝ} (h : r ≤ r') : V α β r ⊆ V α β r' :=
  biUnion_mono subset_rfl fun _ _ => ball_subset_ball h

theorem continuousAt_rf {z : ℂ} (hz : z ≠ 0) : ContinuousAt rf z :=
  (Complex.continuous_conj.continuousAt).inv₀ ((map_ne_zero _).2 hz)

section Collar

variable {T : ℂ → ℂ} {α β δ : ℝ} (hδ : 0 < δ)
  (hTd : DifferentiableOn ℂ T (D ∩ V α β (2 * δ)))
  (hTD : MapsTo T (D ∩ V α β (2 * δ)) D)
  (hTi : InjOn T (D ∩ V α β (2 * δ)))
  (hT0 : ∀ z ∈ D ∩ V α β (2 * δ), T z ≠ 0)
  (hlim : ∀ z₀, ‖z₀‖ = 1 → z₀ ∈ V α β (2 * δ) → ∃ L, ‖L‖ = 1 ∧ Tendsto T (𝓝[D] z₀) (𝓝 L))
include hδ hTd hTD hTi hT0 hlim

/-- Univalence across a collar with the inside, boundary and outside of the circle
preserved by the reflected extension. -/
theorem collar_with_norm : ∃ Ψ : ℂ → ℂ, DifferentiableOn ℂ Ψ (V α β δ) ∧ InjOn Ψ (V α β δ) ∧
    EqOn Ψ T (D ∩ V α β δ) ∧
    (∀ z ∈ V α β δ, (‖z‖ < 1 → ‖Ψ z‖ < 1) ∧ (‖z‖ = 1 → ‖Ψ z‖ = 1) ∧
      (1 < ‖z‖ → 1 < ‖Ψ z‖)) := by
  classical
  set W := D ∩ V α β (2 * δ) with hW
  have hWo : IsOpen W := isOpen_ball.inter (isOpen_V _ _ _)
  have hVV : V α β δ ⊆ V α β (2 * δ) := V_mono (by linarith)
  set B := closedBall (0 : ℂ) 1 ∩ V α β (2 * δ) with hB
  have hcl : B ⊆ closure W := by
    intro z hz
    have := (isOpen_V α β (2 * δ)).inter_closure (t := D)
      ⟨hz.2, by rw [closure_ball _ one_ne_zero]; exact hz.1⟩
    rwa [inter_comm] at this
  have hlimW : ∀ x ∈ B, ∃ L, Tendsto T (𝓝[W] x) (𝓝 L) ∧ (‖x‖ = 1 → ‖L‖ = 1) := by
    intro x hx
    rcases (mem_closedBall_zero_iff.1 hx.1).lt_or_eq with hlt | heq
    · exact ⟨T x, hTd.continuousOn x ⟨mem_ball_zero_iff.2 hlt, hx.2⟩, fun h => absurd h hlt.ne⟩
    · obtain ⟨L, hL1, hL⟩ := hlim x heq hx.2
      exact ⟨L, hL.mono_left (nhdsWithin_mono _ inter_subset_left), fun _ => hL1⟩
  set Ψ₀ := extendFrom W T with hΨ₀
  have hΨ₀c : ContinuousOn Ψ₀ B :=
    continuousOn_extendFrom hcl fun x hx => (hlimW x hx).imp fun L h => h.1
  have hΨ₀W : ∀ z ∈ W, Ψ₀ z = T z := extendFrom_extends hTd.continuousOn
  have hΨ₀1 : ∀ z ∈ B, ‖z‖ = 1 → ‖Ψ₀ z‖ = 1 := by
    intro z hz hz1
    obtain ⟨L, hL, hL1⟩ := hlimW z hz
    rw [hΨ₀, extendFrom_eq (hcl hz) hL]; exact hL1 hz1
  set Ψ : ℂ → ℂ := fun z => if ‖z‖ ≤ 1 then Ψ₀ z else rf (T (rf z)) with hΨ
  have hΨin : ∀ z, ‖z‖ ≤ 1 → Ψ z = Ψ₀ z := fun z hz => if_pos hz
  have hΨout : ∀ z, 1 < ‖z‖ → Ψ z = rf (T (rf z)) := fun z hz => if_neg (not_le.2 hz)
  have hWin : ∀ z ∈ V α β δ, ‖z‖ < 1 → z ∈ W := fun z hz h => ⟨mem_ball_zero_iff.2 h, hVV hz⟩
  have hWout : ∀ z ∈ V α β δ, 1 < ‖z‖ → rf z ∈ W := fun z hz h =>
    ⟨mem_ball_zero_iff.2 (by rw [norm_rf]; exact inv_lt_one_of_one_lt₀ h), hVV (rf_mem_V hz h.le)⟩
  have hΨT : EqOn Ψ T (D ∩ V α β δ) := fun z hz => by
    have h1 := mem_ball_zero_iff.1 hz.1
    rw [hΨin z h1.le, hΨ₀W z (hWin z hz.2 h1)]
  -- differentiability
  have hdiff : ∀ z ∈ V α β δ, DifferentiableAt ℂ Ψ z := by
    intro z hz
    rcases lt_trichotomy ‖z‖ 1 with hlt | heq | hgt
    · have hzW := hWin z hz hlt
      refine (hTd.differentiableAt (hWo.mem_nhds hzW)).congr_of_eventuallyEq ?_
      filter_upwards [hWo.mem_nhds hzW] with w hw
      rw [hΨin w (mem_ball_zero_iff.1 hw.1).le, hΨ₀W w hw]
    · -- a circle point: reflection at the point
      have hzb : ball z δ ⊆ V α β (2 * δ) := ball_subset_V2 hz
      have hzB : z ∈ B := ⟨mem_closedBall_zero_iff.2 heq.le, hVV hz⟩
      obtain ⟨φ₀, ε, hε, hφa, hφeq, hφz, -⟩ := refl_core heq hδ
        (hTd.mono fun w hw => ⟨hw.1, hzb hw.2⟩) (fun w hw => hTD ⟨hw.1, hzb hw.2⟩)
        (hΨ₀c.mono fun w hw => ⟨hw.1, hzb hw.2⟩) (fun w hw => hΨ₀W w ⟨hw.1, hzb hw.2⟩)
        (fun w hw hw1 => hΨ₀1 w ⟨hw.1, hzb hw.2⟩ hw1)
      have hφz1 : ‖φ₀ z‖ = 1 := by rw [hφz]; exact hΨ₀1 z hzB heq
      have hz0 : z ≠ 0 := by rintro rfl; simp at heq
      -- a neighbourhood where `φ₀` is analytic and nonzero
      have hev : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ φ₀ w ∧ φ₀ w ≠ 0 :=
        hφa.eventually_analyticAt.and (hφa.continuousAt.eventually_ne (by
          rintro h; rw [h, norm_zero] at hφz1; exact zero_ne_one hφz1))
      obtain ⟨r₁, hr₁, hr₁s⟩ := Metric.eventually_nhds_iff_ball.1 hev
      set ε' := min (min ε δ) r₁ with hε'
      have hε'0 : 0 < ε' := lt_min (lt_min hε hδ) hr₁
      have hε'ε : ε' ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
      have hε'δ : ε' ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
      have hε'r : ε' ≤ r₁ := min_le_right _ _
      -- on the circle, `φ₀` is the boundary value
      have hcirc : ∀ w, ‖w‖ = 1 → w ∈ ball z ε' → φ₀ w = Ψ₀ w := by
        intro w hw1 hw
        have hwB : w ∈ B := ⟨mem_closedBall_zero_iff.2 hw1.le, hzb (ball_subset_ball hε'δ hw)⟩
        set S := D ∩ ball z ε' with hS
        have hwS : w ∈ closure S := by
          have := (isOpen_ball (x := z) (ε := ε')).inter_closure (t := D)
            ⟨hw, by rw [closure_ball _ one_ne_zero]; exact mem_closedBall_zero_iff.2 hw1.le⟩
          rwa [inter_comm] at this
        haveI : (𝓝[S] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hwS
        have h1 : Tendsto φ₀ (𝓝[S] w) (𝓝 (φ₀ w)) :=
          ((hr₁s w (mem_ball.2 ((mem_ball.1 hw).trans_le hε'r))).1.continuousAt).tendsto.mono_left
            nhdsWithin_le_nhds
        have h2 : Tendsto Ψ₀ (𝓝[S] w) (𝓝 (Ψ₀ w)) :=
          (hΨ₀c w hwB).mono fun u hu => ⟨ball_subset_closedBall hu.1,
            hzb (ball_subset_ball hε'δ hu.2)⟩
        have h3 : Ψ₀ =ᶠ[𝓝[S] w] φ₀ := eventually_nhdsWithin_of_forall fun u hu => by
          rw [hΨ₀W u ⟨hu.1, hzb (ball_subset_ball hε'δ hu.2)⟩,
            hφeq u ⟨hu.1, ball_subset_ball hε'ε hu.2⟩]
        exact tendsto_nhds_unique h1 (h2.congr' h3)
      -- the reflected map agrees with `φ₀`
      set g : ℂ → ℂ := fun w => rf (φ₀ (rf w)) with hg
      have hga : AnalyticAt ℂ g z := by
        refine Complex.analyticAt_iff_eventually_differentiableAt.2 ?_
        have hrf : ∀ᶠ w in 𝓝 z, rf w ∈ ball z r₁ := by
          have := continuousAt_rf hz0
          rw [ContinuousAt, rf_of_norm_one heq] at this
          exact this (ball_mem_nhds z hr₁)
        filter_upwards [hrf, (isOpen_ne (x := (0 : ℂ))).mem_nhds hz0] with w hw hw0
        exact differentiableAt_rf_comp hw0 (hr₁s _ hw).1.differentiableAt (hr₁s _ hw).2
      have hgφ : g =ᶠ[𝓝 z] φ₀ := by
        rcases hga.eventually_eq_or_eventually_ne hφa with h | h
        · exact h
        · exfalso
          have hin : ∀ᶠ t in 𝓝[≠] (0 : ℝ), z * cis t ∈ ball z ε' :=
            ((tendsto_rot heq).mono_right nhdsWithin_le_nhds) (ball_mem_nhds z hε'0)
          obtain ⟨t, ht1, ht2⟩ := (((tendsto_rot heq).eventually h).and hin).exists
          apply ht1
          have hn := norm_mul_cis heq t
          have hwB : z * cis t ∈ B := ⟨mem_closedBall_zero_iff.2 hn.le,
            hzb (ball_subset_ball hε'δ ht2)⟩
          simp only [hg]
          rw [rf_of_norm_one hn, hcirc _ hn ht2, rf_of_norm_one (hΨ₀1 _ hwB hn)]
      have hΨφ : Ψ =ᶠ[𝓝 z] φ₀ := by
        filter_upwards [hgφ, ball_mem_nhds z hε'0] with w hw hwb
        rcases lt_trichotomy ‖w‖ 1 with h1 | h1 | h1
        · rw [hΨin w h1.le, hΨ₀W w ⟨mem_ball_zero_iff.2 h1, hzb (ball_subset_ball hε'δ hwb)⟩,
            hφeq w ⟨mem_ball_zero_iff.2 h1, ball_subset_ball hε'ε hwb⟩]
        · rw [hΨin w h1.le, hcirc w h1 hwb]
        · have hrw := rf_mem_ball heq hwb h1
          rw [hΨout w h1, ← hφeq (rf w) ⟨hrw.1, ball_subset_ball hε'ε hrw.2⟩]
          exact hw
      exact hφa.differentiableAt.congr_of_eventuallyEq hΨφ
    · have hrW := hWout z hz hgt
      have hz0 : z ≠ 0 := by rintro rfl; simp at hgt; linarith
      refine (differentiableAt_rf_comp hz0 (hTd.differentiableAt (hWo.mem_nhds hrW))
        (hT0 _ hrW)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with w hw
      exact hΨout w hw
  have hd : DifferentiableOn ℂ Ψ (V α β δ) := fun z hz => (hdiff z hz).differentiableWithinAt
  -- where the values lie
  have hval : ∀ z ∈ V α β δ, (‖z‖ < 1 → ‖Ψ z‖ < 1) ∧ (‖z‖ = 1 → ‖Ψ z‖ = 1) ∧
      (1 < ‖z‖ → 1 < ‖Ψ z‖) := by
    intro z hz
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [hΨT ⟨mem_ball_zero_iff.2 h, hz⟩]; exact mem_ball_zero_iff.1 (hTD (hWin z hz h))
    · rw [hΨin z h.le]; exact hΨ₀1 z ⟨mem_closedBall_zero_iff.2 h.le, hVV hz⟩ h
    · have hrW := hWout z hz h
      rw [hΨout z h, norm_rf]
      exact one_lt_inv₀ (norm_pos_iff.2 (hT0 _ hrW)) |>.2 (mem_ball_zero_iff.1 (hTD hrW))
  -- injectivity
  refine ⟨Ψ, hd, ?_, hΨT, hval⟩
  intro z₁ hz₁ z₂ hz₂ heq
  have hv₁ := hval z₁ hz₁
  have hv₂ := hval z₂ hz₂
  rcases lt_trichotomy ‖z₁‖ 1 with a1 | a1 | a1 <;> rcases lt_trichotomy ‖z₂‖ 1 with a2 | a2 | a2
  · exact hTi (hWin z₁ hz₁ a1) (hWin z₂ hz₂ a2) (by
      rw [← hΨT ⟨mem_ball_zero_iff.2 a1, hz₁⟩, ← hΨT ⟨mem_ball_zero_iff.2 a2, hz₂⟩]; exact heq)
  · have := hv₁.1 a1; rw [heq, hv₂.2.1 a2] at this; exact absurd this (lt_irrefl _)
  · have := hv₁.1 a1; rw [heq] at this; linarith [hv₂.2.2 a2]
  · have := hv₂.1 a2; rw [← heq, hv₁.2.1 a1] at this; exact absurd this (lt_irrefl _)
  · -- two circle points: the open mapping theorem
    by_contra hne
    have hnc : ∀ z ∈ V α β δ, ‖z‖ = 1 → 𝓝 (Ψ z) ≤ map Ψ (𝓝 z) := by
      intro z hz hz1
      have ha : AnalyticAt ℂ Ψ z := Complex.analyticAt_iff_eventually_differentiableAt.2
        (eventually_of_mem ((isOpen_V α β δ).mem_nhds hz) hdiff)
      rcases ha.eventually_constant_or_nhds_le_map_nhds with h | h
      · exfalso
        -- two distinct inner points near `z` with the same value
        obtain ⟨r, hr, hrs⟩ := Metric.eventually_nhds_iff_ball.1
          (h.and ((isOpen_V α β δ).mem_nhds hz))
        set r' := min r 1 with hr'
        have hr'0 : 0 < r' := lt_min hr (by norm_num)
        have hp : ∀ s : ℝ, 0 < s → s < r' → ((1 - s : ℝ) : ℂ) * z ∈ ball z r ∧
            ‖((1 - s : ℝ) : ℂ) * z‖ < 1 := by
          intro s hs hsr
          have hs1 : s < 1 := hsr.trans_le (min_le_right _ _)
          have hn : ‖((1 - s : ℝ) : ℂ) * z‖ = 1 - s := by
            rw [norm_mul, hz1, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
          refine ⟨?_, by rw [hn]; linarith⟩
          rw [mem_ball, dist_eq_norm]
          have : ((1 - s : ℝ) : ℂ) * z - z = -((s : ℂ) * z) := by push_cast; ring
          rw [this, norm_neg, norm_mul, hz1, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hs]
          exact hsr.trans_le (min_le_left _ _)
        obtain ⟨h1, h1'⟩ := hp (r' / 3) (by positivity) (by linarith)
        obtain ⟨h2, h2'⟩ := hp (r' / 2) (by positivity) (by linarith)
        have hW1 := hWin _ (hrs _ h1).2 h1'
        have hW2 := hWin _ (hrs _ h2).2 h2'
        have he : T (((1 - r' / 3 : ℝ) : ℂ) * z) = T (((1 - r' / 2 : ℝ) : ℂ) * z) := by
          rw [← hΨT ⟨hW1.1, (hrs _ h1).2⟩, ← hΨT ⟨hW2.1, (hrs _ h2).2⟩, (hrs _ h1).1, (hrs _ h2).1]
        have := hTi hW1 hW2 he
        have hz0 : z ≠ 0 := by rintro rfl; simp at hz1
        have := Complex.ofReal_injective (mul_right_cancel₀ hz0 this)
        linarith
      · exact h
    set ω := Ψ z₁ with hω
    have hω1 : ‖ω‖ = 1 := hv₁.2.1 a1
    set r := dist z₁ z₂ / 2 with hr
    have hr0 : 0 < r := half_pos (dist_pos.2 hne)
    have hm₁ : Ψ '' (ball z₁ r ∩ V α β δ) ∈ 𝓝 ω :=
      hnc z₁ hz₁ a1 (image_mem_map (inter_mem (ball_mem_nhds _ hr0) ((isOpen_V α β δ).mem_nhds hz₁)))
    have hm₂ : Ψ '' (ball z₂ r ∩ V α β δ) ∈ 𝓝 (Ψ z₂) :=
      hnc z₂ hz₂ a2 (image_mem_map (inter_mem (ball_mem_nhds _ hr0)
        ((isOpen_V α β δ).mem_nhds hz₂)))
    rw [← heq] at hm₂
    -- an inner value near `ω`
    obtain ⟨ρ, hρ, hρs⟩ := Metric.mem_nhds_iff.1 (inter_mem hm₁ hm₂)
    set s := min (ρ / 2) (1 / 2) with hs
    have hs0 : 0 < s := lt_min (half_pos hρ) (by norm_num)
    have hu : ((1 - s : ℝ) : ℂ) * ω ∈ ball ω ρ := by
      rw [mem_ball, dist_eq_norm]
      have : ((1 - s : ℝ) : ℂ) * ω - ω = -((s : ℂ) * ω) := by push_cast; ring
      rw [this, norm_neg, norm_mul, hω1, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hs0]
      linarith [min_le_left (ρ / 2) (1 / 2)]
    have hun : ‖((1 - s : ℝ) : ℂ) * ω‖ < 1 := by
      rw [norm_mul, hω1, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith [min_le_right (ρ / 2) (1 / 2)])]
      linarith
    obtain ⟨⟨x₁, hx₁, hx₁e⟩, ⟨x₂, hx₂, hx₂e⟩⟩ := hρs hu
    have hin : ∀ x ∈ V α β δ, ‖Ψ x‖ < 1 → ‖x‖ < 1 := by
      intro x hx hlt
      rcases lt_trichotomy ‖x‖ 1 with h | h | h
      · exact h
      · rw [(hval x hx).2.1 h] at hlt; exact absurd hlt (lt_irrefl _)
      · linarith [(hval x hx).2.2 h]
    have h1 := hin x₁ hx₁.2 (by rw [hx₁e]; exact hun)
    have h2 := hin x₂ hx₂.2 (by rw [hx₂e]; exact hun)
    have hx : x₁ = x₂ := hTi (hWin x₁ hx₁.2 h1) (hWin x₂ hx₂.2 h2) (by
      rw [← hΨT ⟨mem_ball_zero_iff.2 h1, hx₁.2⟩, ← hΨT ⟨mem_ball_zero_iff.2 h2, hx₂.2⟩, hx₁e, hx₂e])
    have := dist_triangle_right z₁ z₂ x₁
    have hx₁' := mem_ball.1 hx₁.1
    have hx₂' := mem_ball.1 hx₂.1
    rw [← hx] at hx₂'
    have : dist z₁ z₂ = 2 * r := by rw [hr]; ring
    rw [dist_comm] at hx₁' hx₂'
    linarith
  · have := hv₁.2.1 a1; rw [heq] at this; linarith [hv₂.2.2 a2]
  · have := hv₂.1 a2; rw [← heq] at this; linarith [hv₁.2.2 a1]
  · have := hv₂.2.1 a2; rw [← heq] at this; linarith [hv₁.2.2 a1]
  · have hr1 := hWout z₁ hz₁ a1
    have hr2 := hWout z₂ hz₂ a2
    have h' : T (rf z₁) = T (rf z₂) := by
      have := heq; rw [hΨout z₁ a1, hΨout z₂ a2] at this
      have := congrArg rf this; rwa [rf_rf, rf_rf] at this
    have := congrArg rf (hTi hr1 hr2 h')
    rwa [rf_rf, rf_rf] at this

/-- **Univalence across a collar** (Schwarz reflection in the circle). -/
theorem collar : ∃ Ψ : ℂ → ℂ, DifferentiableOn ℂ Ψ (V α β δ) ∧ InjOn Ψ (V α β δ) ∧
    EqOn Ψ T (D ∩ V α β δ) := by
  obtain ⟨Ψ, hd, hi, he, -⟩ := collar_with_norm hδ hTd hTD hTi hT0 hlim
  exact ⟨Ψ, hd, hi, he⟩

end Collar

/-! ### Koebe distortion: chords against derivatives -/

section Chord

open QuantumZipper.CA.Koebe

/-- The number of discs in the chain along an arc of length at most `2π`. -/
noncomputable def kN (δ : ℝ) : ℕ := ⌈4 * π / δ⌉₊

/-- The constant of `chord_comparable`. -/
noncomputable def Kc (δ : ℝ) : ℝ :=
  (8 * koebeGrowthConst) ^ kN δ * (2 * π + 1 / (koebeCovConst * δ))

theorem Kc_pos {δ : ℝ} (hδ : 0 < δ) : 0 < Kc δ := by
  have := koebeGrowthConst_pos
  have := koebeCovConst_pos
  unfold Kc; positivity

/-- **Chords against derivatives** along an arc with a univalent collar. -/
theorem chord_comparable {f : ℂ → ℂ} {U : Set ℂ} (hd : DifferentiableOn ℂ f U) (hinj : InjOn f U)
    {α β δ : ℝ} (hδ : 0 < δ) (hU : ∀ θ ∈ Icc α β, ball (cis θ) δ ⊆ U) (hab : α ≤ β)
    (h2π : β - α ≤ 2 * π) (hsep : δ ≤ ‖cis β - cis α‖) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Icc α β) :
    ‖f (cis β) - f (cis α)‖ ≤ Kc δ * ‖deriv f (cis θ₀)‖ ∧
      ‖deriv f (cis θ₀)‖ ≤ Kc δ * ‖f (cis β) - f (cis α)‖ := by
  have hg := koebeGrowthConst_pos
  have hc := koebeCovConst_pos
  set k := kN δ with hkdef
  have hk : β - α ≤ k * (δ / 2) := by
    have h1 : 4 * π / δ ≤ k := Nat.le_ceil _
    have h2 : 2 * π = 4 * π / δ * (δ / 2) := by field_simp; ring
    calc β - α ≤ 2 * π := h2π
      _ = 4 * π / δ * (δ / 2) := h2
      _ ≤ k * (δ / 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
  have hP : 0 ≤ (8 * koebeGrowthConst) ^ k := by positivity
  set d := ‖deriv f (cis θ₀)‖ with hd0
  set ch := ‖f (cis β) - f (cis α)‖ with hch
  have hα : α ∈ Icc α β := ⟨le_rfl, hab⟩
  have hβ : β ∈ Icc α β := ⟨hab, le_rfl⟩
  constructor
  · have h := chord_le hd hinj hδ hU k hab hθ₀ hk
    have hd' : 0 ≤ d := norm_nonneg _
    calc ch ≤ (8 * koebeGrowthConst) ^ k * d * (β - α) := h
      _ ≤ (8 * koebeGrowthConst) ^ k * d * (2 * π) :=
          mul_le_mul_of_nonneg_left h2π (mul_nonneg hP hd')
      _ ≤ (8 * koebeGrowthConst) ^ k * (2 * π + 1 / (koebeCovConst * δ)) * d := by
          have : 0 ≤ 1 / (koebeCovConst * δ) := by positivity
          nlinarith [mul_nonneg hP hd', mul_nonneg (mul_nonneg hP hd') this]
      _ = Kc δ * d := by rw [Kc, ← hkdef]
  · have h1 := le_dist_image hd hinj hδ (hU α hα) (hU β hβ (mem_ball_self hδ))
      (by rw [dist_eq_norm]; exact hsep)
    have h2 := deriv_arc hd hinj hδ hU k hα hθ₀ (by
      rw [abs_of_nonneg (by linarith [hθ₀.1])]; linarith [hθ₀.2])
    have hcδ : 0 < koebeCovConst * δ := mul_pos hc hδ
    have h3 : ‖deriv f (cis α)‖ ≤ 1 / (koebeCovConst * δ) * ch := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hcδ]; linarith
    calc d ≤ (8 * koebeGrowthConst) ^ k * ‖deriv f (cis α)‖ := h2
      _ ≤ (8 * koebeGrowthConst) ^ k * (1 / (koebeCovConst * δ) * ch) :=
          mul_le_mul_of_nonneg_left h3 hP
      _ ≤ Kc δ * ch := by
          rw [Kc, ← hkdef]
          have : 0 ≤ ch := norm_nonneg _
          have : 0 ≤ 2 * π := by positivity
          nlinarith [mul_nonneg hP this, mul_nonneg (mul_nonneg hP this) (norm_nonneg (f (cis β) - f (cis α)))]

end Chord

/-! ### Derivatives at a circle point -/

theorem deriv_eq_of_eqOn {ζ : ℂ} (hζn : ‖ζ‖ = 1) {δ : ℝ} (hδ : 0 < δ) {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f ζ) (hg : AnalyticAt ℂ g ζ) (h : EqOn f g (D ∩ ball ζ δ)) :
    deriv f ζ = deriv g ζ := by
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζn
  have hpath : Tendsto (fun r : ℝ => (r : ℂ) * ζ) (𝓝[<] 1) (𝓝[≠] ζ) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun r : ℝ => (r : ℂ) * ζ) (𝓝 1) (𝓝 ((1 : ℝ) * ζ)) :=
        ((Complex.continuous_ofReal.tendsto 1).mul_const ζ)
      rw [Complex.ofReal_one, one_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      intro h
      have h' : ((r : ℂ) - 1) * ζ = 0 := by rw [sub_mul, one_mul]; exact sub_eq_zero.2 h
      rcases mul_eq_zero.1 h' with h'' | h''
      · have : (r : ℂ) = ((1 : ℝ) : ℂ) := by rw [Complex.ofReal_one]; exact sub_eq_zero.1 h''
        exact (ne_of_lt (mem_Iio.1 hr)) (Complex.ofReal_injective this)
      · exact hζ0 h''
  have hin : ∀ᶠ r : ℝ in 𝓝[<] 1, (r : ℂ) * ζ ∈ D ∩ ball ζ δ := by
    filter_upwards [Ioo_mem_nhdsLT (show max 0 (1 - δ) < 1 by
      rcases le_total 0 (1 - δ) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; norm_num)] with r hr
    have hr0 : 0 < r := (le_max_left _ _).trans_lt hr.1
    have hrδ : 1 - δ < r := (le_max_right _ _).trans_lt hr.1
    have hnorm : ‖(r : ℂ) * ζ‖ = r := by
      rw [norm_mul, hζn, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    refine ⟨mem_ball_zero_iff.2 (by rw [hnorm]; exact hr.2), ?_⟩
    rw [mem_ball, dist_eq_norm]
    have : (r : ℂ) * ζ - ζ = -(((1 - r : ℝ) : ℂ) * ζ) := by push_cast; ring
    rw [this, norm_neg, norm_mul, hζn, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith [hr.2])]
    linarith
  have heq : f =ᶠ[𝓝 ζ] g := by
    rcases hf.eventually_eq_or_eventually_ne hg with h' | h'
    · exact h'
    · exfalso
      obtain ⟨r, hr1, hr2⟩ := ((hpath.eventually h').and hin).exists
      exact hr1 (h hr2)
  exact heq.deriv_eq

theorem ball_subset_V_add {α β r r' : ℝ} {z : ℂ} (hz : z ∈ V α β r) :
    ball z r' ⊆ V α β (r + r') := by
  obtain ⟨θ, hθ, hzθ⟩ := mem_iUnion₂.1 hz
  refine fun w hw => mem_iUnion₂.2 ⟨θ, hθ, ?_⟩
  rw [mem_ball] at *
  linarith [dist_triangle w z (cis θ)]

end IGBlueprint.Lib.N74_1Collar
