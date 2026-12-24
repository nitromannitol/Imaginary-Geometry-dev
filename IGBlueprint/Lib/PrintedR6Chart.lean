import InteractingSLE.Spec.Supplement.R6RefPhase
import InteractingSLE.Spec.Analysis.SchwarzHarmonic
import InteractingSLE.Frozen.Spec.IsActiveChart
import InteractingSLE.Frozen.Spec.unboundedPart

/-!
# Two lines from the real axis: the chart of the free component extends across the real line

A conformal chart of the unbounded component of `ℍ \ K` onto `ℍ` which has a limit at a boundary
point off the compact set `K` extends to a neighbourhood of that point, injective, continuous and
open there: holomorphically in the interior, and by Schwarz reflection at a real point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped ComplexConjugate

namespace IGBlueprint.Lib.PrintedR6

open InteractingSLE QuantumZipper
open QuantumZipper.CA (schwarzReflect)

theorem isOpen_unboundedPart {U : Set ℂ} (hU : IsOpen U) : IsOpen (unboundedPart U) := by
  refine isOpen_iff_mem_nhds.2 fun z hz => ?_
  refine mem_of_superset (hU.connectedComponentIn.mem_nhds (mem_connectedComponentIn hz.1))
    fun w hw => ?_
  refine ⟨connectedComponentIn_subset _ _ hw, ?_⟩
  rw [← connectedComponentIn_eq hw]
  exact hz.2

/-- An injective holomorphic function on an open set is open at its points. -/
theorem nhds_le_map_of_injOn {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (hi : InjOn g U) {z : ℂ} (hz : z ∈ U) :
    𝓝 (g z) ≤ map g (𝓝 z) := by
  refine ((hg.analyticOnNhd hU) z hz).eventually_constant_or_nhds_le_map_nhds.resolve_left
    fun hc => ?_
  have h1 : ∀ᶠ w in 𝓝[≠] z, g w = g z ∧ w ∈ U ∧ w ≠ z := by
    filter_upwards [nhdsWithin_le_nhds hc, nhdsWithin_le_nhds (hU.mem_nhds hz),
      self_mem_nhdsWithin] with w a b c using ⟨a, b, c⟩
  obtain ⟨w, hw, hwU, hne⟩ := h1.exists
  exact hne (hi hwU hz hw)

private theorem mem_closure_halfDisc {x w : ℂ} {r : ℝ} (hw : w ∈ ball x r) (h0 : 0 ≤ w.im) :
    w ∈ closure (H ∩ ball x r) := by
  have hc : Tendsto (fun t : ℝ => w + t * I) (𝓝[>] 0) (𝓝 w) := by
    have h : Continuous fun t : ℝ => w + t * I := by fun_prop
    have := h.tendsto 0
    simp only [ofReal_zero, zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hc ?_
  filter_upwards [hc.eventually (isOpen_ball.mem_nhds hw), self_mem_nhdsWithin] with t ht htp
  refine ⟨?_, ht⟩
  have h : (0 : ℝ) < t := htp
  show 0 < (w + t * I).im
  simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
  linarith

theorem chart_extension {K : Set ℂ} (hK : IsCompact K) {Ω : Set ℂ} (hΩ : Ω = unboundedPart (H \ K))
    {p : ℂ} {φ : ℂ → ℂ} (hφ : IsActiveChart Ω p φ) {z : ℂ} (hz0 : 0 ≤ z.im) (hzK : z ∉ K)
    (hzΩ : z ∈ closure Ω) {y : ℂ} (hy : Tendsto φ (𝓝[Ω] z) (𝓝 y)) :
    ∃ (O : Set ℂ) (h : ℂ → ℂ), IsOpen O ∧ z ∈ O ∧ ContinuousOn h O ∧ InjOn h O ∧
      𝓝 (h z) ≤ map h (𝓝 z) ∧
      ∀ w ∈ O, 0 ≤ w.im → ∀ y, Tendsto φ (𝓝[Ω] w) (𝓝 y) → h w = y := by
  obtain ⟨hbij, hdiff, -, -⟩ := hφ
  have hHo : IsOpen H := isOpen_lt continuous_const continuous_im
  have hHKo : IsOpen (H \ K) := hHo.sdiff hK.isClosed
  have hΩo : IsOpen Ω := hΩ ▸ isOpen_unboundedPart hHKo
  have hΩH : Ω ⊆ H := fun w hw => (hΩ ▸ hw : w ∈ unboundedPart (H \ K)).1.1
  -- a disc about `z` whose upper part lies in the component
  have hsubΩ : ∀ r : ℝ, 0 < r → ball z r ⊆ Kᶜ → H ∩ ball z r ⊆ Ω := by
    intro r hr hrK
    have hpre : IsPreconnected (H ∩ ball z r) :=
      ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected
    have hsub : H ∩ ball z r ⊆ H \ K := fun w hw => ⟨hw.1, hrK hw.2⟩
    obtain ⟨w₀, hw₀b, hw₀⟩ := mem_closure_iff_nhds.1 hzΩ _ (ball_mem_nhds z hr)
    have hw₀' : w₀ ∈ H ∩ ball z r := ⟨hΩH hw₀, hw₀b⟩
    have h1 := hpre.subset_connectedComponentIn hw₀' hsub
    rw [hΩ] at hw₀ ⊢
    intro w hw
    refine ⟨hsub hw, ?_⟩
    rw [← connectedComponentIn_eq (h1 hw)]
    exact hw₀.2
  obtain ⟨r, hr, hrK⟩ : ∃ r > 0, ball z r ⊆ Kᶜ :=
    Metric.isOpen_iff.1 hK.isClosed.isOpen_compl z hzK
  have hne : ∀ (r' : ℝ) (w : ℂ), w ∈ ball z r' → 0 ≤ w.im → H ∩ ball z r' ⊆ Ω →
      (𝓝[H ∩ ball z r'] w).NeBot := fun r' w hw h0 _ =>
    mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_halfDisc hw h0)
  have hlast : ∀ (r' : ℝ) (h : ℂ → ℂ), H ∩ ball z r' ⊆ Ω → ContinuousOn h (ball z r') →
      EqOn h φ (H ∩ ball z r') → ∀ w ∈ ball z r', 0 ≤ w.im → ∀ y,
        Tendsto φ (𝓝[Ω] w) (𝓝 y) → h w = y := by
    intro r' h hsub hc heq w hw h0 v hv
    have := hne r' w hw h0 hsub
    have h1 : Tendsto h (𝓝[H ∩ ball z r'] w) (𝓝 (h w)) :=
      (hc.continuousAt (isOpen_ball.mem_nhds hw)).tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto h (𝓝[H ∩ ball z r'] w) (𝓝 v) :=
      (hv.mono_left (nhdsWithin_mono _ hsub)).congr'
        (eventually_nhdsWithin_of_forall fun u hu => (heq hu).symm)
    exact tendsto_nhds_unique h1 h2
  rcases hz0.lt_or_eq with hzpos | hzreal
  · set r' := min r z.im with hr'def
    have hr' : 0 < r' := lt_min hr hzpos
    have hbH : ball z r' ⊆ H := by
      intro w hw
      have h1 : |w.im - z.im| < z.im := by
        rw [← sub_im]
        exact (abs_im_le_norm _).trans_lt
          ((mem_ball_iff_norm.1 hw).trans_le (min_le_right _ _))
      show 0 < w.im
      linarith [(abs_lt.1 h1).1]
    have hsub := hsubΩ r' hr' ((ball_subset_ball (min_le_left _ _)).trans hrK)
    have hbΩ : ball z r' ⊆ Ω := fun w hw => hsub ⟨hbH hw, hw⟩
    refine ⟨ball z r', φ, isOpen_ball, mem_ball_self hr', hdiff.continuousOn.mono hbΩ,
      hbij.injOn.mono hbΩ,
      nhds_le_map_of_injOn isOpen_ball (hdiff.mono hbΩ) (hbij.injOn.mono hbΩ) (mem_ball_self hr'),
      hlast r' φ hsub (hdiff.continuousOn.mono hbΩ) fun _ _ => rfl⟩
  have hzx : (z.re : ℂ) = z := Complex.ext (by simp) (by simpa using hzreal)
  -- the chart is bounded near `z`
  obtain ⟨r₁, hr₁, hr₁r, hbd⟩ : ∃ r₁ > 0, r₁ ≤ r ∧ ∀ w ∈ H ∩ ball z r₁, ‖φ w‖ ≤ ‖y‖ + 1 := by
    have h1 : ∀ᶠ w in 𝓝[Ω] z, ‖φ w‖ < ‖y‖ + 1 := hy.norm.eventually_lt_const (lt_add_one _)
    obtain ⟨d, hd, hdS⟩ := Metric.mem_nhdsWithin_iff.1 h1
    refine ⟨min d r, lt_min hd hr, min_le_right _ _, fun w hw => le_of_lt ?_⟩
    have hsub := hsubΩ (min d r) (lt_min hd hr)
      ((ball_subset_ball (min_le_right _ _)).trans hrK)
    exact hdS ⟨ball_subset_ball (min_le_left _ _) hw.2, hsub hw⟩
  have hsub := hsubΩ r₁ hr₁ ((ball_subset_ball hr₁r).trans hrK)
  set D := H ∩ ball z r₁ with hD
  have hDo : IsOpen D := hHo.inter isOpen_ball
  have hDpre : IsPreconnected D :=
    ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected
  have hDφ : DifferentiableOn ℂ φ D := hdiff.mono hsub
  -- the imaginary part of the chart vanishes at the real points of the disc
  have hlim : ∀ x : ℝ, (x : ℂ) ∈ ball z r₁ →
      Tendsto (fun w => (φ w).im) (𝓝[ball z r₁ ∩ H] (x : ℂ)) (𝓝 0) := by
    intro x hx
    rw [inter_comm]
    refine tendsto_iff_ultrafilter _ _ _ |>.2 fun U hU => ?_
    have hUD : ∀ᶠ w in (U : Filter ℂ), w ∈ D := hU self_mem_nhdsWithin
    have hUx : (U : Filter ℂ) ≤ 𝓝 (x : ℂ) := hU.trans nhdsWithin_le_nhds
    have hmem : ((U.map φ : Ultrafilter ℂ) : Filter ℂ) ≤ 𝓟 (closedBall 0 (‖y‖ + 1)) := by
      rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
      filter_upwards [hUD] with w hw
      exact mem_closedBall_zero_iff.2 (hbd w hw)
    obtain ⟨v, -, hv⟩ := (isCompact_closedBall (0 : ℂ) (‖y‖ + 1)).ultrafilter_le_nhds _ hmem
    have hvt : Tendsto φ U (𝓝 v) := hv
    have hvim : Tendsto (fun w => (φ w).im) U (𝓝 v.im) := (continuous_im.tendsto v).comp hvt
    have hv0 : 0 ≤ v.im := ge_of_tendsto hvim (by
      filter_upwards [hUD] with w hw
      exact le_of_lt (hbij.mapsTo (hsub hw)))
    rcases hv0.lt_or_eq with hpos | hzero
    swap
    · rwa [← hzero] at hvim
    exfalso
    obtain ⟨u, hu, huv⟩ := hbij.surjOn (show v ∈ H from hpos)
    have huim : 0 < u.im := hΩH hu
    set N := Ω ∩ ball u (u.im / 2) with hN
    have hNo : IsOpen N := hΩo.inter isOpen_ball
    have huN : u ∈ N := ⟨hu, mem_ball_self (half_pos huim)⟩
    have h1 : φ '' N ∈ 𝓝 v := by
      rw [← huv]
      refine nhds_le_map_of_injOn hNo (hdiff.mono inter_subset_left)
        (hbij.injOn.mono inter_subset_left) huN ?_
      exact mem_map.2 (mem_of_superset (hNo.mem_nhds huN) (subset_preimage_image _ _))
    have h2 : ∀ᶠ w in (U : Filter ℂ), w ∈ ball u (u.im / 2) := by
      filter_upwards [hvt.eventually h1, hUD] with w ⟨w', hw', he⟩ hw
      rw [← hbij.injOn hw'.1 (hsub hw) he]; exact hw'.2
    have h3 : (x : ℂ) ∈ closedBall u (u.im / 2) := by
      refine isClosed_closedBall.mem_of_tendsto (f := id) (b := (U : Filter ℂ)) hUx ?_
      filter_upwards [h2] with w hw using ball_subset_closedBall hw
    have h4 : |(x : ℂ).im - u.im| ≤ u.im / 2 := by
      rw [← sub_im]
      exact (abs_im_le_norm _).trans (by rwa [mem_closedBall, dist_eq_norm] at h3)
    rw [ofReal_im, zero_sub, abs_neg, abs_of_pos huim] at h4
    linarith
  -- reflect the imaginary part
  have hconj : ∀ w ∈ ball z r₁, conj w ∈ ball z r₁ := by
    intro w hw
    have := QuantumZipper.CA.conj_mem_ball_ofReal (x := z.re) (r := r₁) (z := w) (by rwa [hzx])
    rwa [hzx] at this
  have hharm : InnerProductSpace.HarmonicOnNhd (fun w => (φ w).im) (ball z r₁ ∩ H) := by
    intro w hw
    exact (hDφ.analyticOnNhd hDo w ⟨hw.2, hw.1⟩).harmonicAt_im
  have hodd := InteractingSLE.Analysis.SchwarzHarmonic.harmonicOnNhd_oddExtension
    (u := fun w => (φ w).im) isOpen_ball hconj hharm hlim
  obtain ⟨g, hg, hgre⟩ := hodd.exists_analyticOnNhd_ball_re_eq
  set G : ℂ → ℂ := fun w => I * g w with hGdef
  have hGim : ∀ w ∈ ball z r₁,
      (G w).im = InteractingSLE.Analysis.SchwarzHarmonic.oddExtension (fun w => (φ w).im) w := by
    intro w hw
    rw [← hgre hw]
    simp [hGdef, mul_im]
  have hGa : AnalyticOnNhd ℂ G (ball z r₁) := fun w hw => analyticAt_const.mul (hg w hw)
  have hDne : D.Nonempty := by
    refine ⟨z + (r₁ / 2 : ℝ) * I, ?_, ?_⟩
    · show 0 < (z + (r₁ / 2 : ℝ) * I).im
      rw [add_im, ← hzreal]
      simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero, zero_add]
      exact half_pos hr₁
    · rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real,
        Real.norm_of_nonneg (half_pos hr₁).le]
      exact half_lt_self hr₁
  obtain ⟨c, hc⟩ : ∃ c : ℂ, ∀ w ∈ D, G w - φ w = c := by
    have ha : AnalyticOnNhd ℂ (fun w => G w - φ w) D := fun w hw =>
      (hGa w hw.2).sub (hDφ.analyticOnNhd hDo w hw)
    rcases ha.is_constant_or_isOpen hDpre with h | h
    · exact h
    exfalso
    have ho := h D Subset.rfl hDo
    have hreal : ∀ v ∈ (fun w => G w - φ w) '' D, v.im = 0 := by
      rintro _ ⟨w, hw, rfl⟩
      rw [sub_im, hGim w hw.2,
        InteractingSLE.Analysis.SchwarzHarmonic.oddExtension_of_pos (show 0 < w.im from hw.1),
        sub_self]
    obtain ⟨v, hv⟩ := hDne.image (fun w => G w - φ w)
    obtain ⟨e, he, heS⟩ := Metric.isOpen_iff.1 ho v hv
    have h1 : v + (e / 2 : ℝ) * I ∈ ball v e := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real,
        Real.norm_of_nonneg (half_pos he).le]
      exact half_lt_self he
    have h2 := hreal _ (heS h1)
    rw [add_im, hreal v hv] at h2
    simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero,
      zero_add] at h2
    linarith
  have hcim : c.im = 0 := by
    obtain ⟨w, hw⟩ := hDne
    rw [← hc w hw, sub_im, hGim w hw.2,
      InteractingSLE.Analysis.SchwarzHarmonic.oddExtension_of_pos (show 0 < w.im from hw.1),
      sub_self]
  set h₀ : ℂ → ℂ := fun w => G w - c with hh₀
  have heq₀ : EqOn h₀ φ D := fun w hw => by
    simp only [hh₀, ← hc w hw, sub_sub_cancel]
  have hR : InteractingSLE.R16.IsRealBoundaryConformal h₀ z.re r₁ := by
    unfold InteractingSLE.R16.IsRealBoundaryConformal
    rw [hzx]
    have hh₀d : DifferentiableOn ℂ h₀ (ball z r₁) :=
      hGa.differentiableOn.sub (differentiableOn_const c)
    refine ⟨hh₀d.mono inter_subset_right, hh₀d.continuousOn.mono inter_subset_right,
      fun w hw h0 => ?_, fun w hw => ?_, fun a ha b hb hab => ?_⟩
    · simp only [hh₀, sub_im, hcim, sub_zero, hGim w hw,
        InteractingSLE.Analysis.SchwarzHarmonic.oddExtension_of_im_eq_zero h0]
    · rw [heq₀ hw]; exact hbij.mapsTo (hsub hw)
    · rw [heq₀ ha, heq₀ hb] at hab
      exact hbij.injOn (hsub ha) (hsub hb) hab
  have hd := hR.differentiableOn_schwarzReflect
  have hi := hR.injOn_schwarzReflect
  rw [hzx] at hd hi
  refine ⟨ball z r₁, schwarzReflect h₀, isOpen_ball, mem_ball_self hr₁, hd.continuousOn, hi,
    nhds_le_map_of_injOn isOpen_ball hd hi (mem_ball_self hr₁),
    hlast r₁ _ hsub hd.continuousOn fun w hw => ?_⟩
  have h0 : 0 ≤ w.im := le_of_lt hw.1
  simp only [schwarzReflect, h0, ↓reduceIte]
  exact heq₀ hw

end IGBlueprint.Lib.PrintedR6
