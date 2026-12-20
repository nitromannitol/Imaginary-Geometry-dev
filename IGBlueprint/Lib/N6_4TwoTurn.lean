import IGBlueprint.Lib.N6_4TwoChart
import IGBlueprint.Lib.N6_4Turn
import InteractingSLE.Spec.Sec6.DrivingArgLift
import QuantumZipper.Proofs.Complex.BasicsReflection

/-! Node 6.4, interior tips. **The interior two-chart turn lemma.** For
two-chart comparison data with a live anchor, the comparison chart
`ψ = g₂ ∘ f ∘ g₁⁻¹` has real boundary values along the whole comparison
interval: its composition with the second inverse boundary extension is the
chart read along the first landings, which lie on the common trace or at
live real points of the chart's real set, so the Loewner fibre condition
gives real limits. Reflection makes every interval point regular. The
continued argument `μ = −ℓ₁ + a ∘ g₁⁻¹ + ℓ₂ ∘ ψ` of `ψ'` tends to zero at
the anchor image, since both Loewner logarithm terms vanish at live real
points and the chart argument vanishes on the real set, so it tends to zero
at the tip as well. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open QuantumZipper (H Hbar fwdMap fwdMapInv fwdHull IsForwardSol logDerivFwd)

namespace IGBlueprint.Lib.N6_4

open InteractingSLE IGBlueprint IGBlueprint.Lib.N4_5X

/-- The derivative of the centered inverse Loewner map. -/
theorem hasDerivAt_fwdMapInv' {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {t : ℝ}
    (ht : 0 ≤ t) {ζ : ℂ} (hζ : ζ ∈ QuantumZipper.H) :
    HasDerivAt (fwdMapInv W t) (Complex.exp (-logDerivFwd W t (fwdMapInv W t ζ))) ζ := by
  have hp : fwdMapInv W t ζ ∈ QuantumZipper.H \ fwdHull W t := by
    rw [← QuantumZipper.RS.image_fwdMapInv_H hW hW0 ht]
    exact mem_image_of_mem _ hζ
  have hF := QuantumZipper.FwdHolo.hasDerivAt_fwdMap hW ht hp
  have hG := ((QuantumZipper.RS.differentiableOn_fwdMapInv hW hW0 ht).differentiableAt
    (QuantumZipper.isOpen_H.mem_nhds hζ)).hasDerivAt
  have hc := hF.comp ζ hG
  have hid : (fwdMap W t ∘ fwdMapInv W t) =ᶠ[𝓝 ζ] id := by
    filter_upwards [QuantumZipper.isOpen_H.mem_nhds hζ] with w hw
    exact QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 ht hw
  have h1 : Complex.exp (logDerivFwd W t (fwdMapInv W t ζ)) * deriv (fwdMapInv W t) ζ = 1 :=
    (hc.congr_of_eventuallyEq hid.symm).unique (hasDerivAt_id ζ)
  have h2 : deriv (fwdMapInv W t) ζ = Complex.exp (-logDerivFwd W t (fwdMapInv W t ζ)) := by
    rw [Complex.exp_neg]
    exact eq_inv_of_mul_eq_one_right h1
  rw [← h2]
  exact hG

namespace TwoChart

variable (T : TwoChart)

/-- The comparison chart. -/
def ψ (ζ : ℂ) : ℂ := fwdMap T.W₂ T.q (T.f (fwdMapInv T.W₁ T.t ζ))

/-- The continued argument of its derivative. -/
def μ (ζ : ℂ) : ℝ :=
  -N37_3.logTerm T.W₁ T.t ζ + T.a (fwdMapInv T.W₁ T.t ζ) + N37_3.logTerm T.W₂ T.q (T.ψ ζ)

/-- Sets of the half plane on which the comparison chart is the live composite. -/
def Live (U : Set ℂ) : Prop :=
  U ⊆ QuantumZipper.H ∧ ∀ ζ ∈ U, fwdMapInv T.W₁ T.t ζ ∈ T.D ∧ T.f (fwdMapInv T.W₁ T.t ζ) ∈ QuantumZipper.H \ fwdHull T.W₂ T.q

variable {T}

theorem Live.diff {U : Set ℂ} (hL : T.Live U) : DifferentiableOn ℂ T.ψ U := by
  have h1 : DifferentiableOn ℂ (fwdMapInv T.W₁ T.t) U :=
    (QuantumZipper.RS.differentiableOn_fwdMapInv T.hW₁ T.hW₁0 T.ht.le).mono hL.1
  have h2 : DifferentiableOn ℂ (T.f ∘ fwdMapInv T.W₁ T.t) U :=
    T.diff.comp h1 fun ζ hζ => (hL.2 ζ hζ).1
  exact (QuantumZipper.FwdHolo.differentiableOn_fwdMap T.hW₂ T.hq).comp h2
    fun ζ hζ => (hL.2 ζ hζ).2

theorem Live.maps {U : Set ℂ} (hL : T.Live U) : MapsTo T.ψ U QuantumZipper.H := fun ζ hζ =>
  QuantumZipper.FwdHolo.mapsTo_fwdMap T.hW₂ T.hq (hL.2 ζ hζ).2

theorem Live.inj {U : Set ℂ} (hL : T.Live U) : InjOn T.ψ U := by
  intro ζ₁ h₁ ζ₂ h₂ he
  have e1 := QuantumZipper.FwdHolo.injOn_fwdMap T.hW₂ T.hq (hL.2 ζ₁ h₁).2 (hL.2 ζ₂ h₂).2 he
  have e2 := T.inj (Or.inl (hL.2 ζ₁ h₁).1) (Or.inl (hL.2 ζ₂ h₂).1) e1
  exact QuantumZipper.RS.injOn_fwdMapInv T.hW₁ T.hW₁0 T.ht.le (hL.1 h₁) (hL.1 h₂) e2

theorem Live.fibre {U : Set ℂ} (hL : T.Live U) {ζ : ℂ} (hζ : ζ ∈ U) :
    extendFrom QuantumZipper.H (fwdMapInv T.W₂ T.q) (T.ψ ζ) = T.f (fwdMapInv T.W₁ T.t ζ) :=
  WangWu.extendFrom_fwdMap T.hW₂ T.hW₂0 T.hq (hL.2 ζ hζ).2

theorem Live.inv {U : Set ℂ} (hL : T.Live U) {ζ : ℂ} (hζ : ζ ∈ U) :
    fwdMapInv T.W₂ T.q (T.ψ ζ) = T.f (fwdMapInv T.W₁ T.t ζ) :=
  QuantumZipper.RS.fwdMapInv_fwdMap T.hW₂ T.hW₂0 T.hq (hL.2 ζ hζ).2

/-- **The continued argument is a lift of the comparison derivative.** -/
theorem Live.lift {U : Set ℂ} (hU : IsOpen U) (hL : T.Live U) : Lift U T.ψ T.μ := by
  have hP : ContinuousOn (fwdMapInv T.W₁ T.t) U :=
    ((QuantumZipper.RS.differentiableOn_fwdMapInv T.hW₁ T.hW₁0 T.ht.le).mono hL.1).continuousOn
  refine ⟨((((N37_3.continuousOn_logTerm T.hW₁ T.hW₁0 T.ht.le).mono hL.1).neg).add
    (T.lift.1.comp hP fun ζ hζ => (hL.2 ζ hζ).1)).add
    ((N37_3.continuousOn_logTerm T.hW₂ T.hW₂0 T.hq).comp hL.diff.continuousOn hL.maps), ?_⟩
  intro ζ hζ
  have hζQuantumZipper.H : ζ ∈ QuantumZipper.H := hL.1 hζ
  have hD := (hL.2 ζ hζ).1
  have hLive := (hL.2 ζ hζ).2
  have h1 := hasDerivAt_fwdMapInv' T.hW₁ T.hW₁0 T.ht.le hζQuantumZipper.H
  have h2 := (T.diff.differentiableAt (T.D_open.mem_nhds hD)).hasDerivAt
  have h3 := QuantumZipper.FwdHolo.hasDerivAt_fwdMap T.hW₂ T.hq hLive
  have hd := h3.comp ζ (h2.comp ζ h1)
  have a1 := argOf_exp (-logDerivFwd T.W₁ T.t (fwdMapInv T.W₁ T.t ζ))
  have a2 := argOf_mul (T.lift.2 _ hD) a1
  have a3 := argOf_mul (argOf_exp (logDerivFwd T.W₂ T.q (T.f (fwdMapInv T.W₁ T.t ζ)))) a2
  have hlog : N37_3.logTerm T.W₂ T.q (T.ψ ζ) =
      (logDerivFwd T.W₂ T.q (T.f (fwdMapInv T.W₁ T.t ζ))).im := by
    unfold N37_3.logTerm
    rw [hL.inv hζ]
  have hderiv : deriv T.ψ ζ = Complex.exp (logDerivFwd T.W₂ T.q (T.f (fwdMapInv T.W₁ T.t ζ))) *
      (deriv T.f (fwdMapInv T.W₁ T.t ζ) *
        Complex.exp (-logDerivFwd T.W₁ T.t (fwdMapInv T.W₁ T.t ζ))) := hd.deriv
  change ArgOf (-N37_3.logTerm T.W₁ T.t ζ + T.a (fwdMapInv T.W₁ T.t ζ) +
    N37_3.logTerm T.W₂ T.q (T.ψ ζ)) (deriv T.ψ ζ)
  rw [hlog, hderiv]
  have e : -N37_3.logTerm T.W₁ T.t ζ + T.a (fwdMapInv T.W₁ T.t ζ) +
      (logDerivFwd T.W₂ T.q (T.f (fwdMapInv T.W₁ T.t ζ))).im =
      (logDerivFwd T.W₂ T.q (T.f (fwdMapInv T.W₁ T.t ζ))).im +
        (T.a (fwdMapInv T.W₁ T.t ζ) + (-logDerivFwd T.W₁ T.t (fwdMapInv T.W₁ T.t ζ)).im) := by
    unfold N37_3.logTerm
    rw [Complex.neg_im]
    ring
  rw [e]
  exact a3

/-- The chart read along the first landing, as a limit. -/
theorem tendsto_chart {u : ℝ}
    (hp : extendFrom QuantumZipper.H (fwdMapInv T.W₁ T.t) (u : ℂ) ∈ T.D ∪ Complex.ofReal '' T.J)
    {δ : ℝ} (hδ : 0 < δ) (hL : T.Live (ball (u : ℂ) δ ∩ QuantumZipper.H)) :
    Tendsto (T.f ∘ fwdMapInv T.W₁ T.t) (𝓝[QuantumZipper.H] (u : ℂ))
      (𝓝 (T.f (extendFrom QuantumZipper.H (fwdMapInv T.W₁ T.t) (u : ℂ)))) := by
  have hlim := tendsto_bext T.hη₁ T.hW₁ T.hW₁0 T.ht.le (ofReal_mem_Hbar u)
  have hlim' : Tendsto (fwdMapInv T.W₁ T.t) (𝓝[QuantumZipper.H] (u : ℂ))
      (𝓝[T.D ∪ Complex.ofReal '' T.J] (extendFrom QuantumZipper.H (fwdMapInv T.W₁ T.t) (u : ℂ))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hlim, ?_⟩
    filter_upwards [Filter.inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hδ))
      self_mem_nhdsWithin] with ζ hζ
    exact Or.inl (hL.2 ζ hζ).1
  exact (T.cont _ hp).tendsto.comp hlim'

theorem halfBall_mem {u : ℝ} {δ : ℝ} (hδ : 0 < δ) : ball (u : ℂ) δ ∩ QuantumZipper.H ∈ 𝓝[QuantumZipper.H] (u : ℂ) :=
  Filter.inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hδ)) self_mem_nhdsWithin

/-- **Real boundary values of the comparison chart.** -/
theorem real_limit {u : ℝ}
    (hp : extendFrom QuantumZipper.H (fwdMapInv T.W₁ T.t) (u : ℂ) ∈ T.D ∪ Complex.ofReal '' T.J)
    {δ : ℝ} (hδ : 0 < δ) (hL : T.Live (ball (u : ℂ) δ ∩ QuantumZipper.H)) :
    ∃ x : ℝ, Tendsto T.ψ (𝓝[QuantumZipper.H] (u : ℂ)) (𝓝 (x : ℂ)) := by
  obtain ⟨hFd, hFc, hFi, hFR⟩ := T.hη₂.fiber_hyps T.hW₂ T.hW₂0 T.hq
  set p := extendFrom QuantumZipper.H (fwdMapInv T.W₁ T.t) (u : ℂ) with hpdef
  have hchart := tendsto_chart hp hδ hL
  -- the value is off the image of the open half plane
  have himg : extendFrom QuantumZipper.H (fwdMapInv T.W₂ T.q) '' QuantumZipper.H = QuantumZipper.H \ fwdHull T.W₂ T.q := by
    rw [← QuantumZipper.RS.image_fwdMapInv_H T.hW₂ T.hW₂0 T.hq]
    exact image_congr fun w hw => WangWu.extendFrom_fwdMapInv_eq T.hW₂ T.hW₂0 T.hq hw
  have hc : T.f p ∉ extendFrom QuantumZipper.H (fwdMapInv T.W₂ T.q) '' QuantumZipper.H := by
    rw [himg]
    rintro ⟨hfH, hfK⟩
    rcases hp with hpD | ⟨x, hx, hxe⟩
    · rcases landing_cases T.hη₁ T.hW₁ T.hW₁0 T.ht.le u with hT | ⟨him, -⟩
      · apply hfK
        rw [T.hη₂.2.2 T.q T.hq]
        refine mem_fillH_of_mem ?_ hfH
        rw [← T.trace_eq]
        exact mem_image_of_mem _ hT
      · have := T.D_sub hpD
        change 0 < p.im at this
        rw [hpdef, him] at this
        exact lt_irrefl _ this
    · have h0 := T.real x hx
      rw [hxe] at h0
      change 0 < (T.f p).im at hfH
      rw [h0] at hfH
      exact lt_irrefl _ hfH
  -- the fibre limit
  have hfib : Tendsto (extendFrom QuantumZipper.H (fwdMapInv T.W₂ T.q) ∘ T.ψ) (𝓝[QuantumZipper.H] (u : ℂ)) (𝓝 (T.f p)) := by
    refine hchart.congr' ?_
    filter_upwards [halfBall_mem hδ] with ζ hζ
    exact (hL.fibre hζ).symm
  -- local boundedness
  obtain ⟨C₂, hC₂⟩ := exists_norm_fwdMapInv_sub_le T.hW₂ T.hW₂0 T.hq
  have hbd : ∀ᶠ ζ in 𝓝[QuantumZipper.H] (u : ℂ), ζ ∈ ball (u : ℂ) δ ∩ QuantumZipper.H ∧ ‖T.ψ ζ‖ ≤ ‖T.f p‖ + 1 + C₂ := by
    filter_upwards [halfBall_mem hδ,
      hchart (Metric.ball_mem_nhds (T.f p) one_pos)] with ζ hζ hζ'
    refine ⟨hζ, ?_⟩
    have h1 : ‖T.f (fwdMapInv T.W₁ T.t ζ)‖ ≤ ‖T.f p‖ + 1 := by
      have h : dist ((T.f ∘ fwdMapInv T.W₁ T.t) ζ) (T.f p) < 1 := hζ'
      rw [dist_eq_norm] at h
      have := norm_le_insert' (T.f (fwdMapInv T.W₁ T.t ζ)) (T.f p)
      change ‖T.f (fwdMapInv T.W₁ T.t ζ) - T.f p‖ < 1 at h
      linarith
    have h2 := hC₂ (T.ψ ζ) (hL.maps hζ)
    rw [hL.inv hζ] at h2
    have h3 := norm_le_insert' (T.ψ ζ) (T.f (fwdMapInv T.W₁ T.t ζ))
    rw [norm_sub_rev] at h2
    linarith
  obtain ⟨r₀, hr₀, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hbd
  have hsub' : ball (u : ℂ) r₀ ∩ QuantumZipper.H ⊆ ball (u : ℂ) δ ∩ QuantumZipper.H := fun ζ hζ => (hsub hζ).1
  have hL' : T.Live (ball (u : ℂ) r₀ ∩ QuantumZipper.H) := ⟨fun ζ hζ => hζ.2, fun ζ hζ => hL.2 ζ (hsub' hζ)⟩
  exact exists_real_limit_of_fibre hFd hFc hFi hFR hr₀ hL'.diff.continuousOn hL'.maps
    (fun ζ hζ => (hsub hζ).2) hc hfib

/-- **Every point of the comparison interval is a regular reflected point.** -/
theorem turnRegular {l r : ℝ}
    (hlive : ∀ u ∈ Ioo l r,
      extendFrom QuantumZipper.H (fwdMapInv T.W₁ T.t) (u : ℂ) ∈ T.D ∪ Complex.ofReal '' T.J ∧
      ∃ δ > 0, ∀ ζ ∈ ball (u : ℂ) δ ∩ QuantumZipper.H, fwdMapInv T.W₁ T.t ζ ∈ T.D ∧
        T.f (fwdMapInv T.W₁ T.t ζ) ∈ QuantumZipper.H \ fwdHull T.W₂ T.q)
    {u : ℝ} (hu : u ∈ Ioo l r) : TurnRegular T.ψ T.μ u := by
  have hlim (x : ℝ) (hx : x ∈ Ioo l r) : ∃ v : ℝ, Tendsto T.ψ (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 (v : ℂ)) := by
    obtain ⟨hp, δ, hδ, hδs⟩ := hlive x hx
    exact real_limit hp hδ ⟨fun ζ hζ => hζ.2, hδs⟩
  obtain ⟨-, δ, hδ, hδs⟩ := hlive u hu
  let ρ := min δ (min (u - l) (r - u))
  have hρ : 0 < ρ := lt_min hδ (lt_min (by linarith [hu.1]) (by linarith [hu.2]))
  have hρδ : ρ ≤ δ := min_le_left _ _
  have hL : T.Live (ball (u : ℂ) ρ ∩ QuantumZipper.H) :=
    ⟨fun ζ hζ => hζ.2, fun ζ hζ => hδs ζ ⟨ball_subset_ball hρδ hζ.1, hζ.2⟩⟩
  have hUo : IsOpen (ball (u : ℂ) ρ ∩ QuantumZipper.H) := isOpen_ball.inter QuantumZipper.isOpen_H
  have hreal_in (z : ℂ) (hz : z ∈ ball (u : ℂ) ρ) : z.re ∈ Ioo l r := by
    have h := mem_ball.1 hz
    rw [dist_eq_norm] at h
    have h1 : |z.re - u| < ρ := by
      calc |z.re - u| = |(z - (u : ℂ)).re| := by simp
        _ ≤ ‖z - (u : ℂ)‖ := Complex.abs_re_le_norm _
        _ < ρ := h
    have h2 : ρ ≤ min (u - l) (r - u) := min_le_right _ _
    have h3 := min_le_left (u - l) (r - u)
    have h4 := min_le_right (u - l) (r - u)
    rw [abs_lt] at h1
    exact ⟨by linarith, by linarith⟩
  have hHeq : EqOn (extendFrom QuantumZipper.H T.ψ) T.ψ (ball (u : ℂ) ρ ∩ QuantumZipper.H) := fun z hz =>
    extendFrom_eq (subset_closure hz.2)
      ((hL.diff.continuousOn.continuousAt (hUo.mem_nhds hz)).tendsto.mono_left nhdsWithin_le_nhds)
  have hlimE (z : ℂ) (hz : z ∈ ball (u : ℂ) ρ) (hz0 : z.im = 0) :
      ∃ v : ℝ, Tendsto T.ψ (𝓝[QuantumZipper.H] z) (𝓝 (v : ℂ)) ∧ extendFrom QuantumZipper.H T.ψ z = v := by
    have hze : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [hz0])
    obtain ⟨v, hv⟩ := hlim z.re (hreal_in z hz)
    rw [hze] at hv
    refine ⟨v, hv, extendFrom_eq ?_ hv⟩
    rw [closure_H]
    exact le_of_eq hz0.symm
  have hc : ContinuousOn (extendFrom QuantumZipper.H T.ψ) (Hbar ∩ ball (u : ℂ) ρ) := by
    refine continuousOn_extendFrom (fun z hz => by rw [closure_H]; exact hz.1) ?_
    intro z hz
    rcases (show (0 : ℝ) ≤ z.im from hz.1).lt_or_eq with hpos | h0
    · exact ⟨T.ψ z, (hL.diff.continuousOn.continuousAt
        (hUo.mem_nhds ⟨hz.2, hpos⟩)).tendsto.mono_left nhdsWithin_le_nhds⟩
    · obtain ⟨v, hv, -⟩ := hlimE z hz.2 h0.symm
      exact ⟨v, hv⟩
  have hd : DifferentiableOn ℂ (extendFrom QuantumZipper.H T.ψ) (QuantumZipper.H ∩ ball (u : ℂ) ρ) := by
    rw [inter_comm]
    exact hL.diff.congr hHeq
  have hreal : ∀ z ∈ ball (u : ℂ) ρ, z.im = 0 → (extendFrom QuantumZipper.H T.ψ z).im = 0 := by
    intro z hz hz0
    obtain ⟨v, -, hv⟩ := hlimE z hz hz0
    rw [hv]
    simp
  obtain ⟨G, hGd, hGe, -⟩ := QuantumZipper.CA.exists_reflection_extension hd hc hreal
  have hGψ : EqOn G T.ψ (ball (u : ℂ) ρ ∩ QuantumZipper.H) := fun z hz =>
    (hGe ⟨le_of_lt (show (0 : ℝ) < z.im from hz.2), hz.1⟩).trans (hHeq hz)
  refine ⟨ρ, hρ, G, hL.lift hUo, hGd, hGψ, ?_, ?_, ?_⟩
  · intro z hz hz0
    rw [hGe ⟨(le_of_eq hz0.symm : (0 : ℝ) ≤ z.im), hz⟩]
    exact hreal z hz hz0
  · exact hL.maps.congr hGψ.symm
  · exact hL.inj.congr hGψ.symm

/-- **The continued argument vanishes at the anchor image.** -/
theorem anchor_limit {δ : ℝ} (hδ : 0 < δ) (hL : T.Live (ball (T.ξ : ℂ) δ ∩ QuantumZipper.H)) :
    Tendsto T.μ (𝓝[QuantumZipper.H] (T.ξ : ℂ)) (𝓝 0) := by
  have hyJ : T.y ∈ T.J := T.y_sub ⟨T.y_pos, le_rfl⟩
  have hland : extendFrom QuantumZipper.H (fwdMapInv T.W₁ T.t) (T.ξ : ℂ) = T.y := by
    rw [T.xi_eq]
    exact landing_anchor T.hη₁ T.hW₁ T.hW₁0 T.ht.le T.vy_sol
  have hlim := tendsto_bext T.hη₁ T.hW₁ T.hW₁0 T.ht.le (ofReal_mem_Hbar T.ξ)
  rw [hland] at hlim
  have hH : Tendsto (fwdMapInv T.W₁ T.t) (𝓝[QuantumZipper.H] (T.ξ : ℂ)) (𝓝[QuantumZipper.H] (T.y : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hlim, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    exact QuantumZipper.RS.fwdMapInv_mem_H T.hW₁ T.hW₁0 T.ht.le hζ
  have hDl : Tendsto (fwdMapInv T.W₁ T.t) (𝓝[QuantumZipper.H] (T.ξ : ℂ)) (𝓝[T.D] (T.y : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hlim, ?_⟩
    filter_upwards [halfBall_mem hδ] with ζ hζ
    exact (hL.2 ζ hζ).1
  -- first logarithm term
  have t1 : Tendsto (fun ζ => N37_3.logTerm T.W₁ T.t ζ) (𝓝[QuantumZipper.H] (T.ξ : ℂ)) (𝓝 0) :=
    (Sec6.tendsto_im_logDerivFwd_of_isForwardSol_real T.hW₁ T.ht.le T.vy_sol).comp hH
  -- chart argument term
  have t2 : Tendsto (fun ζ => T.a (fwdMapInv T.W₁ T.t ζ)) (𝓝[QuantumZipper.H] (T.ξ : ℂ)) (𝓝 0) :=
    (T.arg_lim T.y hyJ).comp hDl
  -- second logarithm term
  have hfy : T.f T.y = ((T.f T.y).re : ℂ) := Complex.ext (by simp) (by simp [T.real _ hyJ])
  have hw' : IsForwardSol T.W₂ (((T.f T.y).re : ℝ) : ℂ) T.q T.wy := by
    rw [← hfy]; exact T.wy_sol
  have hchart := tendsto_chart (u := T.ξ) (by rw [hland]; exact Or.inr ⟨T.y, hyJ, rfl⟩) hδ hL
  rw [hland, hfy] at hchart
  have hchartH : Tendsto (T.f ∘ fwdMapInv T.W₁ T.t) (𝓝[QuantumZipper.H] (T.ξ : ℂ))
      (𝓝[QuantumZipper.H] (((T.f T.y).re : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hchart, ?_⟩
    filter_upwards [halfBall_mem hδ] with ζ hζ
    exact (hL.2 ζ hζ).2.1
  have t3 : Tendsto (fun ζ => N37_3.logTerm T.W₂ T.q (T.ψ ζ)) (𝓝[QuantumZipper.H] (T.ξ : ℂ)) (𝓝 0) := by
    refine ((Sec6.tendsto_im_logDerivFwd_of_isForwardSol_real T.hW₂ T.hq hw').comp hchartH).congr' ?_
    filter_upwards [halfBall_mem hδ] with ζ hζ
    change (logDerivFwd T.W₂ T.q (T.f (fwdMapInv T.W₁ T.t ζ))).im =
      (logDerivFwd T.W₂ T.q (fwdMapInv T.W₂ T.q (T.ψ ζ))).im
    rw [hL.inv hζ]
  have h := (t1.neg.add t2).add t3
  simp only [neg_zero, add_zero] at h
  exact h

/-- **The interior two-chart turn lemma.** The continued argument of the
comparison derivative tends to zero at the tip. -/
theorem tip_turn : Tendsto T.μ (𝓝[QuantumZipper.H] (0 : ℂ)) (𝓝 0) := by
  obtain ⟨l, r, hl, hr, hlive⟩ := T.live_interval
  have hξ : T.ξ ∈ Ioo l r := ⟨by linarith [T.xi_pos], hr⟩
  have hreg : ∀ x ∈ Ioo l r, TurnRegular T.ψ T.μ x := fun x hx => turnRegular hlive hx
  obtain ⟨-, δ, hδ, hδs⟩ := hlive T.ξ hξ
  have h := anchored_turn hreg hξ (anchor_limit hδ ⟨fun ζ hζ => hζ.2, hδs⟩) 0
    ⟨hl, by linarith [T.xi_pos]⟩
  rwa [ofReal_zero] at h

end TwoChart

end IGBlueprint.Lib.N6_4
