import IGBlueprint.Lib.N46_1WallPos
import IGBlueprint.Lib.N46_2FinMeaA
import IGBlueprint.Lib.N46_2FinLocD
import IGBlueprint.Lib.N74_1Kernel
import IGBlueprint.Lib.N23_1SimplePrefix
import IGBlueprint.Lib.N29_7FinCell
import IGBlueprint.Lib.N28_1FinGood
import IGBlueprint.Lib.N29_1RadialInterior
import IGBlueprint.Lib.N4_1BVReflect
import IGBlueprint.Lib.N4_1Meas
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N21_3ExtLog
import IGBlueprint.Lib.N20_0PlaneMeas
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
Node 46.1, piece C (`arc_chart`).  Beside a sub-arc of the lower wall, the slit chart of the sub-arc,
read in the exterior disk chart of the wall at a later capacity time, is a conformal chart at a
boundary arc of the unit disk, so it reflects across that arc.
-/
set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N46_1

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin
open QuantumZipper (H)

private theorem ac_exp_near {a b : ℂ} (h : Complex.exp a = Complex.exp b) (hd : ‖a - b‖ < 2 * π) :
    a = b := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h1 : a - b = n * (2 * π * Complex.I) := by rw [hn]; ring
  have h2 : ‖a - b‖ = |(n : ℝ)| * (2 * π) := by
    rw [h1, norm_mul, Complex.norm_intCast]
    simp [abs_of_pos Real.pi_pos]
  have h3 : |(n : ℝ)| < 1 := by
    by_contra h4
    have := mul_le_mul_of_nonneg_right (not_lt.1 h4) (by positivity : (0 : ℝ) ≤ 2 * π)
    rw [one_mul, ← h2] at this
    exact absurd hd (not_lt.2 this)
  have h5 : n = 0 := by
    have : |n| < 1 := by exact_mod_cast h3
    exact Int.abs_lt_one_iff.1 this
  rw [h5] at hn
  simpa using hn

/-- The parameter along a transient injective curve converges when the point does. -/
private theorem ac_param {α : Type} {η : ℝ → ℂ} (hc : Continuous η) (hi : Function.Injective η)
    (h0 : Tendsto η atBot (𝓝 0)) (ht : Tendsto η atTop (Bornology.cobounded ℂ))
    {l : Filter α} [l.NeBot] {g : α → ℂ} {t : α → ℝ} {z : ℂ} (hz : z ≠ 0)
    (hg : Tendsto g l (𝓝 z)) (he : ∀ᶠ a in l, η (t a) = g a) :
    ∃ τ, η τ = z ∧ Tendsto t l (𝓝 τ) := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hbot : ∀ᶠ u in atBot, ‖η u‖ < ‖z‖ / 2 :=
    h0.norm.eventually (gt_mem_nhds (by rw [norm_zero]; positivity))
  have htop : ∀ᶠ u in atTop, 2 * ‖z‖ < ‖η u‖ :=
    (tendsto_norm_cobounded_atTop.comp ht).eventually (eventually_gt_atTop _)
  obtain ⟨A, hA⟩ := eventually_atBot.1 hbot
  obtain ⟨B, hB⟩ := eventually_atTop.1 htop
  have hbd : ∀ᶠ a in l, t a ∈ Icc A B := by
    have h1 : ∀ᶠ a in l, ‖g a‖ ∈ Ioo (‖z‖ / 2) (2 * ‖z‖) :=
      hg.norm.eventually (Ioo_mem_nhds (by linarith) (by linarith))
    filter_upwards [h1, he] with a ha hea
    rw [← hea] at ha
    constructor
    · by_contra h
      exact absurd (hA _ (not_le.1 h).le) (not_lt.2 ha.1.le)
    · by_contra h
      exact absurd (hB _ (not_le.1 h).le) (not_lt.2 ha.2.le)
  have hlim : ∀ u : Ultrafilter α, ↑u ≤ l → ∃ τ, η τ = z ∧ Tendsto t u (𝓝 τ) := by
    intro u hu
    obtain ⟨τ, -, hτ⟩ := isCompact_Icc.ultrafilter_le_nhds (u.map t)
      (le_principal_iff.2 (hu hbd))
    refine ⟨τ, ?_, hτ⟩
    have h1 : Tendsto (fun a => η (t a)) u (𝓝 (η τ)) := (hc.tendsto τ).comp hτ
    have h2 : Tendsto (fun a => η (t a)) u (𝓝 z) :=
      (hg.mono_left hu).congr' ((he.filter_mono hu).mono fun a ha => ha.symm)
    exact tendsto_nhds_unique h1 h2
  obtain ⟨u, hu⟩ := Ultrafilter.exists_le l
  obtain ⟨τ, hτ, -⟩ := hlim u hu
  refine ⟨τ, hτ, (tendsto_iff_ultrafilter _ _ _).2 fun v hv => ?_⟩
  obtain ⟨τ', hτ', h⟩ := hlim v hv
  rwa [hi (hτ.trans hτ'.symm)]

private theorem ac_mem_closure_half {r : ℝ} (hr : 0 < r) {a : ℂ} (ha : ‖a‖ ≤ r) (hai : 0 ≤ a.im) :
    a ∈ closure (halfDisk r) := by
  set z : ℝ → ℂ := fun ε => (1 - ε : ℝ) * a + (ε * r / 2 : ℝ) * Complex.I with hz
  have hcont : Continuous z := by rw [hz]; fun_prop
  have h0 : z 0 = a := by simp [hz]
  have ht : Tendsto z (𝓝[>] 0) (𝓝 a) := h0 ▸ (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with ε hε hε1
  have hε0 : 0 < ε := hε
  have h1 : 0 ≤ 1 - ε := by linarith
  refine ⟨?_, ?_⟩
  · show 0 < (z ε).im
    have : (z ε).im = (1 - ε) * a.im + ε * r / 2 := by
      simp [hz, Complex.add_im, Complex.mul_im]
    rw [this]
    have := mul_nonneg h1 hai
    have := mul_pos hε0 hr
    linarith
  · rw [mem_ball_zero_iff]
    calc ‖z ε‖ ≤ ‖((1 - ε : ℝ) : ℂ) * a‖ + ‖((ε * r / 2 : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = (1 - ε) * ‖a‖ + ε * r / 2 := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_of_nonneg h1, Real.norm_of_nonneg (by positivity)]
      _ ≤ (1 - ε) * r + ε * r / 2 := by
          have := mul_le_mul_of_nonneg_left ha h1
          linarith
      _ < r := by
          have := mul_pos hε0 hr
          nlinarith

private theorem ac_pole_mem : (pole : Sph) ∈ closure half := by
  have h : Tendsto (fun n : ℕ => pt (((n : ℝ) + 1 : ℝ) * Complex.I)) atTop (𝓝 pole) := by
    have h1 : Tendsto (fun n : ℕ => (((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I) atTop
        (Filter.coclosedCompact ℂ) := by
      rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      refine tendsto_norm_atTop_iff_cobounded.1 ?_
      refine (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).congr
        fun n => ?_
      rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg (by positivity)]
    exact OnePoint.tendsto_coe_infty.comp h1
  refine mem_closure_of_tendsto h (Eventually.of_forall fun n => ⟨_, ?_, rfl⟩)
  show 0 < ((((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I).im
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
    Complex.I_re, mul_zero, add_zero]
  positivity

/-- The deterministic form. The chart is injective when `exp ∘ f` is, so it also serves near any
slit point of a sub-arc. -/
theorem ac_core {e : PlaneRay} (hg : e.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) (h0 : Tendsto e.η atBot (𝓝 0))
    (hηc : Continuous e.η) (hne : ∀ t, e.η t ≠ 0) (hi : Function.Injective e.η)
    {v : ℝ → ℂ} (hv : Continuous v) (hve : ∀ t, Complex.exp (v t) = e.η t)
    {σ₁ σ₂ s y r : ℝ} (h12 : σ₁ < σ₂) (h2s : σ₂ < s) (hr : 0 < r) (hry : r < |y|)
    {c : Curve} (hcdef : c = Curve.ofFun fun t => pt (v (σ₁ + t * (σ₂ - σ₁))))
    (hs : c.Simple) (hp : pole ∉ c.trace) {f : ℂ → ℂ}
    (hfdef : f = fun z => localCoord c.slitChart (z + (y : ℝ)))
    (hpole : ∀ z ∈ closure (halfDisk r), c.slitChart (pt (z + (y : ℝ))) ≠ pole)
    (hclear : ∀ z ∈ closure (halfDisk r), ∀ t : ℝ,
      Complex.exp (f z) = Complex.exp (v t) → z.im = 0 ∧ t ∈ Icc σ₁ σ₂) :
    ∃ φ : ℂ → ℂ, (∃ ρ : ℝ, r < ρ ∧ DifferentiableOn ℂ φ (ball 0 ρ) ∧ 
        (∀ w ∈ ball (0 : ℂ) ρ, w.im = 0 → ‖φ w‖ = 1) ∧
        (∀ w ∈ ball (0 : ℂ) ρ, 0 < w.im → ‖φ w‖ < 1) ∧
        (InjOn (Complex.exp ∘ f) (closure (halfDisk r)) → InjOn φ (ball 0 ρ))) ∧
      ∀ w ∈ halfDisk r, φ w ≠ 0 ∧ localCoord (e.inv s) (φ w) = Complex.exp (f w) := by
  -- the sub-arc
  set r0 : RawCurve := ⟨fun u : unitInterval => pt (v (σ₁ + (u : ℝ) * (σ₂ - σ₁))),
    OnePoint.continuous_coe.comp (hv.comp (by fun_prop))⟩ with hr0
  have hcr : c = Curve.ofRaw r0 := by
    rw [hcdef]
    exact N17_2Chart.ofFun_eq fun u => rfl
  have htr : c.trace = range r0 := by rw [hcr]; exact N4_1.trace_ofRaw r0
  have hst : c.start = r0 0 := by rw [hcr]; exact N4_3Rep.start_ofRaw r0
  have hfi : c.finish = r0 1 := by rw [hcr]; exact N4_3Rep.finish_ofRaw r0
  have hvi : Function.Injective v := fun a b hab => hi (by rw [← hve a, ← hve b, hab])
  have hr0i : Function.Injective r0 := by
    intro a b hab
    have h1 : v (σ₁ + (a : ℝ) * (σ₂ - σ₁)) = v (σ₁ + (b : ℝ) * (σ₂ - σ₁)) :=
      OnePoint.coe_injective hab
    have h2 := add_left_cancel (hvi h1)
    exact Subtype.ext (mul_right_cancel₀ (sub_ne_zero.2 h12.ne') h2)
  -- the slit chart
  have hS := N46_2Fin.slit_spec hs hp
  set F := c.slitChart with hF
  obtain ⟨hFe, hF0, hFp, -⟩ := hS
  have hfF : ∀ w, f w = value (F (pt (w + (y : ℝ)))) := fun w => by rw [hfdef]; rfl
  have hptf : ∀ w, F (pt (w + (y : ℝ))) ≠ pole → pt (f w) = F (pt (w + (y : ℝ))) := fun w h => by
    rw [hfF]; exact N46_2Fin.pt_val h
  have hmemH : ∀ w : ℂ, 0 < w.im → pt (w + (y : ℝ)) ∈ half := fun w hw =>
    ⟨w + (y : ℝ), by show 0 < (w + (y : ℂ)).im; simpa using hw, rfl⟩
  have hU : ∀ w : ℂ, 0 < w.im → F (pt (w + (y : ℝ))) ∉ c.trace := fun w hw =>
    hFe.1.2.2.1.mapsTo (hmemH w hw)
  have hshift : Continuous fun w : ℂ => pt (w + (y : ℝ)) :=
    OnePoint.continuous_coe.comp (continuous_id.add continuous_const)
  have hFc : ContinuousOn (fun w : ℂ => F (pt (w + (y : ℝ)))) {z | 0 ≤ z.im} :=
    hFe.2.comp hshift.continuousOn fun w hw => N46_2Fin.pt_mem_closure (by
      have : 0 ≤ w.im := hw
      simpa using this)
  have hfc : ∀ w : ℂ, 0 ≤ w.im → F (pt (w + (y : ℝ))) ≠ pole →
      ContinuousWithinAt f {z | 0 ≤ z.im} w := by
    intro w hw h
    have h1 : ContinuousWithinAt (fun w : ℂ => value (F (pt (w + (y : ℝ))))) {z | 0 ≤ z.im} w :=
      ContinuousAt.comp_continuousWithinAt
        (f := fun z : ℂ => F (pt (z + (y : ℝ)))) (N46_2Fin.contAt_value h) (hFc w hw)
    exact h1.congr (fun z _ => hfF z) (hfF w)
  have hfd : ∀ w : ℂ, 0 < w.im → F (pt (w + (y : ℝ))) ≠ pole → DifferentiableAt ℂ f w := by
    intro w hw h
    have h1 := hFe.1.2.2.2.2 (w + (y : ℝ)) (hmemH w hw) h
    have h2 : DifferentiableAt ℂ (fun z : ℂ => localCoord F (z + (y : ℝ))) w :=
      DifferentiableAt.comp (f := fun z : ℂ => z + ((y : ℝ) : ℂ)) (g := localCoord F) w h1
        (differentiableAt_id.add_const _)
    rw [hfdef]; exact h2
  -- real points of the boundary see the interior of the sub-arc
  have hreal : ∀ t : ℝ, |t| < |y| → F (pt ((t : ℂ) + (y : ℝ))) ≠ pole →
      ∃ τ ∈ Ioo σ₁ σ₂, f (t : ℂ) = v τ := by
    intro t hty h
    have hcast : ((t : ℂ) + (y : ℝ)) = ((t + y : ℝ) : ℂ) := by push_cast; ring
    have hty0 : t + y ≠ 0 := fun h0' => by
      have : t = -y := by linarith
      rw [this, abs_neg] at hty
      exact lt_irrefl _ hty
    have hmem : F (pt ((t + y : ℝ) : ℂ)) ∈ c.trace := by
      have h' : F (pt ((t + y : ℝ) : ℂ)) ≠ pole := hcast ▸ h
      have := N46_2Fin.slit_real hFe h'
      exact not_not.1 this
    rw [htr] at hmem
    obtain ⟨u, hu⟩ := hmem
    have hq : pt ((t + y : ℝ) : ℂ) ∈ closure half := N46_2Fin.pt_mem_closure (by simp)
    have hFr : Extended F half (range r0)ᶜ := htr ▸ hFe
    have hu0 : u ≠ 0 := by
      intro h0'
      have h1 := N46_2Fin.ends hr0i hFr (N46_2Fin.connected_first hr0i) hq
        (N46_2Fin.pt_mem_closure (z := 0) (by simp)) (h0' ▸ hu.symm) (hF0.trans hst)
      exact hty0 (by exact_mod_cast OnePoint.coe_injective h1)
    have hu1 : u ≠ 1 := by
      intro h1'
      have h1 := N46_2Fin.ends hr0i hFr (N46_2Fin.connected_last hr0i) hq ac_pole_mem
        (h1' ▸ hu.symm) (hFp.trans hfi)
      exact OnePoint.coe_ne_infty _ h1
    have hu01 : (u : ℝ) ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne u.2.1 fun h => hu0 (Subtype.ext h.symm),
        lt_of_le_of_ne u.2.2 fun h => hu1 (Subtype.ext h)⟩
    refine ⟨σ₁ + (u : ℝ) * (σ₂ - σ₁), ⟨?_, ?_⟩, ?_⟩
    · have := mul_pos hu01.1 (sub_pos.2 h12)
      linarith
    · have := mul_lt_mul_of_pos_right hu01.2 (sub_pos.2 h12)
      linarith
    · rw [hfF, hcast, ← hu]; rfl
  set K : Set ℂ := closure (halfDisk r) with hK
  have hKsub : K ⊆ closedBall 0 r ∩ {z | 0 ≤ z.im} := by
    refine closure_minimal (fun z hz => ⟨ball_subset_closedBall hz.2, ?_⟩)
      (isClosed_closedBall.inter (isClosed_le continuous_const Complex.continuous_im))
    exact (show 0 < z.im from hz.1).le
  have hKmem : ∀ a : ℂ, ‖a‖ ≤ r → 0 ≤ a.im → a ∈ K := fun a ha hai =>
    ac_mem_closure_half hr ha hai
  have hKc : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) r).of_isClosed_subset isClosed_closure
      fun z hz => (hKsub hz).1
  -- the good neighbourhood
  have hP1 : ∀ x ∈ K, ∀ᶠ w in 𝓝 x, 0 ≤ w.im → F (pt (w + (y : ℝ))) ≠ pole := by
    intro x hx
    have h := (hFc x (hKsub hx).2).eventually_ne (hpole x hx)
    exact eventually_nhdsWithin_iff.1 h
  have hP2 : ∀ x ∈ K, ∀ᶠ w in 𝓝 x, 0 < w.im → Complex.exp (f w) ∉ range e.η := by
    intro x hx
    by_contra hcon
    set l : Filter ℂ := 𝓝[{w | 0 < w.im ∧ Complex.exp (f w) ∈ range e.η}] x with hl
    have : l.NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_iff_frequently.2 ?_)
      refine (not_eventually.1 hcon).mono fun w hw => ?_
      simp only [Classical.not_imp, not_not] at hw
      exact hw
    have hxi := (hKsub hx).2
    have hfx : Tendsto f l (𝓝 (f x)) :=
      (hfc x hxi (hpole x hx)).mono_left
        (nhdsWithin_mono _ fun w hw => (show 0 < w.im from hw.1).le)
    have hex : Tendsto (fun w => Complex.exp (f w)) l (𝓝 (Complex.exp (f x))) :=
      (Complex.continuous_exp.tendsto _).comp hfx
    set t : ℂ → ℝ := fun w => Function.invFun e.η (Complex.exp (f w)) with htd
    have hte : ∀ᶠ w in l, e.η (t w) = Complex.exp (f w) := by
      refine eventually_nhdsWithin_of_forall fun w hw => ?_
      exact Function.invFun_eq (f := e.η) (b := Complex.exp (f w)) hw.2
    obtain ⟨τ, hτ, htτ⟩ := ac_param hηc hi h0 ht (Complex.exp_ne_zero _) hex hte
    rcases (show (0 : ℝ) ≤ x.im from hxi).lt_or_eq with hxp | hx0
    · have := (hclear x hx τ (by rw [hve, hτ])).1
      linarith
    · have hxre : x = (x.re : ℂ) := Complex.ext (by simp) (by simp [← hx0])
      have hxr : |x.re| < |y| := by
        have h1 : ‖x‖ ≤ r := by simpa using (hKsub hx).1
        exact (Complex.abs_re_le_norm x).trans_lt (h1.trans_lt hry)
      obtain ⟨τ₀, hτ₀, hfτ⟩ := hreal x.re hxr (hxre ▸ hpole x hx)
      rw [← hxre] at hfτ
      have hττ : τ = τ₀ := hi (by rw [hτ, hfτ, hve])
      have hvt : Tendsto (fun w => v (t w)) l (𝓝 (f x)) := by
        rw [hfτ, ← hττ]; exact (hv.tendsto τ).comp htτ
      have hd : Tendsto (fun w => ‖f w - v (t w)‖) l (𝓝 0) := by
        have := (hfx.sub hvt).norm
        rwa [sub_self, norm_zero] at this
      have h1 : ∀ᶠ w in l, ‖f w - v (t w)‖ < 2 * π :=
        hd.eventually (gt_mem_nhds (by positivity))
      have h2 : ∀ᶠ w in l, t w ∈ Ioo σ₁ σ₂ := htτ.eventually (hττ ▸ Ioo_mem_nhds hτ₀.1 hτ₀.2)
      have h3 : ∀ᶠ w in l, F (pt (w + (y : ℝ))) ≠ pole := by
        have h4 : ∀ᶠ w in l, 0 ≤ w.im → F (pt (w + (y : ℝ))) ≠ pole :=
          (hP1 x hx).filter_mono nhdsWithin_le_nhds
        filter_upwards [h4, self_mem_nhdsWithin] with w hw hw'
        exact hw (show 0 < w.im from hw'.1).le
      have h5 : ∀ᶠ w in l, False := by
        filter_upwards [h1, h2, h3, hte, self_mem_nhdsWithin] with w hw1 hw2 hw3 hw4 hw5
        have heq : f w = v (t w) := ac_exp_near (by rw [hve, hw4]) hw1
        refine hU w hw5.1 ?_
        rw [← hptf w hw3, htr, heq]
        have hd0 : 0 < σ₂ - σ₁ := sub_pos.2 h12
        have hu : (t w - σ₁) / (σ₂ - σ₁) ∈ unitInterval :=
          ⟨div_nonneg (by linarith [hw2.1]) hd0.le,
            (div_le_one hd0).2 (by linarith [hw2.2])⟩
        refine ⟨⟨_, hu⟩, ?_⟩
        show pt (v (σ₁ + (t w - σ₁) / (σ₂ - σ₁) * (σ₂ - σ₁))) = pt (v (t w))
        rw [div_mul_cancel₀ _ hd0.ne', add_sub_cancel]
      exact h5.exists.elim fun _ h => h
  -- injectivity a little beyond the closed half disk
  have hinj' : ∃ δ > 0, InjOn (Complex.exp ∘ f) (closure (halfDisk r)) →
      InjOn (Complex.exp ∘ f) (H ∩ ball 0 (r + δ)) := by
    by_cases hinj : InjOn (Complex.exp ∘ f) (closure (halfDisk r))
    swap
    · exact ⟨1, one_pos, fun h => absurd h hinj⟩
    suffices h : ∃ δ > 0, InjOn (Complex.exp ∘ f) (H ∩ ball 0 (r + δ)) by
      obtain ⟨δ, hδ, h⟩ := h
      exact ⟨δ, hδ, fun _ => h⟩
    by_contra hcon
    push Not at hcon
    have h1 : ∀ n : ℕ, ∃ a b : ℂ, a ∈ H ∩ ball 0 (r + 1 / ((n : ℝ) + 1)) ∧
        b ∈ H ∩ ball 0 (r + 1 / ((n : ℝ) + 1)) ∧
        Complex.exp (f a) = Complex.exp (f b) ∧ a ≠ b := by
      intro n
      have h2 := hcon (1 / ((n : ℝ) + 1)) (by positivity)
      simp only [InjOn, not_forall] at h2
      obtain ⟨a, ha, b, hb, hab, hne'⟩ := h2
      exact ⟨a, b, ha, hb, hab, hne'⟩
    choose a b ha hb hab hne' using h1
    have hbd : ∀ (n : ℕ) (w : ℂ), w ∈ H ∩ ball 0 (r + 1 / ((n : ℝ) + 1)) →
        w ∈ closedBall (0 : ℂ) (r + 1) := by
      intro n w hw
      refine mem_closedBall_zero_iff.2 ((mem_ball_zero_iff.1 hw.2).le.trans ?_)
      have : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [n.cast_nonneg (α := ℝ)]
      linarith
    obtain ⟨⟨A, B⟩, -, φ, hφ, hlim⟩ :=
      ((isCompact_closedBall (0 : ℂ) (r + 1)).prod (isCompact_closedBall (0 : ℂ) (r + 1))).tendsto_subseq
        (x := fun n => (a n, b n)) fun n => ⟨hbd n _ (ha n), hbd n _ (hb n)⟩
    have hA : Tendsto (fun n => a (φ n)) atTop (𝓝 A) := (continuous_fst.tendsto _).comp hlim
    have hB : Tendsto (fun n => b (φ n)) atTop (𝓝 B) := (continuous_snd.tendsto _).comp hlim
    have hrad : Tendsto (fun n => r + 1 / ((φ n : ℝ) + 1)) atTop (𝓝 r) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).const_add r
      rwa [add_zero] at this
    have hmemK : ∀ (z : ℕ → ℂ) (Z : ℂ), Tendsto (fun n => z (φ n)) atTop (𝓝 Z) →
        (∀ n : ℕ, z n ∈ H ∩ ball 0 (r + 1 / ((n : ℝ) + 1))) → Z ∈ K := by
      intro z Z hz hzm
      refine hKmem Z (le_of_tendsto_of_tendsto' hz.norm hrad fun n => ?_) ?_
      · exact (mem_ball_zero_iff.1 (hzm (φ n)).2).le
      · exact ge_of_tendsto' ((Complex.continuous_im.tendsto _).comp hz)
          fun n => (show 0 < (z (φ n)).im from (hzm (φ n)).1).le
    have hAK := hmemK a A hA ha
    have hBK := hmemK b B hB hb
    have hlimf : ∀ (z : ℕ → ℂ) (Z : ℂ), Z ∈ K → Tendsto (fun n => z (φ n)) atTop (𝓝 Z) →
        (∀ n : ℕ, z n ∈ H ∩ ball 0 (r + 1 / ((n : ℝ) + 1))) →
        Tendsto (fun n => f (z (φ n))) atTop (𝓝 (f Z)) := by
      intro z Z hZ hz hzm
      refine (hfc Z (hKsub hZ).2 (hpole Z hZ)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hz, Eventually.of_forall fun n => ?_⟩)
      exact (show 0 < (z (φ n)).im from (hzm (φ n)).1).le
    have hfa := hlimf a A hAK hA ha
    have hfb := hlimf b B hBK hB hb
    have hAB : A = B := by
      refine hinj hAK hBK (tendsto_nhds_unique
        ((Complex.continuous_exp.tendsto _).comp hfa) ?_)
      exact ((Complex.continuous_exp.tendsto _).comp hfb).congr fun n => (hab (φ n)).symm
    rw [← hAB] at hfb hB
    have hd : Tendsto (fun n => ‖f (a (φ n)) - f (b (φ n))‖) atTop (𝓝 0) := by
      have := (hfa.sub hfb).norm
      rwa [sub_self, norm_zero] at this
    have hpa : ∀ (z : ℕ → ℂ), Tendsto (fun n => z (φ n)) atTop (𝓝 A) →
        (∀ n : ℕ, z n ∈ H ∩ ball 0 (r + 1 / ((n : ℝ) + 1))) →
        ∀ᶠ n in atTop, F (pt (z (φ n) + (y : ℝ))) ≠ pole := by
      intro z hz hzm
      filter_upwards [hz.eventually (hP1 A hAK)] with n hn
      exact hn (show 0 < (z (φ n)).im from (hzm (φ n)).1).le
    have h5 : ∀ᶠ _ in (atTop : Filter ℕ), False := by
      filter_upwards [hd.eventually (gt_mem_nhds (show (0 : ℝ) < 2 * π by positivity)),
        hpa a hA ha, hpa b hB hb] with n hn h1 h2
      have heq : f (a (φ n)) = f (b (φ n)) := ac_exp_near (hab (φ n)) hn
      have h3 : F (pt (a (φ n) + (y : ℝ))) = F (pt (b (φ n) + (y : ℝ))) := by
        rw [← hptf _ h1, ← hptf _ h2, heq]
      have h4 := hFe.1.2.2.1.injOn (hmemH _ (ha (φ n)).1) (hmemH _ (hb (φ n)).1) h3
      exact hne' (φ n) (add_right_cancel (OnePoint.coe_injective h4))
    exact h5.exists.elim fun _ h => h
  obtain ⟨δ₂, hδ₂, hinj2⟩ := hinj'
  obtain ⟨δ₁, hδ₁, hsub⟩ : ∃ δ > 0, thickening δ K ⊆
      interior {w : ℂ | (0 ≤ w.im → F (pt (w + (y : ℝ))) ≠ pole) ∧
        (0 < w.im → Complex.exp (f w) ∉ range e.η)} := by
    refine hKc.exists_thickening_subset_open isOpen_interior fun x hx => ?_
    exact mem_interior_iff_mem_nhds.2 ((hP1 x hx).and (hP2 x hx))
  set ρ := r + min δ₁ (min δ₂ (|y| - r)) with hρ
  have hm0 : 0 < min δ₁ (min δ₂ (|y| - r)) := lt_min hδ₁ (lt_min hδ₂ (sub_pos.2 hry))
  have hrρ : r < ρ := by rw [hρ]; linarith
  have hρ0 : 0 < ρ := hr.trans hrρ
  have hρy : ρ ≤ |y| := by
    have := (min_le_right δ₁ (min δ₂ (|y| - r))).trans (min_le_right _ _)
    rw [hρ]; linarith
  have hρ2 : ρ ≤ r + δ₂ := by
    have := (min_le_right δ₁ (min δ₂ (|y| - r))).trans (min_le_left _ _)
    rw [hρ]; linarith
  have hgood : ∀ w ∈ ball (0 : ℂ) ρ, 0 ≤ w.im → (F (pt (w + (y : ℝ))) ≠ pole) ∧
      (0 < w.im → Complex.exp (f w) ∉ range e.η) := by
    intro w hw hwi
    have hwρ : ‖w‖ < ρ := mem_ball_zero_iff.1 hw
    have hth : w ∈ thickening δ₁ K := by
      rw [mem_thickening_iff]
      by_cases hwr : ‖w‖ ≤ r
      · exact ⟨w, hKmem w hwr hwi, by rwa [dist_self]⟩
      have hwr' : r < ‖w‖ := not_le.1 hwr
      have hw0 : 0 < ‖w‖ := hr.trans hwr'
      have hq0 : 0 ≤ r / ‖w‖ := div_nonneg hr.le hw0.le
      refine ⟨((r / ‖w‖ : ℝ) : ℂ) * w, hKmem _ ?_ ?_, ?_⟩
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0, div_mul_cancel₀ _ hw0.ne']
      · rw [Complex.im_ofReal_mul]; exact mul_nonneg hq0 hwi
      · have h1 : w - ((r / ‖w‖ : ℝ) : ℂ) * w = ((1 - r / ‖w‖ : ℝ) : ℂ) * w := by
          push_cast; ring
        have h2 : 0 ≤ 1 - r / ‖w‖ := sub_nonneg.2 ((div_le_one hw0).2 hwr'.le)
        rw [dist_eq_norm, h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg h2, sub_mul,
          one_mul, div_mul_cancel₀ _ hw0.ne']
        have := min_le_left δ₁ (min δ₂ (|y| - r))
        linarith
    have h := interior_subset (hsub hth)
    exact ⟨h.1 hwi, h.2⟩
  -- the chart in the exterior disk
  have hinv := N24_5Scale.inv_spec hg s
  have hf' := hinv.1
  have hsimp : e.path.Simple := N23_1.path_simple_of_tip_inj hg ht hne hi
  have hdom : unboundedComp (e.trace s) = (pt '' e.trace s)ᶜ :=
    N74_1Kernel.unboundedComp_trace hg ht hsimp s
  have hext : ∀ w ∈ H ∩ ball (0 : ℂ) ρ, Complex.exp (f w) ∈ e.exterior s := by
    intro w hw
    have hwi : 0 < w.im := hw.1
    have h := (hgood w hw.2 hwi.le).2 hwi
    show pt (Complex.exp (f w)) ∈ unboundedComp (e.trace s)
    rw [hdom]
    rintro ⟨z, hz, hzw⟩
    obtain rfl := OnePoint.coe_injective hzw
    rcases hz with h0' | ⟨t, -, ht'⟩
    · exact Complex.exp_ne_zero _ h0'
    · exact h ⟨t, ht'⟩
  set g : ℂ → ℂ := fun w => e.jCoord s (Complex.exp (f w)) with hgdef
  have hgm : ∀ w ∈ H ∩ ball (0 : ℂ) ρ, g w ∈ ball (0 : ℂ) 1 \ {0} := fun w hw =>
    N21_3.jCoord_mem hf' (hext w hw)
  have hgc : ∀ w ∈ H ∩ ball (0 : ℂ) ρ, localCoord (e.inv s) (g w) = Complex.exp (f w) :=
    fun w hw => N21_3.chart_jCoord hf' (hext w hw)
  have hgd : DifferentiableOn ℂ g (ball (0 : ℂ) ρ ∩ H) := by
    refine (N21_3.differentiableOn_jCoord hf').comp (fun w hw => ?_) fun w hw => hext w hw.symm
    have hwi : 0 < w.im := hw.2
    exact ((hfd w hwi ((hgood w hw.1 hwi.le).1)).cexp).differentiableWithinAt
  have hpt : ∀ w ∈ H ∩ ball (0 : ℂ) ρ, pt (Complex.exp (f w)) = e.inv s (pt (g w)) := by
    intro w hw
    rw [← hgc w hw]
    exact (N21_3.chart_spec hf' (hgm w hw)).symm
  have hreal' : ∀ t : ℝ, (t : ℂ) ∈ ball (0 : ℂ) ρ →
      ∃ τ ∈ Ioo σ₁ σ₂, Tendsto (fun w => Complex.exp (f w)) (𝓝[H] (t : ℂ)) (𝓝 (e.η τ)) := by
    intro t htb
    have htρ : |t| < ρ := by simpa using htb
    have htp := (hgood t htb (by simp)).1
    obtain ⟨τ, hτ, hfτ⟩ := hreal t (htρ.trans_le hρy) htp
    refine ⟨τ, hτ, ?_⟩
    rw [← hve, ← hfτ]
    have h1 : Tendsto f (𝓝[H] (t : ℂ)) (𝓝 (f t)) :=
      (hfc t (by simp) htp).mono_left (nhdsWithin_mono _ fun w hw => (show 0 < w.im from hw).le)
    exact (Complex.continuous_exp.tendsto _).comp h1
  have hnear : ∀ t : ℝ, (t : ℂ) ∈ ball (0 : ℂ) ρ →
      ∀ᶠ w in 𝓝[H] (t : ℂ), w ∈ H ∩ ball (0 : ℂ) ρ := fun t htb =>
    Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds htb))
  have hlim : ∀ t : ℝ, (t : ℂ) ∈ ball (0 : ℂ) ρ →
      Tendsto (fun w => ‖g w‖) (𝓝[H] (t : ℂ)) (𝓝 1) := by
    intro t htb
    obtain ⟨τ, hτ, hex⟩ := hreal' t htb
    refine tendsto_order.2 ⟨fun q hq => ?_, fun q hq => ?_⟩
    · set M : Set Sph := e.inv s '' (pt '' closedBall (0 : ℂ) (max q 0)) with hM
      have hsubd : pt '' closedBall (0 : ℂ) (max q 0) ⊆ disc :=
        image_mono (closedBall_subset_ball (max_lt hq one_pos))
      have hMc : IsClosed M :=
        (((isCompact_closedBall _ _).image OnePoint.continuous_coe).image_of_continuousOn
          (hf'.1.1.2.2.2.1.mono hsubd)).isClosed
      have hηM : pt (e.η τ) ∉ M := by
        rintro ⟨z, hz, hze⟩
        have h1 := hf'.1.1.2.2.1.mapsTo (hsubd hz)
        rw [hze, hdom] at h1
        exact h1 ⟨e.η τ, Or.inr ⟨τ, (hτ.2.trans h2s).le, rfl⟩, rfl⟩
      have h2 : ∀ᶠ w in 𝓝[H] (t : ℂ), pt (Complex.exp (f w)) ∈ Mᶜ :=
        ((OnePoint.continuous_coe.tendsto _).comp hex).eventually (hMc.isOpen_compl.mem_nhds hηM)
      filter_upwards [h2, hnear t htb] with w hw hwS
      by_contra hcon
      refine hw ⟨pt (g w), ⟨g w, ?_, rfl⟩, (hpt w hwS).symm⟩
      exact mem_closedBall_zero_iff.2 ((not_lt.1 hcon).trans (le_max_left _ _))
    · filter_upwards [hnear t htb] with w hw
      exact (mem_ball_zero_iff.1 (hgm w hw).1).trans hq
  -- reflection
  obtain ⟨G, hGd, hGe, hGr⟩ := N4_1BVReflect.disk_extension_of_norm_limit (g := g) (x := 0) hρ0
    (by rw [Complex.ofReal_zero]; exact hgd)
    (by
      intro z hz
      rw [Complex.ofReal_zero] at hz
      exact fun h => (hgm z ⟨hz.2, hz.1⟩).2 h)
    (fun t htb => hlim t (by rwa [Complex.ofReal_zero] at htb))
  rw [Complex.ofReal_zero] at hGd hGe hGr
  have hGg : ∀ w ∈ H ∩ ball (0 : ℂ) ρ, G w = g w := fun w hw => hGe ⟨hw.2, hw.1⟩
  have hconj : ∀ z ∈ ball (0 : ℂ) ρ, conj z ∈ ball (0 : ℂ) ρ := fun z hz => by
    rw [mem_ball_zero_iff, RCLike.norm_conj]; exact mem_ball_zero_iff.1 hz
  have hMz : ∀ z ∈ ball (0 : ℂ) ρ, G z * conj (G (conj z)) = 1 := by
    set M : ℂ → ℂ := fun z => G z * conj (G (conj z)) with hM
    have hMd : DifferentiableOn ℂ M (ball 0 ρ) := by
      intro z hz
      have h1 : DifferentiableAt ℂ G z := hGd.differentiableAt (isOpen_ball.mem_nhds hz)
      have h2 : DifferentiableAt ℂ G (conj z) :=
        hGd.differentiableAt (isOpen_ball.mem_nhds (hconj z hz))
      have h3 := h2.conj_conj
      rw [Complex.conj_conj] at h3
      exact (h1.mul h3).differentiableWithinAt
    have h0b : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ0
    have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), M z = 1 := by
      have h1 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝[≠] (0 : ℂ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have := (Complex.continuous_ofReal.tendsto 0).mono_left
            (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
          rwa [Complex.ofReal_zero] at this
        · exact eventually_nhdsWithin_of_forall fun t ht' =>
            Complex.ofReal_ne_zero.2 (show (0 : ℝ) < t from ht').ne'
      refine h1.frequently (Eventually.frequently ?_)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℝ) hρ0)] with t htb
      have htb' : (t : ℂ) ∈ ball (0 : ℂ) ρ := by simpa using htb
      have h2 := hGr t htb' (by simp)
      show G t * conj (G (conj (t : ℂ))) = 1
      rw [Complex.conj_ofReal, Complex.mul_conj, Complex.normSq_eq_norm_sq, h2]
      simp
    exact (hMd.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
      analyticOnNhd_const (convex_ball (0 : ℂ) ρ).isPreconnected h0b hfreq
  have hnorm : ∀ z ∈ ball (0 : ℂ) ρ, ‖G z‖ * ‖G (conj z)‖ = 1 := fun z hz => by
    have := congrArg norm (hMz z hz)
    rwa [norm_mul, RCLike.norm_conj, norm_one] at this
  have hup : ∀ z ∈ ball (0 : ℂ) ρ, 0 < z.im → ‖G z‖ < 1 := fun z hz hzi => by
    rw [hGg z ⟨hzi, hz⟩]
    exact mem_ball_zero_iff.1 (hgm z ⟨hzi, hz⟩).1
  have hlow : ∀ z ∈ ball (0 : ℂ) ρ, z.im < 0 → 1 < ‖G z‖ := fun z hz hzi => by
    have h1 := hup (conj z) (hconj z hz) (by simpa using hzi)
    have h2 := hnorm z hz
    by_contra h3
    have := mul_le_mul_of_nonneg_right (not_lt.1 h3) (norm_nonneg (G (conj z)))
    rw [h2, one_mul] at this
    exact absurd h1 (not_lt.2 this)
  have hupinj : InjOn (Complex.exp ∘ f) (closure (halfDisk r)) →
      ∀ z ∈ ball (0 : ℂ) ρ, ∀ z' ∈ ball (0 : ℂ) ρ, 0 < z.im → 0 < z'.im →
      G z = G z' → z = z' := by
    intro hinj z hz z' hz' hzi hzi' h
    rw [hGg z ⟨hzi, hz⟩, hGg z' ⟨hzi', hz'⟩] at h
    have h1 : Complex.exp (f z) = Complex.exp (f z') := by
      rw [← hgc z ⟨hzi, hz⟩, ← hgc z' ⟨hzi', hz'⟩, h]
    have hsubρ : ball (0 : ℂ) ρ ⊆ ball 0 (r + δ₂) := ball_subset_ball hρ2
    exact hinj2 hinj ⟨hzi, hsubρ hz⟩ ⟨hzi', hsubρ hz'⟩ h1
  have hGinj : InjOn (Complex.exp ∘ f) (closure (halfDisk r)) → InjOn G (ball (0 : ℂ) ρ) := by
    intro hinj z hz z' hz' h
    have hn : ‖G z‖ = ‖G z'‖ := by rw [h]
    rcases lt_trichotomy z.im 0 with hzi | hzi | hzi
    · have h1 := hlow z hz hzi
      have hzi' : z'.im < 0 := by
        rcases lt_trichotomy z'.im 0 with h2 | h2 | h2
        · exact h2
        · rw [hn, hGr z' hz' h2] at h1; exact absurd h1 (lt_irrefl _)
        · exact absurd ((hup z' hz' h2).trans (hn ▸ h1)) (lt_irrefl _)
      have h2 : G (conj z) = G (conj z') := by
        have a1 := hMz z hz
        have a2 := hMz z' hz'
        rw [← h] at a2
        have h0' : G z ≠ 0 := fun h0' => by rw [h0', zero_mul] at a1; exact zero_ne_one a1
        exact (starRingEnd ℂ).injective (mul_left_cancel₀ h0' (a1.trans a2.symm))
      exact (starRingEnd ℂ).injective (hupinj hinj _ (hconj z hz) _ (hconj z' hz')
        (by simpa using hzi) (by simpa using hzi') h2)
    · have h1 := hGr z hz hzi
      have hzi' : z'.im = 0 := by
        rcases lt_trichotomy z'.im 0 with h2 | h2 | h2
        · exact absurd (hn ▸ h1 ▸ hlow z' hz' h2) (lt_irrefl _)
        · exact h2
        · exact absurd (hn ▸ h1 ▸ hup z' hz' h2) (lt_irrefl _)
      by_contra hne''
      set d := dist z z' with hd
      have hd0 : 0 < d := dist_pos.2 hne''
      obtain ⟨ε₁, hε₁, hb1⟩ := Metric.isOpen_iff.1 isOpen_ball z hz
      obtain ⟨ε₂, hε₂, hb2⟩ := Metric.isOpen_iff.1 isOpen_ball z' hz'
      set ε := min (min ε₁ ε₂) (d / 2) with hε
      have hε0 : 0 < ε := lt_min (lt_min hε₁ hε₂) (half_pos hd0)
      have hs1 : ball z ε ⊆ ball 0 ρ :=
        (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans hb1
      have hs2 : ball z' ε ⊆ ball 0 ρ :=
        (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))).trans hb2
      have hdisj : Disjoint (ball z ε) (ball z' ε) := by
        refine ball_disjoint_ball ?_
        have : ε ≤ d / 2 := min_le_right _ _
        linarith
      have hopen : ∀ x : ℂ, x.im = 0 → ball x ε ⊆ ball 0 ρ → IsOpen (G '' ball x ε) := by
        intro x hx hxs
        have han : AnalyticOnNhd ℂ G (ball x ε) :=
          (hGd.mono hxs).analyticOnNhd isOpen_ball
        rcases han.is_constant_or_isOpen (convex_ball x ε).isPreconnected with ⟨c', hc'⟩ | ho
        · exfalso
          set u : ℂ := x + ((ε / 2 : ℝ) : ℂ) * Complex.I with hu
          have hub : u ∈ ball x ε := by
            rw [mem_ball, dist_eq_norm, hu, add_sub_cancel_left, norm_mul, Complex.norm_real,
              Complex.norm_I, mul_one, Real.norm_of_nonneg (by positivity)]
            linarith
          have hui : 0 < u.im := by
            have : u.im = ε / 2 := by simp [hu, hx]
            rw [this]; positivity
          have h3 := hup u (hxs hub) hui
          rw [hc' u hub, ← hc' x (mem_ball_self hε0), hGr x (hxs (mem_ball_self hε0)) hx] at h3
          exact lt_irrefl _ h3
        · exact ho _ Subset.rfl isOpen_ball
      have ho := (hopen z hzi hs1).inter (hopen z' hzi' hs2)
      have hv0 : G z ∈ G '' ball z ε ∩ G '' ball z' ε :=
        ⟨mem_image_of_mem G (mem_ball_self hε0), h ▸ mem_image_of_mem G (mem_ball_self hε0)⟩
      have hcl : Tendsto (fun a : ℝ => (a : ℂ) * G z) (𝓝[<] 1) (𝓝 (G z)) := by
        have := ((Complex.continuous_ofReal.tendsto 1).mul_const (G z)).mono_left
          (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
        rwa [Complex.ofReal_one, one_mul] at this
      have h4 : ∀ᶠ a : ℝ in 𝓝[<] 1, (a : ℂ) * G z ∈ G '' ball z ε ∩ G '' ball z' ε ∧
          a ∈ Ioo (0 : ℝ) 1 := by
        refine (hcl.eventually (ho.mem_nhds hv0)).and ?_
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with a ha ha0
        exact ⟨ha0, ha⟩
      obtain ⟨a, ⟨⟨w1, hw1, e1⟩, ⟨w2, hw2, e2⟩⟩, ha⟩ := h4.exists
      have hlt : ‖(a : ℂ) * G z‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.1.le, h1, mul_one]
        exact ha.2
      have hpos : ∀ w ∈ ball (0 : ℂ) ρ, G w = (a : ℂ) * G z → 0 < w.im := by
        intro w hw he'
        rcases lt_trichotomy w.im 0 with h2 | h2 | h2
        · exact absurd ((he' ▸ hlow w hw h2).trans hlt) (lt_irrefl _)
        · rw [← he', hGr w hw h2] at hlt; exact absurd hlt (lt_irrefl _)
        · exact h2
      have h12' := hupinj hinj w1 (hs1 hw1) w2 (hs2 hw2) (hpos w1 (hs1 hw1) e1) (hpos w2 (hs2 hw2) e2)
        (e1.trans e2.symm)
      exact hdisj.le_bot ⟨hw1, h12' ▸ hw2⟩
    · have h1 := hup z hz hzi
      have hzi' : 0 < z'.im := by
        rcases lt_trichotomy z'.im 0 with h2 | h2 | h2
        · exact absurd ((hn ▸ hlow z' hz' h2).trans h1) (lt_irrefl _)
        · rw [hn, hGr z' hz' h2] at h1; exact absurd h1 (lt_irrefl _)
        · exact h2
      exact hupinj hinj z hz z' hz' hzi hzi' h
  refine ⟨G, ⟨ρ, hrρ, hGd, hGr, hup, hGinj⟩, fun w hw => ?_⟩
  have hwS : w ∈ H ∩ ball (0 : ℂ) ρ := ⟨hw.1, ball_subset_ball hrρ.le hw.2⟩
  rw [hGg w hwS]
  exact ⟨fun h => (hgm w hwS).2 h, hgc w hwS⟩

private theorem ac_q {K : ℝ} {p : Seed} (hK : (8 : ℝ) ≤ K) (hp : p.sector K) : p.q ≤ 2 := by
  rw [hp.2.1]; unfold dual; rw [div_le_iff₀ (by linarith)]; linarith

private theorem ac_avoid {K : ℝ} {p : Seed} (hK : (8 : ℝ) ≤ K) (hp : p.sector K) : avoid p.q ≤ p.ρ := by
  have hq2 := ac_q hK hp
  obtain ⟨-, -, hg, hr⟩ := hp
  have hq0 : 0 < p.q := hg.1
  have hs : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hq0
  have hs2 : Real.sqrt p.q ^ 2 = p.q := Real.sq_sqrt hq0.le
  have key : p.r - period p.q / 2 = (p.ρ + p.q / 2) * (π / Real.sqrt p.q) := by
    unfold Seed.r period chi lam QuantumZipper.chiC InteractingSLE.sleLambda
    field_simp
    rw [hs2]
    ring
  have h0 : 0 ≤ (p.ρ + p.q / 2) * (π / Real.sqrt p.q) := by rw [← key]; linarith
  have h1 : 0 ≤ p.ρ + p.q / 2 := nonneg_of_mul_nonneg_left h0 (div_pos Real.pi_pos hs)
  unfold avoid; linarith

/-- Almost surely the lower wall is a fine transient simple ray. -/
theorem ae_wall_fine {K : ℝ} {p : Seed} (hK : (8 : ℝ) ≤ K) (hp : p.sector K) (α : ℝ) :
    ∀ᵐ x ∂wpField p.r, N29_7Fin.Fine (originRay p α x.rep) ∧
      Function.Injective (originRay p α x.rep).η ∧
      Tendsto (originRay p α x.rep).η atTop (Bornology.cobounded ℂ) := by
  have hg : p.good := hp.2.2.1
  have hk : p.q < 4 := by linarith [ac_q hK hp]
  set Q : PlaneRay → Prop := fun e => N29_7Fin.Fine e ∧ Function.Injective e.η ∧
    Tendsto e.η atTop (Bornology.cobounded ℂ) with hQ
  have hQadd : ∀ (e : PlaneRay) (i : ℤ), Q e → Q (e.addIndex i) :=
    fun e i h => ⟨h.1.addIndex i, h.2.1, h.2.2⟩
  have hray : ∀ᵐ e ∂p.rayLaw, ∀ i : ℤ, Q (e.addIndex i) := by
    obtain ⟨F, hF⟩ := N24_5.exists_F hg
    filter_upwards [hF, N29_1.ae_injective_rayLaw_of_avoid hg hk (ac_avoid hK hp),
      N29_1.ae_logProps hg hk, N28_1Fin.ae_goodPlane hg hk] with e he hi hlog hgood i
    exact hQadd e i ⟨⟨hgood, hlog⟩, hi, he.2.2.2.1⟩
  have hΦ : PlaneVersion p (planeVersion p) :=
    Classical.epsilon_spec (N29_1.exists_planeVersion_of_good hg hk)
  have hent : ∀ᵐ y ∂entrance p, ∀ i : ℤ, Q (y.1.addIndex i) := by
    refine ae_of_ae_map (μ := entrance p) (f := Prod.fst)
      (p := fun e : PlaneRay => ∀ i : ℤ, Q (e.addIndex i)) measurable_fst.aemeasurable ?_
    rw [N24_5.Closed.map_fst_entrance hg]
    exact hray
  have h : ∀ᵐ h ∂plaw p, ∀ i : ℤ, Q ((con (planeVersion p) α h).addIndex i) :=
    ae_read hg hΦ 0 _ (Q := fun y => ∀ i : ℤ, Q (y.1.addIndex i)) hent
  unfold plaw at h
  rw [N28_3.plane_background_law hg] at h
  filter_upwards [ae_of_ae_map (N21_2.measurable_rep (N21_2.seed_r_pos hg)).aemeasurable h]
    with x hx
  have hcon : con (planeVersion p) α x.rep
      = planeVersion p (reduceField p.r (shift x.rep (α * p.σ))) :=
    congrArg (planeVersion p) (show nf p.r 0 (α * p.σ) x.rep
        = reduceField p.r (shift x.rep (α * p.σ)) from
      congrArg (reduceField p.r) (N29_1.moveField_plane_zero _ _))
  rw [hcon] at hx
  unfold originRay
  exact hx _

/-- **Piece C.**  The chart of a sub-arc of the lower wall in the exterior disk of the wall. -/
theorem arc_chart (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) :
    ∀ᵐ x ∂wpField p.r, ∀ (n : ℤ) (σ₁ σ₂ : ℝ) (y r : ℚ) (s : ℕ),
      let S := sheets p (π/2) (sectorWalls p x.rep).1 n
      let c := Curve.ofFun fun t => pt (S.pos (σ₁ + t*(σ₂-σ₁)))
      let f : ℂ → ℂ := fun z => localCoord c.slitChart (z + (y : ℝ))
      σ₁ < σ₂ → Icc σ₁ σ₂ ⊆ S.I → σ₂ < (s : ℝ) →
      (c.Simple ∧ pole ∉ c.trace ∧ 0 < r ∧ r < |y| ∧
        (∀ z ∈ closure (halfDisk r), c.slitChart (pt (z+(y : ℝ))) ≠ pole) ∧
        InjOn (Complex.exp ∘ f) (closure (halfDisk r))) →
      (∀ z ∈ closure (halfDisk r), ∀ t ∈ S.I,
        Complex.exp (f z) = Complex.exp (S.pos t) → z.im = 0 ∧ t ∈ Icc σ₁ σ₂) →
      ∃ φ : ℂ → ℂ, (∃ ρ : ℝ, (r : ℝ) < ρ ∧ DifferentiableOn ℂ φ (Metric.ball 0 ρ) ∧
          InjOn φ (Metric.ball 0 ρ) ∧
          (∀ w ∈ Metric.ball (0 : ℂ) ρ, w.im = 0 → ‖φ w‖ = 1) ∧
          (∀ w ∈ Metric.ball (0 : ℂ) ρ, 0 < w.im → ‖φ w‖ < 1)) ∧
        ∀ w ∈ halfDisk r, φ w ≠ 0 ∧
          localCoord ((originRay p (π/2) x.rep).inv s) (φ w) = Complex.exp (f w) := by
  filter_upwards [ae_wall_fine hK hp (π/2)] with x hx n σ₁ σ₂ y r s
  intro S c f h12 _ h2s hadm hclear
  obtain ⟨hfine, hi, ht⟩ := hx
  set e := originRay p (π/2) x.rep with he
  have hline := N29_7Fin.sheet_line hfine p (π/2) n
  have hSI : S.I = univ := hline.1
  have hSp : S.pos = deck n ∘ e.tipLog := hline.2.1
  have hv : Continuous S.pos := by
    rw [hSp]
    have h : deck n ∘ e.tipLog = fun t => e.tipLog t + fullTurn * n * Complex.I := rfl
    rw [h]
    exact hfine.cont.add continuous_const
  have hve : ∀ t, Complex.exp (S.pos t) = e.η t := fun t => by
    rw [hSp, Function.comp_apply, N29_1.exp_deck]
    exact hfine.exp t
  have hg := hfine.gen
  obtain ⟨hs, hp', hr0, hry, hpole, hinj⟩ := hadm
  have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr0
  have hry' : (r : ℝ) < |(y : ℝ)| := by exact_mod_cast hry
  obtain ⟨φ, ⟨ρ, hρ, hd, hre, hup, hinjφ⟩, hφ⟩ := ac_core (e := e) hg ht (hg 0).1
    (N20_0.continuous_of_generated hg).2 hfine.ne hi hv hve h12 h2s hr' hry' (c := c) rfl hs hp'
    (f := f) rfl hpole fun z hz t h => hclear z hz t (by rw [hSI]; trivial) h
  exact ⟨φ, ⟨ρ, hρ, hd, hinjφ hinj, hre, hup⟩, hφ⟩

end IGBlueprint.Lib.N46_1
