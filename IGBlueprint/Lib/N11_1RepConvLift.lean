import IGBlueprint.Lib.N11_1RepConvLim

/-! # Node 11.1, `Conv`: the arguments of the derivatives converge -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv IsForwardSol logDerivFwd)
open InteractingSLE

namespace IGBlueprint.Lib.N11_1Rep

variable {W : ℝ → ℝ} {η : ℝ → ℂ} {τ T : ℝ≥0∞} {z : ℂ}

theorem tendsto_slice {ι α : Type*} [TopologicalSpace α] {p : Filter ι} {s : Set α} {x : α} (hx : x ∈ s) :
    Tendsto (fun i : ι => (i, x)) p (p ×ˢ 𝓝[s] x) :=
  tendsto_id.prodMk (tendsto_const_pure.mono_right (pure_le_nhdsWithin hx))

theorem cont_of_joint {ι α : Type*} [TopologicalSpace α] {F : ι → α → ℝ} {f : α → ℝ} {p : Filter ι} [p.NeBot] {s : Set α}
    (h : ∀ x ∈ s, Tendsto (fun y : ι × α => F y.1 y.2) (p ×ˢ 𝓝[s] x) (𝓝 (f x))) : ContinuousOn f s := by
  intro x hx
  have hpt : ∀ y ∈ s, Tendsto (fun i => F i y) p (𝓝 (f y)) := fun y hy => (h y hy).comp (tendsto_slice hy)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have h1 := (Metric.tendsto_nhds.1 (h x hx)) (ε / 2) (half_pos hε)
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 h1
  filter_upwards [hB, self_mem_nhdsWithin] with y hy hys
  refine lt_of_le_of_lt (le_of_tendsto ((hpt y hys).dist tendsto_const_nhds) ?_) (half_lt_self hε)
  filter_upwards [hA] with i hi
  exact (hAB (mk_mem_prod hi hy) : dist (F i y) (f x) < ε / 2).le

variable {G : ℝ≥0 → ℂ → ℂ} {c : ℝ≥0 → ℝ} {D : ℂ → ℂ} {O : Set ℂ}

theorem point_angle (hτ : 0 < τ) {x : ℂ} (hGt : ContinuousOn (fun s => (G s x).im) {s | (s : ℝ≥0∞) < τ})
    (hc : ∀ s : ℝ≥0, (s : ℝ≥0∞) < τ → 0 < c s) (hD : D x ≠ 0)
    (hP : Tendsto (fun s => Complex.exp (G s x) / (c s : ℝ)) (tail τ) (𝓝 (D x))) :
    ∃ l : ℝ, Tendsto (fun s => (G s x).im) (tail τ) (𝓝 l) ∧ D x = (‖D x‖ : ℂ) * Complex.exp (l * Complex.I) := by
  have := tail_neBot hτ
  have hn : ‖D x‖ ≠ 0 := norm_ne_zero_iff.2 hD
  have hn' : (‖D x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn
  obtain ⟨l, h1, h2⟩ := angle_lim (F := tail τ) (g := fun s : ℝ≥0 => (G s x).im)
    (w := D x / ‖D x‖) (by rw [norm_div, Complex.norm_real, norm_norm, div_self hn]) (fun S hS => by
      obtain ⟨t, ht, hts⟩ := tail_basis hτ hS
      refine ⟨{s | t ≤ s ∧ (s : ℝ≥0∞) < τ}, (tail_ge ht).and (tail_lt τ), hts, ?_, hGt.mono fun s hs => hs.2⟩
      exact OrdConnected.isPreconnected ⟨fun a ha b hb r hr =>
        ⟨ha.1.trans hr.1, lt_of_le_of_lt (ENNReal.coe_le_coe.2 hr.2) hb.2⟩⟩)
    (by
      refine (hP.div ((Complex.continuous_ofReal.tendsto _).comp hP.norm) hn').congr' ?_
      filter_upwards [tail_lt τ] with s hs
      have hcs := hc s hs
      simp only [Function.comp, Pi.div_apply]
      have e1 : Complex.exp (G s x) = (‖Complex.exp (G s x)‖ : ℂ) * Complex.exp ((G s x).im * Complex.I) := by
        rw [Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
      have e2 : (‖Complex.exp (G s x)‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (Complex.exp_ne_zero _))
      have e3 : ((c s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hcs.ne'
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcs, Complex.ofReal_div,
        div_div_div_cancel_right₀ e3]
      nth_rewrite 1 [e1]
      rw [mul_div_cancel_left₀ _ e2])
  exact ⟨l, h1, by rw [h2, mul_div_cancel₀ _ hn']⟩

theorem joint_angle (hO : IsOpen O) {x : ℂ} (hx : x ∈ O) (hGz : ∀ s : ℝ≥0, (s : ℝ≥0∞) < τ → ContinuousOn (G s) O)
    (hc : ∀ s : ℝ≥0, (s : ℝ≥0∞) < τ → 0 < c s) (hD : D x ≠ 0)
    (hP : Tendsto (fun y : ℝ≥0 × ℂ => Complex.exp (G y.1 y.2) / (c y.1 : ℝ)) (tail τ ×ˢ 𝓝[O] x) (𝓝 (D x))) {l : ℝ}
    (hl : Tendsto (fun s => (G s x).im) (tail τ) (𝓝 l)) :
    Tendsto (fun y : ℝ≥0 × ℂ => (G y.1 y.2).im) (tail τ ×ˢ 𝓝[O] x) (𝓝 l) := by
  have h1 : Tendsto (fun y : ℝ≥0 × ℂ => Complex.exp (G y.1 y.2 - G y.1 x)) (tail τ ×ˢ 𝓝[O] x) (𝓝 1) := by
    have h3 := hP.div (hP.comp ((tendsto_slice hx).comp tendsto_fst)) hD
    rw [div_self hD] at h3
    refine h3.congr' ?_
    filter_upwards [prod_mem_prod (tail_lt τ) univ_mem] with p hp
    have e3 : ((c p.1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hc _ hp.1).ne'
    simp only [Function.comp, Pi.div_apply]
    rw [Complex.exp_sub, div_div_div_cancel_right₀ e3]
  have h2 : ∀ᶠ y : ℝ≥0 × ℂ in tail τ ×ˢ 𝓝[O] x, 0 < (Complex.exp (G y.1 y.2 - G y.1 x)).re :=
    h1.eventually ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp))
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 h2
  rw [hO.nhdsWithin_eq hx] at hB
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.1 (inter_mem hB (hO.mem_nhds hx))
  have h4 : ∀ᶠ y : ℝ≥0 × ℂ in tail τ ×ˢ 𝓝[O] x, G y.1 y.2 - G y.1 x = Complex.log (Complex.exp (G y.1 y.2 - G y.1 x)) := by
    filter_upwards [prod_mem_prod (inter_mem hA (tail_lt τ)) (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr))] with p hp
    exact log_unique (J := Metric.ball x r) (q := fun y => G p.1 y - G p.1 x) (a := x)
      (convex_ball _ _).isPreconnected (((hGz _ hp.1.2).mono fun y hy => (hrB hy).2).sub continuousOn_const)
      (fun y hy => hAB (mk_mem_prod hp.1.1 (hrB hy).1)) (Metric.mem_ball_self hr)
      (sub_self _) p.2 hp.2
  have h5 : Tendsto (fun y : ℝ≥0 × ℂ => G y.1 y.2 - G y.1 x) (tail τ ×ˢ 𝓝[O] x) (𝓝 0) := by
    have h6 := (continuousAt_clog (Complex.one_mem_slitPlane)).tendsto.comp h1
    rw [Complex.log_one] at h6
    exact h6.congr' (h4.mono fun y hy => hy.symm)
  have h7 := ((Complex.continuous_im.tendsto _).comp h5).add (hl.comp tendsto_fst)
  rw [Complex.zero_im, zero_add] at h7
  refine h7.congr fun y => ?_
  simp [Function.comp]

theorem lift_lim (hτ : 0 < τ) (hO : IsOpen O) (hGz : ∀ s : ℝ≥0, (s : ℝ≥0∞) < τ → ContinuousOn (G s) O)
    (hGt : ∀ x ∈ O, ContinuousOn (fun s => (G s x).im) {s | (s : ℝ≥0∞) < τ})
    (hc : ∀ s : ℝ≥0, (s : ℝ≥0∞) < τ → 0 < c s) (hD : ∀ x ∈ O, D x ≠ 0)
    (hP : ∀ x ∈ O, Tendsto (fun y : ℝ≥0 × ℂ => Complex.exp (G y.1 y.2) / (c y.1 : ℝ)) (tail τ ×ˢ 𝓝[O] x) (𝓝 (D x))) :
    ∃ l : ℂ → ℝ, ContinuousOn l O ∧ (∀ x ∈ O, D x = (‖D x‖ : ℂ) * Complex.exp (l x * Complex.I)) ∧
      TendstoLocallyUniformlyOn (fun s y => (G s y).im) l (tail τ) O := by
  have := tail_neBot hτ
  have hex : ∀ x : ℂ, ∃ l : ℝ, x ∈ O → Tendsto (fun s => (G s x).im) (tail τ) (𝓝 l) ∧
      D x = (‖D x‖ : ℂ) * Complex.exp (l * Complex.I) := fun x => by
    by_cases hx : x ∈ O
    · obtain ⟨l, hl⟩ := point_angle hτ (hGt x hx) hc (hD x hx) ((hP x hx).comp (tendsto_slice hx))
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose l hl using hex
  have hj := fun x (hx : x ∈ O) => joint_angle hO hx hGz hc (hD x hx) (hP x hx) (hl x hx).1
  have hlc : ContinuousOn l O := cont_of_joint (F := fun s y => (G s y).im) hj
  exact ⟨l, hlc, fun x hx => (hl x hx).2, of_cc hlc hj⟩

theorem Run.lim_arg (h : Run W η τ z) (hO : IsOpen O)
    (hal : ∀ y ∈ O, ∀ s : ℝ≥0, (s : ℝ≥0∞) < τ → y ∈ QuantumZipper.H \ fwdHull W s)
    {Y : ℂ → ℂ} {v : ℝ≥0 → ℝ} (hc : ∀ s : ℝ≥0, (s : ℝ≥0∞) < τ → 0 < c s) (hYd : DifferentiableOn ℂ Y O) (hYi : InjOn Y O)
    (hY : TendstoLocallyUniformlyOn (fun (s : ℝ≥0) y => (fwdMap W s y - (v s : ℝ)) / (c s : ℝ)) Y (tail τ) O) :
    ∃ l : ℂ → ℝ, ContinuousOn l O ∧ (∀ x ∈ O, deriv Y x ≠ 0 ∧ deriv Y x = (‖deriv Y x‖ : ℂ) * Complex.exp (l x * Complex.I)) ∧
      TendstoLocallyUniformlyOn (fun (s : ℝ≥0) y => (logDerivFwd W s y).im) l (tail τ) O := by
  have hdY : ∀ y ∈ O, deriv Y y ≠ 0 := fun y hy => QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn hO hYd hYi hy
  have hdc : ContinuousOn (deriv Y) O := (hYd.deriv hO).continuousOn
  have h1 := hY.deriv (by
      filter_upwards [tail_lt τ] with s hs
      exact ((QuantumZipper.FwdHolo.differentiableOn_fwdMap h.cont s.coe_nonneg).mono fun y hy => hal y hy s hs).sub_const _
        |>.div_const _) hO
  obtain ⟨l, h2, h3, h4⟩ := lift_lim (G := fun (s : ℝ≥0) y => logDerivFwd W s y) (c := c) h.pos hO
    (fun s hs y hy => (continuousAt_logDerivFwd h.cont s.coe_nonneg (hal y hy _ hs)).continuousWithinAt)
    (fun x hx s hs => by
      obtain ⟨r, hr1, hr2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hs
      have h3 := Ito.continuousOn_logDerivFwd h.cont r.coe_nonneg (hal x hx r hr2) (s : ℝ)
        ⟨s.coe_nonneg, NNReal.coe_le_coe.2 (ENNReal.coe_le_coe.1 hr1.le)⟩
      have h5 : Tendsto (fun s : ℝ≥0 => (s : ℝ)) (𝓝 s) (𝓝[Icc 0 (r : ℝ)] (s : ℝ)) :=
        tendsto_nhdsWithin_iff.2 ⟨NNReal.continuous_coe.continuousAt, by
          filter_upwards [Iio_mem_nhds (ENNReal.coe_lt_coe.1 hr1)] with q hq
          exact ⟨q.coe_nonneg, NNReal.coe_le_coe.2 (le_of_lt hq)⟩⟩
      exact ((Complex.continuous_im.tendsto _).comp (h3.tendsto.comp h5)).mono_left nhdsWithin_le_nhds)
    hc hdY (fun x hx => by
      refine (cc_of h1 hdc hx).congr' ?_
      filter_upwards [prod_mem_prod (tail_lt τ) self_mem_nhdsWithin] with p hp
      simp only [Function.comp]
      rw [deriv_div_const, deriv_sub_const, Ito.deriv_fwdMap_eq_exp h.cont p.1.coe_nonneg (hal _ hp.2 _ hp.1)])
  exact ⟨l, h2, fun x hx => ⟨hdY x hx, h3 x hx⟩, h4⟩

end IGBlueprint.Lib.N11_1Rep
