import IGBlueprint.Lib.N46_2FinLocD
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N4_1Meas
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N1_1Access

/-! # The real line of the chart of a slit

Part of piece D (`side_value`) of 46.1. A real point of the chart of the complement of a sub-arc
never goes to the pole, and the time of the arc read along the real line is continuous, starts at
the first end and tends to the last end. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N46_1

open IGBlueprint IGBlueprint.Lib

/-- A real point is not sent to a point of the image which the half-plane already reaches. -/
theorem slit_ne_pole {F : SphereMap} {U : Region} (hF : Extended F half U) (hU : pole ∈ U)
    (t : ℝ) : F (pt t) ≠ pole := by
  intro ht
  obtain ⟨_, ⟨z, hz, rfl⟩, he⟩ := hF.1.2.2.1.surjOn hU
  have hzi : 0 < z.im := hz
  have hho : IsOpen H := QuantumZipper.isOpen_H
  set q : ℂ → ℂ := fun w => value (F (pt w)) with hq
  have hat : ∀ w : ℂ, 0 < w.im → ContinuousAt (fun w : ℂ => F (pt w)) w := fun w hw =>
    (hF.1.2.2.2.1.continuousAt (hF.1.1.1.mem_nhds ⟨w, hw, rfl⟩)).comp
      OnePoint.continuous_coe.continuousAt
  have hinj : ∀ a b : ℂ, 0 < a.im → 0 < b.im → F (pt a) = F (pt b) → a = b := fun a b ha hb hab =>
    OnePoint.coe_injective (hF.1.2.2.1.injOn ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ hab)
  -- values near the pole are large
  have hbig : ∀ {l : Filter ℂ}, Tendsto (fun w : ℂ => F (pt w)) l (𝓝 pole) →
      (∀ᶠ w in l, F (pt w) ≠ pole) → ∀ M : ℝ, ∀ᶠ w in l, M < ‖q w‖ := by
    intro l hl hne M
    have hK : IsCompact ((pt : ℂ → Sph) '' closedBall (0 : ℂ) M) :=
      (isCompact_closedBall _ _).image OnePoint.continuous_coe
    have hp : (pole : Sph) ∈ ((pt : ℂ → Sph) '' closedBall (0 : ℂ) M)ᶜ := by
      rintro ⟨w, _, hw⟩
      exact OnePoint.coe_ne_infty w hw
    filter_upwards [hl.eventually (hK.isClosed.isOpen_compl.mem_nhds hp), hne] with w hw hw'
    refine not_le.1 fun hle => hw ⟨q w, mem_closedBall_zero_iff.2 hle, ?_⟩
    exact N46_2Fin.pt_val hw'
  have hzne : ∀ᶠ w in 𝓝[≠] z, F (pt w) ≠ pole := by
    have h1 : ∀ᶠ w in 𝓝[≠] z, w ∈ H := nhdsWithin_le_nhds (hho.mem_nhds hz)
    filter_upwards [h1, self_mem_nhdsWithin] with w hw hwz hp
    exact hwz (hinj w z hw hz (hp.trans he.symm))
  have hzlim : Tendsto (fun w : ℂ => F (pt w)) (𝓝[≠] z) (𝓝 pole) := by
    have h1 := (hat z hzi).tendsto
    rw [he] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ w in 𝓝 z, w ∈ H ∧ (w ≠ z → 1 < ‖q w‖ ∧ F (pt w) ≠ pole) := by
    have h1 := eventually_nhdsWithin_iff.1 ((hbig hzlim hzne 1).and hzne)
    exact (show ∀ᶠ w in 𝓝 z, w ∈ H from hho.mem_nhds hz).and h1
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set δ := min ε (z.im / 2) with hδ
  have hδ0 : 0 < δ := lt_min hε (by linarith)
  have hb' : ∀ w ∈ ball z δ, w ∈ H ∧ (w ≠ z → 1 < ‖q w‖ ∧ F (pt w) ≠ pole) := fun w hw =>
    hb w (ball_subset_ball (min_le_left _ _) hw)
  -- the reciprocal of the chart is univalent near `z`
  set g : ℂ → ℂ := fun w => if w = z then 0 else (q w)⁻¹ with hg
  have hgd : DifferentiableOn ℂ g (ball z δ) := by
    refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (ball_mem_nhds z hδ0)).1 ⟨?_, ?_⟩
    · intro w hw
      have hwz : w ≠ z := hw.2
      have h1 := (hb' w hw.1).2 hwz
      have hd : DifferentiableAt ℂ q w := hF.1.2.2.2.2 w ⟨w, (hb' w hw.1).1, rfl⟩ h1.2
      have hq0 : q w ≠ 0 := norm_pos_iff.1 (by linarith [h1.1])
      have hgq : g =ᶠ[𝓝 w] fun v => (q v)⁻¹ := by
        filter_upwards [isOpen_ne.mem_nhds hwz] with v hv
        simp [hg, hv]
      exact ((hd.inv hq0).congr_of_eventuallyEq hgq).differentiableWithinAt
    · rw [← continuousWithinAt_compl_self]
      have h1 : Tendsto (fun w => (q w)⁻¹) (𝓝[≠] z) (𝓝 0) := by
        have h2 : Tendsto (fun w => ‖q w‖) (𝓝[≠] z) atTop := by
          refine tendsto_atTop.2 fun M => ?_
          exact (hbig hzlim hzne M).mono fun w hw => hw.le
        exact tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 h2)
      have h3 : g z = 0 := by simp [hg]
      unfold ContinuousWithinAt
      rw [h3]
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hwz : w ≠ z := hw
      simp [hg, hwz]
  have hgi : InjOn g (ball z δ) := by
    have h0 : ∀ w ∈ ball z δ, w ≠ z → g w ≠ 0 := by
      intro w hw hwz
      have h1 := (hb' w hw).2 hwz
      simp only [hg, if_neg hwz, ne_eq, inv_eq_zero]
      exact norm_pos_iff.1 (by linarith [h1.1])
    have hz0 : g z = 0 := by simp [hg]
    intro a ha b hb1 hab
    by_cases haz : a = z
    · by_cases hbz : b = z
      · rw [haz, hbz]
      · rw [haz, hz0] at hab
        exact absurd hab.symm (h0 b hb1 hbz)
    by_cases hbz : b = z
    · rw [hbz, hz0] at hab
      exact absurd hab (h0 a ha haz)
    simp only [hg, if_neg haz, if_neg hbz, inv_inj] at hab
    refine hinj a b (hb' a ha).1 (hb' b hb1).1 ?_
    rw [← N46_2Fin.pt_val ((hb' a ha).2 haz).2, ← N46_2Fin.pt_val ((hb' b hb1).2 hbz).2]
    exact congrArg pt hab
  have hop : IsOpen (g '' ball z δ) :=
    QuantumZipper.CA.isOpen_image_of_injOn isOpen_ball hgd hgi isOpen_ball subset_rfl
  have h00 : (0 : ℂ) ∈ g '' ball z δ := ⟨z, mem_ball_self hδ0, by simp [hg]⟩
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hop 0 h00
  -- points near the real point also go near the pole
  have htlim : Tendsto (fun w : ℂ => F (pt w)) (𝓝[H] (t : ℂ)) (𝓝 pole) := by
    have h1 : ContinuousWithinAt (fun w : ℂ => F (pt w)) H t :=
      (hF.2 (pt t) (N46_2Fin.pt_mem_closure (by simp))).comp
        OnePoint.continuous_coe.continuousWithinAt fun w hw => subset_closure ⟨w, hw, rfl⟩
    exact ht ▸ h1.tendsto
  have hfar : ∀ᶠ w in 𝓝[H] (t : ℂ), w ∈ ball (t : ℂ) (z.im / 2) :=
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (by linarith))
  have htne : ∀ᶠ w in 𝓝[H] (t : ℂ), F (pt w) ≠ pole := by
    filter_upwards [self_mem_nhdsWithin, hfar] with w hw hwf hp
    have hwz : w = z := hinj w z hw hz (hp.trans he.symm)
    rw [mem_ball, hwz, dist_eq_norm] at hwf
    have h2 := Complex.abs_im_le_norm (z - t)
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, abs_of_pos hzi] at h2
    linarith
  have hne : (𝓝[H] (t : ℂ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    show (t : ℂ) ∈ closure {w : ℂ | 0 < w.im}
    rw [Complex.closure_setOfPred_lt_im]; simp
  obtain ⟨w, ⟨⟨hwb, hwH⟩, hwf⟩, hwne⟩ := ((((hbig htlim htne (max 1 ρ⁻¹)).and
    (self_mem_nhdsWithin : ∀ᶠ w in 𝓝[H] (t : ℂ), w ∈ H)).and hfar).and htne).exists
  have hq1 : 1 < ‖q w‖ := (le_max_left _ _).trans_lt hwb
  have hqρ : ρ⁻¹ < ‖q w‖ := (le_max_right _ _).trans_lt hwb
  have hmem : (q w)⁻¹ ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball_zero_iff, norm_inv]
    exact inv_lt_of_inv_lt₀ hρ hqρ
  obtain ⟨w', hw', hgw⟩ := hsub hmem
  have hq0 : q w ≠ 0 := norm_pos_iff.1 (by linarith)
  have hw'z : w' ≠ z := by
    intro h
    rw [h] at hgw
    simp [hg] at hgw
    exact hq0 hgw.symm
  simp only [hg, if_neg hw'z, inv_inj] at hgw
  have h1 : F (pt w') = F (pt w) := by
    rw [← N46_2Fin.pt_val ((hb' w' hw').2 hw'z).2, ← N46_2Fin.pt_val hwne]
    exact congrArg pt hgw
  have hww : w' = w := hinj w' w (hb' w' hw').1 hwH h1
  rw [hww, mem_ball, dist_eq_norm] at hw'
  rw [mem_ball, dist_eq_norm] at hwf
  have h3 : ‖z - (t : ℂ)‖ ≤ ‖w - z‖ + ‖w - (t : ℂ)‖ := by
    rw [norm_sub_rev w z]
    exact norm_sub_le_norm_sub_add_norm_sub z w t
  have h4 := Complex.abs_im_le_norm (z - t)
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, abs_of_pos hzi] at h4
  have h5 : δ ≤ z.im / 2 := min_le_right _ _
  linarith

/-- The time of the arc along the real line of its slit chart. -/
theorem slit_time {v : ℝ → ℂ} (hv : Continuous v) (hvi : Function.Injective v) {σ₁ σ₂ : ℝ}
    (h12 : σ₁ < σ₂) {c : Curve} (hcdef : c = Curve.ofFun fun t => pt (v (σ₁ + t * (σ₂ - σ₁))))
    (hs : c.Simple) (hp : pole ∉ c.trace) :
    (∀ x : ℝ, c.slitChart (pt x) ≠ pole) ∧ ∃ τ : ℝ → ℝ, Continuous τ ∧ (∀ x, τ x ∈ Icc σ₁ σ₂) ∧
      τ 0 = σ₁ ∧ Tendsto τ atTop (𝓝 σ₂) ∧ Tendsto τ atBot (𝓝 σ₂) ∧
      ∀ x : ℝ, localCoord c.slitChart x = v (τ x) := by
  set r0 : RawCurve := ⟨fun u : unitInterval => pt (v (σ₁ + (u : ℝ) * (σ₂ - σ₁))),
    OnePoint.continuous_coe.comp (hv.comp (by fun_prop))⟩ with hr0
  have hcr : c = Curve.ofRaw r0 := by
    rw [hcdef]
    exact N17_2Chart.ofFun_eq fun u => rfl
  have htr : c.trace = range r0 := by rw [hcr]; exact N4_1.trace_ofRaw r0
  have hst : c.start = r0 0 := by rw [hcr]; exact N4_3Rep.start_ofRaw r0
  have hfi : c.finish = r0 1 := by rw [hcr]; exact N4_3Rep.finish_ofRaw r0
  have hst' : c.start = pt (v σ₁) := by
    rw [hst]; show pt (v (σ₁ + (0 : ℝ) * (σ₂ - σ₁))) = _; simp
  have hfi' : c.finish = pt (v σ₂) := by
    rw [hfi]; show pt (v (σ₁ + (1 : ℝ) * (σ₂ - σ₁))) = _; congr 2; ring
  have S := N46_2Fin.slit_spec hs hp
  set F := c.slitChart with hF
  have hne : ∀ x : ℝ, F (pt x) ≠ pole := fun x => slit_ne_pole S.1 hp x
  refine ⟨hne, ?_⟩
  set q : ℝ → ℂ := fun x => value (F (pt x)) with hq
  have hcl : ∀ x : ℝ, (pt x : Sph) ∈ closure half := fun x => N46_2Fin.pt_mem_closure (by simp)
  have hmem : ∀ x : ℝ, q x ∈ v '' Icc σ₁ σ₂ := by
    intro x
    have h1 : F (pt x) ∈ c.trace := by
      have h2 := N46_2Fin.slit_real S.1 (hne x)
      exact not_not.1 h2
    rw [htr] at h1
    obtain ⟨u, hu⟩ := h1
    refine ⟨σ₁ + (u : ℝ) * (σ₂ - σ₁), ⟨?_, ?_⟩, ?_⟩
    · have := mul_nonneg u.2.1 (sub_nonneg.2 h12.le)
      linarith
    · have := mul_le_mul_of_nonneg_right u.2.2 (sub_nonneg.2 h12.le)
      linarith
    · refine OnePoint.coe_injective ?_
      exact hu.trans (N46_2Fin.pt_val (hne x)).symm
  have hqc : Continuous q := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    refine (N46_2Fin.contAt_value (hne x)).comp (g := value) (f := fun y : ℝ => F (pt y)) ?_
    have h1 : ContinuousOn (fun y : ℝ => F (pt y)) univ :=
      S.1.2.comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn
        fun y _ => hcl y
    exact h1.continuousAt univ_mem
  -- the inverse of the arc
  set K := Icc σ₁ σ₂ with hK
  have : CompactSpace K := isCompact_iff_compactSpace.1 isCompact_Icc
  let j : K → ℂ := fun t => v t
  have hj : IsEmbedding j :=
    ((hv.comp continuous_subtype_val).isClosedEmbedding
      (fun a b hab => Subtype.ext (hvi hab))).isEmbedding
  have hex : ∀ x, ∃ t : K, j t = q x := fun x => by
    obtain ⟨t, ht, he⟩ := hmem x
    exact ⟨⟨t, ht⟩, he⟩
  choose T hT using hex
  have hTc : Continuous T := by
    rw [hj.continuous_iff]
    have e : j ∘ T = q := funext hT
    rw [e]; exact hqc
  set τ : ℝ → ℝ := fun x => (T x : ℝ) with hτ
  have hτv : ∀ x, q x = v (τ x) := fun x => (hT x).symm
  have hτc : Continuous τ := continuous_subtype_val.comp hTc
  have hτ0 : τ 0 = σ₁ := by
    refine hvi ?_
    rw [← hτv]
    have h1 : F (pt ((0 : ℝ) : ℂ)) = pt (v σ₁) := by
      rw [Complex.ofReal_zero, S.2.1, hst']
    show value (F (pt ((0 : ℝ) : ℂ))) = v σ₁
    rw [h1]; rfl
  have hinf : ∀ {l : Filter ℝ}, Tendsto (fun x : ℝ => ‖(x : ℂ)‖) l atTop →
      Tendsto τ l (𝓝 σ₂) := by
    intro l hl
    have h1 : Tendsto (fun x : ℝ => (pt x : Sph)) l (𝓝[closure half] pole) :=
      tendsto_nhdsWithin_iff.2 ⟨N1_1.tendsto_pole_of_norm hl, Eventually.of_forall hcl⟩
    have hpc : (pole : Sph) ∈ closure half := by
      have h2 : Tendsto (fun x : ℝ => (pt x : Sph)) atTop (𝓝 pole) :=
        N1_1.tendsto_pole_of_norm (by
          simpa [Complex.norm_real, Real.norm_eq_abs] using tendsto_abs_atTop_atTop)
      exact isClosed_closure.mem_of_tendsto h2 (Eventually.of_forall hcl)
    have h3 : Tendsto (fun x : ℝ => F (pt x)) l (𝓝 (pt (v σ₂))) := by
      have h4 := (S.1.2 pole hpc).tendsto.comp h1
      rwa [S.2.2.1, hfi'] at h4
    have h5 : Tendsto q l (𝓝 (v σ₂)) := by
      have h6 : ContinuousAt value (pt (v σ₂)) :=
        N46_2Fin.contAt_value (q := pt (v σ₂)) (OnePoint.coe_ne_infty _)
      have h8 := h6.tendsto.comp h3
      exact h8
    have h9 : Tendsto T l (𝓝 ⟨σ₂, h12.le, le_rfl⟩) := by
      rw [hj.tendsto_nhds_iff]
      have e : j ∘ T = q := funext hT
      rw [e]; exact h5
    exact (continuous_subtype_val.tendsto _).comp h9
  refine ⟨τ, hτc, fun x => (T x).2, hτ0, hinf ?_, hinf ?_, hτv⟩
  · simpa [Complex.norm_real, Real.norm_eq_abs] using tendsto_abs_atTop_atTop
  · simpa [Complex.norm_real, Real.norm_eq_abs] using tendsto_abs_atBot_atTop

end IGBlueprint.Lib.N46_1
