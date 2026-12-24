import IGBlueprint.Lib.N72_2FinFoA

/-!
# Node 72.2, FollowStep: the Green potential of a cutoff of the branch profile

`BrHyp.greenPot_eq` is `PoleHyp.greenPot_eq` of 24.1 for a window `N` with a branch `ℓ` of the logarithm of `1 - w/z₀` which is the principal
one on the real line. The only new point is `BrHyp.branch_eq`: near a boundary point of the chart whose image is in the hull the branch at the
end of the flow is the principal one. This boundary point is joined, along the boundary of the chart, to a point whose image is real, and
there the change of the profile tends to `0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology Metric InteractingSLE InteractingSLE.Restart
open InteractingSLE.GB7a InteractingSLE.Restart.FlowStopIdentCMI
open QuantumZipper (H Hbar fwdMap fwdHull IsForwardSol greenH fwdMapInv)
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N72_2Fin.Fo

open IGBlueprint.Lib.N24_1Fin

/-- The hypotheses of the source identity on `[0, t]`, with a branch. -/
structure BrHyp (W : ℝ → ℝ) (t : ℝ) (η : ℝ → ℂ) (z₀ : ℂ) (α b : ℝ) (F : CMCut) (N : Set ℂ) (ℓ : ℂ → ℂ) : Prop where
  cont : Continuous W
  zero : W 0 = 0
  t_pos : 0 < t
  trace_cont : ContinuousOn η (Icc 0 t)
  fill : ∀ s ∈ Ioc (0 : ℝ) t, fwdHull W s = fillH (η '' Icc 0 s)
  pole : z₀ ∈ H \ fwdHull W t
  open_N : IsOpen N
  zero_N : (0 : ℂ) ∈ N
  hull_N : closure (fwdHull W t) ⊆ N
  f_eq : ∀ z ∈ N, z ∈ H → F.f z = brFun α b ℓ z₀ z
  dens_N : ∀ z ∈ N, QuantumZipper.K3.greenDensity F.f z = 0
  br_cont : ContinuousOn ℓ N
  br_exp : ∀ z ∈ N, Complex.exp (ℓ z) = 1 - z / z₀
  br_real : ∀ x : ℝ, (x : ℂ) ∈ N → (ℓ x).im = (poleLog z₀ x).im

variable {W : ℝ → ℝ} {t : ℝ} {η : ℝ → ℂ} {z₀ : ℂ} {α b : ℝ} {F : CMCut} {N : Set ℂ} {ℓ : ℂ → ℂ} {Cv R m : ℝ}

/-- **The branch at the end of the flow is the principal one near the hull.** -/
theorem BrHyp.branch_eq (hI : BrHyp W t η z₀ α b F N ℓ) {s : ℝ} (hs : s ∈ Ioc 0 t) {G : ℂ → ℂ}
    (hFeq : EqOn G (fwdMapInv W s) H) (hFc : ContinuousOn G Hbar) (hFR : ∀ x : ℂ, x.im = 0 → G x ∉ H \ fwdHull W s) {x : ℝ}
    (hx : 0 < (G x).im) : ∀ᶠ ξ in 𝓝[H] (x : ℂ),
      brFun α b ℓ z₀ (G ξ) + poleInt W z₀ α b s (G ξ) = poleFun α b (unc W s z₀) (ξ + W s) := by
  have hW := hI.cont
  have hW0 := hI.zero
  have hs0 : 0 ≤ s := hs.1.le
  have hsI : s ∈ Icc 0 t := ⟨hs0, hs.2⟩
  have hzs : z₀ ∈ H \ fwdHull W s := Ito.mem_diff_fwdHull_of_le hI.pole hs.2
  have hap := pole_im_pos hW hs0 hzs
  set a := unc W s z₀ with ha
  have hΩ : ∀ ξ ∈ H, G ξ ∈ H \ fwdHull W s := fun ξ hξ => by
    rw [hFeq hξ]; exact QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 hs0 hξ
  have hun : ∀ ξ ∈ H, unc W s (G ξ) = ξ + W s := fun ξ hξ => by
    rw [unc, hFeq hξ, QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 hs0 hξ]
  have hGt : ∀ u : ℝ, Tendsto G (𝓝[H] (u : ℂ)) (𝓝 (G u)) := fun u =>
    ((hFc _ (mem_Hbar_of_im_eq_zero (by simp))).mono QuantumZipper.H_subset_Hbar).tendsto
  have hGH : ∀ u : ℝ, G u ∈ Hbar := fun u => by
    have hne : (𝓝[H] (u : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (real_mem_cl u)
    refine (isClosed_le continuous_const Complex.continuous_im).mem_of_tendsto (hGt u) ?_
    filter_upwards [self_mem_nhdsWithin] with ξ hξ using (hΩ ξ hξ).1.le
  obtain ⟨c, hxc, hc0, hcl⟩ := exists_right hW hW0 hs0 hFeq hFc hFR hGH hx
  have hclN : closure (fwdHull W s) ⊆ N := (closure_mono (fwdHull_mono' hs.2)).trans hI.hull_N
  -- a collar of the segment
  obtain ⟨ε, hε, hεN⟩ : ∃ ε > 0, ∀ ξ ∈ Hbar, ∀ u ∈ Icc x c, dist ξ (u : ℂ) < ε → G ξ ∈ N := by
    set J : Set ℂ := (fun u : ℝ => (u : ℂ)) '' Icc x c with hJ
    have hJc : IsCompact J := isCompact_Icc.image Complex.continuous_ofReal
    have hJH : ∀ p ∈ J, p ∈ Hbar := by
      rintro _ ⟨u, -, rfl⟩; exact mem_Hbar_of_im_eq_zero (by simp)
    have hev : ∀ p ∈ J, ∀ᶠ ξ in 𝓝[Hbar] p, G ξ ∈ N := by
      rintro _ ⟨u, hu, rfl⟩
      exact (hFc _ (hJH _ ⟨u, hu, rfl⟩)).tendsto (hI.open_N.mem_nhds (hclN (hcl u hu)))
    set O : Set ℂ := ⋃ p ∈ {p : ℂ × ℝ | 0 < p.2 ∧ ∀ ξ ∈ Hbar, dist ξ p.1 < p.2 → G ξ ∈ N}, ball p.1 p.2 with hO
    have hOo : IsOpen O := isOpen_biUnion fun p _ => isOpen_ball
    have hJO : J ⊆ O := fun p hp => by
      obtain ⟨r, hr, hrs⟩ := Metric.mem_nhdsWithin_iff.1 (hev p hp)
      exact mem_iUnion₂.2 ⟨(p, r), ⟨hr, fun ξ hξ hd => hrs ⟨mem_ball.2 hd, hξ⟩⟩, mem_ball_self hr⟩
    obtain ⟨ε, hε, hεO⟩ := hJc.exists_thickening_subset_open hOo hJO
    refine ⟨ε, hε, fun ξ hξ u hu hd => ?_⟩
    have h1 : ξ ∈ O := hεO (mem_thickening_iff.2 ⟨u, ⟨u, hu, rfl⟩, hd⟩)
    obtain ⟨p, hp, hξp⟩ := mem_iUnion₂.1 h1
    exact hp.2 ξ hξ (mem_ball.1 hξp)
  set d := min (ε / 2) (a.im / 2) with hd
  have hd0 : 0 < d := lt_min (by linarith) (by linarith)
  set S : Set ℂ := {ξ | x - d < ξ.re ∧ ξ.re < c + d ∧ 0 < ξ.im ∧ ξ.im < d} with hS
  have hSH : S ⊆ H := fun ξ hξ => hξ.2.2.1
  have hSl : ∀ ξ ∈ S, ξ.im < a.im := fun ξ hξ => by
    have := hξ.2.2.2; have := min_le_right (ε / 2) (a.im / 2); linarith
  have hSN : ∀ ξ ∈ S, G ξ ∈ N := fun ξ hξ => by
    refine hεN ξ (show (0 : ℝ) ≤ ξ.im from le_of_lt (hSH hξ)) (max x (min ξ.re c)) ⟨le_max_left _ _, max_le hxc.le (min_le_right _ _)⟩ ?_
    have h1 : |ξ.re - max x (min ξ.re c)| ≤ d := by
      obtain ⟨h1, h2, -, -⟩ := hξ
      rcases le_total ξ.re c with h | h
      · rw [min_eq_left h]
        rcases le_total x ξ.re with h' | h'
        · rw [max_eq_right h', sub_self, abs_zero]; exact hd0.le
        · rw [max_eq_left h', abs_le]; constructor <;> linarith
      · rw [min_eq_right h, max_eq_right hxc.le, abs_le]; constructor <;> linarith
    have h2 : |ξ.im| < d := by rw [abs_of_pos hξ.2.2.1]; exact hξ.2.2.2
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    have := min_le_left (ε / 2) (a.im / 2)
    linarith
  have hSp : IsPreconnected S := by
    have h1 : Convex ℝ S := by
      have e : S = Complex.re ⁻¹' Ioo (x - d) (c + d) ∩ Complex.im ⁻¹' Ioo 0 d := by
        ext ξ; simp only [hS, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioo]; tauto
      rw [e]
      exact ((convex_Ioo _ _).linear_preimage Complex.reLm).inter ((convex_Ioo _ _).linear_preimage Complex.imLm)
    exact h1.isPreconnected
  have hSx : ∀ u ∈ Icc x c, S ∈ 𝓝[H] (u : ℂ) := fun u hu => by
    have h1 : {ξ : ℂ | x - d < ξ.re ∧ ξ.re < c + d ∧ ξ.im < d} ∈ 𝓝 (u : ℂ) := by
      refine IsOpen.mem_nhds ?_ ⟨by simp; linarith [hu.1], by simp; linarith [hu.2], by simpa using hd0⟩
      exact (isOpen_lt continuous_const Complex.continuous_re).inter
        ((isOpen_lt Complex.continuous_re continuous_const).inter (isOpen_lt Complex.continuous_im continuous_const))
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with ξ hξ hξH
    exact ⟨hξ.1, hξ.2.1, hξH, hξ.2.2⟩
  -- the defect of the angular part
  set D : ℂ → ℝ := fun ξ => brFun 1 0 ℓ z₀ (G ξ) + poleInt W z₀ 1 0 s (G ξ) - poleFun 1 0 a (ξ + W s) with hD
  have hflow : ∀ ξ ∈ S, ∃ k : ℤ, ∀ α b : ℝ, brFun α b ℓ z₀ (G ξ) + poleInt W z₀ α b s (G ξ) =
      poleFun α b a (ξ + W s) + α * (2 * Real.pi * k) := fun ξ hξ => by
    have h := brFun_flow hW hs0 hzs (hΩ ξ (hSH hξ)) (hI.br_exp _ (hSN ξ hξ)) (by
      rw [hun ξ (hSH hξ)]; simpa using hSl ξ hξ)
    rwa [hun ξ (hSH hξ)] at h
  have hGS : ContinuousOn G S := (hFc.mono QuantumZipper.H_subset_Hbar).mono hSH
  have hbrc : ContinuousOn (brFun 1 0 ℓ z₀) (N ∩ Hbar) := by
    have h1 : ContinuousOn (poleLog (conj z₀)) (N ∩ Hbar) := by
      unfold poleLog
      exact ContinuousOn.clog (by fun_prop) fun w hw => slit_conj hzs.1 hw.2
    have h2 := hI.br_cont.mono (inter_subset_left (t := Hbar))
    unfold brFun
    exact Complex.continuous_im.comp_continuousOn
      ((continuousOn_const.mul (h2.add h1)).add (continuousOn_const.mul (h2.sub h1)))
  have hDc : ContinuousOn D S := by
    have h1 : ContinuousOn (fun ξ => brFun 1 0 ℓ z₀ (G ξ)) S :=
      hbrc.comp hGS fun ξ hξ => ⟨hSN ξ hξ, show (0 : ℝ) ≤ (G ξ).im from le_of_lt (hΩ ξ (hSH hξ)).1⟩
    have h2 : ContinuousOn (fun ξ => poleInt W z₀ 1 0 s (G ξ)) S :=
      (continuousOn_poleInt hW hs0 hzs 1 0).comp hGS fun ξ hξ => hΩ ξ (hSH hξ)
    have h3 : ContinuousOn (fun ξ : ℂ => poleFun 1 0 a (ξ + W s)) S := by
      have h4 : ContinuousOn (fun ξ : ℂ => poleLog a (ξ + W s)) S := by
        unfold poleLog
        exact ContinuousOn.clog (by fun_prop) fun w hw => slit_low hap (by simpa using hSl w hw)
      have h5 : ContinuousOn (fun ξ : ℂ => poleLog (conj a) (ξ + W s)) S := by
        unfold poleLog
        exact ContinuousOn.clog (by fun_prop) fun w hw => slit_conj hap (by simpa using (hSH hw).le)
      unfold poleFun
      exact Complex.continuous_im.comp_continuousOn
        ((continuousOn_const.mul (h4.add h5)).add (continuousOn_const.mul (h4.sub h5)))
    exact (h1.add h2).sub h3
  have hDk : ∀ ξ ∈ S, ∃ k : ℤ, D ξ = 2 * Real.pi * k := fun ξ hξ => by
    obtain ⟨k, hk⟩ := hflow ξ hξ
    exact ⟨k, by rw [hD]; simp only; rw [hk 1 0]; ring⟩
  -- the defect is small near the right end
  have hDlim : Tendsto D (𝓝[H] (c : ℂ)) (𝓝 0) := by
    have hcx : c ∈ Icc x c := ⟨hxc.le, le_rfl⟩
    have hGc : G c = ((G c).re : ℂ) := Complex.ext (by simp) (by simp [hc0])
    have hGN : G c ∈ N := hclN (hcl c hcx)
    have h1 : Tendsto (fun ξ => brFun 1 0 ℓ z₀ (G ξ)) (𝓝[H] (c : ℂ)) (𝓝 0) := by
      have e0 : brFun 1 0 ℓ z₀ (G c) = 0 := by
        have h2 := poleFun_real 1 0 (hzs.1 : 0 < z₀.im).ne' (G c).re
        rw [poleFun] at h2
        rw [brFun_eq, hGc, hI.br_real _ (by rw [← hGc]; exact hGN)]
        simpa using h2
      have h3 : Tendsto G (𝓝[H] (c : ℂ)) (𝓝[N ∩ Hbar] (G c)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨hGt c, ?_⟩
        filter_upwards [hSx c hcx] with ξ hξ using ⟨hSN ξ hξ, show (0 : ℝ) ≤ (G ξ).im from le_of_lt (hΩ ξ (hSH hξ)).1⟩
      have h4 := (hbrc _ ⟨hGN, hGH c⟩).tendsto.comp h3
      rwa [e0] at h4
    have h2 : Tendsto (fun ξ => poleInt W z₀ 1 0 s (G ξ)) (𝓝[H] (c : ℂ)) (𝓝 0) := by
      have h3 : Tendsto G (𝓝[H] (c : ℂ)) (𝓝[H \ fwdHull W s] ((G c).re : ℂ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨by rw [← hGc]; exact hGt c, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with ξ hξ using hΩ ξ hξ
      exact (tendsto_poleInt hW hI.pole 1 0 hsI _).comp h3
    have h3 : Tendsto (fun ξ : ℂ => poleFun 1 0 a (ξ + W s)) (𝓝[H] (c : ℂ)) (𝓝 0) := by
      have h1 := continuousAt_poleFun 1 0 hap.ne' (c + W s)
      have h2 : Tendsto (fun ξ : ℂ => ξ + W s) (𝓝 (c : ℂ)) (𝓝 ((c + W s : ℝ) : ℂ)) := by
        have : Continuous fun ξ : ℂ => ξ + W s := by fun_prop
        simpa using this.tendsto (c : ℂ)
      have h3 := h1.tendsto.comp h2
      rw [poleFun_real 1 0 hap.ne'] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    simpa using (h1.add h2).sub h3
  have hD0 : ∀ ξ ∈ S, D ξ = 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨ξ₁, h1, hne⟩ := hcon
    have hbig : 1 < |D ξ₁| := by
      obtain ⟨k, hk⟩ := hDk ξ₁ h1
      have hk0 : k ≠ 0 := fun h => hne (by rw [hk, h]; simp)
      have h2 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      rw [hk, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      nlinarith [Real.pi_gt_three]
    have hne' : (𝓝[H] (c : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (real_mem_cl c)
    obtain ⟨ξ₂, h2, h3⟩ := ((hDlim.norm.eventually_lt_const (show ‖(0 : ℝ)‖ < 1 by simp)).and
      (hSx c ⟨hxc.le, le_rfl⟩)).exists
    obtain ⟨ξ, hξ, h4⟩ := hSp.intermediate_value h3 h1 hDc.norm (show (1 : ℝ) ∈ Icc ‖D ξ₂‖ ‖D ξ₁‖ from ⟨h2.le, hbig.le⟩)
    obtain ⟨k, hk⟩ := hDk ξ hξ
    simp only [hk, Real.norm_eq_abs] at h4
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h4
    rcases eq_or_ne k 0 with h5 | h5
    · rw [h5] at h4; simp at h4
    · have h6 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs h5
      nlinarith [Real.pi_gt_three]
  filter_upwards [hSx x ⟨le_rfl, hxc.le⟩] with ξ hξ
  obtain ⟨k, hk⟩ := hflow ξ hξ
  have h1 := hD0 ξ hξ
  rw [hD] at h1
  simp only at h1
  rw [hk 1 0] at h1
  have h2 : 2 * Real.pi * (k : ℝ) = 0 := by linarith
  rw [hk α b, h2, mul_zero, add_zero]

/-- **The potential identity for a branch.** -/
theorem BrHyp.greenPot_eq (hI : BrHyp W t η z₀ α b F N ℓ) {s : ℝ} (hs : s ∈ Ioc 0 t) {y : ℂ}
    (hy : y ∈ H \ fwdHull W s) :
    greenPot W (dens F) s y = F.f y + poleInt W z₀ α b s y := by
  suffices h : gapFun W z₀ α b F s y = 0 by
    rw [gapFun] at h
    linarith
  have hW := hI.cont
  have hW0 := hI.zero
  have hs0 : 0 ≤ s := hs.1.le
  have hsI : s ∈ Icc 0 t := ⟨hs0, hs.2⟩
  have ht : 0 ≤ t := hs0.trans hs.2
  obtain ⟨Cv, R, m, hv, hvN⟩ := exists_src hI.open_N hI.zero_N hI.dens_N hW hW0 hI.t_pos hI.hull_N
  have hzs : z₀ ∈ H \ fwdHull W s := Ito.mem_diff_fwdHull_of_le hI.pole hs.2
  obtain ⟨G, hFeq, hFc, hFR⟩ := exists_extension_of_trace hW hW0 hs0
    (hI.trace_cont.mono (Icc_subset_Icc le_rfl hs.2)) (hI.fill s hs)
  set e := gapSpeed W z₀ α b F with he
  have hec : ContinuousOn e (Icc 0 s) :=
    (continuousOn_gapSpeed hW ht hv hI.pole).mono (Icc_subset_Icc le_rfl hs.2)
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hFΩ : ∀ ξ ∈ H, fwdMapInv W s ξ ∈ H \ fwdHull W s := fun ξ hξ =>
    QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 hs0 hξ
  set Rt : ℂ → ℝ := fun ξ => (flowInt W e s (fwdMapInv W s ξ)).im with hRt
  have hRtF : ∀ ξ ∈ H, Rt ξ = gapFun W z₀ α b F s (G ξ) := fun ξ hξ => by
    rw [hFeq hξ]
    show (flowInt W e s (fwdMapInv W s ξ)).im = _
    rw [im_flowInt hW hs0 hec (hFΩ ξ hξ), gapFun_eq_integral hW hv hI.pole hsI (hFΩ ξ hξ)]
  have hharm : InnerProductSpace.HarmonicOnNhd Rt H := by
    intro ξ hξ
    have hd : DifferentiableOn ℂ (fun ξ => flowInt W e s (fwdMapInv W s ξ)) H :=
      (differentiableOn_flowInt hW hs0 hec).comp
        (QuantumZipper.RS.differentiableOn_fwdMapInv hW hW0 hs0) fun ξ hξ => hFΩ ξ hξ
    exact (hd.analyticAt (hHo.mem_nhds hξ)).harmonicAt_im
  have hbdd : Bornology.IsBounded (Rt '' H) := by
    obtain ⟨Ce, hCe⟩ := isCompact_Icc.exists_bound_of_continuousOn hec
    have hCe0 : 0 ≤ Ce := (norm_nonneg _).trans (hCe 0 ⟨le_rfl, hs0⟩)
    obtain ⟨L, hL⟩ := exists_far_bound hW hs0
    refine isBounded_iff_forall_norm_le.2 ⟨max (Ce * L) (2 * Ce * s), ?_⟩
    rintro _ ⟨ξ, hξ, rfl⟩
    rw [Real.norm_eq_abs, hRtF ξ hξ, hFeq hξ, gapFun_eq_integral hW hv hI.pole hsI (hFΩ ξ hξ)]
    rcases le_total (fwdMapInv W s ξ).im L with h | h
    · exact ((abs_integral_kernel_le hW hs0 (hFΩ ξ hξ) hCe).trans
        (mul_le_mul_of_nonneg_left h hCe0)).trans (le_max_left _ _)
    · exact (abs_integral_kernel_le' hs0 hCe (hL _ (hFΩ ξ hξ) h)).trans
        (le_max_right _ _)
  have hlim : ∀ x : ℝ, x ∉ (∅ : Finset ℝ) → Tendsto (fun ξ => Rt ξ - (fun _ => (0 : ℝ)) ξ)
      (𝓝[H] (x : ℂ)) (𝓝 0) := by
    intro x _
    simp only [sub_zero]
    have hxH : (x : ℂ) ∈ Hbar := mem_Hbar_of_im_eq_zero (by simp)
    have hFt : Tendsto G (𝓝[H] (x : ℂ)) (𝓝 (G x)) :=
      ((hFc _ hxH).mono QuantumZipper.H_subset_Hbar).tendsto
    have hcongr : (fun ξ => gapFun W z₀ α b F s (G ξ)) =ᶠ[𝓝[H] (x : ℂ)] Rt := by
      filter_upwards [self_mem_nhdsWithin] with ξ hξ using (hRtF ξ hξ).symm
    refine Tendsto.congr' hcongr ?_
    have hFH : G x ∈ Hbar := by
      have hne : (𝓝[H] (x : ℂ)).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot]
        show (x : ℂ) ∈ closure QuantumZipper.H
        rw [closure_H]; exact hxH
      refine (isClosed_le continuous_const Complex.continuous_im).mem_of_tendsto hFt ?_
      filter_upwards [self_mem_nhdsWithin] with ξ hξ
      rw [hFeq hξ]; exact (hFΩ ξ hξ).1.le
    rcases (show (0 : ℝ) ≤ (G x).im from hFH).lt_or_eq with hpos | hzero
    · -- the image lies in the hull
      have hK : G x ∈ fwdHull W s := by
        by_contra hK; exact hFR x (by simp) ⟨hpos, hK⟩
      have hFN : G x ∈ N := hI.hull_N ((fwdHull_mono' hs.2).trans subset_closure hK)
      have hG := tendsto_greenPot_chart hW hW0 hv hI.open_N hvN hsI hFeq hFc hFN
      have ha : (unc W s z₀).im ≠ 0 := (pole_im_pos hW hs0 hzs).ne'
      have hP : Tendsto (fun ξ : ℂ => poleFun α b (unc W s z₀) (ξ + W s)) (𝓝[H] (x : ℂ)) (𝓝 0) := by
        have h1 := continuousAt_poleFun α b ha (x + W s)
        have h2 : Tendsto (fun ξ : ℂ => ξ + W s) (𝓝 (x : ℂ)) (𝓝 ((x + W s : ℝ) : ℂ)) := by
          have : Continuous fun ξ : ℂ => ξ + W s := by fun_prop
          simpa using this.tendsto (x : ℂ)
        have h3 := h1.tendsto.comp h2
        rw [poleFun_real α b ha] at h3
        exact h3.mono_left nhdsWithin_le_nhds
      have hevN : ∀ᶠ ξ in 𝓝[H] (x : ℂ), G ξ ∈ N := hFt (hI.open_N.mem_nhds hFN)
      have hk := hI.branch_eq hs hFeq hFc hFR hpos
      have heq : (fun ξ => greenPot W (dens F) s (G ξ) - poleFun α b (unc W s z₀) (ξ + W s))
          =ᶠ[𝓝[H] (x : ℂ)] fun ξ => gapFun W z₀ α b F s (G ξ) := by
        filter_upwards [hevN, self_mem_nhdsWithin, hk] with ξ hξN hξ hkξ
        have hFξ : G ξ ∈ H \ fwdHull W s := by rw [hFeq hξ]; exact hFΩ ξ hξ
        rw [gapFun, ← hkξ, hI.f_eq (G ξ) hξN hFξ.1]
        ring
      have := hG.sub hP
      rw [sub_zero] at this
      exact this.congr' heq
    · have hFx : G x = ((G x).re : ℂ) := Complex.ext (by simp) (by simp [hzero.symm])
      have hFt' : Tendsto G (𝓝[H] (x : ℂ)) (𝓝[H \ fwdHull W s] ((G x).re : ℂ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨by rw [← hFx]; exact hFt, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with ξ hξ
        rw [hFeq hξ]; exact hFΩ ξ hξ
      exact (tendsto_gapFun_of_alive hW hv hI.pole hsI _).comp hFt'
  have hzero : InnerProductSpace.HarmonicOnNhd (fun _ : ℂ => (0 : ℝ)) H := fun w _ =>
    ⟨contDiffAt_const, Filter.Eventually.of_forall fun _ => by
      simp [InnerProductSpace.laplacian_const]⟩
  have hEq := eqOn_of_tendsto_sub_H ∅ hharm hzero hbdd
    (isBounded_iff_forall_norm_le.2 ⟨0, by rintro _ ⟨w, -, rfl⟩; simp⟩) hlim
  have hfy : fwdMap W s y ∈ H := QuantumZipper.FwdHolo.mapsTo_fwdMap hW hs0 hy
  have h1 := hEq hfy
  rw [hRtF _ hfy, hFeq hfy, QuantumZipper.RS.fwdMapInv_fwdMap hW hW0 hs0 hy] at h1
  exact h1

end IGBlueprint.Lib.N72_2Fin.Fo
