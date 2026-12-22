import IGBlueprint.Lib.N25_6FinPotA
import Mathlib.Topology.Instances.ZMultiples

/-!
# Node 25.6: the Green potential of the cutoff source, for an arbitrary branch of the profile

`PoleHyp'.greenPot_eq`: node 24.1 proves this identity when the hull is much smaller than the pole.
Here the cutoff agrees with the principal profile only up to a multiple of `2πα` near the hull. At a
point of the hull the multiple is computed along the boundary of the chart, up to the first real
point (`exists_real_right`), where it vanishes.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology Metric InteractingSLE InteractingSLE.Restart
open InteractingSLE.GB7a InteractingSLE.Restart.FlowStopIdentCMI
open QuantumZipper (H Hbar fwdMap fwdHull IsForwardSol greenH fwdMapInv)
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N25_6Fin.Tube

open IGBlueprint.Lib.N24_1Fin

variable {W : ℝ → ℝ} {t : ℝ} {η : ℝ → ℂ} {z₀ : ℂ} {α b : ℝ} {F : CMCut} {N : Set ℂ} {Cv R m : ℝ}

/-- The hypotheses of the source identity on `[0, t]`. -/
structure PoleHyp' (W : ℝ → ℝ) (t : ℝ) (η : ℝ → ℂ) (z₀ : ℂ) (α b : ℝ) (F : CMCut) (N : Set ℂ) :
    Prop where
  cont : Continuous W
  zero : W 0 = 0
  t_pos : 0 < t
  trace_cont : ContinuousOn η (Icc 0 t)
  fill : ∀ s ∈ Ioc (0 : ℝ) t, fwdHull W s = fillH (η '' Icc 0 s)
  pole : z₀ ∈ H \ fwdHull W t
  open_N : IsOpen N
  zero_N : (0 : ℂ) ∈ N
  pole_N : z₀ ∉ N
  hull_N : closure (fwdHull W t) ⊆ N
  f_eq : ∀ z ∈ N, z ∈ H → ∃ k : ℤ, F.f z = poleFun α b z₀ z + 2 * Real.pi * α * k
  dens_N : ∀ z ∈ N, QuantumZipper.K3.greenDensity F.f z = 0

/-- Real points far away are not sent into the hull by the extension of the inverse chart. -/
theorem exists_far (hW : Continuous W) (hW0 : W 0 = 0) {s : ℝ} (hs : 0 ≤ s) {G : ℂ → ℂ}
    (hFeq : EqOn G (fwdMapInv W s) H) (hFc : ContinuousOn G Hbar) :
    ∃ L : ℝ, ∀ x : ℝ, L ≤ x → G x ∉ fwdHull W s := by
  have hK := isHPHull_fwdHull hW hs
  have hg := isMapOut_fwdMap hW hW0 hs
  obtain ⟨ρ₀, hρ₀⟩ := hK.2.1.subset_closedBall 0
  set ρ := max ρ₀ 0 + 1 with hρ
  have hρ0 : 0 < ρ := by have := le_max_right ρ₀ 0; linarith
  have hKρ : fwdHull W s ⊆ closedBall 0 ρ := hρ₀.trans (closedBall_subset_closedBall (by
    have := le_max_left ρ₀ 0; linarith))
  refine ⟨6 * ρ + |W s|, fun x hx hc => ?_⟩
  have hxH : (x : ℂ) ∈ Hbar := mem_Hbar_of_im_eq_zero (by simp)
  have hFt : Tendsto G (𝓝[H] (x : ℂ)) (𝓝 (G x)) :=
    ((hFc _ hxH).mono QuantumZipper.H_subset_Hbar).tendsto
  have hne : (𝓝[H] (x : ℂ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    show (x : ℂ) ∈ closure QuantumZipper.H
    rw [closure_H]; exact hxH
  have hnear : ∀ᶠ ξ : ℂ in 𝓝[H] (x : ℂ), dist ξ (x : ℂ) < ρ / 2 :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds _ (by linarith))
  have h4 : 4 * ρ ≤ ‖G x‖ := by
    refine ge_of_tendsto hFt.norm ?_
    filter_upwards [hnear, self_mem_nhdsWithin] with ξ hξ hξH
    rw [hFeq hξH]
    by_contra hlt
    have hmem := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 hs hξH
    have h5 := norm_mapOut_lt hK hg hρ0 hKρ hmem (not_le.1 hlt)
    rw [QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 hs hξH] at h5
    have h6 : ‖(x : ℂ)‖ ≤ ‖ξ + W s‖ + ‖ξ - x‖ + ‖(W s : ℂ)‖ := by
      have : (x : ℂ) = (ξ + W s) - (ξ - x) - W s := by ring
      calc ‖(x : ℂ)‖ = ‖(ξ + W s) - (ξ - x) - W s‖ := by rw [← this]
        _ ≤ ‖(ξ + W s) - (ξ - x)‖ + ‖(W s : ℂ)‖ := norm_sub_le _ _
        _ ≤ _ := by linarith [norm_sub_le (ξ + (W s : ℂ)) (ξ - x)]
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h6
    rw [dist_eq_norm] at hξ
    linarith [le_abs_self x]
  have h7 := hKρ hc
  rw [mem_closedBall, dist_zero_right] at h7
  linarith

/-- **Along the boundary of the chart the hull is left at a real point.** -/
theorem exists_real_right (hW : Continuous W) (hW0 : W 0 = 0) {s : ℝ} (hs : 0 ≤ s) {G : ℂ → ℂ}
    (hFeq : EqOn G (fwdMapInv W s) H) (hFc : ContinuousOn G Hbar)
    (hFR : ∀ x : ℂ, x.im = 0 → G x ∉ H \ fwdHull W s) (hFim : ∀ x : ℝ, 0 ≤ (G x).im)
    {x : ℝ} (hx : 0 < (G x).im) :
    ∃ x₁ : ℝ, x < x₁ ∧ (G x₁).im = 0 ∧ ∀ v ∈ Icc x x₁, G v ∈ closure (fwdHull W s) := by
  have hcr : Continuous fun v : ℝ => G v := hFc.comp_continuous Complex.continuous_ofReal
    fun v => mem_Hbar_of_im_eq_zero (by simp)
  obtain ⟨L, hL⟩ := exists_far hW hW0 hs hFeq hFc
  have hzero : ∀ v : ℝ, 0 < (G v).im → G v ∈ fwdHull W s := fun v hv => by
    by_contra hK; exact hFR v (by simp) ⟨hv, hK⟩
  set Z := {v : ℝ | x ≤ v ∧ (G v).im = 0} with hZ
  have hZc : IsClosed Z := isClosed_Ici.inter
    (isClosed_eq (Complex.continuous_im.comp hcr) continuous_const)
  have hZn : Z.Nonempty := by
    refine ⟨max x L, le_max_left _ _, ?_⟩
    rcases (hFim (max x L)).lt_or_eq with h | h
    · exact absurd (hzero _ h) (hL _ (le_max_right _ _))
    · exact h.symm
  have hZb : BddBelow Z := ⟨x, fun v hv => hv.1⟩
  have hm := hZc.csInf_mem hZn hZb
  set x₁ := sInf Z with hx₁
  have hlt : x < x₁ := lt_of_le_of_ne hm.1 fun h => by
    have := hm.2; rw [← h] at this; exact hx.ne' this
  have hin : ∀ v ∈ Ico x x₁, G v ∈ fwdHull W s := fun v hv => by
    refine hzero v (lt_of_le_of_ne (hFim v) fun h => ?_)
    exact notMem_of_lt_csInf hv.2 hZb ⟨hv.1, h.symm⟩
  refine ⟨x₁, hlt, hm.2, fun v hv => ?_⟩
  rw [← closure_Ico hlt.ne] at hv
  exact map_mem_closure (f := fun v : ℝ => G v) hcr hv hin

theorem PoleHyp'.greenPot_eq (hI : PoleHyp' W t η z₀ α b F N) {s : ℝ} (hs : s ∈ Ioc 0 t) {y : ℂ}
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
      have hFim : ∀ v : ℝ, 0 ≤ (G v).im := fun v => by
        have hvH : (v : ℂ) ∈ Hbar := mem_Hbar_of_im_eq_zero (by simp)
        have hne : (𝓝[QuantumZipper.H] (v : ℂ)).NeBot := by
          rw [← mem_closure_iff_nhdsWithin_neBot, closure_H]
          exact hvH
        refine (isClosed_le continuous_const Complex.continuous_im).mem_of_tendsto
          ((hFc _ hvH).mono QuantumZipper.H_subset_Hbar).tendsto ?_
        filter_upwards [self_mem_nhdsWithin] with ξ hξ
        rw [hFeq hξ]; exact (hFΩ ξ hξ).1.le
      obtain ⟨x₁, hx₁, hr₁, hcl⟩ := exists_real_right hW hW0 hs0 hFeq hFc hFR hFim hpos
      have hclN : ∀ v ∈ Icc x x₁, G v ∈ N := fun v hv =>
        hI.hull_N (closure_mono (fwdHull_mono' hs.2) (hcl v hv))
      have hG := tendsto_greenPot_chart hW hW0 hv hI.open_N hvN hsI hFeq hFc hFN
      have hG₁ := tendsto_greenPot_chart hW hW0 hv hI.open_N hvN hsI hFeq hFc
        (hclN x₁ ⟨hx₁.le, le_rfl⟩)
      have hapos : 0 < (unc W s z₀).im := pole_im_pos hW hs0 hzs
      have ha : (unc W s z₀).im ≠ 0 := hapos.ne'
      have hP : ∀ v : ℝ, Tendsto (fun ξ : ℂ => poleFun α b (unc W s z₀) (ξ + W s)) (𝓝[H] (v : ℂ))
          (𝓝 0) := fun v => by
        have h1 := continuousAt_poleFun α b ha (v + W s)
        have h2 : Tendsto (fun ξ : ℂ => ξ + W s) (𝓝 (v : ℂ)) (𝓝 ((v + W s : ℝ) : ℂ)) := by
          have : Continuous fun ξ : ℂ => ξ + W s := by fun_prop
          simpa using this.tendsto (v : ℂ)
        have h3 := h1.tendsto.comp h2
        rw [poleFun_real α b ha] at h3
        exact h3.mono_left nhdsWithin_le_nhds
      -- a strip over the segment
      set Sg : Set ℂ := Complex.ofReal '' Icc x x₁ with hSg
      have hSgc : IsCompact Sg := isCompact_Icc.image Complex.continuous_ofReal
      have hSgx : Convex ℝ Sg := by
        have : Sg = Complex.ofRealCLM '' Icc x x₁ := rfl
        rw [this]
        exact (convex_Icc x x₁).linear_image Complex.ofRealCLM.toLinearMap
      obtain ⟨O, hOo, hO⟩ := (_root_.continuousOn_iff'.1 hFc) N hI.open_N
      have hSO : Sg ⊆ O := by
        rintro _ ⟨v, hv, rfl⟩
        have h1 : (v : ℂ) ∈ G ⁻¹' N ∩ Hbar := ⟨hclN v hv, mem_Hbar_of_im_eq_zero (by simp)⟩
        rw [hO] at h1; exact h1.1
      obtain ⟨δ, hδ, hδO⟩ := hSgc.exists_thickening_subset_open hOo hSO
      set δ' := min δ (unc W s z₀).im with hδ'
      have hδ0 : 0 < δ' := lt_min hδ hapos
      set V := thickening δ' Sg ∩ H with hV
      have hVc : IsPreconnected V := ((hSgx.thickening δ').inter
        ((convex_halfSpace_im_gt 0) : Convex ℝ {z : ℂ | 0 < z.im})).isPreconnected
      have hVN : ∀ ξ ∈ V, G ξ ∈ N := fun ξ hξ => by
        have h1 : ξ ∈ O ∩ Hbar := ⟨hδO (thickening_mono (min_le_left _ _) _ hξ.1),
          QuantumZipper.H_subset_Hbar hξ.2⟩
        rw [← hO] at h1; exact h1.1
      have hVim : ∀ ξ ∈ V, ξ.im < (unc W s z₀).im := fun ξ hξ => by
        obtain ⟨_, ⟨v, -, rfl⟩, hd⟩ := mem_thickening_iff.1 hξ.1
        have h1 : |(ξ - v).im| ≤ ‖ξ - v‖ := Complex.abs_im_le_norm _
        rw [Complex.sub_im, Complex.ofReal_im, sub_zero, ← dist_eq_norm] at h1
        exact ((le_abs_self _).trans h1).trans_lt (hd.trans_le (min_le_right _ _))
      set q : ℂ → ℝ := fun ξ => F.f (G ξ) + poleInt W z₀ α b s (G ξ) -
        poleFun α b (unc W s z₀) (ξ + W s) with hq
      have hqT : MapsTo q V (AddSubgroup.zmultiples (2 * Real.pi * α) : Set ℝ) := fun ξ hξ => by
        have hFξ : G ξ ∈ H \ fwdHull W s := by rw [hFeq hξ.2]; exact hFΩ ξ hξ.2
        have hGN := hVN ξ hξ
        obtain ⟨k, hk⟩ := poleInt_mod (α := α) (b := b) hW hs0 hzs hFξ
          (fun h => hI.pole_N (h ▸ hGN))
        obtain ⟨k', hk'⟩ := hI.f_eq _ hGN hFξ.1
        have h2 : unc W s (G ξ) = ξ + W s := by
          rw [unc, hFeq hξ.2, QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 hs0 hξ.2]
        refine AddSubgroup.mem_zmultiples_iff.2 ⟨k + k', ?_⟩
        show _ = F.f (G ξ) + poleInt W z₀ α b s (G ξ) - poleFun α b (unc W s z₀) (ξ + W s)
        rw [hk, hk', h2, zsmul_eq_mul]
        push_cast; ring
      have hqc : ContinuousOn q V := by
        have hGV : ContinuousOn G V := hFc.mono fun ξ hξ => QuantumZipper.H_subset_Hbar hξ.2
        have hsp : ContinuousOn (poleSpeed W z₀ α b) (Icc 0 s) := continuousOn_poleSpeed hW hs0 hzs
        have h1 : ContinuousOn (fun ξ => poleInt W z₀ α b s (G ξ)) V := by
          have h2 := Complex.continuous_im.comp_continuousOn
            (((differentiableOn_flowInt hW hs0 hsp).continuousOn).comp hGV fun ξ hξ => by
              rw [hFeq hξ.2]; exact hFΩ ξ hξ.2)
          refine h2.congr fun ξ hξ => ?_
          exact (im_flowInt hW hs0 hsp (by rw [hFeq hξ.2]; exact hFΩ ξ hξ.2)).symm
        refine ((F.smooth.continuous.comp_continuousOn hGV).add h1).sub ?_
        intro ξ hξ
        have hy0 : 0 < (ξ + W s).im := by simpa using (show 0 < ξ.im from hξ.2)
        have hyim : (ξ + W s).im < (unc W s z₀).im := by simpa using hVim ξ hξ
        have hslit : ∀ c : ℂ, (∀ l : ℝ, 1 ≤ l → ξ + W s ≠ l * c) → c ≠ 0 →
            ContinuousAt (poleLog c) (ξ + W s) := fun c hc hc0 => by
          refine ContinuousAt.clog (by fun_prop) ?_
          rw [Complex.mem_slitPlane_iff]
          by_contra hcon
          push Not at hcon
          refine hc ((ξ + W s) / c).re ?_ ?_
          · have := hcon.1; simp at this ⊢; linarith
          · have h3 : ((ξ + W s) / c).im = 0 := by have := hcon.2; simpa using this
            have h4 : (((ξ + W s) / c).re : ℂ) = (ξ + W s) / c := Complex.ext (by simp) (by simp [h3])
            rw [h4, div_mul_cancel₀ _ hc0]
        have hc0 : unc W s z₀ ≠ 0 := fun h => by rw [h] at hapos; exact lt_irrefl _ hapos
        have c1 := hslit (unc W s z₀) (fun l hl h => by
          have := congrArg Complex.im h
          rw [Complex.im_ofReal_mul] at this
          nlinarith) hc0
        have c2 := hslit (conj (unc W s z₀)) (fun l hl h => by
          have := congrArg Complex.im h
          rw [Complex.im_ofReal_mul, Complex.conj_im] at this
          nlinarith) (by simpa using hc0)
        have c3 : ContinuousAt (poleFun α b (unc W s z₀)) (ξ + W s) := by
          unfold poleFun
          exact Complex.continuous_im.continuousAt.comp
            ((continuousAt_const.mul (c1.add c2)).add (continuousAt_const.mul (c1.sub c2)))
        have c4 : ContinuousAt (fun ξ : ℂ => ξ + W s) ξ := by fun_prop
        exact (ContinuousAt.comp (f := fun ξ : ℂ => ξ + W s) c3 c4).continuousWithinAt
      have hVnhds : ∀ v ∈ Icc x x₁, V ∈ 𝓝[H] (v : ℂ) := fun v hv =>
        inter_mem (mem_nhdsWithin_of_mem_nhds (isOpen_thickening.mem_nhds
          (self_subset_thickening hδ0 _ ⟨v, hv, rfl⟩))) self_mem_nhdsWithin
      have hHne : ∀ v : ℝ, (𝓝[H] (v : ℂ)).NeBot := fun v => by
        rw [← mem_closure_iff_nhdsWithin_neBot]
        show (v : ℂ) ∈ closure QuantumZipper.H
        rw [closure_H]; exact mem_Hbar_of_im_eq_zero (by simp)
      -- at the real end the multiple vanishes
      have hlim₁ : Tendsto q (𝓝[H] (x₁ : ℂ)) (𝓝 0) := by
        have hFx : G x₁ = ((G x₁).re : ℂ) := Complex.ext (by simp) (by simp [hr₁])
        have hFt' : Tendsto G (𝓝[H] (x₁ : ℂ)) (𝓝[H \ fwdHull W s] ((G x₁).re : ℂ)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · rw [← hFx]
            exact ((hFc _ (mem_Hbar_of_im_eq_zero (by simp))).mono QuantumZipper.H_subset_Hbar).tendsto
          · filter_upwards [self_mem_nhdsWithin] with ξ hξ
            rw [hFeq hξ]; exact hFΩ ξ hξ
        have h1 := (tendsto_gapFun_of_alive (α := α) (b := b) hW hv hI.pole hsI _).comp hFt'
        have h2 := (hG₁.sub h1).sub (hP x₁)
        rw [sub_zero, sub_zero] at h2
        refine h2.congr fun ξ => ?_
        show greenPot W (dens F) s (G ξ) - gapFun W z₀ α b F s (G ξ) - _ = _
        rw [gapFun]; ring
      have hq0 : ∀ ξ ∈ V, q ξ = 0 := by
        intro ξ hξ
        have hconst : q =ᶠ[𝓝[H] (x₁ : ℂ)] fun _ => q ξ := by
          filter_upwards [hVnhds x₁ ⟨hx₁.le, le_rfl⟩] with ζ hζ
          exact hVc.constant_of_mapsTo (isDiscrete_iff_discreteTopology.2
            (inferInstanceAs (DiscreteTopology (AddSubgroup.zmultiples (2 * Real.pi * α))))) hqc hqT hζ hξ
        have := hHne x₁
        exact tendsto_nhds_unique (tendsto_const_nhds.congr' hconst.symm) hlim₁
      have heq : (fun ξ => greenPot W (dens F) s (G ξ) - poleFun α b (unc W s z₀) (ξ + W s))
          =ᶠ[𝓝[H] (x : ℂ)] fun ξ => gapFun W z₀ α b F s (G ξ) := by
        filter_upwards [hVnhds x ⟨le_rfl, hx₁.le⟩] with ξ hξ
        have h1 := hq0 ξ hξ
        simp only [hq] at h1
        rw [gapFun]; linarith
      have := hG.sub (hP x)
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

end IGBlueprint.Lib.N25_6Fin.Tube
