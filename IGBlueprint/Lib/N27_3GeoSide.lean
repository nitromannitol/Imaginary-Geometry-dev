import IGBlueprint.Lib.N27_3_Inside

/-! The first line after the contact time lies outside the Jordan curve closed up by the two
lines, when the second line arrives from the side of its starting point (node 27.3). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open LQGMetric.JordanMap (IsJordanCurve)
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace IGBlueprint.Lib.N27_3

theorem after_outside {A B : ℝ → ℂ} {s t T x y σ : ℝ} (hs : 0 < s) (ht : 0 < t) (hsT : s < T)
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 t))
    (hAinj : InjOn A (Icc 0 T)) (hBinj : InjOn B (Icc 0 t))
    (hA0 : A 0 = x) (hB0 : B 0 = y) (hσ : σ = 1 ∨ σ = -1) (hxy : 0 < σ * (y - x))
    (hAH : ∀ u ∈ Ioc (0 : ℝ) T, 0 < (A u).im) (hBH : ∀ u ∈ Ioc (0 : ℝ) t, 0 < (B u).im)
    (hend : A s = B t) (hmeet : ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 t, A u = B v → u = s)
    {F : ℂ ≃ₜ ℂ} {L : ℂ → ℂ → ℝ} (hF : PairLift univ F L) (h0 : F (A s) = 0)
    {N : Set ℝ} (hN : N ∈ 𝓝 s) (hmono : StrictMonoOn (fun u => (F (A u)).re) N)
    (him : ∀ u ∈ N, (F (A u)).im = 0)
    (hfrom : ∀ᶠ v in 𝓝[<] t, σ * (F (B v)).im ≤ 0) :
    IsJordanCurve (A '' Icc 0 s ∪ B '' Icc 0 t ∪ (fun τ : ℝ => (τ : ℂ)) '' uIcc x y) ∧
      ∀ u ∈ Ioc s T,
        A u ∈ jordanOut (A '' Icc 0 s ∪ B '' Icc 0 t ∪ (fun τ : ℝ => (τ : ℂ)) '' uIcc x y) := by
  set seg : Set ℂ := (fun τ : ℝ => (τ : ℂ)) '' uIcc x y with hseg
  set J : Set ℂ := A '' Icc 0 s ∪ B '' Icc 0 t ∪ seg with hJdef
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hsegc : IsCompact seg := isCompact_uIcc.image Complex.continuous_ofReal
  have hsegim : ∀ z ∈ seg, z.im = 0 := by
    rintro z ⟨τ, -, rfl⟩
    exact Complex.ofReal_im τ
  -- the window around the contact time
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
  obtain ⟨δ, hδ, hδε, hδs, hδT⟩ : ∃ δ > 0, 2 * δ < ε ∧ 0 < s - 2 * δ ∧ s + δ < T := by
    refine ⟨min (min (ε / 3) (s / 3)) ((T - s) / 2), ?_, ?_, ?_, ?_⟩
    · exact lt_min (lt_min (by linarith) (by linarith)) (by linarith)
    · have := min_le_left (min (ε / 3) (s / 3)) ((T - s) / 2)
      have := min_le_left (ε / 3) (s / 3)
      linarith
    · have := min_le_left (min (ε / 3) (s / 3)) ((T - s) / 2)
      have := min_le_right (ε / 3) (s / 3)
      linarith
    · have := min_le_right (min (ε / 3) (s / 3)) ((T - s) / 2)
      linarith
  have hwin : Icc (s - 2 * δ) (s + δ) ⊆ N := by
    intro u hu
    apply hεN
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  obtain ⟨δ', hδ', hδ't, hB'⟩ : ∃ δ' > 0, δ' < t ∧ ∀ v ∈ Ioo (t - δ') t,
      σ * (F (B v)).im ≤ 0 := by
    obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hfrom
    refine ⟨min (t - l) (t / 2), lt_min (sub_pos.2 hl) (by linarith), ?_, ?_⟩
    · exact (min_le_right _ _).trans_lt (by linarith)
    · intro v hv
      refine hsub ⟨?_, hv.2⟩
      have := min_le_left (t - l) (t / 2)
      linarith [hv.1]
  have hFA0 : ∀ w : ℂ, ∀ z : ℂ, F z = w → z = F.symm w := fun w z h => by
    rw [← h, F.symm_apply_apply]
  -- a disc about the contact point met only by the two ends
  set K : Set ℂ := A '' Icc 0 (s - 2 * δ) ∪ B '' Icc 0 (t - δ') ∪ seg with hK
  have hKc : IsCompact K := by
    refine ((isCompact_Icc.image_of_continuousOn (hA.mono ?_)).union
      (isCompact_Icc.image_of_continuousOn (hB.mono ?_))).union hsegc
    · exact Icc_subset_Icc_right (by linarith)
    · exact Icc_subset_Icc_right (by linarith)
  have hsT' : s ∈ Icc 0 T := ⟨hs.le, hsT.le⟩
  have htt : t ∈ Icc 0 t := ⟨ht.le, le_rfl⟩
  have h0K : (0 : ℂ) ∉ F '' K := by
    rintro ⟨z, hz, hz0⟩
    have hzA : z = A s := F.injective (hz0.trans h0.symm)
    subst hzA
    rcases hz with (⟨u, hu, he⟩ | ⟨v, hv, he⟩) | hz
    · have := hAinj ⟨hu.1, by linarith [hu.2]⟩ hsT' he
      linarith [hu.2]
    · have hvt : v = t := hBinj ⟨hv.1, by linarith [hv.2]⟩ htt (he.trans hend)
      linarith [hv.2]
    · exact (hAH s ⟨hs, hsT.le⟩).ne' (hsegim _ hz)
  obtain ⟨ρ, hρ, hρK⟩ := Metric.isOpen_iff.1 (F.isClosed_image.2 hKc.isClosed).isOpen_compl 0 h0K
  set U : Set ℂ := ball (0 : ℂ) ρ ∩ {w | 0 < σ * w.im} with hU
  have hUconv : Convex ℝ U := by
    refine (convex_ball _ _).inter ?_
    have : {w : ℂ | 0 < σ * w.im} = {w | 0 < (σ • Complex.imLm) w} := by
      ext w
      rfl
    rw [this]
    exact convex_halfSpace_gt (σ • Complex.imLm).isLinear 0
  have hUJ : Disjoint (F.symm '' U) J := by
    rw [disjoint_left]
    rintro z ⟨w, ⟨hwρ, hwσ⟩, rfl⟩ hz
    have hKw : F.symm w ∈ K → False := fun h => hρK hwρ ⟨_, h, F.apply_symm_apply w⟩
    have himw : ∀ z', F.symm w = z' → 0 < σ * (F z').im := by
      rintro z' rfl
      rwa [F.apply_symm_apply]
    rcases hz with (⟨u, hu, he⟩ | ⟨v, hv, he⟩) | hz
    · by_cases h : u ≤ s - 2 * δ
      · exact hKw (Or.inl (Or.inl ⟨u, ⟨hu.1, h⟩, he⟩))
      · have h1 := himw _ he.symm
        rw [him u (hwin ⟨(not_le.1 h).le, by linarith [hu.2]⟩), mul_zero] at h1
        exact lt_irrefl _ h1
    · by_cases h : v ≤ t - δ'
      · exact hKw (Or.inl (Or.inr ⟨v, ⟨hv.1, h⟩, he⟩))
      · have h1 := himw _ he.symm
        rcases hv.2.lt_or_eq with hvt | hvt
        · exact absurd h1 (not_lt.2 (hB' v ⟨not_le.1 h, hvt⟩))
        · rw [hvt, ← hend, h0] at h1
          simp at h1
    · exact hKw (Or.inr hz)
  -- the point before the contact
  have hcont : ∀ᶠ u in 𝓝 s, ‖F (A u)‖ < ρ := by
    have hAs : ContinuousAt A s := hA.continuousAt (Icc_mem_nhds hs hsT)
    have h1 : ContinuousAt (fun u => ‖F (A u)‖) s :=
      (F.continuous.continuousAt.comp hAs).norm
    exact h1.tendsto.eventually (gt_mem_nhds (by rw [h0, norm_zero]; exact hρ))
  obtain ⟨ε₁, hε₁, hε₁b⟩ := Metric.eventually_nhds_iff.1 hcont
  obtain ⟨d₁, hd₁, hd₁δ, hd₁ε⟩ : ∃ d₁ > 0, d₁ ≤ δ ∧ d₁ < ε₁ := by
    refine ⟨min δ (ε₁ / 2), lt_min hδ (by linarith), min_le_left _ _, ?_⟩
    exact (min_le_right _ _).trans_lt (by linarith)
  have hnear : ∀ u, |u - s| ≤ d₁ → ‖F (A u)‖ < ρ := fun u hu =>
    hε₁b (by rw [Real.dist_eq]; exact hu.trans_lt hd₁ε)
  set u' := s - d₁ with hu'
  set d := d₁ / 2 with hdd
  have hd : 0 < d := half_pos hd₁
  have hIccN : Icc (u' - d) (u' + d) ⊆ N := fun u hu => hwin
    ⟨by have := hu.1; rw [hu', hdd] at this; linarith,
      by have := hu.2; rw [hu', hdd] at this; linarith⟩
  have hu'd : u' ∈ Icc (u' - d) (u' + d) := ⟨by linarith, by linarith⟩
  have hsN : s ∈ N := mem_of_mem_nhds hN
  set a : ℂ := F (A u') with ha
  have haim : a.im = 0 := him u' (hIccN hu'd)
  have hare : a.re < 0 := by
    have h := hmono (hIccN hu'd) hsN (by rw [hu']; linarith)
    have h' : a.re < (F (A s)).re := h
    rwa [h0, Complex.zero_re] at h'
  have haρ : ‖a‖ < ρ := hnear u' (by
    rw [hu', abs_le]
    exact ⟨by linarith, by linarith⟩)
  have hJordan := inside_of_flat (A := A) (B := B) (s := s) (t := t) (x := x) (y := y) (σ := σ)
    hs ht (hA.mono (Icc_subset_Icc_right hsT.le)) hB
    (hAinj.mono (Icc_subset_Icc_right hsT.le)) hBinj hA0 hB0 hσ hxy
    (fun u hu => hAH u ⟨hu.1, hu.2.trans hsT.le⟩) hBH hend
    (fun u hu v hv h => hmeet u ⟨hu.1, hu.2.trans hsT.le⟩ v hv h) hF (u' := u') (d := d) hd
    (by rw [hu', hdd]; linarith) (by rw [hu', hdd]; linarith)
    (fun u hu => him u (hIccN hu)) (hmono.mono hIccN)
  obtain ⟨hJ, hin⟩ := hJordan
  rw [← hseg, ← hJdef] at hJ hin
  refine ⟨hJ, ?_⟩
  set K' : Set ℂ := A '' (Icc 0 (u' - d) ∪ Icc (u' + d) s) ∪ B '' Icc 0 t ∪ seg with hK'
  have hu'ds : u' + d < s := by rw [hu', hdd]; linarith
  have hu'd0 : 0 < u' - d := by rw [hu', hdd]; linarith
  have hK'c : IsCompact K' := by
    refine (((isCompact_Icc.union isCompact_Icc).image_of_continuousOn (hA.mono ?_)).union
      (isCompact_Icc.image_of_continuousOn hB)).union hsegc
    rintro u (hu | hu)
    · exact ⟨hu.1, by linarith [hu.2]⟩
    · exact ⟨by linarith [hu.1], hu.2.trans hsT.le⟩
  have hu'T : u' ∈ Icc 0 T := ⟨by linarith, by linarith⟩
  have haK' : a ∉ F '' K' := by
    rintro ⟨z, hz, hza⟩
    have hzA : z = A u' := F.injective hza
    subst hzA
    rcases hz with (⟨u, hu, he⟩ | ⟨v, hv, he⟩) | hz
    · have huT : u ∈ Icc 0 T := by
        rcases hu with hu | hu
        · exact ⟨hu.1, by linarith [hu.2]⟩
        · exact ⟨by linarith [hu.1], hu.2.trans hsT.le⟩
      have h := hAinj huT hu'T he
      rcases hu with hu | hu
      · linarith [hu.2]
      · linarith [hu.1]
    · have h := hmeet u' hu'T v hv he.symm
      linarith
    · exact (hAH u' ⟨by linarith, hu'T.2⟩).ne' (hsegim _ hz)
  obtain ⟨r₀, hr₀, hr₀K⟩ :=
    Metric.isOpen_iff.1 (F.isClosed_image.2 hK'c.isClosed).isOpen_compl a haK'
  have hleft : (F (A (u' - d))).re < a.re :=
    hmono (hIccN ⟨le_rfl, by linarith⟩) (hIccN hu'd) (by linarith)
  have hright : a.re < (F (A (u' + d))).re :=
    hmono (hIccN hu'd) (hIccN ⟨by linarith, le_rfl⟩) (by linarith)
  obtain ⟨r, hr, hrr, hrρ, hrl, hrr'⟩ : ∃ r > 0, r ≤ r₀ ∧ r ≤ ρ - ‖a‖ ∧
      r ≤ a.re - (F (A (u' - d))).re ∧ r ≤ (F (A (u' + d))).re - a.re := by
    refine ⟨min (min r₀ (ρ - ‖a‖)) (min (a.re - (F (A (u' - d))).re)
      ((F (A (u' + d))).re - a.re)), ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_min (lt_min hr₀ (by linarith)) (lt_min (by linarith) (by linarith))
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  -- real points of the small disc lie on the first line
  have hreal : ∀ z, F z ∈ ball a r → (F z).im = 0 → z ∈ A '' Icc (u' - d) (u' + d) := by
    intro z hz hzim
    have hzre : |(F z).re - a.re| < r := by
      refine lt_of_le_of_lt ?_ (mem_ball_iff_norm.1 hz)
      rw [← Complex.sub_re]
      exact Complex.abs_re_le_norm _
    rw [abs_lt] at hzre
    have hgc : ContinuousOn (fun u => (F (A u)).re) (Icc (u' - d) (u' + d)) :=
      Complex.continuous_re.comp_continuousOn (F.continuous.comp_continuousOn
        (hA.mono (Icc_subset_Icc hu'd0.le (by linarith))))
    obtain ⟨u, hu, he⟩ := intermediate_value_Icc (by linarith : u' - d ≤ u' + d) hgc
      (show (F z).re ∈ Icc (F (A (u' - d))).re (F (A (u' + d))).re from
        ⟨by linarith, by linarith⟩)
    refine ⟨u, hu, F.injective (Complex.ext he ?_)⟩
    rw [him u (hIccN hu), hzim]
  have hwindowJ : A '' Icc (u' - d) (u' + d) ⊆ J := by
    rintro z ⟨u, hu, rfl⟩
    exact Or.inl (Or.inl ⟨u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, rfl⟩)
  have hhalf : ∀ τ : ℝ, τ ≠ 0 →
      Convex ℝ (ball a r ∩ {w : ℂ | 0 < τ * w.im}) ∧
      (τ * τ = 1 → Disjoint (F.symm '' (ball a r ∩ {w | 0 < τ * w.im})) J) := by
    intro τ hτ
    constructor
    · refine (convex_ball _ _).inter ?_
      have : {w : ℂ | 0 < τ * w.im} = {w | 0 < (τ • Complex.imLm) w} := by
        ext w
        rfl
      rw [this]
      exact convex_halfSpace_gt (τ • Complex.imLm).isLinear 0
    · intro _
      rw [disjoint_left]
      rintro z ⟨w, ⟨hwr, hwτ⟩, rfl⟩ hz
      have hK'w : F.symm w ∈ K' → False := fun h =>
        hr₀K (ball_subset_ball hrr hwr) ⟨_, h, F.apply_symm_apply w⟩
      have himw : ∀ u ∈ Icc (u' - d) (u' + d), A u = F.symm w → False := by
        intro u hu he
        have h1 := him u (hIccN hu)
        rw [he, F.apply_symm_apply] at h1
        have h2 : 0 < τ * w.im := hwτ
        rw [h1, mul_zero] at h2
        exact lt_irrefl _ h2
      rcases hz with (⟨u, hu, he⟩ | ⟨v, hv, he⟩) | hz
      · rcases le_or_gt u (u' - d) with h | h
        · exact hK'w (Or.inl (Or.inl ⟨u, Or.inl ⟨hu.1, h⟩, he⟩))
        rcases le_or_gt (u' + d) u with h' | h'
        · exact hK'w (Or.inl (Or.inl ⟨u, Or.inr ⟨h', hu.2⟩, he⟩))
        exact himw u ⟨h.le, h'.le⟩ he
      · exact hK'w (Or.inl (Or.inr ⟨v, hv, he⟩))
      · exact hK'w (Or.inr hz)
  have hlow : F.symm '' (ball a r ∩ {w | 0 < (-σ) * w.im}) ⊆ jordanIn J := by
    have hσn : (-σ) ≠ 0 := neg_ne_zero.2 hσ0
    have hconn : IsPreconnected (F.symm '' (ball a r ∩ {w | 0 < (-σ) * w.im})) :=
      (hhalf (-σ) hσn).1.isPreconnected.image _ F.symm.continuous.continuousOn
    have hdis := (hhalf (-σ) hσn).2 (by rw [neg_mul_neg]; exact hσ2)
    rcases InteractingSLE.WangWu.IsPreconnected.subset_jordanIn_or_subset_jordanOut hJ hconn
      hdis with h | h
    · exact h
    exfalso
    have hsmall : ∀ᶠ η : ℝ in 𝓝[>] 0, η < r :=
      nhdsWithin_le_nhds (gt_mem_nhds hr)
    obtain ⟨η, hηin, hηr, hη0⟩ := (hin.and (hsmall.and self_mem_nhdsWithin)).exists
    have hη0' : (0 : ℝ) < η := hη0
    have hmem : a - σ * η * I ∈ ball a r ∩ {w | 0 < (-σ) * w.im} := by
      constructor
      · rw [mem_ball_iff_norm, show a - σ * η * I - a = -(σ * η * I) by ring, norm_neg,
          norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hη0']
        have h1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
        rw [h1, one_mul]
        exact hηr
      · have h1 : (a - σ * η * I).im = -(σ * η) := by
          simp [haim]
        change 0 < -σ * (a - σ * η * I).im
        rw [h1, neg_mul_neg, ← mul_assoc, hσ2, one_mul]
        exact hη0'
    exact disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut J) hηin
      (h ⟨_, hmem, rfl⟩)
  have hU0 : F.symm '' U ⊆ jordanOut J := by
    have hconn : IsPreconnected (F.symm '' U) :=
      hUconv.isPreconnected.image _ F.symm.continuous.continuousOn
    rcases InteractingSLE.WangWu.IsPreconnected.subset_jordanIn_or_subset_jordanOut hJ hconn
      hUJ with h | h
    swap
    · exact h
    exfalso
    have hAu'J : A u' ∈ J := hwindowJ ⟨u', hu'd, rfl⟩
    have hnb : F ⁻¹' ball a r ∈ 𝓝 (A u') :=
      (isOpen_ball.preimage F.continuous).mem_nhds (mem_ball_self hr)
    obtain ⟨z, hz, hzout⟩ := mem_closure_iff_nhds.1
      (InteractingSLE.WangWu.mem_closure_jordanOut hJ hAu'J) _ hnb
    have hzJ : z ∉ J := hzout.1
    have hzball : F z ∈ ball a r := hz
    rcases lt_trichotomy (σ * (F z).im) 0 with hlt | heq | hgt
    · refine disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut J) (hlow ?_) hzout
      refine ⟨F z, ⟨hzball, ?_⟩, F.symm_apply_apply z⟩
      change 0 < -σ * (F z).im
      rw [neg_mul]
      exact neg_pos.2 hlt
    · have hzim : (F z).im = 0 := (mul_eq_zero.1 heq).resolve_left hσ0
      exact hzJ (hwindowJ (hreal z hzball hzim))
    · refine disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut J) (h ?_) hzout
      refine ⟨F z, ⟨?_, hgt⟩, F.symm_apply_apply z⟩
      rw [mem_ball_zero_iff]
      have h1 : ‖F z - a‖ < r := mem_ball_iff_norm.1 hzball
      have h2 := norm_le_insert' (F z) a
      linarith
  -- the point after the contact
  set u₁ := s + d₁ with hu₁
  have hu₁T : u₁ ∈ Icc 0 T := ⟨by linarith, by linarith⟩
  have hu₁N : u₁ ∈ N := hwin ⟨by linarith, by linarith⟩
  have hnotJ : ∀ u ∈ Ioc s T, A u ∉ J := by
    intro u hu hz
    have huT : u ∈ Icc 0 T := ⟨hs.le.trans hu.1.le, hu.2⟩
    rcases hz with (⟨v, hv, he⟩ | ⟨v, hv, he⟩) | hz
    · have h := hAinj ⟨hv.1, hv.2.trans hsT.le⟩ huT he
      linarith [hv.2, hu.1]
    · have h := hmeet u huT v hv he.symm
      linarith [hu.1]
    · exact (hAH u ⟨hs.trans hu.1, hu.2⟩).ne' (hsegim _ hz)
  have hu₁I : u₁ ∈ Ioc s T := ⟨by linarith, hu₁T.2⟩
  have h1out : A u₁ ∈ jordanOut J := by
    have hJc : IsClosed J := by
      obtain ⟨γ, hγc, -, hγ⟩ := id hJ
      rw [← hγ]
      exact ((isCompact_sphere 0 1).image_of_continuousOn hγc).isClosed
    obtain ⟨r₂, hr₂, hr₂J⟩ := Metric.isOpen_iff.1 hJc.isOpen_compl _ (hnotJ u₁ hu₁I)
    set b : ℂ := F (A u₁) with hb
    have hbim : b.im = 0 := him u₁ hu₁N
    have hbρ : ‖b‖ < ρ := hnear u₁ (by
      rw [hu₁, abs_le]
      exact ⟨by linarith, by linarith⟩)
    have hlim : Tendsto (fun η : ℝ => F.symm (b + σ * η * I)) (𝓝 0) (𝓝 (A u₁)) := by
      have h : Continuous (fun η : ℝ => F.symm (b + σ * η * I)) :=
        F.symm.continuous.comp (by fun_prop)
      have h' := h.tendsto 0
      simpa only [Complex.ofReal_zero, mul_zero, zero_mul, add_zero, hb,
        F.symm_apply_apply] using h'
    have hsmall : ∀ᶠ η : ℝ in 𝓝[>] 0, η < ρ - ‖b‖ :=
      nhdsWithin_le_nhds (gt_mem_nhds (by linarith))
    obtain ⟨η, hηb, hηr, hη0⟩ := (((hlim.mono_left nhdsWithin_le_nhds).eventually
      (ball_mem_nhds _ hr₂)).and (hsmall.and self_mem_nhdsWithin)).exists
    have hη0' : (0 : ℝ) < η := hη0
    have hmem : b + σ * η * I ∈ U := by
      constructor
      · rw [mem_ball_zero_iff]
        refine (norm_add_le _ _).trans_lt ?_
        rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hη0']
        have h1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
        rw [h1, one_mul]
        linarith
      · have h1 : (b + σ * η * I).im = σ * η := by simp [hbim]
        change 0 < σ * (b + σ * η * I).im
        rw [h1, ← mul_assoc, hσ2, one_mul]
        exact hη0'
    have hsub : ball (A u₁) r₂ ⊆ jordanOut J := by
      rcases InteractingSLE.WangWu.IsPreconnected.subset_jordanIn_or_subset_jordanOut hJ
        (convex_ball (A u₁) r₂).isPreconnected (disjoint_left.2 fun z hz => hr₂J hz) with h | h
      · exact absurd (h hηb) fun h' => disjoint_left.1
          (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut J) h' (hU0 ⟨_, hmem, rfl⟩)
      · exact h
    exact hsub (mem_ball_self hr₂)
  intro u hu
  have hconn : IsPreconnected (A '' Ioc s T) :=
    isPreconnected_Ioc.image _ (hA.mono fun v hv => ⟨hs.le.trans hv.1.le, hv.2⟩)
  rcases InteractingSLE.WangWu.IsPreconnected.subset_jordanIn_or_subset_jordanOut hJ hconn
    (disjoint_left.2 fun z hz => by
      obtain ⟨v, hv, rfl⟩ := hz
      exact hnotJ v hv) with h | h
  · exact absurd (h ⟨u₁, hu₁I, rfl⟩) fun h' => disjoint_left.1
      (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut J) h' h1out
  · exact h ⟨u, hu, rfl⟩

end IGBlueprint.Lib.N27_3
