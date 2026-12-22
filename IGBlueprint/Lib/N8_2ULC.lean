import IGBlueprint.Lib.MathlibAll

/-! # Node 8.2, row 15 (C3): uniform local connectivity of the pocket complements

The printed proof of 8.2 (IG.tex 3317-3333) gets uniform local connectivity "by injectivity of the
limiting parametrization. For the complements replace a segment between first and last hits by a
small boundary arc." This file proves that step.

* `unifLocConn_of_boundary`: let the `G n` be open, with `frontier (G n) ⊆ γ n '' S` and
  `γ n '' S ⊆ (G n)ᶜ` for the unit circle `S`. Suppose each `γ n` is continuous and injective on
  `S`, and `γ n → g` uniformly on `S`, with `g` continuous and injective on `S`. Then the
  complements `(G n)ᶜ` are uniformly locally connected in the sense of Pommerenke (1992),
  Sect. 2.2. The conclusion is written out exactly as `UnifLocConn (fun n => (G n)ᶜ)`, the
  hypothesis `hU` of Lib `N8_2.kernel_uniform`.
* `boundary_of_disk`: both frontier hypotheses hold when `G = f '' ball 0 1` is open and `f` is
  continuous and injective on the closed disk.
* `unifLocConn_of_disk`: the combination, for parametrizations of the closed disk.

The file imports only Mathlib.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N8_2ULC

/-- A common bound for the first `N` members of a family, for a property that persists under
shrinking. -/
theorem exists_pos_forall_lt {P : ℕ → ℝ → Prop}
    (hmono : ∀ n δ δ', 0 < δ' → δ' ≤ δ → P n δ → P n δ') (h : ∀ n, ∃ δ > 0, P n δ) (N : ℕ) :
    ∃ δ > 0, ∀ n < N, P n δ := by
  induction N with
  | zero => exact ⟨1, one_pos, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
  | succ N ih =>
    obtain ⟨δ₁, h₁, hP₁⟩ := ih
    obtain ⟨δ₂, h₂, hP₂⟩ := h N
    refine ⟨min δ₁ δ₂, lt_min h₁ h₂, fun n hn => ?_⟩
    by_cases hnN : n < N
    · exact hmono n δ₁ _ (lt_min h₁ h₂) (min_le_left _ _) (hP₁ n hnN)
    · have hn' : n = N := by omega
      subst hn'
      exact hmono n δ₂ _ (lt_min h₁ h₂) (min_le_right _ _) hP₂

/-- A uniformly convergent sequence of continuous maps on a compact set, with continuous limit,
is uniformly equicontinuous. -/
theorem equicontinuous_of_uniform {S : Set ℂ} (hS : IsCompact S) {γ : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hγc : ∀ n, ContinuousOn (γ n) S) (hgc : ContinuousOn g S)
    (hu : TendstoUniformlyOn γ g atTop S) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ n, ∀ s ∈ S, ∀ t ∈ S, dist s t < η → dist (γ n s) (γ n t) < ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hu (ε / 3) (by positivity))
  obtain ⟨η₀, hη₀, hg⟩ := Metric.uniformContinuousOn_iff.1
    (hS.uniformContinuousOn_of_continuous hgc) (ε / 3) (by positivity)
  obtain ⟨η₁, hη₁, hP⟩ := exists_pos_forall_lt
    (P := fun n η => ∀ s ∈ S, ∀ t ∈ S, dist s t < η → dist (γ n s) (γ n t) < ε)
    (by
      intro n η η' _ hle hP s hs t ht hst
      exact hP s hs t ht (lt_of_lt_of_le hst hle))
    (fun n => Metric.uniformContinuousOn_iff.1
      (hS.uniformContinuousOn_of_continuous (hγc n)) ε hε) N
  refine ⟨min η₀ η₁, lt_min hη₀ hη₁, fun n s hs t ht hst => ?_⟩
  by_cases hn : n < N
  · exact hP n hn s hs t ht (lt_of_lt_of_le hst (min_le_right _ _))
  · have h1 := hN n (by omega) s hs
    have h2 := hN n (by omega) t ht
    have h3 := hg s hs t ht (lt_of_lt_of_le hst (min_le_left _ _))
    have h4 := dist_triangle4 (γ n s) (g s) (g t) (γ n t)
    rw [dist_comm (γ n s) (g s)] at h4
    linarith

/-- An injective continuous map on a compact set has a uniformly continuous inverse. -/
theorem inj_uniform {S : Set ℂ} (hS : IsCompact S) {f : ℂ → ℂ} (hf : ContinuousOn f S)
    (hfi : InjOn f S) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ s ∈ S, ∀ t ∈ S, dist (f s) (f t) < δ → dist s t < η := by
  have hKc : IsCompact ((S ×ˢ S) ∩ {p : ℂ × ℂ | η ≤ dist p.1 p.2}) :=
    (hS.prod hS).inter_right (isClosed_le continuous_const continuous_dist)
  rcases ((S ×ˢ S) ∩ {p : ℂ × ℂ | η ≤ dist p.1 p.2}).eq_empty_or_nonempty with hKe | hKne
  · refine ⟨1, one_pos, fun s hs t ht _ => ?_⟩
    by_contra hst
    have hmem : (s, t) ∈ (S ×ˢ S) ∩ {p : ℂ × ℂ | η ≤ dist p.1 p.2} := ⟨⟨hs, ht⟩, not_lt.1 hst⟩
    rw [hKe] at hmem
    simp at hmem
  · have hF : ContinuousOn (fun p : ℂ × ℂ => dist (f p.1) (f p.2))
        ((S ×ˢ S) ∩ {p : ℂ × ℂ | η ≤ dist p.1 p.2}) :=
      continuous_dist.comp_continuousOn
        ((hf.comp continuousOn_fst fun p hp => hp.1.1).prodMk
          (hf.comp continuousOn_snd fun p hp => hp.1.2))
    obtain ⟨p₀, hp₀, hmin⟩ := hKc.exists_isMinOn hKne hF
    have hpos : 0 < dist (f p₀.1) (f p₀.2) := by
      rw [dist_pos]
      intro heq
      have h1 := hfi hp₀.1.1 hp₀.1.2 heq
      have h2 : η ≤ dist p₀.1 p₀.2 := hp₀.2
      rw [h1, dist_self] at h2
      linarith
    refine ⟨_, hpos, fun s hs t ht hst => ?_⟩
    by_contra hst'
    have hmem : (s, t) ∈ (S ×ˢ S) ∩ {p : ℂ × ℂ | η ≤ dist p.1 p.2} := ⟨⟨hs, ht⟩, not_lt.1 hst'⟩
    exact (not_le.2 hst) (isMinOn_iff.1 hmin _ hmem)

/-- Uniform injectivity along a uniformly convergent sequence with injective limit. -/
theorem uniform_inj_family {S : Set ℂ} (hS : IsCompact S) {γ : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hγc : ∀ n, ContinuousOn (γ n) S) (hγi : ∀ n, InjOn (γ n) S) (hgc : ContinuousOn g S)
    (hgi : InjOn g S) (hu : TendstoUniformlyOn γ g atTop S) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ n, ∀ s ∈ S, ∀ t ∈ S, dist (γ n s) (γ n t) < δ → dist s t < η := by
  obtain ⟨δ₀, hδ₀, hg⟩ := inj_uniform hS hgc hgi hη
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hu (δ₀ / 3) (by positivity))
  obtain ⟨δ₁, hδ₁, hP⟩ := exists_pos_forall_lt
    (P := fun n δ => ∀ s ∈ S, ∀ t ∈ S, dist (γ n s) (γ n t) < δ → dist s t < η)
    (by
      intro n δ δ' _ hle hP s hs t ht hst
      exact hP s hs t ht (lt_of_lt_of_le hst hle))
    (fun n => inj_uniform hS (hγc n) (hγi n) hη) N
  refine ⟨min (δ₀ / 3) δ₁, lt_min (by positivity) hδ₁, fun n s hs t ht hst => ?_⟩
  by_cases hn : n < N
  · exact hP n hn s hs t ht (lt_of_lt_of_le hst (min_le_right _ _))
  · have h1 := hN n (by omega) s hs
    have h2 := hN n (by omega) t ht
    have h3 : dist (γ n s) (γ n t) < δ₀ / 3 := lt_of_lt_of_le hst (min_le_left _ _)
    have h4 := dist_triangle4 (g s) (γ n s) (γ n t) (g t)
    rw [dist_comm (γ n t) (g t)] at h4
    exact hg s hs t ht (by linarith)

/-- Short arcs on the unit circle: close points are joined by a nontrivial arc that stays near
the first point. -/
theorem exists_arc {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ∀ s ∈ sphere (0 : ℂ) 1, ∀ t ∈ sphere (0 : ℂ) 1, dist s t < ρ →
      ∃ C ⊆ sphere (0 : ℂ) 1, IsCompact C ∧ IsConnected C ∧ C.Nontrivial ∧ s ∈ C ∧ t ∈ C ∧
        ∀ u ∈ C, dist u s < η := by
  have hexp : Continuous (fun θ : ℝ => Complex.exp (θ * Complex.I)) :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have hexp0 : ContinuousAt (fun θ : ℝ => Complex.exp (θ * Complex.I)) 0 := hexp.continuousAt
  obtain ⟨κ, hκ, hrot⟩ := Metric.continuousAt_iff.1 hexp0 η hη
  obtain ⟨κ', hκ'⟩ : ∃ κ', κ' = min κ 1 := ⟨_, rfl⟩
  have hκ'0 : 0 < κ' := by rw [hκ']; exact lt_min hκ one_pos
  have hκ'κ : κ' ≤ κ := by rw [hκ']; exact min_le_left _ _
  have hκ'1 : κ' ≤ 1 := by rw [hκ']; exact min_le_right _ _
  obtain ⟨ρ, hρ, harg⟩ := Metric.continuousAt_iff.1
    (Complex.continuousAt_arg Complex.one_mem_slitPlane) (κ' / 2) (by positivity)
  refine ⟨ρ, hρ, fun s hs t ht hst => ?_⟩
  have hs1 : ‖s‖ = 1 := mem_sphere_zero_iff_norm.1 hs
  have ht1 : ‖t‖ = 1 := mem_sphere_zero_iff_norm.1 ht
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, norm_zero] at hs1
    exact zero_ne_one hs1
  have hw1 : ‖t / s‖ = 1 := by rw [norm_div, hs1, ht1, div_one]
  have hwd : dist (t / s) 1 < ρ := by
    rw [dist_eq_norm, div_sub_one hs0, norm_div, hs1, div_one, ← dist_eq_norm, dist_comm]
    exact hst
  obtain ⟨α, hα⟩ : ∃ α, α = Complex.arg (t / s) := ⟨_, rfl⟩
  have hαb : |α| < κ' / 2 := by
    have h := harg hwd
    rwa [Complex.arg_one, Real.dist_eq, sub_zero, ← hα] at h
  obtain ⟨c, hc⟩ : ∃ c, c = |α| + κ' / 4 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; have := abs_nonneg α; linarith
  have hcκ : c < κ' := by rw [hc]; linarith
  have hAt : s * Complex.exp (α * Complex.I) = t := by
    have h := Complex.norm_mul_exp_arg_mul_I (t / s)
    rw [hw1, Complex.ofReal_one, one_mul, ← hα] at h
    rw [h]
    exact mul_div_cancel₀ t hs0
  have hne : s * Complex.exp (c * Complex.I) ≠ s := by
    intro h
    have h1 : Complex.exp (c * Complex.I) = 1 := by
      have h' : s * Complex.exp (c * Complex.I) = s * 1 := by rw [mul_one]; exact h
      exact mul_left_cancel₀ hs0 h'
    have h2 := Complex.exp_ofReal_mul_I_im c
    rw [h1, Complex.one_im] at h2
    have h3 : 0 < Real.sin c := Real.sin_pos_of_pos_of_lt_pi hc0 (by linarith [Real.pi_gt_three])
    linarith
  have hs0C : s ∈ (fun θ : ℝ => s * Complex.exp (θ * Complex.I)) '' Icc (-c) c :=
    ⟨0, ⟨by linarith, by linarith⟩, by simp⟩
  refine ⟨(fun θ : ℝ => s * Complex.exp (θ * Complex.I)) '' Icc (-c) c, ?_,
    isCompact_Icc.image (continuous_const.mul hexp),
    (isConnected_Icc (by linarith)).image _ (continuous_const.mul hexp).continuousOn,
    ⟨s, hs0C, s * Complex.exp (c * Complex.I), ⟨c, ⟨by linarith, le_refl c⟩, rfl⟩,
      fun h => hne h.symm⟩,
    hs0C, ⟨α, abs_le.1 (by linarith : |α| ≤ c), hAt⟩, ?_⟩
  · rintro _ ⟨θ, -, rfl⟩
    rw [mem_sphere_zero_iff_norm]
    show ‖s * Complex.exp (θ * Complex.I)‖ = 1
    rw [norm_mul, hs1, Complex.norm_exp_ofReal_mul_I, one_mul]
  · rintro _ ⟨θ, hθ, rfl⟩
    show dist (s * Complex.exp (θ * Complex.I)) s < η
    have hθκ : dist θ 0 < κ := by
      rw [Real.dist_eq, sub_zero]
      exact lt_of_le_of_lt (abs_le.2 ⟨hθ.1, hθ.2⟩) (by linarith)
    have h := hrot hθκ
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at h
    rw [dist_eq_norm, ← mul_sub_one, norm_mul, hs1, one_mul, ← dist_eq_norm]
    exact h

/-- A preconnected set meeting an open set and its complement meets its frontier. -/
theorem meets_frontier {X : Type*} [TopologicalSpace X] {s G : Set X} (hs : IsPreconnected s)
    (hG : IsOpen G) {x y : X} (hx : x ∈ s) (hxG : x ∈ G) (hy : y ∈ s) (hyG : y ∉ G) :
    ∃ z ∈ s, z ∈ frontier G := by
  by_contra hno
  push Not at hno
  have hfr : ∀ z ∈ s, z ∉ G → z ∉ closure G := fun z hz hzG hzc =>
    hno z hz (by rw [hG.frontier_eq]; exact ⟨hzc, hzG⟩)
  have hsub : s ⊆ G ∪ (closure G)ᶜ := by
    intro z hz
    by_cases hzG : z ∈ G
    · exact Or.inl hzG
    · exact Or.inr (hfr z hz hzG)
  obtain ⟨z, -, hz1, hz2⟩ := hs G (closure G)ᶜ hG isClosed_closure.isOpen_compl hsub
    ⟨x, hx, hxG⟩ ⟨y, hy, hfr y hy hyG⟩
  exact hz2 (subset_closure hz1)

/-- Points of a segment stay within the segment's length of its start. -/
theorem dist_lineMap_le {a b : ℂ} {ν : ℝ} (hν : ν ∈ Icc (0 : ℝ) 1) :
    dist (AffineMap.lineMap a b ν) a ≤ dist a b := by
  rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg hν.1]
  exact mul_le_of_le_one_left dist_nonneg hν.2

/-- **First hit.** A segment from a point outside the open set `G` that enters `G` meets the
frontier of `G`, and its part before the first frontier point lies outside `G`. -/
theorem first_hit {G : Set ℂ} (hG : IsOpen G) {a b : ℂ} (ha : a ∉ G) {μ : ℝ}
    (hμ : μ ∈ Icc (0 : ℝ) 1) (hμG : AffineMap.lineMap a b μ ∈ G) :
    ∃ l ∈ Icc (0 : ℝ) 1, AffineMap.lineMap a b l ∈ frontier G ∧
      (fun ν : ℝ => AffineMap.lineMap a b ν) '' Icc 0 l ⊆ Gᶜ := by
  have hp : Continuous (fun ν : ℝ => AffineMap.lineMap a b ν) := AffineMap.lineMap_continuous
  have hit : ∀ ν ∈ Icc (0 : ℝ) 1, AffineMap.lineMap a b ν ∈ G →
      ∃ ν' ∈ Icc (0 : ℝ) ν, AffineMap.lineMap a b ν' ∈ frontier G := by
    intro ν hν hνG
    have ha0 : (fun ν : ℝ => AffineMap.lineMap a b ν) 0 ∉ G := by
      show AffineMap.lineMap a b (0 : ℝ) ∉ G
      rwa [AffineMap.lineMap_apply_zero]
    obtain ⟨z, ⟨ν', hν', rfl⟩, hz⟩ := meets_frontier
      (isPreconnected_Icc.image _ hp.continuousOn) hG
      (mem_image_of_mem _ (right_mem_Icc.2 hν.1)) hνG
      (mem_image_of_mem _ (left_mem_Icc.2 hν.1)) ha0
    exact ⟨ν', hν', hz⟩
  have hΛc : IsClosed (Icc (0 : ℝ) 1 ∩ (fun ν : ℝ => AffineMap.lineMap a b ν) ⁻¹' frontier G) :=
    isClosed_Icc.inter (isClosed_frontier.preimage hp)
  obtain ⟨ν₀, hν₀, hν₀f⟩ := hit μ hμ hμG
  have hne : (Icc (0 : ℝ) 1 ∩ (fun ν : ℝ => AffineMap.lineMap a b ν) ⁻¹' frontier G).Nonempty :=
    ⟨ν₀, ⟨hν₀.1, hν₀.2.trans hμ.2⟩, hν₀f⟩
  have hbdd : BddBelow (Icc (0 : ℝ) 1 ∩ (fun ν : ℝ => AffineMap.lineMap a b ν) ⁻¹' frontier G) :=
    ⟨0, fun x hx => hx.1.1⟩
  have hl := hΛc.csInf_mem hne hbdd
  refine ⟨_, hl.1, hl.2, ?_⟩
  rintro _ ⟨ν, hν, rfl⟩ hνG
  have hν1 : ν ∈ Icc (0 : ℝ) 1 := ⟨hν.1, hν.2.trans hl.1.2⟩
  obtain ⟨ν', hν', hν'f⟩ := hit ν hν1 hνG
  have hle : sInf (Icc (0 : ℝ) 1 ∩ (fun ν : ℝ => AffineMap.lineMap a b ν) ⁻¹' frontier G) ≤ ν' :=
    csInf_le hbdd ⟨⟨hν'.1, hν'.2.trans hν1.2⟩, hν'f⟩
  have heq : ν' = ν := le_antisymm hν'.2 (hν.2.trans hle)
  rw [heq, hG.frontier_eq] at hν'f
  exact hν'f.2 hνG

/-- **Uniform local connectivity of the complements** (Pommerenke 1992, Sect. 2.2) from
uniformly convergent injective boundary parametrizations on the unit circle with injective
limit. The conclusion is `UnifLocConn (fun n => (G n)ᶜ)` of Lib `N8_2Kernel`, written out. -/
theorem unifLocConn_of_boundary {G : ℕ → Set ℂ} {γ : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hGo : ∀ n, IsOpen (G n)) (hfr : ∀ n, frontier (G n) ⊆ γ n '' sphere 0 1)
    (hrange : ∀ n, γ n '' sphere 0 1 ⊆ (G n)ᶜ)
    (hγc : ∀ n, ContinuousOn (γ n) (sphere 0 1)) (hγi : ∀ n, InjOn (γ n) (sphere 0 1))
    (hgc : ContinuousOn g (sphere 0 1)) (hgi : InjOn g (sphere 0 1))
    (hu : TendstoUniformlyOn γ g atTop (sphere 0 1)) :
    ∀ ε > 0, ∃ δ > 0, ∀ n, ∀ a ∈ (G n)ᶜ, ∀ b ∈ (G n)ᶜ, ‖a - b‖ < δ →
      ∃ B ⊆ (G n)ᶜ, IsCompact B ∧ IsConnected B ∧ B.Nontrivial ∧ a ∈ B ∧ b ∈ B ∧
        diam B < ε := by
  intro ε hε
  have hS : IsCompact (sphere (0 : ℂ) 1) := isCompact_sphere 0 1
  obtain ⟨η, hη, hequi⟩ := equicontinuous_of_uniform hS hγc hgc hu (by positivity : 0 < ε / 4)
  obtain ⟨ρ, hρ, harc⟩ := exists_arc hη
  obtain ⟨δ₁, hδ₁, hinj⟩ := uniform_inj_family hS hγc hγi hgc hgi hu hρ
  -- close frontier points are joined by small boundary arcs
  have hbd : ∀ n, ∀ a' ∈ frontier (G n), ∀ b' ∈ frontier (G n), dist a' b' < δ₁ →
      ∃ C ⊆ (G n)ᶜ, IsCompact C ∧ IsConnected C ∧ C.Nontrivial ∧ a' ∈ C ∧ b' ∈ C ∧
        ∀ u ∈ C, dist u a' < ε / 4 := by
    intro n a' ha' b' hb' hab'
    obtain ⟨s, hs, rfl⟩ := hfr n ha'
    obtain ⟨t, ht, rfl⟩ := hfr n hb'
    obtain ⟨C, hCS, hCc, hCconn, hCnt, hsC, htC, hCd⟩ :=
      harc s hs t ht (hinj n s hs t ht hab')
    refine ⟨γ n '' C, (image_mono hCS).trans (hrange n),
      hCc.image_of_continuousOn ((hγc n).mono hCS), hCconn.image _ ((hγc n).mono hCS), ?_,
      mem_image_of_mem _ hsC, mem_image_of_mem _ htC, ?_⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := hCnt
      exact ⟨γ n x, mem_image_of_mem _ hx, γ n y, mem_image_of_mem _ hy,
        fun h => hxy (hγi n (hCS hx) (hCS hy) h)⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact hequi n v (hCS hv) s hs (hCd v hv)
  have hp : ∀ x y : ℂ, Continuous (fun ν : ℝ => AffineMap.lineMap x y ν) :=
    fun x y => AffineMap.lineMap_continuous
  refine ⟨min (δ₁ / 3) (ε / 8), lt_min (by positivity) (by positivity), ?_⟩
  intro n a ha b hb hab
  rw [← dist_eq_norm] at hab
  have hab1 : dist a b < δ₁ / 3 := lt_of_lt_of_le hab (min_le_left _ _)
  have hab2 : dist a b < ε / 8 := lt_of_lt_of_le hab (min_le_right _ _)
  by_cases hab0 : a = b
  · subst hab0
    by_cases haf : a ∈ frontier (G n)
    · -- a boundary point: a small boundary arc through it
      obtain ⟨C, hCG, hCc, hCconn, hCnt, haC, -, hCd⟩ :=
        hbd n a haf a haf (by rw [dist_self]; exact hδ₁)
      refine ⟨C, hCG, hCc, hCconn, hCnt, haC, haC, ?_⟩
      have hdiam : diam C ≤ 2 * (ε / 4) :=
        diam_le_of_subset_closedBall (x := a) (by positivity) fun u hu => le_of_lt (hCd u hu)
      linarith
    · -- an interior point of the complement: a short radial segment
      have hac : a ∉ closure (G n) := fun hc =>
        haf (by rw [(hGo n).frontier_eq]; exact ⟨hc, ha⟩)
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isClosed_closure (s := G n)).isOpen_compl a hac
      obtain ⟨r', hr'⟩ : ∃ r', r' = min (r / 2) (ε / 4) := ⟨_, rfl⟩
      have hr'0 : 0 < r' := by rw [hr']; exact lt_min (by positivity) (by positivity)
      have hr'r : r' < r := by rw [hr']; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hr'ε : r' ≤ ε / 4 := by rw [hr']; exact min_le_right _ _
      have hd : dist a (a + (r' : ℂ)) = r' := by
        have h1 : a + (r' : ℂ) - a = (r' : ℂ) := by ring
        rw [dist_comm, dist_eq_norm, h1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr'0]
      have hsub : (fun ν : ℝ => AffineMap.lineMap a (a + (r' : ℂ)) ν) '' Icc 0 1 ⊆
          closedBall a r' := by
        rintro _ ⟨ν, hν, rfl⟩
        rw [mem_closedBall]
        exact (dist_lineMap_le (a := a) (b := a + (r' : ℂ)) hν).trans hd.le
      have ha0 : a ∈ (fun ν : ℝ => AffineMap.lineMap a (a + (r' : ℂ)) ν) '' Icc 0 1 :=
        ⟨0, left_mem_Icc.2 zero_le_one, AffineMap.lineMap_apply_zero _ _⟩
      refine ⟨(fun ν : ℝ => AffineMap.lineMap a (a + (r' : ℂ)) ν) '' Icc 0 1, ?_,
        isCompact_Icc.image (hp _ _), (isConnected_Icc zero_le_one).image _ (hp _ _).continuousOn,
        ⟨a, ha0, a + (r' : ℂ), ⟨1, right_mem_Icc.2 zero_le_one, AffineMap.lineMap_apply_one _ _⟩,
          ?_⟩, ha0, ha0, ?_⟩
      · intro x hx hxG
        have hx1 := hsub hx
        rw [mem_closedBall] at hx1
        have hx' : x ∈ ball a r := by rw [mem_ball]; linarith
        exact absurd (subset_closure hxG) (hball hx')
      · intro h
        have h0 : dist a (a + (r' : ℂ)) = 0 := by rw [← h, dist_self]
        linarith
      · have hdiam : diam ((fun ν : ℝ => AffineMap.lineMap a (a + (r' : ℂ)) ν) '' Icc 0 1) ≤
            2 * r' := diam_le_of_subset_closedBall hr'0.le hsub
        linarith
  · by_cases hseg : ∃ μ ∈ Icc (0 : ℝ) 1, AffineMap.lineMap a b μ ∈ G n
    · -- the segment enters G n: replace its middle by a small boundary arc
      obtain ⟨μ, hμ, hμG⟩ := hseg
      obtain ⟨l₁, hl₁, ha'f, hP₁⟩ := first_hit (hGo n) ha hμ hμG
      have hμ' : 1 - μ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hμ.2], by linarith [hμ.1]⟩
      obtain ⟨l₂, hl₂, hb'f, hP₂⟩ := first_hit (a := b) (b := a) (hGo n) hb hμ'
        (by rw [AffineMap.lineMap_apply_one_sub]; exact hμG)
      have hda : dist (AffineMap.lineMap a b l₁) a ≤ dist a b := dist_lineMap_le hl₁
      have hdb : dist (AffineMap.lineMap b a l₂) b ≤ dist a b := by
        rw [dist_comm a b]; exact dist_lineMap_le hl₂
      have hd' : dist (AffineMap.lineMap a b l₁) (AffineMap.lineMap b a l₂) < δ₁ := by
        have h4 := dist_triangle4 (AffineMap.lineMap a b l₁) a b (AffineMap.lineMap b a l₂)
        rw [dist_comm b (AffineMap.lineMap b a l₂)] at h4
        linarith
      obtain ⟨C, hCG, hCc, hCconn, -, ha'C, hb'C, hCd⟩ := hbd n _ ha'f _ hb'f hd'
      have hP₁c : IsConnected ((fun ν : ℝ => AffineMap.lineMap a b ν) '' Icc 0 l₁) :=
        (isConnected_Icc hl₁.1).image _ (hp a b).continuousOn
      have hP₂c : IsConnected ((fun ν : ℝ => AffineMap.lineMap b a ν) '' Icc 0 l₂) :=
        (isConnected_Icc hl₂.1).image _ (hp b a).continuousOn
      have ha'P : AffineMap.lineMap a b l₁ ∈ (fun ν : ℝ => AffineMap.lineMap a b ν) '' Icc 0 l₁ :=
        ⟨l₁, right_mem_Icc.2 hl₁.1, rfl⟩
      have hb'P : AffineMap.lineMap b a l₂ ∈ (fun ν : ℝ => AffineMap.lineMap b a ν) '' Icc 0 l₂ :=
        ⟨l₂, right_mem_Icc.2 hl₂.1, rfl⟩
      have haP : a ∈ (fun ν : ℝ => AffineMap.lineMap a b ν) '' Icc 0 l₁ :=
        ⟨0, left_mem_Icc.2 hl₁.1, AffineMap.lineMap_apply_zero _ _⟩
      have hbP : b ∈ (fun ν : ℝ => AffineMap.lineMap b a ν) '' Icc 0 l₂ :=
        ⟨0, left_mem_Icc.2 hl₂.1, AffineMap.lineMap_apply_zero _ _⟩
      have hsub : ((fun ν : ℝ => AffineMap.lineMap a b ν) '' Icc 0 l₁ ∪ C) ∪
          (fun ν : ℝ => AffineMap.lineMap b a ν) '' Icc 0 l₂ ⊆ closedBall a (3 * ε / 8) := by
        rintro x ((⟨ν, hν, rfl⟩ | hx) | ⟨ν, hν, rfl⟩)
        · simp only [mem_closedBall]
          have h1 := dist_lineMap_le (a := a) (b := b) ⟨hν.1, hν.2.trans hl₁.2⟩
          linarith
        · rw [mem_closedBall]
          have h1 := hCd x hx
          have h2 := dist_triangle x (AffineMap.lineMap a b l₁) a
          linarith
        · simp only [mem_closedBall]
          have h1 := dist_lineMap_le (a := b) (b := a) ⟨hν.1, hν.2.trans hl₂.2⟩
          have h2 := dist_triangle (AffineMap.lineMap b a ν) b a
          rw [dist_comm b a] at h1 h2
          linarith
      refine ⟨((fun ν : ℝ => AffineMap.lineMap a b ν) '' Icc 0 l₁ ∪ C) ∪
          (fun ν : ℝ => AffineMap.lineMap b a ν) '' Icc 0 l₂,
        union_subset (union_subset hP₁ hCG) hP₂,
        ((isCompact_Icc.image (hp a b)).union hCc).union (isCompact_Icc.image (hp b a)),
        IsConnected.union ⟨AffineMap.lineMap b a l₂, Or.inr hb'C, hb'P⟩
          (IsConnected.union ⟨AffineMap.lineMap a b l₁, ha'P, ha'C⟩ hP₁c hCconn) hP₂c,
        ⟨a, Or.inl (Or.inl haP), b, Or.inr hbP, hab0⟩, Or.inl (Or.inl haP), Or.inr hbP, ?_⟩
      have hdiam := diam_le_of_subset_closedBall (by positivity) hsub
      linarith
    · -- the segment stays outside G n
      push Not at hseg
      have hsub : (fun ν : ℝ => AffineMap.lineMap a b ν) '' Icc 0 1 ⊆ closedBall a (ε / 8) := by
        rintro _ ⟨ν, hν, rfl⟩
        simp only [mem_closedBall]
        have h1 := dist_lineMap_le (a := a) (b := b) hν
        linarith
      refine ⟨(fun ν : ℝ => AffineMap.lineMap a b ν) '' Icc 0 1, ?_,
        isCompact_Icc.image (hp a b), (isConnected_Icc zero_le_one).image _ (hp a b).continuousOn,
        ⟨a, ⟨0, left_mem_Icc.2 zero_le_one, AffineMap.lineMap_apply_zero _ _⟩,
          b, ⟨1, right_mem_Icc.2 zero_le_one, AffineMap.lineMap_apply_one _ _⟩, hab0⟩,
        ⟨0, left_mem_Icc.2 zero_le_one, AffineMap.lineMap_apply_zero _ _⟩,
        ⟨1, right_mem_Icc.2 zero_le_one, AffineMap.lineMap_apply_one _ _⟩, ?_⟩
      · rintro _ ⟨ν, hν, rfl⟩
        exact hseg ν hν
      · have hdiam := diam_le_of_subset_closedBall (by positivity) hsub
        linarith

/-- The frontier hypotheses of `unifLocConn_of_boundary` for a domain parametrized by the closed
disk: if `G = f '' ball 0 1` is open and `f` is continuous and injective on the closed disk, then
`frontier G ⊆ f '' sphere 0 1 ⊆ Gᶜ`. -/
theorem boundary_of_disk {G : Set ℂ} {f : ℂ → ℂ} (hG : IsOpen G)
    (hf : ContinuousOn f (closedBall 0 1)) (hfi : InjOn f (closedBall 0 1))
    (him : f '' ball 0 1 = G) :
    frontier G ⊆ f '' sphere 0 1 ∧ f '' sphere 0 1 ⊆ Gᶜ := by
  have hcl : closure G ⊆ f '' closedBall 0 1 := by
    refine closure_minimal ?_ ((isCompact_closedBall 0 1).image_of_continuousOn hf).isClosed
    rw [← him]
    exact image_mono ball_subset_closedBall
  constructor
  · intro x hx
    rw [hG.frontier_eq] at hx
    obtain ⟨z, hz, rfl⟩ := hcl hx.1
    have hz1 : ¬ dist z 0 < 1 := by
      intro h
      apply hx.2
      rw [← him]
      exact mem_image_of_mem f (mem_ball.2 h)
    exact ⟨z, mem_sphere.2 (le_antisymm (mem_closedBall.1 hz) (not_lt.1 hz1)), rfl⟩
  · rintro _ ⟨z, hz, rfl⟩ hzG
    rw [← him] at hzG
    obtain ⟨w, hw, hwz⟩ := hzG
    have hwz' := hfi (ball_subset_closedBall hw) (sphere_subset_closedBall hz) hwz
    rw [hwz', mem_ball] at hw
    rw [mem_sphere] at hz
    linarith

/-- **Uniform local connectivity from disk parametrizations.** If the open `G n = f n '' ball 0 1`
come from maps continuous and injective on the closed disk, whose boundary values converge
uniformly on the unit circle to a continuous injective `g`, then the complements `(G n)ᶜ` are
uniformly locally connected. -/
theorem unifLocConn_of_disk {G : ℕ → Set ℂ} {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hGo : ∀ n, IsOpen (G n)) (hfc : ∀ n, ContinuousOn (f n) (closedBall 0 1))
    (hfi : ∀ n, InjOn (f n) (closedBall 0 1)) (him : ∀ n, f n '' ball 0 1 = G n)
    (hgc : ContinuousOn g (sphere 0 1)) (hgi : InjOn g (sphere 0 1))
    (hu : TendstoUniformlyOn f g atTop (sphere 0 1)) :
    ∀ ε > 0, ∃ δ > 0, ∀ n, ∀ a ∈ (G n)ᶜ, ∀ b ∈ (G n)ᶜ, ‖a - b‖ < δ →
      ∃ B ⊆ (G n)ᶜ, IsCompact B ∧ IsConnected B ∧ B.Nontrivial ∧ a ∈ B ∧ b ∈ B ∧
        diam B < ε :=
  unifLocConn_of_boundary hGo (fun n => (boundary_of_disk (hGo n) (hfc n) (hfi n) (him n)).1)
    (fun n => (boundary_of_disk (hGo n) (hfc n) (hfi n) (him n)).2)
    (fun n => (hfc n).mono sphere_subset_closedBall)
    (fun n => (hfi n).mono sphere_subset_closedBall) hgc hgi hu

end IGBlueprint.Lib.N8_2ULC
