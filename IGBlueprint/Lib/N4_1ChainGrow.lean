import IGBlueprint.Lib.N4_1ChainFlow

/-!
# Continuity in time of the comparison maps and growth of the image hulls

For the image chain (`N4_1Chain`); see `N4_1ChainFlow`.
-/

set_option autoImplicit false

noncomputable section

open Set Metric Filter Topology Complex
open scoped ComplexConjugate
open InteractingSLE hiding isMapOut_mapOut
open InteractingSLE.ConformalImage
open InteractingSLE.Aux10 (rect isOpen_rect convex_rect conj_mem_rect re_mem_rect rect_mono exists_near_of_mem_rect)
open QuantumZipper (H Hbar)

namespace IGBlueprint.Lib.N4_1Chain.Chain

variable {Ω C Ω' C' : Set ℂ} {p L R q p' L' R' q' : ℝ} {ψ φ : ℂ → ℂ} {K : ℝ → Set ℂ} {W : ℝ → ℝ} {S ρ M κ : ℝ}

/-- **All derivatives of the comparison maps are uniformly continuous in time.** -/
theorem closeD (h : Chain Ω C p L R q Ω' C' p' L' R' q' ψ φ K W S ρ M κ) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 S, |t - s| ≤ δ → P K L R s (ρ / 8) ⊆ P K L R t (3 * ρ / 8) ∧
      ∀ w ∈ P K L R s (ρ / 8), ‖iteratedDeriv n (rf ψ (K t)) w - iteratedDeriv n (rf ψ (K s)) w‖ ≤ ε := by
  have hρ := h.ρpos
  set e : ℝ := ε * (ρ / 16) ^ n / n.factorial with he
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hepos : 0 < e := by positivity
  obtain ⟨δ, hδ, hc⟩ := h.close hepos
  refine ⟨δ, hδ, fun s hs t ht hst => ?_⟩
  obtain ⟨hsub, hb⟩ := hc s hs t ht hst
  refine ⟨(rect_mono (by linarith)).trans hsub, fun w hw => ?_⟩
  have hball : closedBall w (ρ / 16) ⊆ P K L R s (ρ / 4) := fun u hu => by
    rw [mem_closedBall, dist_eq_norm] at hu
    exact rect_near hw (by linarith)
  have hds : DifferentiableOn ℂ (rf ψ (K s)) (P K L R s (ρ / 4)) :=
    (h.refl hs).diff.mono (rect_mono (by linarith))
  have hdt : DifferentiableOn ℂ (rf ψ (K t)) (P K L R s (ρ / 4)) :=
    (h.refl ht).diff.mono (hsub.trans (rect_mono (by linarith)))
  have hd : DiffContOnCl ℂ (rf ψ (K t) - rf ψ (K s)) (ball w (ρ / 16)) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball w (by positivity)]
    exact (hdt.sub hds).mono hball
  have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (by positivity) hd
    fun z hz => hb z (hball (sphere_subset_closedBall hz))
  have hwn : P K L R s (ρ / 4) ∈ 𝓝 w := (isOpen_rect _ _ _).mem_nhds (rect_mono (by linarith) hw)
  have h2 : iteratedDeriv n (rf ψ (K t) - rf ψ (K s)) w =
      iteratedDeriv n (rf ψ (K t)) w - iteratedDeriv n (rf ψ (K s)) w :=
    iteratedDeriv_sub (hdt.analyticAt hwn).contDiffAt (hds.analyticAt hwn).contDiffAt
  rw [h2] at h1
  refine h1.trans (le_of_eq ?_)
  rw [he]
  field_simp

/-- The image driver. -/
def U (ψ : ℂ → ℂ) (K : ℝ → Set ℂ) (W : ℝ → ℝ) (t : ℝ) : ℝ := (rf ψ (K t) (W t)).re

theorem ofReal_U (h : Chain Ω C p L R q Ω' C' p' L' R' q' ψ φ K W S ρ M κ) {t : ℝ} (ht : t ∈ Icc 0 S) :
    ((U ψ K W t : ℝ) : ℂ) = rf ψ (K t) (W t) := h.U_ofReal ht

/-- Joint continuity of the derivatives at the driver and at any moving point. -/
theorem continuousOn_iteratedDeriv (h : Chain Ω C p L R q Ω' C' p' L' R' q' ψ φ K W S ρ M κ) (n : ℕ) {t₀ σ : ℝ}
    {T : Set ℝ} (hT : T ⊆ Icc 0 S) (hsub : ∀ t ∈ T, P K L R t₀ σ ⊆ P K L R t (ρ / 8)) :
    ContinuousOn (fun x : ℝ × ℂ => iteratedDeriv n (rf ψ (K x.1)) x.2) (T ×ˢ P K L R t₀ σ) := by
  have hρ := h.ρpos
  rintro ⟨s, w⟩ ⟨hs, hw⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hc⟩ := h.closeD n (show 0 < ε / 3 by positivity)
  have hsS := hT hs
  have hws := hsub s hs hw
  have hcont : ContinuousAt (iteratedDeriv n (rf ψ (K s))) w := by
    have han : AnalyticAt ℂ (rf ψ (K s)) w :=
      (h.refl hsS).diff.analyticAt ((isOpen_rect _ _ _).mem_nhds (rect_mono (by linarith) hws))
    exact (han.iterated_deriv n |>.continuousAt).congr (by rw [← iteratedDeriv_eq_iterate])
  obtain ⟨δ', hδ', hc'⟩ := Metric.continuousAt_iff.1 hcont (ε / 3) (by positivity)
  refine ⟨min δ δ', lt_min hδ hδ', ?_⟩
  rintro ⟨t, u⟩ ⟨ht, hu⟩ hd
  rw [Prod.dist_eq, max_lt_iff] at hd
  have h1 := (hc s hsS t (hT ht) (by rw [← Real.dist_eq]; exact hd.1.le.trans (min_le_left _ _))).2 u (hsub s hs hu)
  have h2 := hc' (hd.2.trans_le (min_le_right _ _))
  rw [dist_eq_norm] at h2 ⊢
  calc _ ≤ ‖iteratedDeriv n (rf ψ (K t)) u - iteratedDeriv n (rf ψ (K s)) u‖ +
        ‖iteratedDeriv n (rf ψ (K s)) u - iteratedDeriv n (rf ψ (K s)) w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε := by linarith

/-- Near a time, a fixed smaller rectangle stays inside the moving ones. -/
theorem exists_rect_sub (h : Chain Ω C p L R q Ω' C' p' L' R' q' ψ φ K W S ρ M κ) {σ σ' : ℝ} (hσ : σ < σ') :
    ∃ δ > 0, ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 S, |t - s| ≤ δ → P K L R s σ ⊆ P K L R t σ' := by
  obtain ⟨δ₂, hδ₂, h₂⟩ := unif h.endL (sub_pos.2 hσ)
  obtain ⟨δ₃, hδ₃, h₃⟩ := unif h.endR (sub_pos.2 hσ)
  exact ⟨min δ₂ δ₃, lt_min hδ₂ hδ₃, fun s hs t ht hst =>
    rect_shift (h₂ s hs t ht (hst.trans (min_le_left _ _))) (h₃ s hs t ht (hst.trans (min_le_right _ _)))⟩

/-- Every derivative of the comparison map at the driver is continuous in time. -/
theorem continuousOn_deriv_drv (h : Chain Ω C p L R q Ω' C' p' L' R' q' ψ φ K W S ρ M κ) (n : ℕ) :
    ContinuousOn (fun t => iteratedDeriv n (rf ψ (K t)) (W t)) (Icc 0 S) := by
  have hρ := h.ρpos
  intro s hs
  obtain ⟨δ, hδ, hsub⟩ := h.exists_rect_sub (show ρ / 16 < ρ / 8 by linarith)
  have hWs : ContinuousWithinAt W (Icc 0 S) s := h.grow.continuousOn s hs
  have hj := h.continuousOn_iteratedDeriv n (t₀ := s) (σ := ρ / 16)
    (T := Icc 0 S ∩ closedBall s δ) inter_subset_left
    fun t ht => hsub s hs t ht.1 (by rw [← Real.dist_eq]; exact ht.2)
  have hs' : s ∈ Icc 0 S ∩ closedBall s δ := ⟨hs, mem_closedBall_self hδ.le⟩
  have h1 := hj (s, (W s : ℂ)) ⟨hs', h.W_mem hs (by positivity)⟩
  have hev : ∀ᶠ t in 𝓝[Icc 0 S] s, (t, (W t : ℂ)) ∈ (Icc 0 S ∩ closedBall s δ) ×ˢ P K L R s (ρ / 16) := by
    have hW' : Tendsto (fun t => (W t : ℂ)) (𝓝[Icc 0 S] s) (𝓝 (W s : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hWs
    filter_upwards [inter_mem_nhdsWithin (Icc 0 S) (closedBall_mem_nhds s hδ),
      hW' ((isOpen_rect _ _ _).mem_nhds (h.W_mem hs (show 0 < ρ / 16 by positivity)))] with t ht ht'
    exact ⟨ht, ht'⟩
  have h2 : Tendsto (fun t : ℝ => (t, (W t : ℂ))) (𝓝[Icc 0 S] s) (𝓝 (s, (W s : ℂ))) := by
    have a1 : Tendsto (fun t : ℝ => t) (𝓝[Icc 0 S] s) (𝓝 s) := tendsto_id.mono_left nhdsWithin_le_nhds
    have a2 : Tendsto (fun t => (W t : ℂ)) (𝓝[Icc 0 S] s) (𝓝 (W s : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hWs
    exact a1.prodMk_nhds a2
  have h3 := tendsto_nhdsWithin_iff.2 ⟨h2, hev⟩
  have h4 : Tendsto (fun x : ℝ × ℂ => iteratedDeriv n (rf ψ (K x.1)) x.2)
      (𝓝[(Icc 0 S ∩ closedBall s δ) ×ˢ P K L R s (ρ / 16)] (s, (W s : ℂ)))
      (𝓝 (iteratedDeriv n (rf ψ (K s)) (W s))) := h1
  have h5 := h4.comp h3
  have h6 : Tendsto (fun t => iteratedDeriv n (rf ψ (K t)) (W t)) (𝓝[Icc 0 S] s)
      (𝓝 (iteratedDeriv n (rf ψ (K s)) (W s))) := h5
  exact h6

theorem continuousOn_U (h : Chain Ω C p L R q Ω' C' p' L' R' q' ψ φ K W S ρ M κ) :
    ContinuousOn (U ψ K W) (Icc 0 S) := by
  have := h.continuousOn_deriv_drv 0
  simp only [iteratedDeriv_zero] at this
  exact Complex.continuous_re.comp_continuousOn this

/-- **The image hulls grow continuously** with driver `U`. -/
theorem grow' (h : Chain Ω C p L R q Ω' C' p' L' R' q' ψ φ K W S ρ M κ) :
    IsContinuouslyGrowing (fun t => ψ '' K t) (U ψ K W) S where
  isHPHull := h.img
  zero := by simp [h.grow.zero]
  mono s hs t ht hst := image_mono (h.grow.mono s hs t ht hst)
  strict s hs t ht hst := by
    obtain ⟨z, hz, hzs⟩ := h.grow.strict s hs t ht hst
    refine ⟨ψ z, ⟨z, hz, rfl⟩, ?_⟩
    rintro ⟨u, hu, huz⟩
    exact hzs (h.duo.injOn (h.duo.A.sub (h.sub s hs hu)) (h.duo.A.sub (h.sub t ht hz)) huz ▸ hu)
  continuousOn := h.continuousOn_U
  growth ε hε := by
    have hρ := h.ρpos
    have hΛ := h.Λpos
    obtain ⟨δ, hδ, hg⟩ := h.grow.growth (min (ρ / 4) (ε / Λ ρ M)) (lt_min (by positivity) (by positivity))
    refine ⟨δ, hδ, fun s hs t ht hst hd => ?_⟩
    have h1 := h.inc_sub hs ht ((min_le_left _ _).trans_lt (by linarith)) (hg s hs t ht hst hd)
    refine h1.trans (closedBall_subset_closedBall ?_)
    have h2 : min (ρ / 4) (ε / Λ ρ M) ≤ ε / Λ ρ M := min_le_right _ _
    rw [le_div_iff₀ hΛ] at h2
    linarith

end IGBlueprint.Lib.N4_1Chain.Chain
