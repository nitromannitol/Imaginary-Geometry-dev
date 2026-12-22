import IGBlueprint.Lib.N4_1ChainClear
import IGBlueprint.Lib.N4_1ChainRefl

/-!
# The comparison map of a hull and its image, with uniform bounds

For the image chain (`N4_1Chain`). For a homeomorphism `ψ` of two planar pictures (`Duo`) and a hull `K ⊆ C`, the
comparison map is `rf ψ K = g_{ψ(K)} ∘ ψ ∘ g_K⁻¹`, reflected across the real line. `Duo.frame` shows that it is a
`Refl` on the rectangle of a fixed size `ρ` around `[bv K L, bv K R]`, with one bound `M` and one lower bound `κ` for
the derivative that work for every hull `K ⊆ C`.
-/

set_option autoImplicit false

noncomputable section

open Set Metric Filter Topology Complex
open scoped ComplexConjugate
open InteractingSLE hiding isMapOut_mapOut
open InteractingSLE.ConformalImage
open InteractingSLE.Aux10 (rect isOpen_rect convex_rect conj_mem_rect re_mem_rect rect_mono exists_near_of_mem_rect)
open QuantumZipper (H Hbar)

namespace IGBlueprint.Lib.N4_1Chain

/-- The inverse of the mapping-out function. -/
def inv (K : Set ℂ) (w : ℂ) : ℂ := Function.invFunOn (mapOut K) (H \ K) w

theorem inv_spec {K : Set ℂ} (hK : IsHPHull K) {w : ℂ} (hw : w ∈ H) :
    inv K w ∈ H \ K ∧ mapOut K (inv K w) = w := by
  obtain ⟨z, hz, hzw⟩ := (isMapOut_mapOut hK).1.2.surjOn hw
  exact ⟨Function.invFunOn_mem ⟨z, hz, hzw⟩, Function.invFunOn_eq ⟨z, hz, hzw⟩⟩

theorem inv_mapOut {K : Set ℂ} (hK : IsHPHull K) {z : ℂ} (hz : z ∈ H \ K) : inv K (mapOut K z) = z := by
  have h := inv_spec hK (mapOut_mem hK hz)
  exact (isMapOut_mapOut hK).1.2.injOn h.1 hz h.2

theorem differentiableOn_inv {K : Set ℂ} (hK : IsHPHull K) : DifferentiableOn ℂ (inv K) H := by
  obtain ⟨g, hg, hg1, -⟩ := (isMapOut_mapOut hK).exists_symm hK
  refine hg.congr fun w hw => ?_
  exact (isMapOut_mapOut hK).1.2.injOn (inv_spec hK hw).1 (hg1 w hw).1 ((inv_spec hK hw).2.trans (hg1 w hw).2.symm)

/-- The comparison map above the real line. -/
def cmp (ψ : ℂ → ℂ) (K : Set ℂ) (w : ℂ) : ℂ := mapOut (ψ '' K) (ψ (inv K w))

/-- The reflected comparison map. -/
def rf (ψ : ℂ → ℂ) (K : Set ℂ) : ℂ → ℂ := reflectMapOut (cmp ψ K)

theorem rf_of_pos (ψ : ℂ → ℂ) (K : Set ℂ) {w : ℂ} (hw : 0 < w.im) : rf ψ K w = cmp ψ K w :=
  reflectMapOut_of_pos _ hw

theorem rf_mapOut (ψ : ℂ → ℂ) {K : Set ℂ} (hK : IsHPHull K) {z : ℂ} (hz : z ∈ H \ K) :
    rf ψ K (mapOut K z) = mapOut (ψ '' K) (ψ z) := by
  rw [rf_of_pos ψ K (mapOut_mem hK hz), cmp, inv_mapOut hK hz]

variable {Ω C Ω' C' : Set ℂ} {p L R q p' L' R' q' : ℝ} {ψ φ : ℂ → ℂ}

theorem Duo.mem_diff (h : Duo Ω C p L R q Ω' C' p' L' R' q' ψ φ) {K : Set ℂ} (hKC : K ⊆ C) {z : ℂ}
    (hz : z ∈ Ω) (hzK : z ∈ H \ K) : ψ z ∈ H \ ψ '' K := by
  refine ⟨h.mem_H hz hzK.1, ?_⟩
  rintro ⟨u, hu, huz⟩
  exact hzK.2 (h.injOn (h.A.sub (hKC hu)) hz huz ▸ hu)

/-- The imaginary part of the comparison map vanishes at a real point whose upper neighbourhood comes from a
compact subset of `Ω`. -/
theorem Duo.tendsto_im (h : Duo Ω C p L R q Ω' C' p' L' R' q' ψ φ) {K Q : Set ℂ} (hK : IsHPHull K)
    (hK' : IsHPHull (ψ '' K)) (hKC : K ⊆ C) (hQ : IsCompact Q) (hQΩ : Q ⊆ Ω) {M : ℝ} {x : ℝ} {N : Set ℂ}
    (hN : N ∈ 𝓝 (x : ℂ)) (hNQ : ∀ w ∈ N, 0 < w.im → inv K w ∈ Q)
    (hNM : ∀ w ∈ N, 0 < w.im → ‖cmp ψ K w‖ ≤ M) :
    Tendsto (fun w => (cmp ψ K w).im) (𝓝[H] (x : ℂ)) (𝓝 0) := by
  have hpos : ∀ w ∈ N, 0 < w.im → 0 < (cmp ψ K w).im := fun w hw h0 =>
    mapOut_mem hK' (h.mem_diff hKC (hQΩ (hNQ w hw h0)) (inv_spec hK h0).1)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set E : Set ℂ := closedBall 0 M ∩ {v | ε ≤ v.im} with hE
  have hEc : IsCompact E := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const Complex.continuous_im)
  have hEH : E ⊆ H := fun v hv => lt_of_lt_of_le hε hv.2
  have hVc : IsCompact (inv (ψ '' K) '' E) :=
    hEc.image_of_continuousOn ((differentiableOn_inv hK').continuousOn.mono hEH)
  set Y : Set ℂ := Q ∩ ψ ⁻¹' (inv (ψ '' K) '' E) with hY
  have hYc : IsCompact Y := by
    refine hQ.of_isClosed_subset ?_ inter_subset_left
    exact (h.cont.mono hQΩ).preimage_isClosed_of_isClosed hQ.isClosed hVc.isClosed
  have hYK : Y ⊆ H \ K := by
    rintro z ⟨hzQ, v, hv, hvz⟩
    have hv' := (inv_spec hK' (hEH hv)).1
    rw [hvz] at hv'
    refine ⟨h.A.mem_H (hQΩ hzQ) fun h0 => ne_of_gt (show 0 < (ψ z).im from hv'.1) ((h.real z (hQΩ hzQ)).2 h0),
      fun hzK => hv'.2 ⟨z, hzK, rfl⟩⟩
  have hIc : IsCompact (mapOut K '' Y) :=
    hYc.image_of_continuousOn ((isMapOut_mapOut hK).1.1.continuousOn.mono hYK)
  have hxI : (x : ℂ) ∉ mapOut K '' Y := by
    rintro ⟨z, hz, hzx⟩
    have : 0 < (mapOut K z).im := mapOut_mem hK (hYK hz)
    rw [hzx] at this
    simp at this
  filter_upwards [inter_mem_nhdsWithin H (inter_mem hN (hIc.isClosed.isOpen_compl.mem_nhds hxI))] with w hw
  have hw0 : 0 < w.im := hw.1
  have hp := hpos w hw.2.1 hw0
  rw [Real.dist_eq, sub_zero, abs_of_pos hp]
  by_contra hcon
  rw [not_lt] at hcon
  refine hw.2.2 ⟨inv K w, ⟨hNQ w hw.2.1 hw0, cmp ψ K w, ⟨?_, hcon⟩, ?_⟩, (inv_spec hK hw0).2⟩
  · rw [mem_closedBall_zero_iff]
    exact hNM w hw.2.1 hw0
  · exact inv_mapOut hK' (h.mem_diff hKC (hQΩ (hNQ w hw.2.1 hw0)) (inv_spec hK hw0).1)

/-- **The comparison map is a reflected conformal map on a rectangle of uniform size.** -/
theorem Duo.refl_exists (h : Duo Ω C p L R q Ω' C' p' L' R' q' ψ φ) : ∃ ρ M : ℝ, 0 < ρ ∧ 0 < M ∧
    ∀ K, IsHPHull K → K ⊆ C → IsHPHull (ψ '' K) → Refl (rf ψ K) (bv K L) (bv K R) ρ M ∧
      (∀ w ∈ rect (bv K L) (bv K R) ρ, 0 < w.im → inv K w ∈ Ω) ∧
      rf ψ K (bv K L) = bv (ψ '' K) L' ∧ rf ψ K (bv K R) = bv (ψ '' K) R' := by
  obtain ⟨ρ, m, Q, hρ, hm, hQ, hQΩ, hA⟩ := h.A.clear
  obtain ⟨_, m', _, _, hm', _, _, hB⟩ := h.B.clear
  obtain ⟨r, hr⟩ := h.B.bdd.exists_norm_le
  refine ⟨ρ / 2, |r| + m', half_pos hρ, by positivity, fun K hK hKC hK' => ?_⟩
  obtain ⟨hab, -, -, -, hclear⟩ := hA K hK hKC
  obtain ⟨-, hmove, -⟩ := hB (ψ '' K) hK' (h.image_core hKC)
  set P := rect (bv K L) (bv K R) (ρ / 2) with hP
  have hPQ : ∀ w ∈ P, 0 < w.im → inv K w ∈ Q := by
    intro w hw h0
    obtain ⟨y, hy, hyw⟩ := exists_near_of_mem_rect hab.le hw
    have hs := inv_spec hK h0
    exact hclear _ hs.1 y hy (by rw [hs.2]; linarith)
  have hmaps : ∀ w ∈ P, 0 < w.im → ψ (inv K w) ∈ H \ ψ '' K := fun w hw h0 =>
    h.mem_diff hKC (hQΩ (hPQ w hw h0)) (inv_spec hK h0).1
  have hM : ∀ w ∈ P, 0 < w.im → ‖cmp ψ K w‖ ≤ |r| + m' := by
    intro w hw h0
    have h1 := hmove _ (hmaps w hw h0)
    have h2 := (hr _ (h.maps (hQΩ (hPQ w hw h0)))).trans (le_abs_self r)
    calc ‖cmp ψ K w‖ = ‖ψ (inv K w) + (mapOut (ψ '' K) (ψ (inv K w)) - ψ (inv K w))‖ := by
          rw [cmp]; congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add h2 h1)
  have hd : DifferentiableOn ℂ (cmp ψ K) (H ∩ P) := by
    have h1 : DifferentiableOn ℂ (fun w => ψ (inv K w)) (H ∩ P) :=
      h.diff.comp ((differentiableOn_inv hK).mono inter_subset_left) fun w hw =>
        ⟨hQΩ (hPQ w hw.2 hw.1), (inv_spec hK hw.1).1.1⟩
    exact (isMapOut_mapOut hK').1.1.comp h1 fun w hw => hmaps w hw.2 hw.1
  have hi : InjOn (cmp ψ K) (H ∩ P) := by
    intro u hu v hv huv
    have h1 := (isMapOut_mapOut hK').1.2.injOn (hmaps u hu.2 hu.1) (hmaps v hv.2 hv.1) huv
    have h2 := h.injOn (hQΩ (hPQ u hu.2 hu.1)) (hQΩ (hPQ v hv.2 hv.1)) h1
    rw [← (inv_spec hK hu.1).2, ← (inv_spec hK hv.1).2, h2]
  have hR : Refl (rf ψ K) (bv K L) (bv K R) (ρ / 2) (|r| + m') :=
    refl_of_upper hab (half_pos hρ) hd (fun w hw => mapOut_mem hK' (hmaps w hw.2 hw.1)) hi
      (fun x hx => h.tendsto_im hK hK' hKC hQ hQΩ ((isOpen_rect _ _ _).mem_nhds hx) hPQ hM)
      fun w hw => hM w hw.2 hw.1
  refine ⟨hR, fun w hw h0 => hQΩ (hPQ w hw h0), ?_⟩
  -- the values at the two marked points
  have hval : ∀ x x' : ℝ, (x : ℂ) ∈ Ω → ψ x = x' → IsFree K x → IsFree (ψ '' K) x' →
      ((bv K x : ℝ) : ℂ) ∈ P → rf ψ K (bv K x) = bv (ψ '' K) x' := by
    intro x x' hxΩ hxx' hfx hfx' hxP
    have hne := InteractingSLE.Theorem14.SB.Fm.neBot_nhdsWithin_H_real x
    have hc : ContinuousAt (rf ψ K) (bv K x : ℂ) :=
      (hR.diff.differentiableAt ((isOpen_rect _ _ _).mem_nhds hxP)).continuousAt
    have h1 : Tendsto (fun z => rf ψ K (mapOut K z)) (𝓝[H] (x : ℂ)) (𝓝 (rf ψ K (bv K x))) :=
      hc.tendsto.comp (tendsto_bv hK hfx)
    have hΩn : ∀ᶠ z in 𝓝[H] (x : ℂ), z ∈ Ω := by
      obtain ⟨ε, hε, hs⟩ := h.A.rel _ hxΩ
      filter_upwards [inter_mem_nhdsWithin H (ball_mem_nhds (x : ℂ) hε)] with z hz
      exact hs z hz.2 (le_of_lt (show 0 < z.im from hz.1))
    have hψ : Tendsto ψ (𝓝[H] (x : ℂ)) (𝓝[H] (x' : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · rw [← hxx']
        have : 𝓝[H] (x : ℂ) ≤ 𝓝[Ω] (x : ℂ) :=
          le_inf (nhdsWithin_le_nhds) (le_principal_iff.2 hΩn)
        exact (h.cont _ hxΩ).tendsto.mono_left this
      · filter_upwards [hΩn, self_mem_nhdsWithin] with z hz hzH
        exact h.mem_H hz hzH
    have h2 := (tendsto_bv hK' hfx').comp hψ
    refine tendsto_nhds_unique (h1.congr' ?_) h2
    have hev : ∀ᶠ z in 𝓝[H] (x : ℂ), z ∈ H \ K := by
      obtain ⟨s, hs, hsd⟩ := hfx
      filter_upwards [inter_mem_nhdsWithin H (ball_mem_nhds (x : ℂ) hs)] with z hz
      exact ⟨hz.1, Set.disjoint_left.1 hsd hz.2⟩
    filter_upwards [hev] with z hz
    exact rf_mapOut ψ hK hz
  have hC' := h.image_core hKC
  exact ⟨hval L L' (h.A.seg le_rfl h.A.LR.le) h.atL ((h.A.free_left le_rfl).mono hKC)
      ((h.B.free_left le_rfl).mono hC') (hR.mem ⟨le_rfl, hab.le⟩),
    hval R R' (h.A.seg h.A.LR.le le_rfl) h.atR ((h.A.free_right le_rfl).mono hKC)
      ((h.B.free_right le_rfl).mono hC') (hR.mem ⟨hab.le, le_rfl⟩)⟩

/-- **Uniform frame**: the comparison maps have one size, one bound and one lower bound for the derivative. -/
theorem Duo.frame (h : Duo Ω C p L R q Ω' C' p' L' R' q' ψ φ) : ∃ ρ M κ : ℝ, 0 < ρ ∧ 0 < M ∧ 0 < κ ∧
    ∀ K, IsHPHull K → K ⊆ C → IsHPHull (ψ '' K) → Refl (rf ψ K) (bv K L) (bv K R) ρ M ∧
      (∀ w ∈ rect (bv K L) (bv K R) ρ, 0 < w.im → inv K w ∈ Ω) ∧
      rf ψ K (bv K L) = bv (ψ '' K) L' ∧ rf ψ K (bv K R) = bv (ψ '' K) R' ∧
      ∀ x ∈ Icc (bv K L) (bv K R), κ ≤ (deriv (rf ψ K) x).re := by
  obtain ⟨ρ, M, hρ, hM, hF⟩ := h.refl_exists
  obtain ⟨ρ', M', hρ', hM', hF'⟩ := h.symm.refl_exists
  refine ⟨ρ, M, ρ' / 4 / M', hρ, hM, by positivity, fun K hK hKC hK' => ?_⟩
  obtain ⟨hR, hΩ, hL, hR'⟩ := hF K hK hKC hK'
  refine ⟨hR, hΩ, hL, hR', fun x hx => ?_⟩
  have hback : φ '' (ψ '' K) = K := h.image_image (hKC.trans h.A.sub)
  obtain ⟨hR₂, -⟩ := hF' (ψ '' K) hK' (h.image_core hKC) (hback.symm ▸ hK)
  set G := rf ψ K with hG
  set G₂ := rf φ (ψ '' K) with hG₂
  have hxP : (x : ℂ) ∈ rect (bv K L) (bv K R) ρ := hR.mem hx
  have hPn := (isOpen_rect (bv K L) (bv K R) ρ).mem_nhds hxP
  -- the value lies in the image segment
  have hmem : ∀ u ∈ Icc (bv K L) (bv K R), u ∈ Ioo (bv K L - ρ) (bv K R + ρ) := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hGx : ((G x).re : ℝ) ∈ Icc (bv (ψ '' K) L') (bv (ψ '' K) R') := by
    have hab := hR.ab.le
    have h1 := hR.strictMono.monotoneOn (hmem _ ⟨le_rfl, hab⟩) (hmem x hx) hx.1
    have h2 := hR.strictMono.monotoneOn (hmem x hx) (hmem _ ⟨hab, le_rfl⟩) hx.2
    simp only [hL, hR', Complex.ofReal_re] at h1 h2
    exact ⟨h1, h2⟩
  have hGre : (((G x).re : ℝ) : ℂ) = G x := Complex.ext (by simp) (by simp [hR.real x hxP])
  have hGP : G x ∈ rect (bv (ψ '' K) L') (bv (ψ '' K) R') ρ' := by
    have := hR₂.mem hGx
    rwa [hGre] at this
  have hdG : DifferentiableAt ℂ G x := hR.diff.differentiableAt hPn
  have hGn := (isOpen_rect (bv (ψ '' K) L') (bv (ψ '' K) R') ρ').mem_nhds hGP
  have hdG₂ : DifferentiableAt ℂ G₂ (G x) := hR₂.diff.differentiableAt hGn
  -- `G₂ ∘ G = id` near `x`
  have hup : ∀ w ∈ rect (bv K L) (bv K R) ρ, 0 < w.im → G₂ (G w) = w := by
    intro w hw h0
    have hs := inv_spec hK h0
    have h1 : G w = mapOut (ψ '' K) (ψ (inv K w)) := rf_of_pos ψ K h0
    rw [h1, hG₂, rf_mapOut φ hK' (h.mem_diff hKC (hΩ w hw h0) hs.1), hback, h.left _ (hΩ w hw h0), hs.2]
  have hid : (fun w => G₂ (G w)) =ᶠ[𝓝 (x : ℂ)] fun w => w := by
    have han : AnalyticAt ℂ (fun w => G₂ (G w)) x := by
      have a1 : AnalyticAt ℂ G x := hR.diff.analyticAt hPn
      have a2 : AnalyticAt ℂ G₂ (G x) := hR₂.diff.analyticAt hGn
      exact a2.comp a1
    refine (han.frequently_eq_iff_eventually_eq analyticAt_id).1 ?_
    have hne := InteractingSLE.Theorem14.SB.Fm.neBot_nhdsWithin_H_real x
    have hle : 𝓝[H] (x : ℂ) ≤ 𝓝[≠] (x : ℂ) := nhdsWithin_mono _ fun w (hw : 0 < w.im) hwx => by
      rw [show w = (x : ℂ) from hwx] at hw
      simp at hw
    refine Filter.Frequently.filter_mono (Filter.Eventually.frequently ?_) hle
    filter_upwards [inter_mem_nhdsWithin H hPn] with w hw
    exact hup w hw.2 hw.1
  have hchain : deriv G₂ (G x) * deriv G x = 1 := by
    have h1 := (hdG₂.hasDerivAt.comp (x : ℂ) hdG.hasDerivAt)
    have h2 : HasDerivAt (fun w => G₂ (G w)) 1 (x : ℂ) := (hasDerivAt_id (x : ℂ)).congr_of_eventuallyEq hid
    exact h1.unique h2
  have hb : ‖deriv G₂ (G x)‖ ≤ M' / (ρ' / 4) := by
    have hG' : (((G x).re : ℝ) : ℂ) ∈ rect (bv (ψ '' K) L') (bv (ψ '' K) R') (ρ' / 2) :=
      ball_subset_rect hGx (mem_ball_self (by positivity))
    have := hR₂.norm_iteratedDeriv_le 1 hG'
    rw [hGre, iteratedDeriv_one] at this
    simpa using this
  have hdp := hR.dpos x hxP
  have hnorm : ‖deriv G x‖ = (deriv G x).re := by
    have : deriv G x = (((deriv G x).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hdp.1])
    rw [this, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re, abs_of_pos hdp.2]
  have h1 : ‖deriv G₂ (G x)‖ * (deriv G x).re = 1 := by
    rw [← hnorm, ← norm_mul, hchain, norm_one]
  have h2 : 1 ≤ M' / (ρ' / 4) * (deriv G x).re := by
    rw [← h1]
    exact mul_le_mul_of_nonneg_right hb hdp.2.le
  rw [div_le_iff₀ hM']
  have h3 : M' / (ρ' / 4) * (deriv G x).re = (deriv G x).re * M' / (ρ' / 4) := by ring
  rw [h3, le_div_iff₀ (by positivity)] at h2
  linarith

end IGBlueprint.Lib.N4_1Chain
