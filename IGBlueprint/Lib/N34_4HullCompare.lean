import IGBlueprint.Lib.N34_4LateDefs
import IGBlueprint.Lib.N27_4TipOrder

/-! Node 34.4, `landing_late44`, the hull comparison: a small change of an obstacle near one
boundary point changes the boundary extension of the inverse mapping-out function little. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4
open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N27_3 IGBlueprint.Lib.N27_4
open IGBlueprint.Lib.SphereRiemann
open QuantumZipper (H Hbar)
open scoped ComplexConjugate

theorem closure_H_eq44 : closure H = Hbar := by
  have h : H = {z : ℂ | 0 < z.im} := rfl
  rw [h, Complex.closure_setOf_lt_im]
  rfl

theorem isClosed_Hbar44 : IsClosed Hbar := closure_H_eq44 ▸ isClosed_closure

theorem H_subset_Hbar44 : H ⊆ Hbar := closure_H_eq44 ▸ subset_closure

theorem Obstacle44.hull {B : Set ℂ} (h : Obstacle44 B) : IsHPHull (InteractingSLE.fillH B) :=
  isHPHull_fillH_of_isPreconnected h.1 h.2.1

/-- A function on the half-plane whose difference from the identity tends to zero at infinity
and which is bounded on bounded sets is a bounded perturbation of the identity. -/
theorem mapOut_disp44 {K : Set ℂ} (hK : IsHPHull K) :
    ∃ M : ℝ, ∀ z ∈ H \ K, ‖ConformalImage.mapOut K z - z‖ ≤ M := by
  have hg := ConformalImage.isMapOut_mapOut hK
  obtain ⟨C, hC⟩ := hg.exists_norm_le hK
  have h1 : ∀ᶠ z in cocompact ℂ ⊓ 𝓟 (H \ K), ‖ConformalImage.mapOut K z - z‖ < 1 :=
    by
      rw [← Metric.cobounded_eq_cocompact]
      exact (Metric.tendsto_nhds.1 hg.2 1 one_pos).mono fun z hz => by
        simpa only [dist_zero_right] using hz
  rw [eventually_inf_principal] at h1
  obtain ⟨t, ht, hts⟩ := mem_cocompact.1 h1
  obtain ⟨R, hR⟩ := ht.isBounded.exists_norm_le
  refine ⟨max 1 (C + 2 * R), fun z hz => ?_⟩
  by_cases hzt : z ∈ t
  · have h2 := hC z hz
    have h3 := hR z hzt
    have h4 := norm_sub_le (ConformalImage.mapOut K z) z
    exact le_trans (by linarith) (le_max_right _ _)
  · exact le_trans (hts hzt hz).le (le_max_left _ _)

/-- A boundary extension moves points by a bounded amount. -/
theorem Ext44.disp_of {B : Set ℂ} {h : ℂ → ℂ} (hB : Obstacle44 B) (hh : Ext44 B h) {M : ℝ}
    (hM : ∀ z ∈ H \ InteractingSLE.fillH B,
      ‖ConformalImage.mapOut (InteractingSLE.fillH B) z - z‖ ≤ M) :
    ∀ ζ ∈ Hbar, ‖h ζ - ζ‖ ≤ M := by
  have hg := (ConformalImage.isMapOut_mapOut hB.hull).1.2
  have hH : ∀ ζ ∈ H, ‖h ζ - ζ‖ ≤ M := by
    intro ζ hζ
    have hsurj := hg.surjOn hζ
    have h1 := Function.invFunOn_mem hsurj
    have h2 := Function.invFunOn_eq hsurj
    rw [hh.eqOn hζ]
    have h3 := hM _ h1
    rw [h2, norm_sub_rev] at h3
    exact h3
  intro ζ hζ
  rw [← closure_H_eq44] at hζ
  have hc : ContinuousOn (fun ζ => ‖h ζ - ζ‖) (closure H) := by
    rw [closure_H_eq44]
    exact (hh.cont.sub continuousOn_id).norm
  have hb : (fun ζ => ‖h ζ - ζ‖) '' H ⊆ Iic M := by
    rintro _ ⟨z, hz, rfl⟩
    exact hH z hz
  exact (hc.image_closure.trans (closure_minimal hb isClosed_Iic)) ⟨ζ, hζ, rfl⟩

theorem Ext44.disp {B : Set ℂ} {h : ℂ → ℂ} (hB : Obstacle44 B) (hh : Ext44 B h) :
    ∃ M : ℝ, ∀ ζ ∈ Hbar, ‖h ζ - ζ‖ ≤ M := by
  obtain ⟨M, hM⟩ := mapOut_disp44 hB.hull
  exact ⟨M, hh.disp_of hB hM⟩

/-- A mapping-out function of a hull in the disk of radius `r` moves every point by at most
`13 r`. -/
theorem mapOut_disp_unif44 {L : Set ℂ} (hL : IsHPHull L) {r : ℝ} (hr : 0 < r)
    (hLr : L ⊆ closedBall (0 : ℂ) r) :
    ∀ z ∈ H \ L, ‖ConformalImage.mapOut L z - z‖ ≤ 13 * r := by
  intro z hz
  have hg := ConformalImage.isMapOut_mapOut hL
  have hLr' : L ⊆ closedBall ((0 : ℝ) : ℂ) r := by simpa using hLr
  by_cases hfar : 4 * r ≤ ‖z - ((0 : ℝ) : ℂ)‖
  · exact (hg.norm_sub_le_of_four_mul_le hL hr hLr' hz.1 hfar).trans (by linarith)
  · have h1 := hg.norm_sub_center_le hL hr hLr' hz
    rw [not_le] at hfar
    simp only [ofReal_zero, sub_zero] at h1 hfar
    have h2 := norm_sub_le (ConformalImage.mapOut L z) z
    linarith

/-- Sequences in the closed half-plane whose images under a bounded perturbation of the identity
stay bounded have convergent subsequences. -/
theorem sub_tendsto44 {h : ℂ → ℂ} {M C : ℝ} (hM : ∀ ζ ∈ Hbar, ‖h ζ - ζ‖ ≤ M) {ω : ℕ → ℂ}
    (hω : ∀ n, ω n ∈ Hbar) (hb : ∀ n, ‖h (ω n)‖ ≤ C) :
    ∃ a ∈ Hbar, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (ω ∘ φ) atTop (𝓝 a) := by
  have hmem : ∀ n, ω n ∈ closedBall (0 : ℂ) (C + M) := by
    intro n
    rw [mem_closedBall_zero_iff]
    have h1 := hM _ (hω n)
    have h2 := hb n
    have h3 := norm_le_norm_add_norm_sub (h (ω n)) (ω n)
    linarith
  obtain ⟨a, -, φ, hφ, ht⟩ := tendsto_subseq_of_bounded isBounded_closedBall hmem
  exact ⟨a, isClosed_Hbar44.mem_of_tendsto ht (Eventually.of_forall fun n => hω _), φ, hφ, ht⟩

/-- Points of the closed half-plane sent near a value taken only once are near its preimage. -/
theorem near_unique44 {h : ℂ → ℂ} {y : ℂ} {x : ℂ} {M : ℝ} (hc : ContinuousOn h Hbar)
    (hM : ∀ ζ ∈ Hbar, ‖h ζ - ζ‖ ≤ M) (huniq : ∀ ω ∈ Hbar, h ω = y → ω = x) {ε : ℝ}
    (hε : 0 < ε) : ∃ ρ > (0 : ℝ), ∀ ω ∈ Hbar, ‖h ω - y‖ ≤ ρ → ‖ω - x‖ ≤ ε := by
  by_contra hcon
  push_neg at hcon
  have H1 : ∀ n : ℕ, ∃ ω ∈ Hbar, ‖h ω - y‖ ≤ 1 / ((n : ℝ) + 1) ∧ ε < ‖ω - x‖ :=
    fun n => hcon _ (by positivity)
  choose ω hω hy hx using H1
  have hbd : ∀ n, ‖h (ω n)‖ ≤ ‖y‖ + 1 := by
    intro n
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h2 := norm_le_norm_add_norm_sub y (h (ω n))
    rw [norm_sub_rev] at h2
    linarith [hy n]
  obtain ⟨a, ha, φ, hφ, ht⟩ := sub_tendsto44 hM hω hbd
  have htw : Tendsto (ω ∘ φ) atTop (𝓝[Hbar] a) :=
    tendsto_nhdsWithin_iff.2 ⟨ht, Eventually.of_forall fun n => hω _⟩
  have h1 : Tendsto (fun n => h (ω (φ n))) atTop (𝓝 (h a)) := (hc a ha).tendsto.comp htw
  have h2 : Tendsto (fun n => h (ω (φ n))) atTop (𝓝 y) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => hy (φ n))
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  have hax : a = x := huniq a ha (tendsto_nhds_unique h1 h2)
  have h3 : Tendsto (fun n => ‖ω (φ n) - x‖) atTop (𝓝 ‖a - x‖) := (ht.sub_const x).norm
  have h4 : ε ≤ ‖a - x‖ := ge_of_tendsto' h3 fun n => (hx _).le
  rw [hax, sub_self, norm_zero] at h4
  linarith

theorem Ext44.left_inv {B : Set ℂ} {h : ℂ → ℂ} (hB : Obstacle44 B) (hh : Ext44 B h) {z : ℂ}
    (hz : z ∈ H \ InteractingSLE.fillH B) :
    h (ConformalImage.mapOut (InteractingSLE.fillH B) z) = z ∧
      ConformalImage.mapOut (InteractingSLE.fillH B) z ∈ H := by
  have hg := (ConformalImage.isMapOut_mapOut hB.hull).1.2
  have hw := hg.mapsTo hz
  have hsurj := hg.surjOn hw
  have h1 := Function.invFunOn_mem hsurj
  have h2 := Function.invFunOn_eq hsurj
  refine ⟨?_, hw⟩
  rw [hh.eqOn hw]
  exact hg.injOn h1 hz h2

theorem Ext44.mem_closure {B : Set ℂ} {h : ℂ → ℂ} (hh : Ext44 B h) {ζ : ℂ} (hζ : ζ ∈ Hbar) :
    h ζ ∈ closure (H \ InteractingSLE.fillH B) := by
  have h2 : ContinuousOn h (closure H) := by rw [closure_H_eq44]; exact hh.cont
  have h3 := h2.image_closure ⟨ζ, by rwa [closure_H_eq44], rfl⟩
  rwa [hh.image] at h3

theorem Ext44.surj_closure {B : Set ℂ} {h : ℂ → ℂ} (hB : Obstacle44 B) (hh : Ext44 B h) {z : ℂ}
    (hz : z ∈ closure (H \ InteractingSLE.fillH B)) : ∃ ζ ∈ Hbar, h ζ = z := by
  obtain ⟨M, hM⟩ := hh.disp hB
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hz
  set g := ConformalImage.mapOut (InteractingSLE.fillH B) with hgdef
  have hw : ∀ n, g (u n) ∈ H := fun n => (hh.left_inv hB (hu n)).2
  obtain ⟨C, hC⟩ := (isBounded_range_of_tendsto u hlim).exists_norm_le
  obtain ⟨a, ha, φ, hφ, ht⟩ := sub_tendsto44 (ω := fun n => g (u n)) (C := C) hM
    (fun n => H_subset_Hbar44 (hw n)) (fun n => by
      rw [(hh.left_inv hB (hu n)).1]; exact hC _ ⟨n, rfl⟩)
  have htw : Tendsto ((fun n => g (u n)) ∘ φ) atTop (𝓝[Hbar] a) :=
    tendsto_nhdsWithin_iff.2 ⟨ht, Eventually.of_forall fun n => H_subset_Hbar44 (hw _)⟩
  have h1 : Tendsto (fun n => h (g (u (φ n)))) atTop (𝓝 (h a)) := (hh.cont a ha).tendsto.comp htw
  have h2 : Tendsto (fun n => h (g (u (φ n)))) atTop (𝓝 z) := by
    have h3 : (fun n => h (g (u (φ n)))) = u ∘ φ := funext fun n => (hh.left_inv hB (hu _)).1
    rw [h3]
    exact hlim.comp hφ.tendsto_atTop
  exact ⟨a, ha, tendsto_nhds_unique h1 h2⟩

/-- The obstacle seen after mapping out the smaller hull, and its boundary extension. -/
theorem relative_ext44 {B B₁ : Set ℂ} {h h₁ : ℂ → ℂ} (hB : Obstacle44 B) (hh : Ext44 B h)
    (hB₁ : Obstacle44 B₁) (hh₁ : Ext44 B₁ h₁) (hinj : InjOn h₁ Hbar)
    (hsub : InteractingSLE.fillH B₁ ⊆ InteractingSLE.fillH B) :
    ∃ F : ℂ → ℂ,
      InteractingSLE.YuanCharacterisation.IsBdryExt
        (ConformalImage.mapOut (InteractingSLE.fillH B₁) ''
          (InteractingSLE.fillH B \ InteractingSLE.fillH B₁))
        (ConformalImage.mapOut (ConformalImage.mapOut (InteractingSLE.fillH B₁) ''
          (InteractingSLE.fillH B \ InteractingSLE.fillH B₁))) F ∧
      (∀ ω ∈ Hbar, F ω ∈ Hbar ∧ h₁ (F ω) = h ω) ∧
      (∀ w ∈ H, F w = ConformalImage.mapOut (InteractingSLE.fillH B₁) (h w)) := by
  set K := InteractingSLE.fillH B with hKdef
  set K₁ := InteractingSLE.fillH B₁ with hK₁def
  set g := ConformalImage.mapOut K with hgdef
  set g₁ := ConformalImage.mapOut K₁ with hg₁def
  set E := g₁ '' (K \ K₁) with hEdef
  have hK : IsHPHull K := hB.hull
  have hK₁ : IsHPHull K₁ := hB₁.hull
  obtain ⟨hE, hcomp⟩ := mapOut_comp_of_hull_subset hK₁ hK hsub
  have hgE := ConformalImage.isMapOut_mapOut hE
  have hg := ConformalImage.isMapOut_mapOut hK
  have hg₁ := ConformalImage.isMapOut_mapOut hK₁
  -- the values of the two inverse maps
  have hhH : ∀ w ∈ H, h w ∈ H \ K ∧ g (h w) = w := by
    intro w hw
    have hsurj := hg.1.2.surjOn hw
    rw [hh.eqOn hw]
    exact ⟨Function.invFunOn_mem hsurj, Function.invFunOn_eq hsurj⟩
  have hh₁H : ∀ w ∈ H, h₁ w ∈ H \ K₁ ∧ g₁ (h₁ w) = w := by
    intro w hw
    have hsurj := hg₁.1.2.surjOn hw
    rw [hh₁.eqOn hw]
    exact ⟨Function.invFunOn_mem hsurj, Function.invFunOn_eq hsurj⟩
  have hh₁g : ∀ z ∈ H \ K₁, h₁ (g₁ z) = z := fun z hz => (hh₁.left_inv hB₁ hz).1
  obtain ⟨M₁, hM₁⟩ := hh₁.disp hB₁
  have himage : ∀ z ∈ closure (H \ K₁), ∃ ζ ∈ Hbar, h₁ ζ = z := fun z hz =>
    hh₁.surj_closure hB₁ hz
  set F : ℂ → ℂ := fun ω => Function.invFunOn h₁ Hbar (h ω) with hFdef
  have hDsub : H \ K ⊆ H \ K₁ := diff_subset_diff_right hsub
  have hFspec : ∀ ω ∈ Hbar, F ω ∈ Hbar ∧ h₁ (F ω) = h ω := by
    intro ω hω
    have hcl : h ω ∈ closure (H \ K₁) := by
      refine closure_mono hDsub ?_
      have h1 : h ω ∈ closure (h '' H) := by
        have h2 : ContinuousOn h (closure H) := by rw [closure_H_eq44]; exact hh.cont
        exact h2.image_closure ⟨ω, by rwa [closure_H_eq44], rfl⟩
      rwa [hh.image] at h1
    have hex := himage _ hcl
    exact ⟨Function.invFunOn_mem hex, Function.invFunOn_eq hex⟩
  have hFH : ∀ w ∈ H, F w = g₁ (h w) := by
    intro w hw
    have h1 := hFspec w (H_subset_Hbar44 hw)
    have h2 := hhH w hw
    have h3 : g₁ (h w) ∈ H := hg₁.1.2.mapsTo (hDsub h2.1)
    exact hinj h1.1 (H_subset_Hbar44 h3) (h1.2.trans (hh₁g _ (hDsub h2.1)).symm)
  have hFcont : ContinuousOn F Hbar := by
    intro ω hω
    have hbdd : ∀ᶠ ω' in 𝓝[Hbar] ω, F ω' ∈ closedBall (0 : ℂ) (‖h ω‖ + 1 + M₁) := by
      have h1 : ∀ᶠ ω' in 𝓝[Hbar] ω, ‖h ω'‖ < ‖h ω‖ + 1 :=
        (hh.cont ω hω).norm.eventually (gt_mem_nhds (by linarith))
      filter_upwards [h1, self_mem_nhdsWithin] with ω' h2 hω'
      have h3 := hFspec ω' hω'
      have h4 := hM₁ _ h3.1
      rw [h3.2] at h4
      have h5 := norm_le_norm_add_norm_sub (h ω') (F ω')
      rw [mem_closedBall_zero_iff]
      linarith
    refine (isCompact_closedBall (0 : ℂ) (‖h ω‖ + 1 + M₁)).tendsto_nhds_of_unique_mapClusterPt
      hbdd fun a _ ha => ?_
    obtain ⟨U, hU, hUa⟩ := mapClusterPt_iff_ultrafilter.1 ha
    have haH : a ∈ Hbar := by
      refine isClosed_Hbar44.mem_of_tendsto hUa ?_
      exact (eventually_nhdsWithin_of_forall fun ω' hω' => (hFspec ω' hω').1).filter_mono hU
    have h1 : Tendsto (fun ω' => h₁ (F ω')) U (𝓝 (h₁ a)) :=
      (hh₁.cont a haH).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hUa, (eventually_nhdsWithin_of_forall fun ω' hω' => (hFspec ω' hω').1).filter_mono hU⟩)
    have h2 : Tendsto (fun ω' => h₁ (F ω')) U (𝓝 (h ω)) := by
      refine ((hh.cont ω hω).tendsto.mono_left hU).congr' ?_
      exact (eventually_nhdsWithin_of_forall fun ω' hω' =>
        (hFspec ω' hω').2.symm).filter_mono hU
    have h3 : h₁ a = h ω := tendsto_nhds_unique h1 h2
    exact hinj haH (hFspec ω hω).1 (h3.trans (hFspec ω hω).2.symm)
  have himg : ∀ z ∈ H \ K, g₁ z ∈ H \ E := by
    intro z hz
    refine ⟨hg₁.1.2.mapsTo (hDsub hz), ?_⟩
    rintro ⟨z', hz', he⟩
    have : z' = z := hg₁.1.2.injOn ⟨hK.1 hz'.1, hz'.2⟩ (hDsub hz) he
    exact hz.2 (this ▸ hz'.1)
  have hmem : ∀ w ∈ H, F w ∈ H \ E ∧ ConformalImage.mapOut E (F w) = w := by
    intro w hw
    have h2 := hhH w hw
    rw [hFH w hw]
    refine ⟨himg _ h2.1, ?_⟩
    have h3 := hcomp h2.1
    exact h3.symm.trans h2.2
  refine ⟨F, ⟨hE, hgE, hmem, ?_, hFcont, ?_, ?_⟩, hFspec, hFH⟩
  · have h1 : DifferentiableOn ℂ (g₁ ∘ h) H :=
      hg₁.1.1.comp hh.holo fun w hw => hDsub (hhH w hw).1
    exact h1.congr fun w hw => hFH w hw
  · intro x
    have hxH : (x : ℂ) ∈ Hbar := show (0 : ℝ) ≤ (x : ℂ).im by simp
    rw [hE.isOpen.frontier_eq]
    refine ⟨?_, fun hcon => ?_⟩
    · have h2 : ContinuousOn F (closure H) := by rw [closure_H_eq44]; exact hFcont
      have h3 := h2.image_closure ⟨(x : ℂ), by rwa [closure_H_eq44], rfl⟩
      exact closure_mono (image_subset_iff.2 fun w hw => (hmem w hw).1) h3
    · -- `F x` inside would put `h x` in the domain
      have h1 := hFspec _ hxH
      have h2 : F (x : ℂ) ∈ g₁ '' (H \ K) := by
        obtain ⟨z, hz, he⟩ := hg₁.1.2.surjOn hcon.1
        refine ⟨z, ⟨hz.1, fun hzK => hcon.2 ⟨z, ⟨hzK, hz.2⟩, he⟩⟩, he⟩
      obtain ⟨z, hz, he⟩ := h2
      have h3 : h (x : ℂ) = z := by rw [← h1.2, ← he, hh₁g z (hDsub hz)]
      exact hh.line x (h3 ▸ hz)
  · obtain ⟨M, hM⟩ := hh.disp hB
    have h1 : ∀ ω ∈ Hbar, ‖F ω - ω‖ ≤ M₁ + M := by
      intro ω hω
      have h2 := hFspec ω hω
      have h3 := hM₁ _ h2.1
      rw [h2.2, norm_sub_rev] at h3
      have h4 := hM ω hω
      have h5 := norm_sub_le_norm_sub_add_norm_sub (F ω) (h ω) ω
      linarith
    exact ⟨M₁ + M, h1⟩

/-- The half-plane minus a half-disk is preconnected. -/
theorem isPreconnected_far44 (x R : ℝ) (hR : 0 ≤ R) :
    IsPreconnected {w : ℂ | w ∈ H ∧ R < ‖w - x‖} := by
  set f : ℝ × ℝ → ℂ := fun p => (x : ℂ) + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)
  have himg : f '' (Ioi R ×ˢ Ioo 0 π) = {w : ℂ | w ∈ H ∧ R < ‖w - x‖} := by
    ext w
    constructor
    · rintro ⟨⟨ρ, θ⟩, ⟨hρ, hθ⟩, rfl⟩
      have hρ0 : 0 < ρ := hR.trans_lt hρ
      refine ⟨?_, ?_⟩
      · show 0 < (f (ρ, θ)).im
        have : (f (ρ, θ)).im = ρ * Real.sin θ := by
          simp [f, Complex.exp_ofReal_mul_I_im]
        rw [this]
        exact mul_pos hρ0 (Real.sin_pos_of_mem_Ioo hθ)
      · have : f (ρ, θ) - x = (ρ : ℂ) * Complex.exp ((θ : ℂ) * I) := by
          simp [f]
        rw [this, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hρ0]
        exact hρ
    · rintro ⟨hw, hR'⟩
      have him : 0 < (w - x).im := by
        have : 0 < w.im := hw
        simpa using this
      have harg0 : 0 < (w - x).arg := by
        refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 him.le) fun h => ?_
        have := (Complex.arg_eq_zero_iff.1 h.symm).2
        linarith
      have hargπ : (w - x).arg < π :=
        Complex.arg_lt_pi_iff.2 (Or.inr him.ne')
      refine ⟨(‖w - x‖, (w - x).arg), ⟨hR', harg0, hargπ⟩, ?_⟩
      show (x : ℂ) + (‖w - x‖ : ℂ) * Complex.exp (((w - x).arg : ℂ) * I) = w
      rw [Complex.norm_mul_exp_arg_mul_I]
      ring
  rw [← himg]
  refine (isPreconnected_Ioi.prod isPreconnected_Ioo).image f ?_
  exact (Continuous.continuousOn (by fun_prop))

theorem hull_compare44 : HullCompare44 := by
  intro B h y x hB hh hinj _ hx ε hε
  set K := InteractingSLE.fillH B with hKdef
  have hK : IsHPHull K := hB.hull
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ K ⊆ closedBall (0 : ℂ) r := by
    obtain ⟨r, hr⟩ := hK.2.1.exists_norm_le
    exact ⟨max r 1, lt_of_lt_of_le one_pos (le_max_right _ _),
      fun z hz => mem_closedBall_zero_iff.2 ((hr z hz).trans (le_max_left _ _))⟩
  have hxH : (x : ℂ) ∈ Hbar := show (0 : ℝ) ≤ (x : ℂ).im by simp
  have huniq : ∀ ω ∈ Hbar, h ω = y → ω = x := fun ω hω he => hinj hω hxH (he.trans hx.symm)
  set M := 13 * r with hMdef
  have hM0 : 0 < M := by positivity
  have hMh : ∀ ζ ∈ Hbar, ‖h ζ - ζ‖ ≤ M := hh.disp_of hB (mapOut_disp_unif44 hK hr0 hr)
  set R := ε / 4 with hRdef
  have hR0 : 0 < R := by positivity
  set δ := min (R / 2) (R * R / (2 * M + 1)) with hδdef
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδR : δ ≤ R / 2 := min_le_left _ _
  have hδM : 2 * M * δ ≤ R * R := by
    have h1 : δ ≤ R * R / (2 * M + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  obtain ⟨ρ₀, hρ₀, hnear⟩ := near_unique44 hh.cont hMh huniq (ε := δ / 2) (by positivity)
  refine ⟨min ρ₀ ε, lt_min hρ₀ hε, fun B₁ h₁ hB₁ hh₁ hinj₁ hsub hcov => ?_⟩
  set ρ := min ρ₀ ε with hρdef
  set K₁ := InteractingSLE.fillH B₁ with hK₁def
  have hK₁ : IsHPHull K₁ := hB₁.hull
  have hsubK : K₁ ⊆ K := InteractingSLE.fillH_mono hsub
  have hMh₁ : ∀ ζ ∈ Hbar, ‖h₁ ζ - ζ‖ ≤ M :=
    hh₁.disp_of hB₁ (mapOut_disp_unif44 hK₁ hr0 (hsubK.trans hr))
  obtain ⟨F, hF, hFspec, hFH⟩ := relative_ext44 hB hh hB₁ hh₁ hinj₁ hsubK
  rw [← hKdef, ← hK₁def] at hF
  rw [← hK₁def] at hFH
  set g₁ := ConformalImage.mapOut K₁ with hg₁def
  set g := ConformalImage.mapOut K with hgdef
  set E := g₁ '' (K \ K₁) with hEdef
  have hg₁ := ConformalImage.isMapOut_mapOut hK₁
  have hg := ConformalImage.isMapOut_mapOut hK
  have hFM : ∀ ω ∈ Hbar, ‖F ω - ω‖ ≤ 2 * M := by
    intro ω hω
    have h2 := hFspec ω hω
    have h3 := hMh₁ _ h2.1
    rw [h2.2, norm_sub_rev] at h3
    have h4 := hMh ω hω
    have h5 := norm_sub_le_norm_sub_add_norm_sub (F ω) (h ω) ω
    linarith
  have hEK : ∀ e ∈ E, e ∈ H ∧ h₁ e ∈ closedBall y ρ := by
    rintro e ⟨z, hz, rfl⟩
    have hz' : z ∈ H \ K₁ := ⟨hK.1 hz.1, hz.2⟩
    have h2 := hh₁.left_inv hB₁ hz'
    refine ⟨h2.2, ?_⟩
    rw [h2.1]
    exact (hcov hz.1).resolve_left hz.2
  have hbdry : ∀ x' : ℝ, x' ∈ InteractingSLE.YuanCharacterisation.bdrySet E F →
      ‖(x' : ℂ) - x‖ ≤ δ / 2 := by
    intro x' hx'
    have hx'H : (x' : ℂ) ∈ Hbar := show (0 : ℝ) ≤ (x' : ℂ).im by simp
    have hcl : closure E ⊆ Hbar := by
      rw [← closure_H_eq44]
      exact closure_mono fun e he => (hEK e he).1
    have h1 : h₁ (F x') ∈ closedBall y ρ := by
      have h2 := (hh₁.cont.mono hcl).image_closure ⟨F x', hx', rfl⟩
      have h3 : h₁ '' E ⊆ closedBall y ρ := by
        rintro _ ⟨e, he, rfl⟩
        exact (hEK e he).2
      exact closure_minimal h3 isClosed_closedBall h2
    rw [(hFspec _ hx'H).2, mem_closedBall, dist_eq_norm] at h1
    exact hnear _ hx'H (h1.trans (min_le_left _ _))
  -- the difference from the identity tends to zero at infinity
  have htend : Tendsto (fun w => F w - w) (cocompact ℂ ⊓ 𝓟 H) (𝓝 0) := by
    have hhK : ∀ w ∈ H, h w ∈ H \ K ∧ g (h w) = w := by
      intro w hw
      have hsurj := hg.1.2.surjOn hw
      rw [hh.eqOn hw]
      exact ⟨Function.invFunOn_mem hsurj, Function.invFunOn_eq hsurj⟩
    have t1 : Tendsto h (cocompact ℂ ⊓ 𝓟 H) (cocompact ℂ ⊓ 𝓟 (H \ K₁)) :=
      tendsto_inf.2 ⟨hh.proper, tendsto_principal.2 (eventually_inf_principal.2
        (Eventually.of_forall fun w hw => diff_subset_diff_right hsubK (hhK w hw).1))⟩
    have t2 : Tendsto h (cocompact ℂ ⊓ 𝓟 H) (cocompact ℂ ⊓ 𝓟 (H \ K)) :=
      tendsto_inf.2 ⟨hh.proper, tendsto_principal.2 (eventually_inf_principal.2
        (Eventually.of_forall fun w hw => (hhK w hw).1))⟩
    rw [← Metric.cobounded_eq_cocompact] at t1 t2
    have t3 := (hg₁.2.comp t1).sub (hg.2.comp t2)
    rw [Metric.cobounded_eq_cocompact] at t3
    rw [sub_zero] at t3
    refine t3.congr' ?_
    refine eventually_inf_principal.2 (Eventually.of_forall fun w hw => ?_)
    simp only [Function.comp_apply]
    have e1 : ConformalImage.mapOut K (h w) = w := (hhK w hw).2
    have e2 : F w = ConformalImage.mapOut K₁ (h w) := hFH w hw
    rw [e1, e2]
    ring
  set G := InteractingSLE.YuanCharacterisation.reflExt F with hGdef
  have hGM : ∀ z : ℂ, ‖G z - z‖ ≤ 2 * M := by
    intro z
    rcases le_or_gt 0 z.im with hz | hz
    · rw [hGdef, InteractingSLE.YuanCharacterisation.reflExt_of_nonneg hz]
      exact hFM z hz
    · rw [hGdef, InteractingSLE.YuanCharacterisation.reflExt_of_neg hz]
      have hcz : conj z ∈ Hbar := show 0 ≤ (conj z).im by rw [conj_im]; linarith
      calc ‖conj (F (conj z)) - z‖ = ‖conj (F (conj z) - conj z)‖ := by simp
        _ = ‖F (conj z) - conj z‖ := Complex.norm_conj _
        _ ≤ 2 * M := hFM _ hcz
  have hGtend : Tendsto (fun z => G z - z) (cocompact ℂ) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    have h1 : ∀ᶠ w in cocompact ℂ ⊓ 𝓟 H, ‖F w - w‖ < η / 2 :=
      (Metric.tendsto_nhds.1 htend (η / 2) (by positivity)).mono fun w hw => by
        simpa only [dist_zero_right] using hw
    rw [eventually_inf_principal] at h1
    obtain ⟨t, ht, hts⟩ := mem_cocompact.1 h1
    obtain ⟨R0, hR0'⟩ := ht.isBounded.exists_norm_le
    have hbar : ∀ w ∈ Hbar, R0 < ‖w‖ → ‖F w - w‖ ≤ η / 2 := by
      intro w hw hwR
      have hcl : w ∈ closure (H ∩ {z : ℂ | R0 < ‖z‖}) := by
        have ho : IsOpen {z : ℂ | R0 < ‖z‖} := isOpen_lt continuous_const continuous_norm
        rw [inter_comm]
        exact ho.inter_closure ⟨hwR, by rw [closure_H_eq44]; exact hw⟩
      have hc : ContinuousOn (fun w => ‖F w - w‖) (closure (H ∩ {z : ℂ | R0 < ‖z‖})) := by
        refine (hF.continuousOn.sub continuousOn_id).norm.mono ?_
        rw [← closure_H_eq44]
        exact closure_mono inter_subset_left
      have h2 : ∀ z ∈ H ∩ {z : ℂ | R0 < ‖z‖}, ‖F z - z‖ ∈ Iic (η / 2) := by
        intro z hz
        have hzt : z ∉ t := fun hzt => absurd (hR0' z hzt) (not_le.2 hz.2)
        exact (hts hzt hz.1).le
      have h4 : (fun w => ‖F w - w‖) '' (H ∩ {z : ℂ | R0 < ‖z‖}) ⊆ Iic (η / 2) := by
        rintro _ ⟨z, hz, rfl⟩
        exact h2 z hz
      exact (hc.image_closure.trans (closure_minimal h4 isClosed_Iic)) ⟨w, hcl, rfl⟩
    have h3 : ∀ᶠ z in cocompact ℂ, R0 < ‖z‖ :=
      (tendsto_norm_cocompact_atTop (E := ℂ)).eventually (eventually_gt_atTop R0)
    filter_upwards [h3] with z hz
    rw [dist_zero_right]
    refine lt_of_le_of_lt (b := η / 2) ?_ (by linarith)
    rcases le_or_gt 0 z.im with hz0 | hz0
    · rw [hGdef, InteractingSLE.YuanCharacterisation.reflExt_of_nonneg hz0]
      exact hbar z hz0 hz
    · rw [hGdef, InteractingSLE.YuanCharacterisation.reflExt_of_neg hz0]
      have hcz : conj z ∈ Hbar := show 0 ≤ (conj z).im by rw [conj_im]; linarith
      calc ‖conj (F (conj z)) - z‖ = ‖conj (F (conj z) - conj z)‖ := by simp
        _ = ‖F (conj z) - conj z‖ := Complex.norm_conj _
        _ ≤ η / 2 := hbar _ hcz (by rwa [Complex.norm_conj])
  -- Schwarz's lemma at infinity
  have hdecay : ∀ z : ℂ, R ≤ ‖z - x‖ → ‖G z - z‖ ≤ R := by
    intro z hz
    set φ : ℂ → ℂ := Function.update
      (fun u => G ((x : ℂ) + (δ : ℂ) / u) - ((x : ℂ) + (δ : ℂ) / u)) 0 0 with hφdef
    have hφd : DifferentiableOn ℂ φ (ball 0 1) := by
      rw [← differentiableOn_compl_singleton_and_continuousAt_iff
        (ball_mem_nhds (0 : ℂ) one_pos)]
      constructor
      · rintro u ⟨hu, hu0⟩
        have hu0' : u ≠ 0 := hu0
        refine DifferentiableAt.differentiableWithinAt ?_
        have hev : φ =ᶠ[𝓝 u] fun u => G ((x : ℂ) + (δ : ℂ) / u) - ((x : ℂ) + (δ : ℂ) / u) := by
          filter_upwards [isOpen_ne.mem_nhds hu0'] with v hv
          exact Function.update_of_ne hv _ _
        refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
        set w := (x : ℂ) + (δ : ℂ) / u with hw
        have hwx : δ < ‖w - x‖ := by
          have h1 : w - x = (δ : ℂ) / u := by rw [hw]; ring
          rw [h1, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0,
            lt_div_iff₀ (norm_pos_iff.2 hu0')]
          have h2 : ‖u‖ < 1 := mem_ball_zero_iff.1 hu
          nlinarith
        have hGd : DifferentiableAt ℂ G w := by
          by_cases him : w.im = 0
          · have hwre : w = (w.re : ℂ) := by
              apply Complex.ext
              · simp
              · simpa using him
            rw [hwre]
            refine hF.differentiableAt_reflExt_of_real (r := ‖w - x‖ - δ / 2)
              (by linarith) fun y' hy' hmem => ?_
            have h1 := hbdry y' hmem
            have h2 : ‖w - x‖ ≤ ‖w - (y' : ℂ)‖ + ‖(y' : ℂ) - x‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
            have h3 : ‖w - (y' : ℂ)‖ = |y' - w.re| := by
              conv_lhs => rw [hwre]
              rw [← ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
            linarith
          · exact hF.differentiableAt_reflExt_of_im_ne him
        have hin : DifferentiableAt ℂ (fun v : ℂ => (x : ℂ) + (δ : ℂ) / v) u :=
          (differentiableAt_const _).add ((differentiableAt_const _).div differentiableAt_id hu0')
        exact (hGd.comp u hin).sub hin
      · rw [hφdef, continuousAt_update_same]
        have h1 : Tendsto (fun u : ℂ => (x : ℂ) + (δ : ℂ) / u) (𝓝[≠] 0) (cocompact ℂ) := by
          rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
          have h2 : Tendsto (fun u : ℂ => δ * ‖u⁻¹‖ + -‖(x : ℂ)‖) (𝓝[≠] 0) atTop :=
            tendsto_atTop_add_const_right _ _
              ((tendsto_norm_inv_nhdsNE_zero_atTop (α := ℂ)).const_mul_atTop hδ0)
          refine tendsto_atTop_mono (fun u => ?_) h2
          have h3 : ‖(δ : ℂ) / u‖ = δ * ‖u⁻¹‖ := by
            rw [div_eq_mul_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0]
          have h4 := norm_sub_le ((x : ℂ) + (δ : ℂ) / u) x
          rw [add_sub_cancel_left, h3] at h4
          linarith
        exact hGtend.comp h1
    have hφ0 : φ 0 = 0 := by rw [hφdef]; exact Function.update_self _ _ _
    have hmaps : MapsTo φ (ball 0 1) (closedBall (φ 0) (2 * M)) := by
      intro u _
      rw [hφ0, mem_closedBall_zero_iff]
      by_cases hu : u = 0
      · rw [hu, hφ0, norm_zero]; positivity
      · rw [hφdef, Function.update_of_ne hu]
        exact hGM _
    have hzx : 0 < ‖z - x‖ := hR0.trans_le hz
    have hzx0 : z - x ≠ 0 := norm_pos_iff.1 hzx
    set u := (δ : ℂ) / (z - x) with hudef
    have hun : ‖u‖ = δ / ‖z - x‖ := by
      rw [hudef, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0]
    have hu1 : u ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hun, div_lt_one hzx]
      linarith
    have hu0 : u ≠ 0 := div_ne_zero (by exact_mod_cast hδ0.ne') hzx0
    have hxu : (x : ℂ) + (δ : ℂ) / u = z := by
      rw [hudef]
      have : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ0.ne'
      field_simp
      ring
    have h1 := Complex.dist_le_div_mul_dist_of_mapsTo_ball hφd hmaps hu1
    rw [hφ0, dist_zero_right, dist_zero_right, div_one, hun] at h1
    have h2 : φ u = G z - z := by
      rw [hφdef, Function.update_of_ne hu0]
      show G ((x : ℂ) + (δ : ℂ) / u) - ((x : ℂ) + (δ : ℂ) / u) = G z - z
      rw [hxu]
    rw [h2] at h1
    refine h1.trans ?_
    rw [← mul_div_assoc, div_le_iff₀ hzx]
    exact hδM.trans (mul_le_mul_of_nonneg_left hz hR0.le)
  have hfar : ∀ w ∈ Hbar, R ≤ ‖w - x‖ → ‖F w - w‖ ≤ R := by
    intro w hw hwx
    have h1 := hdecay w hwx
    rwa [hGdef, InteractingSLE.YuanCharacterisation.reflExt_of_nonneg
      (show 0 ≤ w.im from hw)] at h1
  -- the image of the far part covers the far part
  have hFmem : ∀ w ∈ H, F w ∈ H \ E ∧ ConformalImage.mapOut E (F w) = w := hF.mem
  have hcover : {w : ℂ | w ∈ H ∧ 2 * R < ‖w - x‖} ⊆ F '' {z : ℂ | z ∈ H ∧ R < ‖z - x‖} := by
    set W := {z : ℂ | z ∈ H ∧ R < ‖z - x‖} with hWdef
    have hgE := ConformalImage.isMapOut_mapOut hF.hull
    have hFW : F '' W = (H \ E) ∩ ConformalImage.mapOut E ⁻¹' W := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨(hFmem z hz.1).1, ?_⟩
        show ConformalImage.mapOut E (F z) ∈ W
        rw [(hFmem z hz.1).2]
        exact hz
      · rintro ⟨hw, hwW⟩
        refine ⟨_, hwW, ?_⟩
        have h1 := hFmem _ hwW.1
        exact hgE.1.2.injOn h1.1 hw h1.2
    have hopen : IsOpen (F '' W) := by
      rw [hFW]
      have hWo : IsOpen W :=
        QuantumZipper.isOpen_H.inter (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const)))
      exact hgE.1.1.continuousOn.isOpen_inter_preimage hF.hull.isOpen hWo
    refine (isPreconnected_far44 x (2 * R) (by positivity)).subset_of_closure_inter_subset hopen
      ?_ ?_
    · set z₀ : ℂ := (x : ℂ) + (4 * R : ℝ) * I with hz₀
      have hz₀n : ‖z₀ - x‖ = 4 * R := by
        rw [hz₀, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hz₀H : z₀ ∈ H := by
        show 0 < z₀.im
        have : z₀.im = 4 * R := by simp [hz₀]
        rw [this]
        positivity
      have hz₀W : z₀ ∈ W := ⟨hz₀H, by rw [hz₀n]; linarith⟩
      refine ⟨F z₀, ⟨(hFmem z₀ hz₀H).1.1, ?_⟩, ⟨z₀, hz₀W, rfl⟩⟩
      have h1 := hfar z₀ (H_subset_Hbar44 hz₀H) (by rw [hz₀n]; linarith)
      have h2 := norm_sub_le_norm_sub_add_norm_sub z₀ (F z₀) (x : ℂ)
      rw [norm_sub_rev z₀ (F z₀), hz₀n] at h2
      linarith
    · rintro w ⟨hwcl, hwH, hwx⟩
      obtain ⟨v, hv, hvlim⟩ := mem_closure_iff_seq_limit.1 hwcl
      choose z hzW hzv using hv
      obtain ⟨C, hC⟩ := (isBounded_range_of_tendsto v hvlim).exists_norm_le
      obtain ⟨a, ha, φ, hφ, ht⟩ := sub_tendsto44 (h := F) (C := C) hFM
        (fun n => H_subset_Hbar44 (hzW n).1) (fun n => by rw [hzv]; exact hC _ ⟨n, rfl⟩)
      have htw : Tendsto (z ∘ φ) atTop (𝓝[Hbar] a) :=
        tendsto_nhdsWithin_iff.2
          ⟨ht, Eventually.of_forall fun n => H_subset_Hbar44 (hzW _).1⟩
      have h1 : Tendsto (fun n => F (z (φ n))) atTop (𝓝 (F a)) :=
        (hF.continuousOn a ha).tendsto.comp htw
      have h2 : Tendsto (fun n => F (z (φ n))) atTop (𝓝 w) := by
        have h3 : (fun n => F (z (φ n))) = v ∘ φ := funext fun n => hzv _
        rw [h3]
        exact hvlim.comp hφ.tendsto_atTop
      have hFa : F a = w := tendsto_nhds_unique h1 h2
      have haR : R ≤ ‖a - x‖ :=
        ge_of_tendsto' ((ht.sub_const (x : ℂ)).norm) fun n => (hzW _).2.le
      have haR' : R < ‖a - x‖ := by
        refine lt_of_le_of_ne haR fun heq => ?_
        have h3 := hfar a ha haR
        rw [hFa] at h3
        have h4 := norm_sub_le_norm_sub_add_norm_sub w a (x : ℂ)
        linarith
      have haH : a ∈ H := by
        refine lt_of_le_of_ne (show (0 : ℝ) ≤ a.im from ha) fun him => ?_
        have hare : a = (a.re : ℂ) := by
          apply Complex.ext
          · simp
          · simpa using him.symm
        have hnb : a.re ∉ InteractingSLE.YuanCharacterisation.bdrySet E F := by
          intro hmem
          have h3 := hbdry _ hmem
          rw [← hare] at h3
          linarith
        have h4 := hF.im_eq_zero hnb
        rw [← hare, hFa] at h4
        have : 0 < w.im := hwH
        linarith
      exact ⟨a, ⟨haH, haR'⟩, hFa⟩
  have hE2 : E ⊆ closedBall (x : ℂ) (2 * R) := by
    intro e he
    rw [mem_closedBall, dist_eq_norm]
    by_contra hcon
    rw [not_le] at hcon
    obtain ⟨z, hz, hze⟩ := hcover ⟨(hEK e he).1, hcon⟩
    exact (hFmem z hz.1).1.2 (hze ▸ he)
  have hdisp : ∀ ω ∈ Hbar, ‖F ω - ω‖ ≤ 3 * R := by
    have hH : ∀ ω ∈ H, ‖F ω - ω‖ ≤ 3 * R := by
      intro ω hω
      by_cases hωx : R ≤ ‖ω - x‖
      · exact (hfar ω (H_subset_Hbar44 hω) hωx).trans (by linarith)
      rw [not_le] at hωx
      have h1 : ‖F ω - x‖ ≤ 2 * R := by
        by_contra hcon
        rw [not_le] at hcon
        obtain ⟨z, hz, hze⟩ := hcover ⟨(hFmem ω hω).1.1, hcon⟩
        have : z = ω := hF.injOn hz.1 hω hze
        rw [this] at hz
        exact absurd hz.2 (not_lt.2 hωx.le)
      have h2 := norm_sub_le_norm_sub_add_norm_sub (F ω) (x : ℂ) ω
      rw [norm_sub_rev (x : ℂ) ω] at h2
      linarith
    intro ω hω
    rw [← closure_H_eq44] at hω
    have hc : ContinuousOn (fun ω => ‖F ω - ω‖) (closure H) := by
      rw [closure_H_eq44]
      exact (hF.continuousOn.sub continuousOn_id).norm
    have h2 : ∀ z ∈ H, ‖F z - z‖ ∈ Iic (3 * R) := hH
    have h4 : (fun ω => ‖F ω - ω‖) '' H ⊆ Iic (3 * R) := by
      rintro _ ⟨z, hz, rfl⟩
      exact h2 z hz
    exact (hc.image_closure.trans (closure_minimal h4 isClosed_Iic)) ⟨ω, hω, rfl⟩
  have h3R : 3 * R ≤ ε := by rw [hRdef]; linarith
  have hfromB : ∀ ζ ∈ Hbar, h₁ ζ ∈ closure (H \ K) → ∃ ω ∈ Hbar, h ω = h₁ ζ ∧ F ω = ζ := by
    intro ζ hζ hcl
    obtain ⟨ω, hω, he⟩ := hh.surj_closure hB hcl
    have h2 := hFspec ω hω
    exact ⟨ω, hω, he, hinj₁ h2.1 hζ (h2.2.trans he)⟩
  refine ⟨?_, ?_, ?_⟩
  · intro ζ hζ hζy
    by_cases hcl : h₁ ζ ∈ closure (H \ K)
    · obtain ⟨ω, hω, he, hFω⟩ := hfromB ζ hζ hcl
      have h1 : ‖ω - x‖ ≤ δ / 2 := hnear ω hω (by rw [he]; exact hζy.trans (min_le_left _ _))
      have h2 := hdisp ω hω
      rw [hFω] at h2
      have h4 := norm_sub_le_norm_sub_add_norm_sub ζ ω (x : ℂ)
      rw [hRdef] at h2 hδR
      linarith
    · have h1 : ζ ∈ closure H := by rwa [closure_H_eq44]
      obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 h1
      have htw : Tendsto u atTop (𝓝[Hbar] ζ) :=
        tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => H_subset_Hbar44 (hu n)⟩
      have h2 : Tendsto (fun n => h₁ (u n)) atTop (𝓝 (h₁ ζ)) := (hh₁.cont ζ hζ).tendsto.comp htw
      have h3 : ∀ᶠ n in atTop, h₁ (u n) ∉ closure (H \ K) :=
        h2.eventually (isClosed_closure.isOpen_compl.mem_nhds hcl)
      have h4 : ∀ᶠ n in atTop, ‖u n - x‖ ≤ 2 * R := by
        filter_upwards [h3] with n hn
        have h5 : h₁ (u n) ∈ H \ K₁ := by
          have hsurj := hg₁.1.2.surjOn (hu n)
          rw [hh₁.eqOn (hu n)]
          exact Function.invFunOn_mem hsurj
        have h6 : h₁ (u n) ∈ K := by
          by_contra h7
          exact hn (subset_closure ⟨h5.1, h7⟩)
        have h8 : g₁ (h₁ (u n)) = u n := by
          have hsurj := hg₁.1.2.surjOn (hu n)
          rw [hh₁.eqOn (hu n)]
          exact Function.invFunOn_eq hsurj
        have h9 : u n ∈ E := ⟨h₁ (u n), ⟨h6, h5.2⟩, h8⟩
        have := hE2 h9
        rwa [mem_closedBall, dist_eq_norm] at this
      have h5 : ‖ζ - x‖ ≤ 2 * R := le_of_tendsto ((hlim.sub_const (x : ℂ)).norm) h4
      exact h5.trans (by linarith)
  · intro ζ hζ
    by_cases hζy : ‖h₁ ζ - y‖ ≤ ε
    · exact Or.inl hζy
    refine Or.inr ?_
    have hcl : h₁ ζ ∈ closure (H \ K) := by
      have h1 : h₁ ζ ∈ closure ((H \ K) ∪ closedBall y ρ) := by
        refine closure_mono (fun z hz => ?_) (hh₁.mem_closure hζ)
        by_cases hzK : z ∈ K
        · exact Or.inr ((hcov hzK).resolve_left hz.2)
        · exact Or.inl ⟨hz.1, hzK⟩
      rw [closure_union, isClosed_closedBall.closure_eq] at h1
      refine h1.resolve_right fun h2 => hζy ?_
      rw [mem_closedBall, dist_eq_norm] at h2
      exact h2.trans (min_le_right _ _)
    obtain ⟨ω, hω, he, hFω⟩ := hfromB ζ hζ hcl
    refine ⟨ω, hω, ?_, he⟩
    have h2 := hdisp ω hω
    rw [hFω, norm_sub_rev] at h2
    exact h2.trans h3R
  · intro ω hω
    have h2 := hFspec ω hω
    exact ⟨F ω, h2.1, (hdisp ω hω).trans h3R, h2.2⟩

end IGBlueprint.Lib.N34_4
