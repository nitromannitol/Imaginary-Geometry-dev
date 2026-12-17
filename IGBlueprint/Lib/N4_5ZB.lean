import IGBlueprint.Lib.N4_5X
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Node 4.5, the frozen value: boundary limits through the inverse map

The boundary limits of the renormalized maps (condition (b) of the flow data) by a cluster set
argument through the inverse map, which extends continuously to the closed upper half region.

Let `F` be continuous on `ℍ̄`, holomorphic and injective on `ℍ`, with `F(ℍ) ⊆ U`, and let `g` be a
continuous inverse `U → ℍ` (`F ∘ g = id` on `U`). Let `Φ : ℍ → U` tend to a point `p ∉ U` at a real
point `x`, with `g ∘ Φ` bounded near `x`. Then `g ∘ Φ` has a real limit at `x` (`exists_limit`):

* every limit of `g ∘ Φ` along an ultrafilter is a real `v` with `F v = p` (`F v ∈ U` otherwise);
* by connectedness, two such limits `v₁ < v₂` would give `F = p` on `(v₁, v₂)` (`between`);
* a map continuous up to a real interval and constant there is constant (Schwarz reflection and
  the identity theorem), against injectivity (`not_const_on_interval`).
-/

set_option autoImplicit false

noncomputable section

open Set Metric Filter Topology Complex
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N4_5ZB

local notation "QH" => QuantumZipper.H
local notation "QHb" => QuantumZipper.Hbar

/-- **A univalent map is not constant on a real interval of its boundary.** -/
theorem not_const_on_interval {F : ℂ → ℂ} (hFc : ContinuousOn F QHb) (hFd : DifferentiableOn ℂ F QH)
    (hFi : InjOn F QH) {a b : ℝ} (hab : a < b) {p : ℂ} : ¬ ∀ t ∈ Ioo a b, F t = p := by
  intro hp
  set m := (a + b) / 2
  set r := (b - a) / 2
  have hr : 0 < r := by simp only [r]; linarith
  have hreal_t : ∀ z ∈ ball (m : ℂ) r, z.im = 0 → z.re ∈ Ioo a b := fun z hz h0 => by
    rw [mem_ball, Complex.dist_eq] at hz
    have h1 : |z.re - m| < r := by
      have := Complex.abs_re_le_norm (z - m)
      simp only [Complex.sub_re, Complex.ofReal_re] at this
      linarith
    rw [abs_lt] at h1
    constructor <;> simp only [m, r] at h1 ⊢ <;> linarith [h1.1, h1.2]
  have hre : ∀ z : ℂ, z.im = 0 → z = ((z.re : ℝ) : ℂ) := fun z h0 =>
    Complex.ext (by simp) (by simp [h0])
  obtain ⟨G, hGd, hGE, -⟩ := QuantumZipper.CA.exists_reflection_extension (g := fun z => F z - p)
    (x := m) (r := r) ((hFd.mono inter_subset_left).sub_const p)
    ((hFc.mono inter_subset_left).sub continuousOn_const) (fun z hz h0 => by
      simp only [Complex.sub_im]
      rw [hre z h0, hp _ (hreal_t z hz h0)]; simp)
  have hmB : (m : ℂ) ∈ ball (m : ℂ) r := mem_ball_self hr
  have hzero : EqOn G 0 (ball (m : ℂ) r) := by
    refine (hGd.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball _ _).isPreconnected hmB ?_
    rw [Filter.frequently_iff]
    intro S hS
    obtain ⟨ε, hε, hεS⟩ := Metric.mem_nhdsWithin_iff.1 hS
    set t : ℝ := min ε r / 2
    have ht : 0 < t := by positivity
    have htε : t < ε := by simp only [t]; linarith [min_le_left ε r]
    have htr : t < r := by simp only [t]; linarith [min_le_right ε r]
    have hz : ((m + t : ℝ) : ℂ) ∈ ball (m : ℂ) r := by
      rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        add_sub_cancel_left, abs_of_pos ht]; exact htr
    refine ⟨((m + t : ℝ) : ℂ), hεS ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        add_sub_cancel_left, abs_of_pos ht]; exact htε
    · simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_inj]; linarith
    · rw [hGE ⟨by simp [QuantumZipper.Hbar], hz⟩]
      have := hp _ (hreal_t _ hz (by simp))
      simp only [Complex.ofReal_re] at this
      show F _ - p = 0
      rw [this, sub_self]
  -- two points of `ℍ` with the same image
  set z₁ : ℂ := (m : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I
  set z₂ : ℂ := (m : ℂ) + ((r / 3 : ℝ) : ℂ) * Complex.I
  have hmem : ∀ c : ℝ, 0 < c → c < r → (m : ℂ) + (c : ℂ) * Complex.I ∈ QH ∩ ball (m : ℂ) r :=
    fun c hc hcr => ⟨by show 0 < ((m : ℂ) + (c : ℂ) * Complex.I).im; simpa using hc, by
      rw [mem_ball, Complex.dist_eq, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]; exact hcr⟩
  have h1 := hmem (r / 2) (by positivity) (by linarith)
  have h2 := hmem (r / 3) (by positivity) (by linarith)
  have e1 : F z₁ = p := by
    have := hzero h1.2; rw [hGE ⟨(show (0:ℝ) ≤ _ from le_of_lt h1.1), h1.2⟩] at this
    simpa [z₁, sub_eq_zero] using this
  have e2 : F z₂ = p := by
    have := hzero h2.2; rw [hGE ⟨(show (0:ℝ) ≤ _ from le_of_lt h2.1), h2.2⟩] at this
    simpa [z₂, sub_eq_zero] using this
  have := hFi h1.1 h2.1 (e1.trans e2.symm)
  have h' := congrArg Complex.im this
  simp at h'
  linarith

section Cluster

variable {F g Φ : ℂ → ℂ} {U : Set ℂ} {x : ℝ} {p : ℂ} {M δ₀ : ℝ}

theorem convex_QH : Convex ℝ QH := convex_halfSpace_gt Complex.imLm.isLinear 0

/-- **Cluster values are real preimages of `p`.** -/
theorem cluster (hFc : ContinuousOn F QHb) (hFU : MapsTo F QH U) (hgU : MapsTo g U QH)
    (hFg : ∀ u ∈ U, F (g u) = u) (hΦU : MapsTo Φ (QH ∩ ball (x : ℂ) δ₀) U)
    (hΦp : Tendsto Φ (𝓝[QH] (x : ℂ)) (𝓝 p)) (hpU : p ∉ U) (hδ₀ : 0 < δ₀)
    (hM : ∀ z ∈ QH ∩ ball (x : ℂ) δ₀, ‖g (Φ z)‖ ≤ M)
    (𝒰 : Ultrafilter ℂ) (h𝒰 : (𝒰 : Filter ℂ) ≤ 𝓝[QH] (x : ℂ)) :
    ∃ v : ℝ, Tendsto (fun z => g (Φ z)) 𝒰 (𝓝 (v : ℂ)) ∧ F v = p := by
  have hS : QH ∩ ball (x : ℂ) δ₀ ∈ (𝒰 : Filter ℂ) :=
    h𝒰 (inter_mem_nhdsWithin _ (ball_mem_nhds _ hδ₀))
  have hK : IsCompact (closedBall (0 : ℂ) M ∩ QHb) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hle : ((Ultrafilter.map (fun z => g (Φ z)) 𝒰 : Ultrafilter ℂ) : Filter ℂ) ≤
      𝓟 (closedBall (0 : ℂ) M ∩ QHb) := by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    exact mem_of_superset hS fun z hz =>
      ⟨mem_closedBall_zero_iff.2 (hM z hz), (show (0:ℝ) ≤ _ from le_of_lt (hgU (hΦU hz)))⟩
  obtain ⟨w, ⟨-, hwH⟩, hw⟩ := hK.ultrafilter_le_nhds _ hle
  have hGw : Tendsto (fun z => g (Φ z)) 𝒰 (𝓝 w) := hw
  have hGw' : Tendsto (fun z => g (Φ z)) 𝒰 (𝓝[QHb] w) :=
    tendsto_nhdsWithin_iff.2 ⟨hGw, mem_of_superset hS fun z hz => (show (0:ℝ) ≤ _ from le_of_lt (hgU (hΦU hz)))⟩
  have h1 : Tendsto (fun z => F (g (Φ z))) 𝒰 (𝓝 (F w)) := ((hFc w hwH).tendsto).comp hGw'
  have h2 : Tendsto (fun z => F (g (Φ z))) 𝒰 (𝓝 p) :=
    (hΦp.mono_left h𝒰).congr' (mem_of_superset hS fun z hz => (hFg _ (hΦU hz)).symm)
  have hFw : F w = p := tendsto_nhds_unique h1 h2
  have hwim : w.im = 0 := by
    refine le_antisymm (not_lt.1 fun hpos => hpU ?_) hwH
    rw [← hFw]; exact hFU hpos
  have hwr : w = ((w.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hwim])
  exact ⟨w.re, hwr ▸ hGw, hwr ▸ hFw⟩

/-- **Values between two cluster values are preimages of `p`.** -/
theorem between (hFc : ContinuousOn F QHb) (hFU : MapsTo F QH U) (hgU : MapsTo g U QH)
    (hFg : ∀ u ∈ U, F (g u) = u) (hgc : ContinuousOn g U)
    (hΦU : MapsTo Φ (QH ∩ ball (x : ℂ) δ₀) U) (hΦc : ContinuousOn Φ (QH ∩ ball (x : ℂ) δ₀))
    (hΦp : Tendsto Φ (𝓝[QH] (x : ℂ)) (𝓝 p)) (hpU : p ∉ U) (hδ₀ : 0 < δ₀)
    (hM : ∀ z ∈ QH ∩ ball (x : ℂ) δ₀, ‖g (Φ z)‖ ≤ M)
    {𝒰₁ 𝒰₂ : Ultrafilter ℂ} (h₁ : (𝒰₁ : Filter ℂ) ≤ 𝓝[QH] (x : ℂ))
    (h₂ : (𝒰₂ : Filter ℂ) ≤ 𝓝[QH] (x : ℂ)) {v₁ v₂ : ℝ}
    (hv₁ : Tendsto (fun z => g (Φ z)) 𝒰₁ (𝓝 (v₁ : ℂ)))
    (hv₂ : Tendsto (fun z => g (Φ z)) 𝒰₂ (𝓝 (v₂ : ℂ))) {t : ℝ} (ht : t ∈ Ioo v₁ v₂) :
    F t = p := by
  set G : ℂ → ℂ := fun z => g (Φ z)
  set T : Set ℂ := {z | (G z).re = t}
  have hnb : (𝓝[QH] (x : ℂ) ⊓ 𝓟 T).NeBot := by
    rw [Filter.inf_neBot_iff]
    intro N hN T' hT'
    rw [mem_principal] at hT'
    obtain ⟨δ, hδ, hδN⟩ := Metric.mem_nhdsWithin_iff.1 hN
    set A := QH ∩ ball (x : ℂ) (min δ δ₀)
    have hAS : A ⊆ QH ∩ ball (x : ℂ) δ₀ := fun z hz =>
      ⟨hz.1, ball_subset_ball (min_le_right _ _) hz.2⟩
    have hAmem : ∀ 𝒰 : Ultrafilter ℂ, (𝒰 : Filter ℂ) ≤ 𝓝[QH] (x : ℂ) → A ∈ (𝒰 : Filter ℂ) :=
      fun 𝒰 h => h (inter_mem_nhdsWithin _ (ball_mem_nhds _ (lt_min hδ hδ₀)))
    have hGc : ContinuousOn G A := (hgc.comp hΦc hΦU).mono hAS
    have hpre : IsPreconnected ((fun z => (G z).re) '' A) :=
      ((convex_QH.inter (convex_ball _ _)).isPreconnected.image _
        (Complex.continuous_re.comp_continuousOn hGc))
    have hlo : ∃ z ∈ A, (G z).re < t := by
      have := Filter.Eventually.and (hAmem 𝒰₁ h₁) ((Complex.continuous_re.tendsto _).comp hv₁ (Iio_mem_nhds
        (by simpa using ht.1)))
      obtain ⟨z, hz⟩ := this.exists
      exact ⟨z, hz.1, hz.2⟩
    have hhi : ∃ z ∈ A, t < (G z).re := by
      have := Filter.Eventually.and (hAmem 𝒰₂ h₂) ((Complex.continuous_re.tendsto _).comp hv₂ (Ioi_mem_nhds
        (by simpa using ht.2)))
      obtain ⟨z, hz⟩ := this.exists
      exact ⟨z, hz.1, hz.2⟩
    obtain ⟨z₁, hz₁, hlt₁⟩ := hlo
    obtain ⟨z₂, hz₂, hlt₂⟩ := hhi
    obtain ⟨z, hzA, hzt⟩ := hpre.Icc_subset (mem_image_of_mem _ hz₁) (mem_image_of_mem _ hz₂)
      ⟨hlt₁.le, hlt₂.le⟩
    exact ⟨z, hδN ⟨ball_subset_ball (min_le_left _ _) hzA.2, hzA.1⟩, hT' hzt⟩
  set 𝒱 := Ultrafilter.of (𝓝[QH] (x : ℂ) ⊓ 𝓟 T)
  have h𝒱 : (𝒱 : Filter ℂ) ≤ 𝓝[QH] (x : ℂ) ⊓ 𝓟 T := Ultrafilter.of_le _
  obtain ⟨w, hw, hFw⟩ := cluster hFc hFU hgU hFg hΦU hΦp hpU hδ₀ hM 𝒱 (h𝒱.trans inf_le_left)
  have hre : Tendsto (fun z => (G z).re) 𝒱 (𝓝 w) := by
    have := (Complex.continuous_re.tendsto _).comp hw
    simpa only [Function.comp_def, Complex.ofReal_re] using this
  have hT : T ∈ (𝒱 : Filter ℂ) := h𝒱 (mem_inf_of_right (mem_principal_self T))
  have hwt : w = t := tendsto_nhds_unique hre (tendsto_const_nhds.congr' (mem_of_superset hT
    fun z hz => hz.symm))
  rw [← hwt]; exact hFw

/-- **The boundary limit through the inverse map.** -/
theorem exists_limit (hFc : ContinuousOn F QHb) (hFd : DifferentiableOn ℂ F QH)
    (hFi : InjOn F QH) (hFU : MapsTo F QH U) (hgU : MapsTo g U QH)
    (hFg : ∀ u ∈ U, F (g u) = u) (hgc : ContinuousOn g U)
    (hΦU : MapsTo Φ (QH ∩ ball (x : ℂ) δ₀) U) (hΦc : ContinuousOn Φ (QH ∩ ball (x : ℂ) δ₀))
    (hΦp : Tendsto Φ (𝓝[QH] (x : ℂ)) (𝓝 p)) (hpU : p ∉ U) (hδ₀ : 0 < δ₀)
    (hM : ∀ z ∈ QH ∩ ball (x : ℂ) δ₀, ‖g (Φ z)‖ ≤ M) :
    ∃ v : ℝ, Tendsto (fun z => g (Φ z)) (𝓝[QH] (x : ℂ)) (𝓝 (v : ℂ)) := by
  have := IGBlueprint.Lib.N4_5X.nhdsWithin_QH_neBot x
  obtain ⟨v₀, hv₀, -⟩ := cluster hFc hFU hgU hFg hΦU hΦp hpU hδ₀ hM
    (Ultrafilter.of (𝓝[QH] (x : ℂ))) (Ultrafilter.of_le _)
  refine ⟨v₀, (tendsto_iff_ultrafilter _ _ _).2 fun 𝒰 h𝒰 => ?_⟩
  obtain ⟨v, hv, -⟩ := cluster hFc hFU hgU hFg hΦU hΦp hpU hδ₀ hM 𝒰 h𝒰
  have hbtw : ∀ {𝒰₁ 𝒰₂ : Ultrafilter ℂ}, (𝒰₁ : Filter ℂ) ≤ 𝓝[QH] (x : ℂ) →
      (𝒰₂ : Filter ℂ) ≤ 𝓝[QH] (x : ℂ) → ∀ {v₁ v₂ : ℝ},
      Tendsto (fun z => g (Φ z)) 𝒰₁ (𝓝 (v₁ : ℂ)) → Tendsto (fun z => g (Φ z)) 𝒰₂ (𝓝 (v₂ : ℂ)) →
      ∀ t ∈ Ioo v₁ v₂, F t = p := by
    intro 𝒰₁ 𝒰₂ h₁ h₂ v₁ v₂ hv₁ hv₂ t ht
    exact between hFc hFU hgU hFg hgc hΦU hΦc hΦp hpU hδ₀ hM h₁ h₂ hv₁ hv₂ ht
  rcases lt_trichotomy v v₀ with hlt | heq | hgt
  · exact (not_const_on_interval hFc hFd hFi hlt
      (hbtw h𝒰 (Ultrafilter.of_le _) hv hv₀)).elim
  · exact heq ▸ hv
  · exact (not_const_on_interval hFc hFd hFi hgt
      (hbtw (Ultrafilter.of_le _) h𝒰 hv₀ hv)).elim

end Cluster

end IGBlueprint.Lib.N4_5ZB
