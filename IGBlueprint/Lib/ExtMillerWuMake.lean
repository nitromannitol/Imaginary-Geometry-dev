import IGBlueprint.Lib.ExtMillerWuZero
import IGBlueprint.Lib.ExtMillerWuDimS
import InteractingSLE.Spec.ZhanGT4.A1DualComap
import InteractingSLE.Stochastic.Bessel.Existence

/-!
# Miller–Wu, boundary dimension: the process of a one-force evolution

A driver whose gap to the force point is a Bessel path of a Brownian motion is, off a null set, one
of the processes `Sys`; the dimension bounds are transported to it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE InteractingSLE.MartChar.RealFlow
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

/-- A Bessel path and its driver give the path data of a one-force process. -/
theorem pth_of_bessel {κ ρ : ℝ} (hρ : -2 < ρ) {b T : ℝ≥0 → ℝ} (hb : Continuous b) (hb0 : b 0 = 0)
    (h : Bessel.IsBesselPath (ρ + 2) 0 (fun t => -(√κ * b t)) T) :
    Pth (fun s => 2 / (ρ + 2) * (T s.toNNReal + √κ * b s.toNNReal) - T s.toNNReal)
      (fun s => T s.toNNReal) (fun s => 2 / (ρ + 2) * (T s.toNNReal + √κ * b s.toNNReal)) := by
  obtain ⟨hc, hnn, hnull, hint, heq⟩ := h
  have h2 : (0 : ℝ) < ρ + 2 := by linarith
  have hTc : Continuous fun s : ℝ => T s.toNNReal := hc.comp continuous_real_toNNReal
  have hbc : Continuous fun s : ℝ => b s.toNNReal := hb.comp continuous_real_toNNReal
  have hi : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable (fun u => 2 / T u.toNNReal) volume 0 s := by
    intro s hs
    have := (hint s.toNNReal).const_mul 2
    rw [Real.coe_toNNReal s hs] at this
    exact this.congr fun u _ => by simp only [div_eq_mul_inv]
  have hz : 0 = T 0 := by
    have h0 := heq 0
    simpa [hb0] using h0.symm
  refine ⟨((continuous_const.mul (hTc.add (continuous_const.mul hbc))).sub hTc), hTc,
    fun s => hnn _, ?_, fun s _ => rfl, fun s hs => ?_, hi, hnull⟩
  · show T (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero]; exact hz.symm
  · have h1 := heq s.toNNReal
    rw [Real.coe_toNNReal s hs] at h1
    have h3 : ∫ u in (0 : ℝ)..s, (ρ + 2) / T u.toNNReal =
        (ρ + 2) / 2 * ∫ u in (0 : ℝ)..s, 2 / T u.toNNReal := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1
      funext u
      ring
    rw [h3] at h1
    rw [h1]
    field_simp
    ring

/-- **The dimension for a driver whose gap to its force point is a Bessel path.** -/
theorem ae_dim_of_bessel {κ ρ : ℝ} (hκ : 0 < κ) (hρ : -2 < ρ) (hn : 0 < ρ + 4 - κ / 2)
    (hn2 : ρ + 4 - κ / 2 < 2) (hα1 : al κ ρ ≤ 1) {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B W U : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hU : ∀ᵐ ω ∂P, Bessel.IsBesselPath (ρ + 2) 0 (fun t => -(√κ * B t ω)) (fun t => U t ω))
    (hW : ∀ᵐ ω ∂P, ∀ t, W t ω = 2 / (ρ + 2) * (U t ω + √κ * B t ω) - U t ω)
    (hfin : ∀ᵐ ω ∂P, ∀ x : ℝ, 0 < x → ∃ t : ℝ≥0, ¬ Alive (fun s : ℝ => W s.toNNReal ω) x t)
    (hgerm : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t →
      ∃ x : ℝ, 0 < x ∧ ¬ Alive (fun s : ℝ => W s.toNNReal ω) x t) :
    ∀ᵐ ω ∂P, ∀ A : Set ℝ, (∀ a b : ℝ, 0 < a → IsCompact (A ∩ Icc a b)) →
      (∀ x y : ℝ, 0 < x → x < y → (∃ s : ℝ≥0, Alive (fun s : ℝ => W s.toNNReal ω) y s ∧
        ¬ Alive (fun s : ℝ => W s.toNNReal ω) x s) → (A ∩ Icc x y).Nonempty) →
      (∀ a ∈ A, ∀ x y : ℝ, 0 < x → x < a → a < y →
        ∃ s : ℝ≥0, Alive (fun s : ℝ => W s.toNNReal ω) y s ∧
          ¬ Alive (fun s : ℝ => W s.toNNReal ω) x s) →
      dimH (A ∩ Ioi 0) = ENNReal.ofReal (1 - al κ ρ) := by
  have h2 : (0 : ℝ) < ρ + 2 := by linarith
  have hsκ : 0 < √κ := Real.sqrt_pos.2 hκ
  obtain ⟨b, hbm, hbc, hb0, hbB, hbe⟩ := QuantumZipper.RS.exists_good_version0 hB
  have hc : 0 < (ρ + 2) / κ := div_pos h2 hκ
  set T : ℝ≥0 → Ω → ℝ := fun t ω => √κ * Bessel.besselProc ((ρ + 2) / κ) 0 (fun t ω => -b t ω) t ω
    with hT
  set V : ℝ≥0 → Ω → ℝ := fun t ω => 2 / (ρ + 2) * (T t ω + √κ * b t ω) with hV
  have hTb : ∀ᵐ ω ∂P, Bessel.IsBesselPath (ρ + 2) 0 (fun t => -(√κ * b t ω)) (fun t => T t ω) := by
    filter_upwards [Bessel.ae_isBesselPath hbB.toIsPreBrownianReal.neg (fun ω => (hbc ω).neg)
      (fun r => (hbm r).neg) hc le_rfl] with ω h
    have h' := h.const_mul hsκ
    rw [Real.sq_sqrt hκ.le, mul_div_cancel₀ _ hκ.ne', mul_zero] at h'
    have e : (fun t => √κ * (-b) t ω) = fun t => -(√κ * b t ω) := by
      funext t; simp
    rw [e] at h'
    exact h'
  have hTU : ∀ᵐ ω ∂P, ∀ t, W t ω = V t ω - T t ω := by
    filter_upwards [hTb, hU, hbe, hW] with ω h1 h3 h4 h5 t
    have h6 : (fun t => -(√κ * b t ω)) = fun t => -(√κ * B t ω) := by
      funext t; rw [h4 t]
    rw [h6] at h1
    have h7 := congrFun (h1.eq h2 h3) t
    rw [h5 t, hV]
    simp only
    rw [h7, h4 t]
  obtain ⟨G', hG'0, hG'm, hG'⟩ : ∃ N : Set Ω, {ω | ¬ (Bessel.IsBesselPath (ρ + 2) 0
      (fun t => -(√κ * b t ω)) (fun t => T t ω) ∧ ∀ t, W t ω = V t ω - T t ω)} ⊆ N ∧
      MeasurableSet N ∧ P N = 0 := by
    have := ae_iff.1 (hTb.and hTU)
    exact ⟨toMeasurable P _, subset_toMeasurable _ _, measurableSet_toMeasurable _ _, by
      rw [measure_toMeasurable]; exact this⟩
  set G : Set Ω := G'ᶜ
  have hGm : MeasurableSet G := hG'm.compl
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := measure_eq_zero_iff_ae_notMem.1 hG'
  have hGg : ∀ ω ∈ G, Bessel.IsBesselPath (ρ + 2) 0
      (fun t => -(√κ * b t ω)) (fun t => T t ω) ∧ ∀ t, W t ω = V t ω - T t ω := by
    intro ω hω
    by_contra h
    exact hω (hG'0 h)
  have hmp := Sec2.T24Bridge.measurePreserving_conull_subtype hGm hGae
  have hprob : IsProbabilityMeasure (P.comap ((↑) : G → Ω)) := by
    refine ⟨?_⟩
    have := hmp.measure_preimage (s := univ) nullMeasurableSet_univ
    rw [preimage_univ] at this
    exact this.trans measure_univ
  set 𝓕 := Bessel.natFilt hbm
  have hF := OneForce.isFilteredBrownianReal_natFilt hbB hbm
  have hTa : ∀ t, Measurable[𝓕 t] (T t) := fun t =>
    (Bessel.besselProc_measurable 𝓕 (fun t => (Bessel.natFilt_adapted hbm t).neg)
      (fun ω => (hbc ω).neg) hc t).const_mul _
  have hS : Sys κ ρ (P.comap ((↑) : G → Ω))
      (Sec2.T24Bridge.pullbackFiltration 𝓕 ((↑) : G → Ω) measurable_subtype_coe)
      (fun t g => b t g) (fun t g => T t g) (fun t g => V t g) := by
    refine ⟨hκ, hρ, ?_, fun g => hbc g, fun t => ?_, fun g => ?_, fun t g => ?_⟩
    · exact ZhanGT4.A1Dual.isFilteredBrownianReal_comap measurable_subtype_coe hmp.map_eq hF
    · exact @Measurable.comp _ _ _ ((𝓕 t).comap _) (𝓕 t) _ _ _ (hTa t) (comap_measurable _)
    · exact pth_of_bessel hρ (hbc g) (hb0 g) (hGg g g.2).1
    · simp only [hV]
      field_simp
      ring
  have hdr : ∀ g : G, dr (fun t (g : G) => T t g) (fun t g => V t g) g =
      fun s : ℝ => W s.toNNReal g := fun g => by
    funext s
    exact ((hGg g g.2).2 _).symm
  have hge := hS.ae_dim_ge hn hn2
    (by
      filter_upwards [hmp.quasiMeasurePreserving.ae hfin] with g hg
      rw [hdr]; exact hg)
    (by
      filter_upwards [hmp.quasiMeasurePreserving.ae hgerm] with g hg
      rw [hdr]; exact hg)
    (fun E hE => zero_one_subtype
      (fun E hE => natFilt_zero_one hbB.toIsPreBrownianReal hbm hbc hb0 hE) hGm hGae E hE)
  have hle := hS.ae_dim_le hn hα1
  rw [← hmp.map_eq, (MeasurableEmbedding.subtype_coe hGm).ae_map_iff]
  filter_upwards [hge, hle] with g h1 h3 A hA hA1 hA2
  refine le_antisymm (h3 A fun a ha x y hx hxa hay => ?_) (h1 A hA fun x y hx hxy h => ?_)
  · have := hA2 a ha x y hx hxa hay
    rw [← hdr g] at this
    exact this
  · refine hA1 x y hx hxy ?_
    rw [← hdr g]
    exact h

end IGBlueprint.Lib.ExtMillerWu
