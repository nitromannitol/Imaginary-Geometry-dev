import IGBlueprint.Lib.N79_1FomCon
import IGBlueprint.Lib.N79_1FopExt
import IGBlueprint.Lib.N21_1DiskIntegrand
import IGBlueprint.Lib.GapFatou

/-!
# Node 79.1, `PathMoveStep`: one path

`Good`: what one path of the word with the mark `w` has almost surely. While the tip is off the closed disc, the Poisson readings of the layer tend to the
difference of the drifts of the two marks (`tendsto_reading`); the energy of this difference is at most the energy of the layer (`energy_le`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fop

open IGBlueprint IGBlueprint.Lib.N79_1F IGBlueprint.Lib.N79_1Fom IGBlueprint.Lib.N21_1Pair

/-- What a path of the word with the mark `w` has almost surely. -/
structure Good (q α β w v : ℝ) (r : Radial) (b : Angle) : Prop where
  sol : r.solves q 0 (forceWord w v α β) b
  life : r.life = ⊤
  start : r.W 0 = v
  gen : ∀ t, diskGenerated r.W t
  tip : Continuous (radialTip r.W)
  ener : ∀ (t : ℝ≥0) (φ : DiskTest),
    ∫⁻ u in Ioc (0 : ℝ) t, ENNReal.ofReal (against (r.poisson u.toNNReal) φ ^ 2) ≤ ENNReal.ofReal (greenCov D φ φ)

variable {q α β w w' v ε : ℝ} {r : Radial} {b : Angle}

theorem energy_of_event {N : ℕ} (hc : Continuous r.W ∧ ∀ i, Continuous (r.V i)) (hg : radialValidityEvent N r) (hl : r.life = ⊤)
    (t : ℝ≥0) (φ : DiskTest) :
    ∫⁻ u in Ioc (0 : ℝ) t, ENNReal.ofReal (against (r.poisson u.toNNReal) φ ^ 2) ≤ ENNReal.ofReal (greenCov D φ φ) := by
  have h := diskIntegrand_bound N (fun _ : Unit => r) (fun _ => hc) φ ()
  refine le_trans ?_ (le_trans (lintegral_mono_set (Ioc_subset_Ioi_self : Ioc (0 : ℝ) t ⊆ Ioi 0)) h)
  refine le_of_eq (setLIntegral_congr_fun measurableSet_Ioc fun u _ => ?_)
  rw [diskIntegrand_eq (X := fun _ : Unit => r) hc.1 hg (by rw [hl]; exact ENNReal.ofReal_lt_top) φ]

theorem gapE : r.gap (forceWord w v α β) (0 : Fin 3) = (fun s => r.V 0 s - r.W s) ∧
    r.gap (forceWord w v α β) (1 : Fin 3) = (fun s => r.V 1 s - r.W s) ∧
    r.gap (forceWord w v α β) (2 : Fin 3) = (fun s => (r.V 2 s + 2 * π) - r.W s) := by
  refine ⟨?_, ?_, ?_⟩ <;> funext s
  · change r.V 0 s + 2 * π * ((0 : ℤ) : ℝ) - r.W s = _
    push_cast; ring
  · change r.V 1 s + 2 * π * ((0 : ℤ) : ℝ) - r.W s = _
    push_cast; ring
  · change r.V 2 s + 2 * π * ((1 : ℤ) : ℝ) - r.W s = _
    push_cast; ring

/-- The gaps of the state at a time are the gaps of the path. -/
theorem cut_gap (t : ℝ≥0) (i : Fin 3) : (r.atCut (forceWord w v α β) t).ordered →
    r.gap (forceWord w v α β) i t ∈ Icc 0 (2 * π) := by
  intro ho
  have := ho.2 (Fin.cast (by simp [Radial.atCut, forceWord]) i)
  fin_cases i <;> exact this

namespace Good

variable (h : Good q α β w v r b)

include h

theorem cW : Continuous r.W := h.sol.1.1

theorem cV (i : ℕ) : Continuous (r.V i) := h.sol.1.2.1 i

theorem at_ (t : ℝ≥0) : (r.atCut (forceWord w v α β) t).ordered ∧ ((r.atCut (forceWord w v α β) t).killed ↔ (t : ℝ≥0∞) = r.life) ∧
    (∀ i, noCollisionTime (r.gap (forceWord w v α β) i) t ∧
      r.V i.val t = (forceWord w v α β).v i + cotInt (r.gap (forceWord w v α β) i) t) ∧
    r.W t = (forceWord w v α β).w + Real.sqrt q * b t + q * 0 * t -
      (∑ i : (forceWord w v α β).Idx, (forceWord w v α β).ρ i * cotInt (r.gap (forceWord w v α β) i) t) / 2 :=
  h.sol.2 t (by rw [h.life]; exact le_top)

theorem flow1 (T : ℝ≥0) : Flow r.W (r.V 1) w T := by
  refine ⟨h.cV 1, fun t _ => ?_⟩
  obtain ⟨ho, -, hf, -⟩ := h.at_ t
  have h1 := cut_gap t 1 ho
  have h2 := hf (1 : Fin 3)
  rw [gapE.2.1] at h1 h2
  exact ⟨h1, h2.1, h2.2⟩

theorem flow0 (T : ℝ≥0) : Flow r.W (r.V 0) v T := by
  refine ⟨h.cV 0, fun t _ => ?_⟩
  obtain ⟨ho, -, hf, -⟩ := h.at_ t
  have h1 := cut_gap t 0 ho
  have h2 := hf (0 : Fin 3)
  rw [gapE.1] at h1 h2
  exact ⟨h1, h2.1, h2.2⟩

theorem flow2 (T : ℝ≥0) : Flow r.W (fun t => r.V 2 t + 2 * π) (v + 2 * π) T := by
  refine ⟨(h.cV 2).add continuous_const, fun t _ => ?_⟩
  obtain ⟨ho, -, hf, -⟩ := h.at_ t
  have h1 := cut_gap t 2 ho
  have h2 := hf (2 : Fin 3)
  rw [gapE.2.2] at h1 h2
  refine ⟨h1, h2.1, ?_⟩
  have h3 := h2.2
  change r.V 2 t = v + _ at h3
  change r.V 2 t + 2 * π = v + 2 * π + _
  rw [h3]; ring

theorem driver (t : ℝ≥0) : r.W t = v + Real.sqrt q * b t -
    (α * cotInt (fun s => r.V 0 s - r.W s) t + 2 * cotInt (fun s => r.V 1 s - r.W s) t + β * cotInt (fun s => (r.V 2 s + 2 * π) - r.W s) t) / 2 := by
  have h1 := (h.at_ t).2.2.2
  have h2 : ∑ i : (forceWord w v α β).Idx, (forceWord w v α β).ρ i * cotInt (r.gap (forceWord w v α β) i) t =
      α * cotInt (fun s => r.V 0 s - r.W s) t + 2 * cotInt (fun s => r.V 1 s - r.W s) t + β * cotInt (fun s => (r.V 2 s + 2 * π) - r.W s) t := by
    refine (Fin.sum_univ_three (fun i : Fin 3 => (forceWord w v α β).ρ i * cotInt (r.gap (forceWord w v α β) i) t)).trans ?_
    rw [gapE.1, gapE.2.1, gapE.2.2]
    rfl
  rw [h2] at h1
  rw [h1]
  change v + _ + _ - _ = _
  ring

end Good

/-- The moved force point exists while the tip is off the closed disc. -/
theorem Good.exists_flow (h : Good q α β w v r b) (h3 : FlowStep) (hw : w - v ∈ Ioo 0 (2 * π)) (hw' : w' - v ∈ Ioo 0 (2 * π))
    (hd : |w' - w| < ε) {T : ℝ≥0} (hT : Off r.W w ε T) :
    ∃ V' : Angle, Flow r.W V' w' T ∧ ∀ t ≤ T, r.V 0 t ≤ V' t ∧ V' t ≤ r.V 2 t + 2 * π := by
  refine h3 r.W (r.V 1) (r.V 0) (fun t => r.V 2 t + 2 * π) w w' ε T h.cW ?_ ?_ hd (fun t _ => h.gen t) hT (h.flow1 T) ?_ ?_
  · rwa [h.start]
  · rwa [h.start]
  · rw [h.start]; exact h.flow0 T
  · rw [h.start]; exact h.flow2 T

/-- **The readings of the layer tend to the difference of the drifts.** -/
theorem Good.tendsto_reading (h : Good q α β w v r b) (h2 : KernelStep) (hw : w - v ∈ Ioo 0 (2 * π)) (hw' : w' - v ∈ Ioo 0 (2 * π))
    (hd : |w' - w| < ε) {T : ℝ≥0} (hT : Off r.W w ε T) {φ : ℕ → DiskTest} (hφ : Layer q w w' ε φ) {V' : Angle} (hV : Flow r.W V' w' T)
    {t : ℝ≥0} (ht : t ≤ T) :
    Tendsto (fun n => against (r.poisson t) (φ n)) atTop
      (𝓝 ((Real.cot ((r.V 1 t - r.W t) / 2) - Real.cot ((V' t - r.W t) / 2)) / Real.sqrt q)) := by
  have hs (n : ℕ) (z : ℂ) (hz : z ∉ ball (cis w) ε) : φ n z = 0 := image_eq_zero_of_notMem_tsupport fun hh => hz (hφ.supp n hh)
  have hsD (n : ℕ) (z : ℂ) (hz : z ∉ D) : φ n z = 0 := image_eq_zero_of_notMem_tsupport fun hh => hz (interior_subset ((φ n).tsupport_subset hh))
  rcases h2 r.W (r.V 1) V' w w' ε T h.cW (by rwa [h.start]) (by rwa [h.start]) hd (fun t _ => h.gen t) hT (h.flow1 T) hV t ht with
    ⟨he, hdis⟩ | ⟨hsub, g, hg, hg', hlim⟩
  · rw [he, sub_self, zero_div]
    refine tendsto_const_nhds.congr fun n => ?_
    unfold against
    refine (integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)).symm
    by_cases hz : z ∈ ball (cis w) ε
    · have h1 : r.poisson t z = 0 := if_neg fun hh => disjoint_left.1 hdis hz hh
      simp [h1]
    · simp [hs n z hz]
  · have hW := (h.cW.comp continuous_real_toNNReal).continuousOn (s := Icc 0 (t : ℝ))
    have hdiff : DifferentiableOn ℂ (fun z => radQ (radialMap r.W t z * cis (-r.W t))) (ball (cis w) ε ∩ D) := by
      intro z hz
      have hz' := hsub hz
      have h1 : DifferentiableAt ℂ (fun z => radialMap r.W t z * cis (-r.W t)) z := (radialMap_deriv_inverse hW hz').differentiableAt.mul_const _
      have h2 : ‖radialMap r.W t z * cis (-r.W t)‖ < 1 := by
        rw [norm_mul, norm_cis, mul_one]
        exact mem_ball_zero_iff.1 (radialMap_mem hz')
      have h3 : 1 - radialMap r.W t z * cis (-r.W t) ≠ 0 := by
        intro h0
        rw [← sub_eq_zero.1 h0, norm_one] at h2
        exact lt_irrefl _ h2
      exact (((differentiableAt_const (1 : ℂ)).add h1).div ((differentiableAt_const (1 : ℂ)).sub h1) h3).differentiableWithinAt
    have h4 := hφ.edge _ g hdiff hlim
    rw [hg, hg'] at h4
    refine h4.congr fun n => ?_
    unfold against
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ ball (cis w) ε ∩ D
    · have h1 : r.poisson t z = (radQ (radialMap r.W t z * cis (-r.W t))).re := if_pos (hsub hz)
      simp only [h1]
    · have h0 : φ n z = 0 := by
        by_cases hz1 : z ∈ ball (cis w) ε
        · exact hsD n z fun hz2 => hz ⟨hz1, hz2⟩
        · exact hs n z hz1
      simp [h0]

end IGBlueprint.Lib.N79_1Fop
