import IGBlueprint.Lib.N79_1CmnDefs
import IGBlueprint.Lib.N11_1FinMax

/-!
# Node 79.1, `CutMean`: the two charts of a marked cut, and the maximum principle between its edges
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.AnnularCut IGBlueprint.QMarkov
open IGBlueprint.Lib.N79_2 IGBlueprint.Lib.N21_3 QLines
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1Cmn

variable {J : AnnularCut}

theorem tipRead (hJ : J.marked) : TipRead J := by
  obtain ⟨e, h1, h2, h3⟩ := hJ.2.2.2.2.2.2.2.1
  exact ⟨e, h1, h2, h3⟩

theorem ray_spec (hJ : J.marked) : (refRay J).generated ∧ J.stub = (refRay J).prefixTo J.time :=
  let h := Classical.epsilon_spec (tipRead hJ)
  ⟨h.1, h.2.1⟩

/-- the physical point over a point of the strip -/
def phys (J : AnnularCut) : ℂ → ℂ := logMap J.modulus J.map

theorem window_pre (hJ : J.marked) : points J.window = pt ⁻¹' (J.outer.region ∩ (refRay J).domain J.time) := by
  obtain ⟨hf, -, -, -, hreg, hO, -⟩ := cut_data hJ (ray_spec hJ).1 (ray_spec hJ).2
  have hdom : IsOpen ((refRay J).domain J.time) := hf.1.1.2.1.1
  show interior (pt ⁻¹' J.region) = _
  rw [hreg]
  exact ((hO.inter hdom).preimage OnePoint.continuous_coe).interior_eq

theorem phys_props (hJ : J.marked) : DifferentiableOn ℂ (phys J) (strip J.modulus) ∧
    (∀ w ∈ strip J.modulus, pt (phys J w) = J.logPoint w) ∧ phys J '' strip J.modulus = points J.window := by
  obtain ⟨-, hF, -, -, -, -, -, hpole, -⟩ := cut_data hJ (ray_spec hJ).1 (ray_spec hJ).2
  obtain ⟨h1, h2, -, -, h5⟩ := logMap_props hF fun h => hpole h.1
  exact ⟨h1, fun w hw => h2 w hw, h5.trans (window_pre hJ).symm⟩

/-- Every point of the window is seen in one turn of the strip. -/
theorem phys_turn (hJ : J.marked) {z : ℂ} (hz : z ∈ points J.window) :
    ∃ w ∈ strip J.modulus, w.im ∈ Icc 0 (2 * π) ∧ phys J w = z := by
  rw [← (phys_props hJ).2.2] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  set n : ℤ := ⌊w.im / (2 * π)⌋ with hn
  have hre : (w + ((-n : ℤ) * (2 * π) : ℝ) * Complex.I).re = w.re := by simp
  refine ⟨w + ((-n : ℤ) * (2 * π) : ℝ) * Complex.I, ?_, ?_, ?_⟩
  · show (w + ((-n : ℤ) * (2 * π) : ℝ) * Complex.I).re ∈ Ioo 0 J.modulus
    rw [hre]; exact hw
  · have h1 := Int.floor_le (w.im / (2 * π))
    have h2 := Int.lt_floor_add_one (w.im / (2 * π))
    rw [le_div_iff₀ Real.two_pi_pos] at h1
    rw [div_lt_iff₀ Real.two_pi_pos] at h2
    have e : (w + ((-n : ℤ) * (2 * π) : ℝ) * Complex.I).im = w.im - n * (2 * π) := by simp; ring
    rw [e]
    exact ⟨by linarith, by linarith⟩
  · unfold phys logMap
    have e1 : w + ((-n : ℤ) * (2 * π) : ℝ) * Complex.I - (J.modulus : ℂ) =
        (w - J.modulus) + (-n : ℤ) * (2 * π * Complex.I) := by push_cast; ring
    rw [e1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem in_phys (hJ : J.marked) {w : ℂ} (hw : w ∈ strip J.modulus) : inChart J (phys J w) = stubMap J w := by
  show value ((refRay J).j J.time (pt (phys J w))) = value ((refRay J).j J.time (J.logPoint w))
  rw [(phys_props hJ).2.1 w hw]

/-- **The inner chart.** -/
theorem chart_in (hJ : J.marked) : Chart J.window (inChart J) := by
  obtain ⟨hf, -⟩ := cut_data hJ (ray_spec hJ).1 (ray_spec hJ).2
  have hsub : points J.window ⊆ (refRay J).exterior J.time := fun z hz => by
    rw [window_pre hJ] at hz
    exact hz.2
  refine ⟨cut_window_admissible hJ, (differentiableOn_jCoord hf).mono hsub, fun a ha b hb h => ?_,
    fun z hz => (jCoord_mem hf (hsub hz)).1, ?_⟩
  · have h1 := chart_jCoord hf (hsub ha)
    have h2 := chart_jCoord hf (hsub hb)
    have h' : (refRay J).jCoord J.time a = (refRay J).jCoord J.time b := h
    rw [← h1, ← h2, h']
  · obtain ⟨-, -, -, -, -, ⟨r0, hr0, h⟩, -⟩ := ref_strip hJ (tipRead hJ)
    refine ⟨max r0 (1 / 2), lt_max_of_lt_right (by norm_num), max_lt hr0 (by norm_num), fun ζ hζ => ?_⟩
    obtain ⟨w, hw, e⟩ := h ζ ((le_max_left _ _).trans_lt hζ.1) hζ.2
    exact ⟨phys J w, (phys_props hJ).2.2 ▸ mem_image_of_mem _ hw, (in_phys hJ hw).trans e⟩

/-- **The outer chart.** -/
theorem chart_out (hJ : J.marked) : Chart J.window (outChart J.outer) := by
  obtain ⟨-, -, -, -, hreg, -, -, hpole, hc, -, -⟩ := cut_data hJ (ray_spec hJ).1 (ray_spec hJ).2
  have hc' : Extended J.outer.diskChart (pt '' Metric.ball (0 : ℂ) 1) J.outer.region := hc
  obtain ⟨-, hpt, hφd, hφi⟩ := plane_chart Metric.isOpen_ball hc' hpole
  set φ : ℂ → ℂ := localCoord J.outer.diskChart with hφ
  have hinv : ∀ b ∈ Metric.ball (0 : ℂ) 1, outChart J.outer (φ b) = b := by
    intro b hb
    have hex : ∃ x, x ∈ disc ∧ J.outer.diskChart x = pt (φ b) := ⟨pt b, ⟨b, hb, rfl⟩, (hpt b hb).symm⟩
    obtain ⟨h1, h2⟩ := Classical.epsilon_spec hex
    have h3 : Classical.epsilon (fun x => x ∈ disc ∧ J.outer.diskChart x = pt (φ b)) = pt b :=
      hc.1.2.2.1.injOn h1 ⟨b, hb, rfl⟩ (h2.trans (hpt b hb))
    show value (Classical.epsilon fun x => x ∈ disc ∧ J.outer.diskChart x = pt (φ b)) = b
    rw [h3]; rfl
  have hreach : ∀ z : ℂ, pt z ∈ J.outer.region → ∃ b ∈ Metric.ball (0 : ℂ) 1, φ b = z := by
    intro z hz
    obtain ⟨x, ⟨b, hb, rfl⟩, hbz⟩ := hc'.1.2.2.1.surjOn hz
    exact ⟨b, hb, OnePoint.coe_injective ((hpt b hb).trans hbz)⟩
  have hwin : ∀ z ∈ points J.window, pt z ∈ J.outer.region := fun z hz => by
    rw [window_pre hJ] at hz; exact hz.1
  have hopen : IsOpen (φ '' Metric.ball (0 : ℂ) 1) :=
    QuantumZipper.CA.isOpen_image_of_injOn' Metric.isOpen_ball hφd hφi
  have hdiff : DifferentiableOn ℂ (outChart J.outer) (φ '' Metric.ball (0 : ℂ) 1) := by
    have h : DifferentiableOn ℂ (Function.invFunOn φ (Metric.ball 0 1)) (φ '' Metric.ball (0 : ℂ) 1) := by
      rintro _ ⟨b, hb, rfl⟩
      exact (QuantumZipper.CA.Koebe.hasDerivAt_invFunOn_of_injOn Metric.isOpen_ball hφd hφi
        hb).differentiableAt.differentiableWithinAt
    refine h.congr ?_
    rintro _ ⟨b, hb, rfl⟩
    rw [hinv b hb]
    exact (hφi.leftInvOn_invFunOn hb).symm
  refine ⟨cut_window_admissible hJ, hdiff.mono fun z hz => ?_, fun a ha b hb h => ?_, fun z hz => ?_, ?_⟩
  · obtain ⟨b, hb, e⟩ := hreach z (hwin z hz)
    exact ⟨b, hb, e⟩
  · obtain ⟨a', ha', rfl⟩ := hreach a (hwin a ha)
    obtain ⟨b', hb', rfl⟩ := hreach b (hwin b hb)
    rw [hinv a' ha', hinv b' hb'] at h
    rw [h]
  · obtain ⟨b, hb, rfl⟩ := hreach z (hwin z hz)
    rw [hinv b hb]; exact hb
  · -- the fill is compact in the outer region
    have he : Topology.IsEmbedding (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe.isEmbedding
    have hfp : ∀ x ∈ J.fill, ∃ z : ℂ, pt z = x := fun x hx => by
      have h1 : x ≠ pole := fun h => hpole (h ▸ hJ.2.1 hx)
      exact ⟨value x, pt_value h1⟩
    have hK : IsCompact (pt ⁻¹' J.fill) := by
      refine he.isCompact_iff.2 ?_
      rw [image_preimage_eq_of_subset fun x hx => ?_]
      · exact hJ.2.2.1
      · obtain ⟨z, hz⟩ := hfp x hx; exact ⟨z, hz⟩
    have hKs : pt ⁻¹' J.fill ⊆ φ '' Metric.ball (0 : ℂ) 1 := fun z hz => by
      obtain ⟨b, hb, e⟩ := hreach z (hJ.2.1 hz)
      exact ⟨b, hb, e⟩
    have hC : IsCompact (outChart J.outer '' (pt ⁻¹' J.fill)) :=
      hK.image_of_continuousOn (hdiff.continuousOn.mono hKs)
    have hC1 : outChart J.outer '' (pt ⁻¹' J.fill) ⊆ Metric.ball (0 : ℂ) 1 := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨b, hb, rfl⟩ := hKs hz
      rw [hinv b hb]; exact hb
    obtain ⟨r, hr0, hr1, hr⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ x ∈ outChart J.outer '' (pt ⁻¹' J.fill), ‖x‖ ≤ r := by
      rcases (outChart J.outer '' (pt ⁻¹' J.fill)).eq_empty_or_nonempty with h0 | h0
      · exact ⟨1 / 2, by norm_num, by norm_num, fun x hx => by rw [h0] at hx; exact hx.elim⟩
      · obtain ⟨x, hx, hm⟩ := hC.exists_isMaxOn h0 continuous_norm.continuousOn
        exact ⟨max ‖x‖ (1 / 2), lt_max_of_lt_right (by norm_num),
          max_lt (mem_ball_zero_iff.1 (hC1 hx)) (by norm_num), fun y hy => (hm hy).trans (le_max_left _ _)⟩
    refine ⟨r, hr0, hr1, fun ζ hζ => ?_⟩
    have hζb : ζ ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hζ.2
    refine ⟨φ ζ, ?_, hinv ζ hζb⟩
    have h1 : pt (φ ζ) ∈ J.region := by
      refine ⟨?_, fun h => ?_⟩
      · rw [hpt ζ hζb]; exact hc.1.2.2.1.mapsTo ⟨ζ, hζb, rfl⟩
      · have h2 := hr _ (mem_image_of_mem (outChart J.outer) (show φ ζ ∈ pt ⁻¹' J.fill from h))
        rw [hinv ζ hζb] at h2
        exact absurd hζ.1 (not_lt.2 h2)
    rw [window_pre hJ, mem_preimage, ← hreg]
    exact h1

end IGBlueprint.Lib.N79_1Cmn
