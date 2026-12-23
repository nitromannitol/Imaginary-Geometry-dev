import IGBlueprint.Lib.N79_1PosStaEnd

/-!
# Step 1a of 79.1: `StartStep`, the assembly

For each rational half disc the line of the edge and the path of the band agree, almost surely, up to a small crosscut around the mark.
So a line of the strip, which begins along the line of the edge, begins along the path of the band.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1PosSta

open IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.Lib.N6_3Nest (semiNest)
open IGBlueprint.Lib.N79_1Pos (TubeStep FieldStep StartStep Codes Further bandWin stripRead mark mouth goal)
open IGBlueprint.Lib.N79_1Edge (halfBall)

variable {I : AnnularCut} {p : PairParameters} {m : Bool → ℝ} {η : ℝ} {j : Bool} {T : N79_1Pos.Tube}

/-- **One half disc.** The path of the band and the line of the edge agree up to a crosscut off the mark. -/
theorem one_disc (hTu : TubeStep) (hFi : FieldStep) (hp : p.good) (hI : I.marked) (hse : I.separated) (hma : I.outer.matched p)
    (hη : 0 < η) (hR : N80_3Fin.RibbonFits I m η) (hT : T.fits p I m η j) {F : Fld (bandWin I m η j) → Curve} (hF : Codes p I m η j T F)
    {c ε : ℝ} (hε : 0 < ε) (hε' : 2 * ε < min π I.modulus) (hy : |mark I j - c| < ε) (hW : (edgeWord p I j c ε (mark I j)).ready) :
    ∃ K : Set Sph, IsClosed K ∧ pt (mark I j * Complex.I) ∉ K ∧ ∀ᵐ h ∂I.gaussian p,
      (F (stripRead p I j (bandWin I m η j) h)).run 0 = pt (mark I j * Complex.I) ∧
      (I.edgeLine p j c ε (mark I j) h).Simple ∧ (I.edgeLine p j c ε (mark I j) h).run 0 = pt (mark I j * Complex.I) ∧
      (F (stripRead p I j (bandWin I m η j) h)).through K = (I.edgeLine p j c ε (mark I j) h).through K := by
  have hM : 0 < I.modulus := hI.2.2.2.1
  have hq : 0 < 1 + |m j| := by positivity
  set s₀ := min (I.modulus / 8) (η * I.modulus / (8 * (1 + |m j|))) with hs₀
  have p0 : 0 < s₀ := lt_min (by positivity) (by positivity)
  have small : ∀ s : ℝ, 0 < s → s ≤ s₀ → ∀ z : ℂ, ‖z‖ ≤ 4 → 0 ≤ z.im → spin s (mark I j) z ∈ mouth I m j η := fun s h0 h1 z hz hz0 => by
    have h2 := h1.trans (min_le_left _ _)
    have h3 := (le_div_iff₀ (by positivity)).1 (h1.trans (min_le_right _ _))
    have h4 : 0 < η * I.modulus := mul_pos hη hM
    exact spin_near h0 (by linarith) (by linarith) hz hz0
  have hst : I.start j = pt (mark I j * Complex.I) := by cases j <;> rfl
  have hc := hT.1
  rw [hst] at hc
  have hreal : ∀ (s x : ℝ), (spin s (mark I j) x).re = 0 := fun s x => by rw [spin_re, Complex.ofReal_im, mul_zero]
  obtain ⟨G₀, hG₀⟩ := exists_flat hc p0 (fun w hw => hw.1.1)
    (fun z hz => band_mono (by linarith) hM (half_mouth hz p0 (small s₀ p0 le_rfl)))
    (fun x _ h => by have h1 := h.1.1; rw [hreal] at h1; exact lt_irrefl _ h1)
    (fun x _ h => by
      have h1 := congrArg Complex.re (OnePoint.coe_injective h)
      rw [hreal] at h1
      simp at h1
      exact hM.ne' h1)
  obtain ⟨s, hs, hs1, hs2, G, hG, m1, m2, m3⟩ := exists_scale hp hT hy p0 (show 0 < (ε - |mark I j - c|) / 4 by linarith) hG₀
  obtain ⟨α, a1, a2, a3, a4, R, hRm, r1, r2⟩ := two_launches hp.1.1 hW hT.2.2.2.1 hs hG m1 m2 m3
  have hin := small s hs hs2
  have hD : ∀ z : ℂ, ‖z‖ ≤ 3 → 0 ≤ z.im → ‖(s : ℂ) * z + ((-mark I j : ℝ) : ℂ) + c‖ < ε := fun z hz _ => by
    have e : (s : ℂ) * z + ((-mark I j : ℝ) : ℂ) + c = s * z - ((mark I j - c : ℝ) : ℂ) := by push_cast; ring
    have h1 : ‖(s : ℂ) * z‖ ≤ s * 3 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]; exact mul_le_mul_of_nonneg_left hz hs.le
    have h2 : ‖((mark I j - c : ℝ) : ℂ)‖ = |mark I j - c| := Complex.norm_real _
    rw [e]
    have h3 := norm_sub_le ((s : ℂ) * z) ((mark I j - c : ℝ) : ℂ)
    rw [h2] at h3
    linarith
  have hD2 : ∀ z ∈ halfDisk 2, (s : ℂ) * z + ((-mark I j : ℝ) : ℂ) ∈ points (halfBall (-c) ε) := fun z hz => by
    refine mem_half.2 ⟨?_, ?_⟩
    · have h1 := hD z (by have := mem_ball_zero_iff.1 hz.2; linarith) (show 0 < z.im from hz.1).le
      rwa [Complex.ofReal_neg c, sub_neg_eq_add]
    · rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]; exact mul_pos hs hz.1
  have hin2 : ∀ z ∈ halfDisk 2, spin s (mark I j) z ∈ N79_1Pos.band I m j (3 / 2 * η) := fun z hz =>
    band_mono (by linarith) hM (half_mouth ⟨hz.1, ball_subset_ball (by norm_num) hz.2⟩ hs hin)
  refine ⟨place s (mark I j) '' Arc, closed_image (aff_cont (scale_ne hs) _), ?_, ?_⟩
  · have h := image_notMem (aff_inj (scale_ne hs) (mark I j * Complex.I))
    have e : aff (-Complex.I * s) (mark I j * Complex.I) (pt 0) = pt (mark I j * Complex.I) := by
      rw [aff_pt, mul_zero, zero_add]
    rwa [e] at h
  filter_upwards [chord_side hTu hFi hp hI hse hma hη hR hT hF hs hG hin a1 a2 a4 hRm r2,
    edge_side hp hI hε hε' hs hy hW a3 hD hRm r1] with h h1 h2
  refine ⟨h1.1, h2.1, h2.2.1, ?_⟩
  rw [h1.2, h2.2.2, strip_field hI hη hR hs hε hε' hin2 hD2 h]

/-- **`StartStep`**, from the parts `TubeStep` and `FieldStep`. -/
theorem startStep (hTu : TubeStep) (hFi : FieldStep) : StartStep := by
  intro p I m η hp hI hse hma hη hR j T hT F hF
  have key : ∀ᵐ h ∂I.gaussian p, ∀ c ε : ℚ, 0 < (ε : ℝ) → 2 * (ε : ℝ) < min π I.modulus → |mark I j - c| < ε →
      (edgeWord p I j c ε (mark I j)).ready → ∃ K : Set Sph, IsClosed K ∧ pt (mark I j * Complex.I) ∉ K ∧
        (F (stripRead p I j (bandWin I m η j) h)).run 0 = pt (mark I j * Complex.I) ∧
        (I.edgeLine p j c ε (mark I j) h).Simple ∧ (I.edgeLine p j c ε (mark I j) h).run 0 = pt (mark I j * Complex.I) ∧
        (F (stripRead p I j (bandWin I m η j) h)).through K = (I.edgeLine p j c ε (mark I j) h).through K := by
    rw [ae_all_iff]; intro c
    rw [ae_all_iff]; intro ε
    by_cases h1 : 0 < (ε : ℝ) ∧ 2 * (ε : ℝ) < min π I.modulus ∧ |mark I j - c| < ε ∧ (edgeWord p I j c ε (mark I j)).ready
    · obtain ⟨K, k1, k2, k3⟩ := one_disc hTu hFi hp hI hse hma hη hR hT hF h1.1 h1.2.1 h1.2.2.1 h1.2.2.2
      filter_upwards [k3] with h k4 _ _ _ _ using ⟨K, k1, k2, k4⟩
    · exact Eventually.of_forall fun h a b c d => absurd ⟨a, b, c, d⟩ h1
  filter_upwards [key] with h hh A hA
  obtain ⟨hAs, hA0, -, -, hfo⟩ := hA
  have hst : I.start j = pt (mark I j * Complex.I) := by cases j <;> rfl
  have hA0' : A.run 0 = pt (mark I j * Complex.I) := hA0.trans hst
  obtain ⟨c, ε, y, a, b, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hfo.2 0 ⟨le_rfl, one_pos⟩ (by
    rw [hA0']; exact ⟨_, by simp, rfl⟩)
  rcases h4 with ⟨-, rfl, rfl⟩ | ⟨h4, h4', -⟩
  · obtain ⟨K, k1, k2, k3, k4, k5, k6⟩ := hh c ε (by exact_mod_cast h1) h2 h3 h5
    exact further k1 hAs k4 k6 (by rw [k3]; exact k2) (by rw [k5]; exact k2) (hA0'.trans k5.symm) ⟨h6, h7.le⟩ h8
  · exact absurd (h4.trans h4') (lt_irrefl _)

end IGBlueprint.Lib.N79_1PosSta

#print axioms IGBlueprint.Lib.N79_1PosSta.startStep
