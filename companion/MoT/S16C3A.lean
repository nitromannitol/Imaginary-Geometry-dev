import MoT.S16C3AI
import MoT.S16C2

/-!
# Piece 16.C3a: equal lengths on the two shores

The slit cone is the cone field with the first ray of the pair of 16.C2. `shores_ae`: at almost every sample of the field and the pair, one list of
the pieces has equal shores. 16.C3c with `u = 0`: all lists have the same lengths. `null_multiple`: then the times at multiply visited points have
no length. Parts: `S16C3AA` to `S16C3AI`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set IGBlueprint MoT.Anc MoT.Sk16
open scoped ENNReal

namespace MoT.S16C3A

/-- The lengths of the shores do not depend on the list. -/
theorem list_free {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) :
    ∀ᵐ q ∂coneSlit γ W, ∀ d d', IsSlitCut γ q d → IsSlitCut γ q d' → ∀ s, shoreLen γ d' s = shoreLen γ d s := by
  filter_upwards [S16C3B.weyl hγ hW] with q hq d d' hd hd' s
  have h := (hq (fun _ => 0) continuousOn_const (locallyIntegrable_const 0)).2 d d' hd
    (by rw [Lib.N25_2.regular_zero, add_zero]; exact hd') s
  rw [h]
  simp only [mul_zero, Real.exp_zero, ENNReal.ofReal_one]
  exact withDensity_one

/-- **16.C3a.** For almost every slit cone and every list `d` of its pieces: the lengths of the two shores of the slit, read on the time line of
the curve, are the same measure, and the times at points which the curve visits more than once have length zero. -/
theorem shores {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) :
    ∀ᵐ q ∂coneSlit γ W, ∀ d, IsSlitCut γ q d →
      shoreLen γ d .left = shoreLen γ d .right ∧ ∀ s, shoreLen γ d s (multipleTimes (q.2 0)) = 0 := by
  obtain ⟨M, hM, h1, h2, ho, c1, c2⟩ := S16C2.pair_of_rays hγ hW
  have := outLaw_prob hγ hW
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have : StandardBorelSpace Curve := Lib.N56_3Fin.borel_curve
  have hs := slit_map (γ := γ) (W := W) measurable_fst h1
  have h3 := S16C3B.ae_map_exists hs.1 (shores_ae hγ hW h1 h2 ho c1 c2)
  rw [hs.2] at h3
  filter_upwards [h3, list_free hγ hW, S16C4.incidences hγ hW] with q hq hl hg d hd
  obtain ⟨y, ⟨d₀, hd₀, he⟩, rfl⟩ := hq
  have h4 : shoreLen γ d .left = shoreLen γ d .right := by rw [hl d₀ d hd₀ hd, hl d₀ d hd₀ hd, he]
  exact ⟨h4, null_multiple hd (hg d hd) h4⟩

end MoT.S16C3A
