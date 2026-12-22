import IGBlueprint.Lib.N27_4_CoverDefs
import SmallGammaGeodesics.CC.Pullback

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.N27_4CapBoundary
open QuantumZipper.CA.Koebe

theorem cap_inverse {ε : ℝ} (he : 0 < ε) {J : ℂ → ℂ}
    (hd : DifferentiableOn ℂ J (ball 0 (2*ε))) (hi : InjOn J (ball 0 (2*ε)))
    (hu : MapsTo J (halfDisk (2*ε)) H)
    (hr : ∀ z ∈ ball (0 : ℂ) (2*ε), z.im = 0 → (J z).im = 0)
    (hl : ∀ z ∈ ball (0 : ℂ) (2*ε), z.im < 0 → (J z).im < 0)
    {q : ℚ} (hq : 0 < (q : ℝ)) (hs : ball (J 0) (4*(q : ℝ)) ⊆ J '' ball 0 ε) :
    ∃ G, CapInverse J G ε q := by
  have hsub : ball (0:ℂ) ε ⊆ ball 0 (2*ε) := ball_subset_ball (by linarith)
  have hd' := hd.mono hsub
  have hi' := hi.mono hsub
  set L := Function.invFunOn J (ball (0:ℂ) ε) with hL
  have hLinv : ∀ z ∈ ball (0:ℂ) ε, L (J z) = z := fun z hz => hi'.leftInvOn_invFunOn hz
  have hLd : DifferentiableOn ℂ L (J '' ball 0 ε) :=
    SmallGammaGeodesics.CC.differentiableOn_leftInv isOpen_ball hd' hi' hLinv
  have hqc : (q:ℂ) ≠ 0 := by
    intro h
    have : (q:ℝ) = 0 := by exact_mod_cast h
    linarith
  set A : ℂ → ℂ := fun z => (q:ℂ)*z + J 0 with hAdef
  have hAsub : MapsTo A (ball 0 4) (J '' ball 0 ε) := by
    intro z hz
    refine hs ?_
    rw [mem_ball, dist_eq_norm]
    have : A z - J 0 = (q:ℂ)*z := by simp [hAdef]
    rw [this, norm_mul]
    have hn : ‖(q:ℂ)‖ = (q:ℝ) := by
      have : (q:ℂ) = ((q:ℝ):ℂ) := by norm_cast
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
    rw [hn]
    have h4 := mem_ball_zero_iff.1 hz
    have := mul_lt_mul_of_pos_left h4 hq
    linarith
  have hkey : ∀ z ∈ ball (0:ℂ) 4, L (A z) ∈ ball (0:ℂ) ε ∧ J (L (A z)) = A z := by
    intro z hz
    obtain ⟨v, hv, hJv⟩ := hAsub hz
    have : L (A z) = v := by rw [← hJv]; exact hLinv v hv
    rw [this]; exact ⟨hv, hJv⟩
  have hinj : InjOn (L ∘ A) (ball 0 4) := by
    intro z hz w hw h
    have h1 : A z = A w := by
      rw [← (hkey z hz).2, ← (hkey w hw).2]
      exact congrArg J h
    exact mul_left_cancel₀ hqc (add_right_cancel h1)
  have h0 : (J 0).im = 0 := hr 0 (mem_ball_self (by linarith)) (by simp)
  have him : ∀ z ∈ ball (0:ℂ) 4, (J (L (A z))).im = (q:ℝ) * z.im := by
    intro z hz
    rw [(hkey z hz).2]
    have : (q:ℂ) = ((q:ℝ):ℂ) := by norm_cast
    simp only [hAdef]
    rw [Complex.add_im, this, Complex.im_ofReal_mul, h0, add_zero]
  refine ⟨L ∘ A, ?_⟩
  refine ⟨hLd.comp (by fun_prop) hAsub, fun z hz => (hkey z hz).1, fun z hz => (hkey z hz).2,
    ?_, ?_, hinj⟩
  · intro z hz
    have hz4 : z ∈ ball (0:ℂ) 4 := hz.2
    have hz0 : 0 < z.im := hz.1
    have h2 := hsub (hkey z hz4).1
    have h1 := him z hz4
    have hpos : 0 < (q:ℝ) * z.im := mul_pos hq hz0
    change 0 < (L (A z)).im
    rcases lt_trichotomy (L (A z)).im 0 with h | h | h
    · have := hl _ h2 h
      linarith
    · have := hr _ h2 h
      linarith
    · exact h
  · intro x hx
    have hx4 : (x:ℂ) ∈ ball (0:ℂ) 4 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact hx
    have h2 := hsub (hkey x hx4).1
    have h1 := him x hx4
    rw [Complex.ofReal_im, mul_zero] at h1
    change (L (A x)).im = 0
    rcases lt_trichotomy (L (A x)).im 0 with h | h | h
    · have := hl _ h2 h
      linarith
    · exact h
    · have hm : L (A x) ∈ halfDisk (2*ε) := ⟨h, h2⟩
      have : 0 < (J (L (A x))).im := hu hm
      linarith

end IGBlueprint.Lib.N27_4
