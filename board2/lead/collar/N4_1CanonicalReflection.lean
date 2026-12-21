import InteractingSLE.Foundations.Loewner.ConformalImageFullRate

/-! The reflected collar is a canonical function of the map-out, so
reflections on different protected discs agree on their overlaps. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped ComplexConjugate
open InteractingSLE ConformalImage QuantumZipper
namespace IGBlueprint.Lib.N4_1

theorem reflectMapOut_eqOn_extension {g G : ℂ → ℂ} {x ρ : ℝ}
    (hG : ContinuousOn G (ball (x : ℂ) ρ)) (hEq : EqOn G g (ball (x : ℂ) ρ ∩ H))
    (hconj : ∀ z ∈ ball (x : ℂ) ρ, G (conj z) = conj (G z)) :
    EqOn (reflectMapOut g) G (ball (x : ℂ) ρ) := by
  intro z hz
  rcases lt_trichotomy z.im 0 with hneg|hzero|hpos
  · rw [reflectMapOut_of_neg g hneg,← hEq ⟨ConformalImageFull.conj_mem_ball hz,show 0 < (conj z).im by simp; linarith⟩,hconj z hz,conj_conj]
  · rw [reflectMapOut_of_eq g hzero]
    have hnhds : 𝓝[ball (x : ℂ) ρ ∩ H] z = 𝓝[H] z :=
      nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hz))
    have ht : Tendsto g (𝓝[ball (x : ℂ) ρ ∩ H] z) (𝓝 (G z)) :=
      (hG z hz).mono_left (nhdsWithin_mono _ inter_subset_left) |>.congr' (hEq.eventuallyEq_of_mem self_mem_nhdsWithin)
    have : (𝓝[H] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1
      (closure_mono inter_subset_right (subset_closure_ball_inter_H _ _ ⟨hz,hzero.ge⟩))
    rw [hnhds] at ht
    exact ht.limUnder_eq
  · rw [reflectMapOut_of_pos g hpos]
    exact (hEq ⟨hz,hpos⟩).symm

theorem reflectMapOut_protected {E : Set ℂ} {g : ℂ → ℂ} (hE : IsHPHull E) (hg : IsMapOut E g)
    {x ρ : ℝ} (hρ : 0 < ρ) (hd : Disjoint (ball (x : ℂ) ρ) E) :
    let G := reflectMapOut g
    DifferentiableOn ℂ G (ball (x : ℂ) (ρ/2)) ∧
    InjOn G (ball (x : ℂ) (ρ/2)) ∧
    (∀ z ∈ ball (x : ℂ) (ρ/2), G (conj z) = conj (G z)) ∧
    (∀ z ∈ ball (x : ℂ) (ρ/2) ∩ Hbar, ∀ w ∈ ball (x : ℂ) (ρ/2) ∩ Hbar,
      ‖G w - G z‖ ≤ 48 * ‖w-z‖) ∧
    (∀ z ∈ ball (x : ℂ) (ρ/2), z.im = 0 → (G z).im = 0) := by
  intro G
  obtain ⟨F,hFd,hFe,hFc,-,-,hFi,-,-,hFr⟩ := ConformalImageFull.IsMapOut.exists_reflection_full hE hg hρ hd
  have hF := reflectMapOut_eqOn_extension hFd.continuousOn hFe hFc
  obtain ⟨B,hBd,hBe,hBc,-,hBl,-⟩ := hg.exists_reflection hE hd
  have hB := reflectMapOut_eqOn_extension hBd.continuousOn hBe hBc
  refine ⟨hFd.congr hF,hFi.congr hF.symm,?_,?_,?_⟩
  · intro z hz
    change reflectMapOut g (conj z) = conj (reflectMapOut g z)
    rw [hF (ConformalImageFull.conj_mem_ball hz),hF hz,hFc z hz]
  · intro z hz w hw
    change ‖reflectMapOut g w - reflectMapOut g z‖ ≤ 48 * ‖w-z‖
    rw [hB hz.1,hB hw.1]
    exact hBl z hz w hw
  · intro z hz hz0
    change (reflectMapOut g z).im = 0
    rw [hF hz]
    exact hFr z hz hz0

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.reflectMapOut_eqOn_extension
#print axioms IGBlueprint.Lib.N4_1.reflectMapOut_protected
