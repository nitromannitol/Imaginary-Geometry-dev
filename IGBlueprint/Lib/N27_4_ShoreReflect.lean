import IGBlueprint.Lib.N27_4PocketCut
import IGBlueprint.Lib.N27_4CapFacts
import IGBlueprint.Lib.N27_4_DiskAtlas
import InteractingSLE.Foundations.Loewner.CapacityEstimates

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.N27_4CapBoundary IGBlueprint.N27_4HeldCut
open QuantumZipper (Hbar)

theorem shore_reflect {A : Set ℂ} (ha : IsHPHull A) {M : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn M (shoreDisk r)) (hd : DifferentiableOn ℂ M (halfDisk r))
    (hi : InjOn M (halfDisk r)) (hl : MapsTo M (halfDisk r) (H \ A))
    (hb : ∀ x : ℝ, |x| < r → M x ∉ H \ A) :
    ∃ J : ℂ → ℂ, DifferentiableOn ℂ J (ball 0 r) ∧ InjOn J (ball 0 r) ∧
      EqOn J (fun z => ConformalImage.mapOut A (M z)) (halfDisk r) ∧
      MapsTo J (halfDisk r) H ∧
      (∀ z ∈ ball (0 : ℂ) r, z.im = 0 → (J z).im = 0) ∧
      (∀ z ∈ ball (0 : ℂ) r, z.im < 0 → (J z).im < 0) := by
  have hg := ConformalImage.isMapOut_mapOut ha
  have hdc : DifferentiableOn ℂ (fun z => ConformalImage.mapOut A (M z)) (halfDisk r) :=
    hg.1.1.comp hd hl
  have hic : InjOn (fun z => ConformalImage.mapOut A (M z)) (halfDisk r) :=
    hg.1.2.injOn.comp hi hl
  have hmc : MapsTo (fun z => ConformalImage.mapOut A (M z)) (halfDisk r) H :=
    hg.1.2.mapsTo.comp hl
  have hset : Metric.ball ((0:ℝ):ℂ) r ∩ QuantumZipper.H = halfDisk r := by
    rw [Complex.ofReal_zero, inter_comm]; rfl
  have him0 : ∀ t ∈ Ioo ((0:ℝ) - r) (0 + r),
      Tendsto (fun z => (ConformalImage.mapOut A (M z)).im) (𝓝[QuantumZipper.H] (t : ℂ))
        (𝓝 0) := by
    intro t ht
    have htr : |t| < r := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have htn : ‖(t:ℂ)‖ < r := by rwa [Complex.norm_real, Real.norm_eq_abs]
    have htS : (t:ℂ) ∈ shoreDisk r := ⟨by simp, htn⟩
    have hev : ∀ᶠ z in 𝓝[QuantumZipper.H] (t : ℂ), z ∈ halfDisk r := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 htn))] with z hz hzb
      exact ⟨hz, hzb⟩
    have h1 : Tendsto M (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 (M t)) :=
      (hc _ htS).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨tendsto_id.mono_left nhdsWithin_le_nhds,
          hev.mono fun z hz => ⟨le_of_lt hz.1, mem_ball_zero_iff.1 hz.2⟩⟩)
    have h2 : Tendsto M (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝[H \ A] (M t)) :=
      tendsto_nhdsWithin_iff.2 ⟨h1, hev.mono fun z hz => hl hz⟩
    exact (IsMapOut.tendsto_im_nhdsWithin ha hg (hb t htr)).comp h2
  obtain ⟨J, hJd, hJe, hJ0, hJn, hJi⟩ := exists_schwarz_inj_extension_of_im_zero
    (Φ := fun z => ConformalImage.mapOut A (M z)) (x₀ := 0) (δ := r) hr (by rw [hset]; exact hdc)
    (by rw [hset]; exact fun z hz => hmc hz) (by rw [hset]; exact hic) him0
  rw [hset] at hJe
  rw [Complex.ofReal_zero] at hJd hJ0 hJn hJi
  exact ⟨J, hJd, hJi, hJe, fun z hz => by rw [hJe hz]; exact hmc hz, hJ0, hJn⟩

end IGBlueprint.Lib.N27_4
