import IGBlueprint.Lib.N24_4DiskMeasure
import IGBlueprint.Lib.N24_4Signed
import IGBlueprint.Fields

/-! Polarization on sufficiently late complements for arbitrary plane tests. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology QuantumZipper QuantumZipper.K3
open scoped RealInnerProductSpace ENNReal
namespace IGBlueprint.Lib.N24_4
open Real

theorem pos_late {e : PlaneRay} (he : e.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ))
    {f : ℂ → ℝ} (hf : Continuous f) (hk : HasCompactSupport f) :
    ∀ᶠ m : ℕ in atTop, IsAdmissibleDual univ (zeroSpace (e.outside m)) (testMeasPos f) := by
  have hk' : HasCompactSupport (fun z => max (f z) 0) :=
    hk.comp_left (g := fun x : ℝ => max x 0) (by simp)
  obtain ⟨b,hb,hs⟩ := disk_bound hk'
  filter_upwards [crosses_disk he ht b] with m hm
  have eq : testMeasPos f = volume.withDensity (fun z => ENNReal.ofReal (max (f z) 0)) := by
    simp [testMeasPos,ENNReal.ofReal_max]
  rw [eq]
  exact disk_admissible hb hm (hf.max continuous_const) hk' (fun _ => le_max_right _ _) hs

theorem grounded_late {e : PlaneRay} (he : e.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) (φ : PlaneTest) :
    ∀ᶠ m : ℕ in atTop, Grounded (e.outside m) φ :=
  (pos_late he ht φ.continuous φ.hasCompactSupport).and
    (pos_late he ht φ.continuous.neg φ.hasCompactSupport.neg)

theorem variance_late {e : PlaneRay} (he : e.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) (φ ψ : PlaneTest) :
    ∀ᶠ m : ℕ in atTop, greenCov (e.outside m) (φ+ψ : PlaneTest) (φ+ψ : PlaneTest) =
      greenCov (e.outside m) φ φ + greenCov (e.outside m) ψ ψ +
        2 * greenCov (e.outside m) φ ψ := by
  filter_upwards [grounded_late he ht φ,grounded_late he ht ψ,grounded_late he ht (φ+ψ)]
    with m h₁ h₂ h₃
  unfold greenCov
  change Grounded (e.outside m) ((φ : ℂ → ℝ) + (ψ : ℂ → ℝ)) at h₃
  erw [signed_pair h₃ h₃,signed_pair h₁ h₁,signed_pair h₂ h₂,signed_pair h₁ h₂,
    signed_add h₁ h₂ h₃ φ.continuous ψ.continuous,
    inner_add_left,inner_add_right,inner_add_right,
    real_inner_comm (groundedVector (e.outside m) ψ) (groundedVector (e.outside m) φ)]
  ring

end IGBlueprint.Lib.N24_4
