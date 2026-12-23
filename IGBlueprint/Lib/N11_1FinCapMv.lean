import IGBlueprint.Lib.N4_1Pull
import IGBlueprint.Lib.N4_1Meas
import IGBlueprint.Lib.N26_1FinField
import InteractingSLE.GFF.LocalSets.SubdomainCov

/-! # Node 11.1, `CapDensity`: tests moved by conformal maps

`Mv f S φ ψ`: the test `ψ` is the test `φ`, supported in `S`, moved by the conformal map `f`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set TopologicalSpace Function
open LQGMetric
open InteractingSLE (upperHalfPlaneOpens)
open SupercriticalConformalCovariance (confPushTest)

namespace IGBlueprint.Lib.N11_1FinCap

open IGBlueprint

/-- `ψ` is `φ` moved by `f`. -/
structure Mv (f : ℂ → ℂ) (S : Set ℂ) (φ ψ : HTest) : Prop where
  from_ : tsupport φ ⊆ S
  to_ : tsupport ψ ⊆ f '' S
  eq : ∀ z ∈ S, ψ (f z) * ‖deriv f z‖ ^ 2 = φ z

variable {f g : ℂ → ℂ} {S T : Set ℂ} {φ φ' ψ ψ' χ : HTest}

/-- A test in `S` as a test of the window `S`. -/
def inw (S : Set ℂ) (hS : IsOpen S) (φ : HTest) (h : tsupport φ ⊆ S) : Test (⟨S, hS⟩ : Window) :=
  ⟨φ, φ.contDiff, φ.hasCompactSupport, h⟩

theorem mv_exists (hS : IsOpen S) (hd : DifferentiableOn ℂ f S) (hi : InjOn f S)
    (hm : MapsTo f S IGBlueprint.H) (h : tsupport φ ⊆ S) : ∃ ψ, Mv f S φ ψ := by
  obtain ⟨P, h1, -, -, h2⟩ := N4_1.pullAdd_eq (V := ⟨S, hS⟩) (g := fun _ => 0) hd hi hm
    (fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn hS hd hi hz) continuousOn_const
  exact ⟨P (inw S hS φ h), h, h1 _, h2 (inw S hS φ h)⟩

theorem Mv.unique (hd : ∀ z ∈ S, deriv f z ≠ 0) (h : Mv f S φ ψ) (h' : Mv f S φ ψ') : ψ = ψ' := by
  ext w
  by_cases hw : w ∈ f '' S
  · obtain ⟨z, hz, rfl⟩ := hw
    have h0 : ‖deriv f z‖ ^ 2 ≠ 0 := by have := hd z hz; positivity
    exact mul_right_cancel₀ h0 ((h.eq z hz).trans (h'.eq z hz).symm)
  · rw [image_eq_zero_of_notMem_tsupport fun hh => hw (h.to_ hh),
      image_eq_zero_of_notMem_tsupport fun hh => hw (h'.to_ hh)]

theorem Mv.int (hS : IsOpen S) (hd : DifferentiableOn ℂ f S) (hi : InjOn f S)
    (hm : MapsTo f S IGBlueprint.H) (h : Mv f S φ ψ) (u : ℂ → ℝ) :
    ∫ y, u y * ψ y = ∫ z, u (f z) * φ z := by
  have h0 := fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn hS hd hi (z₀ := z) hz
  obtain ⟨P, h1, -, h3, h2⟩ := N4_1.pullAdd_eq (V := ⟨S, hS⟩) (g := fun _ => 0) hd hi hm h0
    continuousOn_const
  have e : ψ = P (inw S hS φ h.from_) := h.unique h0 ⟨h.from_, h1 _, h2 (inw S hS φ h.from_)⟩
  rw [e, h3]
  rfl

theorem Mv.sub (h : Mv f S φ ψ) (h' : Mv f S φ' ψ') : Mv f S (φ - φ') (ψ - ψ') where
  from_ := (tsupport_sub (φ : ℂ → ℝ) φ').trans (union_subset h.from_ h'.from_)
  to_ := (tsupport_sub (ψ : ℂ → ℝ) ψ').trans (union_subset h.to_ h'.to_)
  eq := fun z hz => by
    show (ψ (f z) - ψ' (f z)) * _ = φ z - φ' z
    rw [sub_mul, h.eq z hz, h'.eq z hz]

theorem Mv.comb (h : Mv f S φ ψ) (h' : Mv f S φ' ψ') (s : ℝ) : Mv f S (s • φ + φ') (s • ψ + ψ') where
  from_ := (tsupport_add (s • (φ : ℂ → ℝ)) φ').trans (union_subset
    ((tsupport_smul_subset_right (fun _ : ℂ => s) (φ : ℂ → ℝ)).trans h.from_) h'.from_)
  to_ := (tsupport_add (s • (ψ : ℂ → ℝ)) ψ').trans (union_subset
    ((tsupport_smul_subset_right (fun _ : ℂ => s) (ψ : ℂ → ℝ)).trans h.to_) h'.to_)
  eq := fun z hz => by
    show (s * ψ (f z) + ψ' (f z)) * _ = s * φ z + φ' z
    rw [add_mul, mul_assoc, h.eq z hz, h'.eq z hz]

theorem Mv.tight (hd : DifferentiableOn ℂ f S) (h0 : ∀ z ∈ S, deriv f z ≠ 0) (h : Mv f S φ ψ) :
    tsupport ψ ⊆ f '' tsupport φ := by
  refine closure_minimal (fun y hy => ?_)
    (φ.hasCompactSupport.isCompact.image_of_continuousOn (hd.continuousOn.mono h.from_)).isClosed
  obtain ⟨z, hz, rfl⟩ := h.to_ (subset_tsupport _ hy)
  refine ⟨z, subset_tsupport _ ?_, rfl⟩
  show φ z ≠ 0
  rw [← h.eq z hz]
  have := h0 z hz
  exact mul_ne_zero hy (by positivity)

theorem Mv.comp (hS : IsOpen S) (hd : DifferentiableOn ℂ f S) (hT : IsOpen T)
    (hg : DifferentiableOn ℂ g T) (hi : InjOn g T) (hST : f '' S ⊆ T) (h : Mv f S φ ψ) (h' : Mv g T ψ χ) :
    Mv (g ∘ f) S φ χ where
  from_ := h.from_
  to_ := by
    rw [image_comp]
    exact (h'.tight hg fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn hT hg hi hz).trans
      (image_mono h.to_)
  eq := fun z hz => by
    rw [deriv_comp z (hg.differentiableAt (hT.mem_nhds (hST ⟨z, hz, rfl⟩)))
      (hd.differentiableAt (hS.mem_nhds hz)), norm_mul, mul_pow, ← mul_assoc]
    show χ (g (f z)) * _ * _ = _
    rw [h'.eq _ (hST ⟨z, hz, rfl⟩), h.eq z hz]

/-- The covariance is conformally invariant. -/
theorem Mv.cov (hS : IsOpen S) (hd : DifferentiableOn ℂ f S) (hi : InjOn f S) (h : Mv f S φ ψ)
    (h' : Mv f S φ' ψ') :
    QuantumZipper.zeroGFFTestCov (f '' S) ψ ψ' = QuantumZipper.zeroGFFTestCov S φ φ' := by
  have h0 := fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn hS hd hi (z₀ := z) hz
  have hb := N4_1.bij_imgWin (O := ⟨S, hS⟩) hd hi
  have e : ∀ {φ ψ : HTest} (h : Mv f S φ ψ), (ψ : ℂ → ℝ) = confPushTest hb (inw S hS φ h.from_) := by
    intro φ ψ h
    funext w
    by_cases hw : w ∈ f '' S
    · obtain ⟨z, hz, rfl⟩ := hw
      have h2 : ‖deriv f z‖ ^ 2 ≠ 0 := by have := h0 z hz; positivity
      exact mul_right_cancel₀ h2 ((h.eq z hz).trans
        (N4_1.confPush_apply_image (O := ⟨S, hS⟩) hd hi h0 (inw S hS φ h.from_) hz).symm)
    · rw [image_eq_zero_of_notMem_tsupport fun hh => hw (h.to_ hh)]
      exact (image_eq_zero_of_notMem_tsupport fun hh =>
        hw ((confPushTest hb (inw S hS φ h.from_)).tsupport_subset hh)).symm
  rw [e h, e h']
  exact SupercriticalConformalCovariance.ZBConformal.zeroGFFTestCov_conformal hb _ _

end IGBlueprint.Lib.N11_1FinCap
