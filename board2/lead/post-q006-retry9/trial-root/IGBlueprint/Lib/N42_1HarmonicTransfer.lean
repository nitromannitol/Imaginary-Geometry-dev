import IGBlueprint.Lib.N4_6PullCongr
import IGBlueprint.Lib.N4_6
import QuantumZipper.Proofs.Thm18.LWFarPocketFar

/-! Harmonic representatives transfer through an injective chart on any
smaller open window where its additive correction is harmonic. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Topology InnerProductSpace
open scoped Classical

namespace IGBlueprint.Lib.N42_1HarmonicTransfer

open N4_6FieldCompose

/-- The Jacobian identity localizes the support of a pushed test to the
image of the original compact support. -/
theorem push_support {U V : Window} {g : ℂ → ℂ}
    (hd : DifferentiableOn ℂ g (points V)) (hi : InjOn g (points V))
    (P : Test V → Test U) (hs : ∀ φ, tsupport (P φ : ℂ → ℝ) ⊆ g '' points V)
    (hj : ∀ (φ : Test V), ∀ z ∈ points V, P φ (g z) * ‖deriv g z‖ ^ 2 = φ z)
    (φ : Test V) : tsupport (P φ : ℂ → ℝ) ⊆ g '' tsupport (φ : ℂ → ℝ) := by
  have hK : IsCompact (g '' tsupport (φ : ℂ → ℝ)) :=
    (show IsCompact (tsupport (φ : ℂ → ℝ)) from φ.hasCompactSupport).image_of_continuousOn (hd.continuousOn.mono φ.tsupport_subset)
  apply closure_minimal _ hK.isClosed
  intro y hy
  obtain ⟨z,hz,rfl⟩ := hs φ (subset_closure hy)
  have hne : deriv g z ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hd hi hz
  have hφ : φ z ≠ 0 := by
    rw [← hj φ z hz]
    exact mul_ne_zero hy (pow_ne_zero _ (norm_ne_zero_iff.2 hne))
  exact ⟨z,subset_closure hφ,rfl⟩

/-- A harmonic mean remains harmonic in physical coordinates after the
chart pullback and a harmonic additive correction. -/
theorem harmonic_transfer {U V C : Window} (hC : C ≤ V)
    {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g (points C)) (hi : InjOn g (points C))
    (hm : MapsTo g (points C) (points U)) {b : ℂ → ℝ} (hb : ContinuousOn b (points C))
    {m : Fld U} {T : Fld V} {W A : Set ℂ} (hWC : W ⊆ points C)
    (hWA : MapsTo g W A) (hbW : HarmonicOnNhd b W) (hmA : HarmonicDist m A)
    (hread : restrictField C T = pullAdd C g b m) : HarmonicDist T W := by
  obtain ⟨v,hv,hrep⟩ := hmA
  obtain ⟨P,hPs,hPe,hPi,hPj⟩ := pullAdd_rule hd hi hm hb
  have hcomp : HarmonicOnNhd (v ∘ g) W := fun z hz =>
    QuantumZipper.Thm18Asm.LWFar.pocket_harmonicAt_comp
      (hd.analyticAt (C.isOpen.mem_nhds (hWC hz))) (hv _ (hWA hz))
  refine ⟨fun z => v (g z) + b z,fun z hz => (hcomp z hz).add (hbW z hz),?_⟩
  intro φ hφ
  let ψ : Test C := ⟨φ,φ.contDiff,φ.hasCompactSupport,hφ.trans hWC⟩
  have he : asTest V ψ = φ := by
    rw [N2_3R.asTest_eq hC]
    ext z
    simp [N2_3R.incl,TestFunction.monoCLM_apply,hC,ψ]
  have hs : tsupport (P ψ : ℂ → ℝ) ⊆ A := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := push_support hd hi P hPs hPj ψ hy
    exact hWA (hφ hz)
  have hi₁ : Integrable (fun z => v (g z) * φ z) := by
    have hcont : ContinuousOn (v ∘ g) (tsupport (φ : ℂ → ℝ)) :=
      hcomp.continuousOn.mono hφ
    exact ((hcont.mul φ.continuous.continuousOn).integrableOn_compact φ.hasCompactSupport).integrable_of_forall_notMem_eq_zero
      (fun z hz => by change v (g z) * φ z=0; rw [image_eq_zero_of_notMem_tsupport hz,mul_zero])
  have hi₂ : Integrable (fun z => b z * φ z) := by
    have hcont := hb.mono (hφ.trans hWC)
    exact ((hcont.mul φ.continuous.continuousOn).integrableOn_compact φ.hasCompactSupport).integrable_of_forall_notMem_eq_zero
      (fun z hz => by change b z * φ z=0; rw [image_eq_zero_of_notMem_tsupport hz,mul_zero])
  calc
    T φ = restrictField C T ψ := by rw [N2_3R.restrictField_apply hC,he]
    _ = m (P ψ) + ∫ z, b z * ψ z := by rw [hread,hPe]
    _ = (∫ z,v (g z) * φ z) + ∫ z,b z * φ z := by rw [hrep _ hs,hPi]; rfl
    _ = ∫ z,(v (g z) + b z) * φ z := by rw [← integral_add hi₁ hi₂]; simp only [add_mul]

/-- Inverting the stored conformal chart recovers exactly the restriction
of the ambient field with the additive correction reversed. -/
theorem inverse_read {C : Window} (hC : C ≤ hWin) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f H) (hfi : InjOn f H) (hfm : MapsTo f H H)
    {a : ℂ → ℝ} (ha : ContinuousOn a H)
    (hg : DifferentiableOn ℂ g (points C)) (hgi : InjOn g (points C))
    (hgm : MapsTo g (points C) H) (hinv : ∀ z ∈ points C, f (g z) = z)
    (T : HField) (m : HField) (hread : m = pullAdd hWin f a T) :
    restrictField C T = pullAdd C g (fun z => -a (g z)) m := by
  rw [hread]
  change restrictField C T = pullAdd C g (-(a ∘ g)) (pullAdd hWin f a T)
  rw [pullAdd_comp (U:=hWin) (V:=hWin) (W:=C) hf hfi hfm ha hg hgi hgm
    ((ha.comp hg.continuousOn hgm).neg)]
  change restrictField C T = pullAdd C (fun z=>f (g z)) (fun z=>a (g z)+ -a (g z)) T
  rw [N4_6FieldRead.pullAdd_congr_on T (g := fun z => z) (b := fun _ => 0)
    (fun z hz => hinv z hz) (fun z _ => add_neg_cancel (a (g z))),
    N4_6.pullAdd_id hC _ (fun _ => rfl)]

end IGBlueprint.Lib.N42_1HarmonicTransfer

#print axioms IGBlueprint.Lib.N42_1HarmonicTransfer.push_support
#print axioms IGBlueprint.Lib.N42_1HarmonicTransfer.harmonic_transfer
#print axioms IGBlueprint.Lib.N42_1HarmonicTransfer.inverse_read
