import IGBlueprint.Lib.N21_1DiskRestartChart
import IGBlueprint.Lib.N21_1DiskFlowRead
import IGBlueprint.Lib.N4_6FieldRandom

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Complex InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2.Assembly (PCode enc)
open IGBlueprint.Lib.RadSew

/-- The actual rechart test has a pointwise Borel version on the observed
continuous driver and finite clock. -/
theorem exists_diskRechartTestCode (φ : DiskTest) :
    ∃ F : (PCode×ℝ≥0) → ℂ → ℝ,(∀ z,Measurable fun p => F p z) ∧
      ∀ {r : Radial},Continuous r.W → ∀ a : CircleWord,∀ q b C : ℝ,∀ s : ℝ≥0,
        ∃ ψ : DiskTest,(∀ z,F (enc r.W,s) z=ψ z) ∧ tsupport ψ⊆r.dom s ∧
          (∀ h : DiskField,r.rechart (a.strength q) (chi q) b s h φ=h ψ+against (diskRechartShift r a q b s) φ) ∧
          (∀ t : ℝ≥0,against (r.poisson (s+t)) ψ=against ((r.rest s).poisson t) φ) ∧
          against (r.survivorMean a q b C s) ψ+against (diskRechartShift r a q b s) φ=against ((r.atCut a s).harmonic q C) φ ∧
          greenCov (r.dom s) ψ ψ=greenCov D φ φ := by
  let G (p : PCode×ℝ≥0) (z : ℂ) := diskMapRead (p.1,p.2,z)
  have hG (z : ℂ) : Measurable fun p => G p z := measurable_diskMapRead.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  choose d hdm hd using fun z => IGBlueprint.Lib.N4_6FieldRandom.exists_measurable_deriv_at hG z
  let F (p : PCode×ℝ≥0) (z : ℂ) := if z∈radialDomain (decodeAngle p.1) p.2 then ‖d z p‖^2*φ (G p z) else 0
  refine ⟨F,?_,?_⟩
  · intro z
    exact Measurable.ite ((measurable_fst.prodMk (measurable_snd.prodMk measurable_const)) measurableSet_diskSurvives)
      (((hdm z).norm.pow_const 2).mul (φ.continuous.measurable.comp (hG z))) measurable_const
  · intro r hc a q b C s
    obtain ⟨ψ,hS,hF,hP,hM,hCov,hread⟩ := exists_diskRechartTest_read hc a q b C s φ
    refine ⟨ψ,?_,hS,hF,hP,hM,hCov⟩
    intro z
    by_cases hz : z∈r.dom s
    · have hEq : EqOn (G (enc r.W,s)) (r.g s) (r.dom s) := by
        intro y hy
        simp only [G,diskMapRead,decodeAngle_enc hc,Prod.fst,Prod.snd,if_pos (show y∈radialDomain r.W s from hy)]
        rfl
      have hN : r.dom s∈𝓝 z := (RadGen.isOpen_radialDomain (contW hc s)).mem_nhds hz
      have hA : G (enc r.W,s)=ᶠ[𝓝 z] r.g s := Filter.mem_of_superset hN hEq
      have hDiff : DifferentiableAt ℂ (G (enc r.W,s)) z := (radialMap_deriv_inverse (contW hc s) hz).differentiableAt.congr_of_eventuallyEq hA
      have he : deriv (G (enc r.W,s)) z=deriv (r.g s) z := hA.deriv_eq
      rw [hread z,if_pos hz]
      simp only [F,decodeAngle_enc hc,Prod.fst,Prod.snd,if_pos (show z∈radialDomain r.W s from hz)]
      rw [hd z _ hDiff,he,hEq hz]
    · simp only [F,decodeAngle_enc hc,Prod.fst,Prod.snd,if_neg (show z∉radialDomain r.W s from hz),hread z,if_neg hz]

end IGBlueprint.Lib.N21_1Pair
