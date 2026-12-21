import IGBlueprint.Lib.N21_1DiskRestartChart
import IGBlueprint.Lib.N21_1DiskFlowRead
import IGBlueprint.Lib.N21_1DiskCoordRead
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
theorem exists_diskRechartTestCode_both (φ : DiskTest) :
    ∃ F : (PCode×ℝ≥0) → ℂ → ℝ,(∀ z,Measurable fun p => F p z) ∧
      ∀ {r : Radial},Continuous r.W → ∀ a : CircleWord,∀ q b C : ℝ,∀ s : ℝ≥0,
        ∃ ψ : DiskTest,(∀ z,F (enc r.W,s) z=ψ z) ∧ (∀ z,F ((encodePast r s).1,s) z=ψ z) ∧ tsupport ψ⊆r.dom s ∧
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
    have hRead (c : PCode) (hDom : ∀ z,z∈radialDomain (decodeAngle c) s ↔ z∈r.dom s)
        (hMap : EqOn (G (c,s)) (r.g s) (r.dom s)) (z : ℂ) : F (c,s) z=ψ z := by
      by_cases hz : z∈r.dom s
      · have hN : r.dom s∈𝓝 z := (RadGen.isOpen_radialDomain (contW hc s)).mem_nhds hz
        have hA : G (c,s)=ᶠ[𝓝 z] r.g s := Filter.mem_of_superset hN hMap
        have hDiff : DifferentiableAt ℂ (G (c,s)) z := (radialMap_deriv_inverse (contW hc s) hz).differentiableAt.congr_of_eventuallyEq hA
        have he : deriv (G (c,s)) z=deriv (r.g s) z := hA.deriv_eq
        rw [hread z,if_pos hz]
        simp only [F,Prod.fst,Prod.snd,if_pos ((hDom z).2 hz)]
        rw [hd z _ hDiff,he,hMap hz]
      · simp only [F,Prod.fst,Prod.snd,if_neg (fun h => hz ((hDom z).1 h)),hread z,if_neg hz]
    refine ⟨ψ,hRead (enc r.W) ?_ ?_,hRead (encodePast r s).1 ?_ ?_,hS,hF,hP,hM,hCov⟩
    · intro z; rw [decodeAngle_enc hc]; rfl
    · intro z hz
      simp only [G,diskMapRead,decodeAngle_enc hc,Prod.fst,Prod.snd,if_pos (show z∈radialDomain r.W s from hz)]
      rfl
    · intro z
      have hw : EqOn (decodeAngle (encodePast r s).1) r.W (Iic s) := by
        intro u hu
        change decodeAngle (enc (fun v => r.W (min s v))) u=r.W u
        have hwc : Continuous (fun v => r.W (min s v)) := hc.comp (continuous_const.min continuous_id)
        rw [decodeAngle_enc hwc]
        change r.W (min s u)=r.W u
        rw [min_eq_right hu]
      constructor <;> rintro ⟨y,hy⟩
      · exact ⟨y,(diskSol_congr_driver hw).1 hy⟩
      · exact ⟨y,(diskSol_congr_driver hw).2 hy⟩
    · intro z hz
      have hw : EqOn (decodeAngle (encodePast r s).1) r.W (Iic s) := by
        intro u hu
        change decodeAngle (enc (fun v => r.W (min s v))) u=r.W u
        have hwc : Continuous (fun v => r.W (min s v)) := hc.comp (continuous_const.min continuous_id)
        rw [decodeAngle_enc hwc]
        change r.W (min s u)=r.W u
        rw [min_eq_right hu]
      obtain ⟨y,hy⟩ := hz
      have hh := (diskSol_congr_driver hw).2 hy
      change (if z∈radialDomain (decodeAngle (encodePast r s).1) s then radialMap _ s z else 0)=r.g s z
      rw [if_pos (show z∈radialDomain (decodeAngle (encodePast r s).1) s from ⟨y,hh⟩),radialMap_eq hh]
      exact (radialMap_eq hy).symm

theorem exists_diskRechartTestCode (φ : DiskTest) :
    ∃ F : (PCode×ℝ≥0) → ℂ → ℝ,(∀ z,Measurable fun p => F p z) ∧
      ∀ {r : Radial},Continuous r.W → ∀ a : CircleWord,∀ q b C : ℝ,∀ s : ℝ≥0,
        ∃ ψ : DiskTest,(∀ z,F (enc r.W,s) z=ψ z) ∧ tsupport ψ⊆r.dom s ∧
          (∀ h : DiskField,r.rechart (a.strength q) (chi q) b s h φ=h ψ+against (diskRechartShift r a q b s) φ) ∧
          (∀ t : ℝ≥0,against (r.poisson (s+t)) ψ=against ((r.rest s).poisson t) φ) ∧
          against (r.survivorMean a q b C s) ψ+against (diskRechartShift r a q b s) φ=against ((r.atCut a s).harmonic q C) φ ∧
          greenCov (r.dom s) ψ ψ=greenCov D φ φ := by
  obtain ⟨F,hF,h⟩ := exists_diskRechartTestCode_both φ
  refine ⟨F,hF,?_⟩
  intro r hc a q b C s
  obtain ⟨ψ,hψ,_,hS,hR,hP,hM,hCov⟩ := h hc a q b C s
  exact ⟨ψ,hψ,hS,hR,hP,hM,hCov⟩

end IGBlueprint.Lib.N21_1Pair
