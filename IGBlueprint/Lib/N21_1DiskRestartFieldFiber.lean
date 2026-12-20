import IGBlueprint.Lib.N21_1DiskTerminalFiberChar
import IGBlueprint.Lib.N21_1DiskRestartCov
import IGBlueprint.Lib.N21_1DiskJointKernel

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE Complex Finset
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair
open LQGMetric
open IGBlueprint.Lib.N2_2Noise (gam)

/-- Countable generating evaluations determine the full disk field law. -/
theorem diskField_map_eq_of_char {Γ : Type} [MeasurableSpace Γ] {γ : Measure Γ} [IsProbabilityMeasure γ]
    {F G : Γ → DiskField} (hF : Measurable F) (hG : Measurable G)
    (h : ∀ φ : DiskTest,∫ ξ,cexp (I*((F ξ φ:ℝ):ℂ)) ∂γ=∫ ξ,cexp (I*((G ξ φ:ℝ):ℂ)) ∂γ) :
    γ.map F=γ.map G := by
  have he := IGBlueprint.Lib.N2_2Law.map_eq_of_cf (measurable_diskGenValues.comp hF) (measurable_diskGenValues.comp hG)
    (fun S c => by
      have hS := h (∑ i∈S,c i • diskGen i)
      simpa only [Function.comp_apply,diskGenValues,map_sum,map_smul,smul_eq_mul] using hS)
  let R := pairJInv dWin ∘ diskGenLift
  have hRm : Measurable R := (measurable_pairJInv dWin).comp measurable_diskGenLift
  have hRe (H : DiskField) : R (diskGenValues H)=H := by
    change pairJInv dWin (diskGenLift (diskGenValues H))=H
    rw [diskGenLift_eval,pairJInv_pairJ]
  have hEq := congrArg (fun μ : Measure (ℕ→ℝ) => μ.map R) he
  rw [Measure.map_map hRm (measurable_diskGenValues.comp hF),Measure.map_map hRm (measurable_diskGenValues.comp hG)] at hEq
  rw [show R ∘ (diskGenValues ∘ F)=F from funext fun ξ => hRe (F ξ),show R ∘ (diskGenValues ∘ G)=G from funext fun ξ => hRe (G ξ)] at hEq
  exact hEq

/-- Recharting is measurable in the input field for each continuous
radial path, as follows from the exact pushed test. -/
theorem measurable_diskRechart_field {r : Radial} (hc : Continuous r.W) (a : CircleWord) (q b : ℝ) (s : ℝ≥0) :
    Measurable (r.rechart (a.strength q) (chi q) b s) := by
  apply measurable_distOn_iff.2
  intro φ
  obtain ⟨ψ,_,hF,_,_,_⟩ := exists_diskRechartTest hc a q b 0 s φ
  have he : (fun h : DiskField => r.rechart (a.strength q) (chi q) b s h φ)=fun h => h ψ+against (diskRechartShift r a q b s) φ := funext hF
  rw [he]
  exact (measurable_distOn_apply ψ).add_const _

/-- A deterministic comparison of the two conditional Gaussian field
laws using the sewn terminal covariance and mean equality. -/
theorem diskRestart_fiberLaw {r : Radial} (hc : Continuous r.W ∧ ∀ i,Continuous (r.V i))
    (a : CircleWord) (q b C : ℝ) (s : ℝ≥0) (hg : radialValidityEvent a.data.length r) (hs : (s:ℝ≥0∞)<r.life)
    (hgr : radialValidityEvent a.data.length (r.rest s))
    (hInt : ∀ ψ,MemLp (diskIntegrand a.data.length id ψ r) 2 (volume.restrict (Ioi 0)))
    {F G : (ℕ→ℝ) → DiskField} (hF : Measurable F) (hG : Measurable G) {M M' : DiskField}
    (hChar : ∀ φ : DiskTest,∫ ξ,cexp (I*((F ξ φ:ℝ):ℂ)) ∂gam=charGaussian (M φ) (diskVCov a.data.length id Radial.life φ φ r))
    (hChar' : ∀ φ : DiskTest,∫ ξ,cexp (I*((G ξ φ:ℝ):ℂ)) ∂gam=charGaussian (M' φ) (diskVCov a.data.length id Radial.life φ φ (r.rest s)))
    (hMean : ∀ n,r.rechart (a.strength q) (chi q) b s (M+regular dWin (a.harmonic q C)) (diskGen n)=
      (M'+regular dWin ((r.atCut a s).harmonic q C)) (diskGen n)) :
    gam.map (fun ξ => r.rechart (a.strength q) (chi q) b s (F ξ+regular dWin (a.harmonic q C)))=
      gam.map (fun ξ => G ξ+regular dWin ((r.atCut a s).harmonic q C)) := by
  have hMeq : r.rechart (a.strength q) (chi q) b s (M+regular dWin (a.harmonic q C))=M'+regular dWin ((r.atCut a s).harmonic q C) := by
    have he : diskGenValues (r.rechart (a.strength q) (chi q) b s (M+regular dWin (a.harmonic q C)))=diskGenValues (M'+regular dWin ((r.atCut a s).harmonic q C)) := funext hMean
    have h' := congrArg (pairJInv dWin ∘ diskGenLift) he
    simpa only [Function.comp_apply,diskGenLift_eval,pairJInv_pairJ] using h'
  apply diskField_map_eq_of_char ((measurable_diskRechart_field hc.1 a q b s).comp ((IGBlueprint.Lib.N25_2.measurable_add_fld _).comp hF))
    ((IGBlueprint.Lib.N25_2.measurable_add_fld _).comp hG)
  intro φ
  obtain ⟨ψ,hSupp,hTest,hPoisson,hInitial,hCov⟩ := exists_diskRechartTest hc.1 a q b C s φ
  have hV := diskVCov_rest_eq hc hg hs hgr hSupp hPoisson hCov (hInt ψ)
  have hM := congrArg (fun h : DiskField => h φ) hMeq
  rw [hTest] at hM
  change M ψ+(regular dWin (a.harmonic q C)) ψ+against (diskRechartShift r a q b s) φ =
    M' φ+(regular dWin ((r.atCut a s).harmonic q C)) φ at hM
  let c := (regular dWin (a.harmonic q C)) ψ+against (diskRechartShift r a q b s) φ
  let c' := (regular dWin ((r.atCut a s).harmonic q C)) φ
  have hM' : M ψ+c=M' φ+c' := by dsimp [c,c'];linarith
  have hL (ξ : ℕ→ℝ) : r.rechart (a.strength q) (chi q) b s (F ξ+regular dWin (a.harmonic q C)) φ=F ξ ψ+c := by
    rw [hTest]
    exact add_assoc (F ξ ψ) ((regular dWin (a.harmonic q C)) ψ) (against (diskRechartShift r a q b s) φ)
  change (∫ ξ,cexp (I*((r.rechart (a.strength q) (chi q) b s (F ξ+regular dWin (a.harmonic q C)) φ:ℝ):ℂ)) ∂gam) =
    ∫ ξ,cexp (I*((G ξ φ+c':ℝ):ℂ)) ∂gam
  simp_rw [hL]
  have hshift (x y : ℝ) : cexp (I*((x+y:ℝ):ℂ))=cexp (I*(y:ℂ))*cexp (I*(x:ℂ)) := by
    rw [Complex.ofReal_add,mul_add,Complex.exp_add,mul_comm]
  simp_rw [hshift,integral_const_mul,hChar ψ,hChar' φ]
  change cexp (I*(c:ℂ))*charGaussian (M ψ) (diskVCov a.data.length id Radial.life ψ ψ r)=
    cexp (I*(c':ℂ))*charGaussian (M' φ) (diskVCov a.data.length id Radial.life φ φ (r.rest s))
  rw [hV]
  unfold charGaussian
  rw [← Complex.exp_add,← Complex.exp_add]
  congr 1
  have hMc : ((M ψ:ℝ):ℂ)+(c:ℂ)=((M' φ:ℝ):ℂ)+(c':ℂ) := by exact_mod_cast hM'
  linear_combination I*hMc

end IGBlueprint.Lib.N21_1Pair
