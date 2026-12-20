import IGBlueprint.Lib.N21_1DiskWindowSew
import IGBlueprint.Lib.N21_1DiskMeanSew
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N4_7

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open Set Filter Topology MeasureTheory Complex InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.RadSew
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

/-- The chart shift in the frozen rechart definition. -/
def diskRechartShift (r : Radial) (a : CircleWord) (q b : ℝ) (s : ℝ≥0) (z : ℂ) : ℝ :=
  a.strength q*(logRatio D (r.inv s) (-(s:ℝ)) z).im-
    chi q*(logDeriv D (r.inv s) (-(s:ℝ)) z).im+b*(logRatio D (r.inv s) (-(s:ℝ)) z).re

/-- A test in the continuation disk has an old ambient test supported
inside the active domain, with exact transformation of field, all future
Poisson factors, and the conditional initial harmonic mean. -/
theorem exists_diskRechartTest_read {r : Radial} (hc : Continuous r.W) (a : CircleWord) (q b C : ℝ)
    (s : ℝ≥0) (φ : DiskTest) :
    ∃ ψ : DiskTest,tsupport ψ⊆r.dom s ∧
      (∀ h : DiskField,r.rechart (a.strength q) (chi q) b s h φ=h ψ+against (diskRechartShift r a q b s) φ) ∧
      (∀ t : ℝ≥0,against (r.poisson (s+t)) ψ=against ((r.rest s).poisson t) φ) ∧
      against (r.survivorMean a q b C s) ψ+against (diskRechartShift r a q b s) φ=against ((r.atCut a s).harmonic q C) φ ∧
      greenCov (r.dom s) ψ ψ=greenCov D φ φ ∧
      ∀ z : ℂ,ψ z=if z∈r.dom s then ‖deriv (r.g s) z‖^2*φ (r.g s z) else 0 := by
  let U : Window := ⟨r.dom s,RadGen.isOpen_radialDomain (contW hc s)⟩
  have hU : U≤dWin := by
    change r.dom s⊆(dWin:Set ℂ)
    rw [show (dWin:Set ℂ)=D from points_diskWin]
    exact fun _ hz => radialDomain_subset_D hz
  have hbij : IsConformalBijection (r.inv s) dWin U := by
    constructor
    · rw [show (dWin:Set ℂ)=D from points_diskWin]
      exact radialInv_differentiableOn (contW hc s)
    · rw [show (dWin:Set ℂ)=D from points_diskWin]
      exact RadGen.bijOn_radialInv (contW hc s)
  let ψU := confPushTest hbij φ
  let ψ := asTest dWin ψU
  have hψ : (ψ:ℂ→ℝ)=ψU := funext (IGBlueprint.Lib.N4_7.asTest_apply hU ψU)
  have hS : tsupport ψ⊆r.dom s := by rw [hψ]; exact ψU.tsupport_subset
  have hInt (f : ℂ → ℝ) : against f ψ=against (f ∘ r.inv s) φ := by
    unfold against
    rw [hψ,integral_mul_confPushTest hbij]
    rfl
  have hShift : ContinuousOn (diskRechartShift r a q b s) D := by
    obtain ⟨hl,_,_⟩ := logRatio_radialInv (contW hc s)
    obtain ⟨hd,_,_⟩ := radialInv_logDeriv_spec (contW hc s)
    exact ((continuousOn_const.mul (continuous_im.comp_continuousOn hl.continuousOn)).sub
      (continuousOn_const.mul (continuous_im.comp_continuousOn hd.continuousOn))).add
      (continuousOn_const.mul (continuous_re.comp_continuousOn hl.continuousOn))
  refine ⟨ψ,hS,?_,?_,?_,?_,?_⟩
  · intro h
    obtain ⟨P,hPs,hF,_,hPj⟩ := IGBlueprint.Lib.N4_6FieldCompose.pullAdd_rule (U := dWin) (V := dWin)
      hbij.1 hbij.2.injOn (fun _ hz => hU (hbij.2.mapsTo hz)) (points_diskWin.symm ▸ hShift)
    have hImage : r.inv s '' points dWin = (U:Set ℂ) := hbij.2.image_eq
    have hEq : P φ=ψ := by
      ext z
      by_cases hz : z∈r.dom s
      · obtain ⟨x,hx,rfl⟩ := hbij.2.surjOn hz
        have hleft : ∀ y∈points dWin,Function.invFunOn (r.inv s) (points dWin) (r.inv s y)=y :=
          fun y hy => hbij.2.injOn.leftInvOn_invFunOn hy
        have hd := SmallGammaGeodesics.CC.hasDerivAt_leftInv dWin.isOpen hbij.1 hbij.2.injOn hleft ⟨x,hx,rfl⟩
        rw [hleft x hx] at hd
        have hn : ‖deriv (r.inv s) x‖≠0 := norm_ne_zero_iff.2
          (QuantumZipper.CA.deriv_ne_zero_of_injOn dWin.isOpen hbij.1 hbij.2.injOn hx)
        apply mul_right_cancel₀ (pow_ne_zero 2 hn)
        rw [hPj φ x hx,hψ]
        symm
        change (U:Set ℂ).indicator (fun y => ‖deriv (Function.invFunOn (r.inv s) (points dWin)) y‖^2*
          φ (Function.invFunOn (r.inv s) (points dWin) y)) (r.inv s x)*‖deriv (r.inv s) x‖^2=φ x
        rw [indicator_of_mem (hbij.2.mapsTo hx),hd.deriv,hleft x hx,norm_inv]
        field_simp
      · have hNot : z∉tsupport (P φ : ℂ→ℝ) := fun h => hz (show z∈(U:Set ℂ) from hImage ▸ hPs φ h)
        rw [image_eq_zero_of_notMem_tsupport hNot,image_eq_zero_of_notMem_tsupport (fun h => hz (hS h))]
    change pullAdd dWin (r.inv s) (diskRechartShift r a q b s) h φ=_
    rw [hF h φ,hEq]
    rfl
  · intro t
    rw [hInt]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      by_cases hz : z∈D
      · have hzU := (RadGen.bijOn_radialInv (contW hc s)).mapsTo hz
        change r.poisson (s+t) (r.inv s z)*φ z=(r.rest s).poisson t z*φ z
        have hzU' : r.inv s z∈r.dom s := hzU
        have he : r.g s (r.inv s z)=z := (RadGen.invOn_radial (contW hc s)).1 hz
        rw [radial_poisson_sew hzU',he]
      · have h0 : φ z=0 := φ.zero_on_compl (by change z∉points dWin; rw [points_diskWin];exact hz)
        simp [h0]
  · rw [hInt]
    unfold against
    have h : ∀ z∈D,((r.survivorMean a q b C s ∘ r.inv s) z+diskRechartShift r a q b s z)=(r.atCut a s).harmonic q C z :=
      fun z hz => by dsimp [diskRechartShift]; linarith [radial_rechart_mean hc a q b C s hz]
    rw [← integral_add]
    · apply integral_congr_ae
      exact ae_of_all _ fun z => by
        change (r.survivorMean a q b C s ∘ r.inv s) z*φ z+diskRechartShift r a q b s z*φ z = _
        rw [← add_mul]
        by_cases hz : z∈D
        · rw [h z hz]
        · have h0 : φ z=0 := φ.zero_on_compl (by change z∉points dWin; rw [points_diskWin];exact hz)
          simp [h0]
    · apply IGBlueprint.Lib.N4_6FieldCompose.integrable_mul_test
      rw [points_diskWin]
      have hcont : ContinuousOn (r.survivorMean a q b C s) (r.dom s) :=
        fun z hz => ((survivorMean_harmonic r hc a q b C s) z hz).1.continuousAt.continuousWithinAt
      exact hcont.comp (radialInv_differentiableOn (contW hc s)).continuousOn (RadGen.bijOn_radialInv (contW hc s)).mapsTo
    · exact IGBlueprint.Lib.N4_6FieldCompose.integrable_mul_test (points_diskWin.symm ▸ hShift) φ
  · have hh := zeroGFFTestCov_conformal hbij φ φ
    change greenCov (r.dom s) ψU ψU=greenCov (points dWin) φ φ at hh
    rw [points_diskWin] at hh
    unfold greenCov at *
    rw [hψ]
    exact hh

  · intro z
    by_cases hz : z∈r.dom s
    · rw [if_pos hz,hψ]
      change (U:Set ℂ).indicator (fun y => ‖deriv (Function.invFunOn (r.inv s) (points dWin)) y‖^2 *
        φ (Function.invFunOn (r.inv s) (points dWin) y)) z = _
      rw [indicator_of_mem (show z∈(U:Set ℂ) from hz)]
      have hEq : EqOn (Function.invFunOn (r.inv s) (points dWin)) (r.g s) (r.dom s) := by
        intro y hy
        obtain ⟨x,hx,rfl⟩ := hbij.2.surjOn hy
        have hleft : Function.invFunOn (r.inv s) (points dWin) (r.inv s x)=x := hbij.2.injOn.leftInvOn_invFunOn hx
        exact hleft.trans ((RadGen.invOn_radial (contW hc s)).1 (points_diskWin ▸ hx)).symm
      have hN : r.dom s∈𝓝 z := (RadGen.isOpen_radialDomain (contW hc s)).mem_nhds hz
      have heq : Function.invFunOn (r.inv s) (points dWin)=ᶠ[𝓝 z] r.g s := Filter.mem_of_superset hN hEq
      have hD : deriv (Function.invFunOn (r.inv s) (points dWin)) z=deriv (r.g s) z := heq.deriv_eq
      rw [hD,hEq hz]
    · rw [if_neg hz]
      exact image_eq_zero_of_notMem_tsupport (fun h => hz (hS h))

/-- A test in the continuation disk has an old ambient test supported
inside the active domain, with exact transformation of field, all future
Poisson factors, and the conditional initial harmonic mean. -/
theorem exists_diskRechartTest {r : Radial} (hc : Continuous r.W) (a : CircleWord) (q b C : ℝ)
    (s : ℝ≥0) (φ : DiskTest) :
    ∃ ψ : DiskTest,tsupport ψ⊆r.dom s ∧
      (∀ h : DiskField,r.rechart (a.strength q) (chi q) b s h φ=h ψ+against (diskRechartShift r a q b s) φ) ∧
      (∀ t : ℝ≥0,against (r.poisson (s+t)) ψ=against ((r.rest s).poisson t) φ) ∧
      against (r.survivorMean a q b C s) ψ+against (diskRechartShift r a q b s) φ=against ((r.atCut a s).harmonic q C) φ ∧
      greenCov (r.dom s) ψ ψ=greenCov D φ φ := by
  obtain ⟨ψ,hS,hF,hP,hM,hCov,_⟩ := exists_diskRechartTest_read hc a q b C s φ
  exact ⟨ψ,hS,hF,hP,hM,hCov⟩

end IGBlueprint.Lib.N21_1Pair
