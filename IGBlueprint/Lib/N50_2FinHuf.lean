import IGBlueprint.Lib.N50_2FinHul
import IGBlueprint.Lib.N50_2FinDefs
import IGBlueprint.Lib.N14_1LocalField

/-!
# Node 50.2: capacity, chart, word and field of a cut with the hull of a stage
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_2Fin
open IGBlueprint.Lib.N29_4Fin (Kf Gf Lf)
open IGBlueprint.Lib.N29_8Fin (Fi)
open IGBlueprint.Lib.StrongMarkov (GoodSt)
open InteractingSLE.MartChar.RealFlow (rightImg)
open InteractingSLE (IsMapOut isMapOut_fwdMap hcap_fwdHull isHPHull_fwdHull IsHPHull)
open QuantumZipper (fwdHull fwdMap fwdMapInv logDerivFwd)

theorem hcapOf_eq {K L : Set ℂ} (h : K = L) (hK : IsHPHull K) (hL : IsHPHull L) : Hydro.hcapOf K hK = Hydro.hcapOf L hL := by
  subst h; rfl

namespace Fits
variable {A : Curve} {b : Stage} {T : ℝ≥0} (F : Fits A b T)
include F

/-- **The capacity.** -/
theorem cap : A.halfCut.cap 1 = T := by
  have hv := F.cut.valid
  have h1 := N29_3.two_mul_eq_hcap hv.1 (t := 1) (c := (vp A).cap 1) (f := (vp A).f 1) (by
    have := N29_4Fin.hydro hv 1
    rwa [← N29_4Fin.ext_eq hv] at this) (N29_4Fin.hull hv 1)
  replace h1 := h1.trans (hcapOf_eq F.hull (N29_4Fin.hull hv 1) (isHPHull_fwdHull F.dc T.coe_nonneg))
  have h2 : Hydro.hcapOf _ (isHPHull_fwdHull F.dc T.coe_nonneg) = 2 * (T : ℝ) := hcap_fwdHull F.dc F.dz T.coe_nonneg
  rw [h2] at h1
  have h3 : (vp A).cap 1 = A.halfCut.cap 1 := by unfold HalfPath.cap; rw [vp_data]
  rw [← h3]
  exact_mod_cast mul_left_cancel₀ two_ne_zero h1

theorem mapE : EqOn (Gf (vp A) 1) (fun z => fwdMap b.toDrive.realDriver T z + b.W T) (H \ Kf (vp A) 1) := by
  have hv := F.cut.valid
  have h1 := isMapOut_fwdMap F.dc F.dz T.coe_nonneg
  rw [← F.hull] at h1
  have h2 := IsMapOut.eqOn (N29_4Fin.hull hv 1) (N29_4Fin.mapOut hv 1) h1
  have h3 : b.toDrive.realDriver T = b.W T := by show b.W (T : ℝ).toNNReal = _; rw [Real.toNNReal_coe]
  intro z hz
  have := h2 hz
  rwa [h3] at this

theorem unzip_mem {z : ℂ} (hz : z ∈ H) : b.unzip T z ∈ H \ Kf (vp A) 1 ∧ fwdMap b.toDrive.realDriver T (b.unzip T z) = z := by
  rw [F.hull]
  exact ⟨QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull F.dc F.dz T.coe_nonneg hz, QuantumZipper.RS.fwdMap_fwdMapInv F.dc F.dz T.coe_nonneg hz⟩

/-- **The chart inside.** -/
theorem chart {z : ℂ} (hz : z ∈ H) : Fc A (z + b.W T) = b.unzip T z := by
  obtain ⟨h1, h2⟩ := F.unzip_mem hz
  have h3 := F.mapE h1
  simp only [h2] at h3
  rw [Fc_eq, ← h3]
  exact N29_8Fin.Fi_Gf F.cut.valid h1

/-- **The chart on the closed half.** -/
theorem chartC : EqOn (A.hydroChart ∘ translate (b.W T)) (b.zipChart T) (closure half) := by
  have hc := LiftedFuture.zipChart_spec F.good F.pos
  have hh := F.cut.hydroAt.hydro
  have him : ((b.W T : ℝ) : ℂ).im = 0 := Complex.ofReal_im _
  have hcont : ContinuousOn (A.hydroChart ∘ translate (b.W T)) (closure half) :=
    hh.1.2.comp (N5_2.continuous_translate _).continuousOn (N5_2L.translate_closure him)
  have e : EqOn (A.hydroChart ∘ translate (b.W T)) (b.zipChart T) half := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' : z + b.W T ∈ H := by
      show 0 < (z + (b.W T : ℂ)).im
      rw [Complex.add_im, him, add_zero]; exact hz
    show A.hydroChart (pt (z + b.W T)) = b.zipChart T (pt z)
    rw [hc.2 z hz, N59_2Fin.hydroChart_pt F.cut.hydroAt (le_of_lt hz')]
    exact congrArg pt (F.chart hz)
  exact e.of_subset_closure hcont hc.1 subset_closure le_rfl

/-- **The field.** -/
theorem field (K : ℝ) (g : HField) : moveField hWin (b.W T) 0 (A.hydroField K g) = b.active K g T := by
  have hC := F.cut.conf
  have hv := F.cut.valid
  have hsh : ∀ z ∈ H, z + (b.W T : ℂ) ∈ H := fun z hz => by
    show 0 < (z + (b.W T : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz
  have hmH : MapsTo (Fc A) H H := fun z hz => Fc_mem F.cut hz
  rw [hydroField_eq]
  unfold moveField coordField Stage.active
  have hac : ContinuousOn (fun z => -chi K * Ac A z) H := continuousOn_const.mul F.cut.lift.1
  have hbc : ContinuousOn (fun _ : ℂ => (0 : ℝ)) H := continuousOn_const
  rw [N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := hWin) hC.1 hC.2.injOn hmH hac
    (by fun_prop) (add_left_injective _).injOn hsh hbc]
  refine N14_1.pullAdd_congrOn (V := hWin) (fun z hz => F.chart hz) (fun z hz => ?_) g
  obtain ⟨h1, -⟩ := F.unzip_mem hz
  have h2 : (Lf (vp A) 1) (b.unzip T z) = logDerivFwd b.toDrive.realDriver T (b.unzip T z) := by
    have h3 := InteractingSLE.Sec7.ReverseArc.isCanonicalDerivLog_logDerivFwd F.dc F.dz T.coe_nonneg
    rw [← F.hull] at h3
    refine (N29_4Fin.canon hv 1).eqOn (h3.congr (N29_4Fin.hull hv 1) fun w hw => ?_) (N29_4Fin.hull hv 1) (N29_4Fin.mapOut hv 1) h1
    rw [F.mapE hw]
    have h3 : b.toDrive.realDriver T = b.W T := by show b.W (T : ℝ).toNNReal = _; rw [Real.toNNReal_coe]
    rw [h3]
  show -chi K * Ac A (z + b.W T) + 0 = chi K * (logDerivFwd b.toDrive.realDriver T (b.unzip T z)).im
  have h4 : Ac A (z + b.W T) = -(Lf (vp A) 1 (b.unzip T z)).im := by
    unfold Ac
    rw [F.chart hz, ← vp_arg, N29_4Fin.argDeriv_eq hv]
    rw [N29_4Fin.ext_eq hv]; exact h1
  rw [h4, h2]; ring

theorem lt : A.endImage .left < A.endImage .right := by
  have h := (IGBlueprint.n29_3 (vp A) F.cut.valid).2.2.2.2.2.2.1 1
  rw [vp_edge, vp_edge] at h
  refine h ?_
  have h3 : (vp A).cap 1 = A.halfCut.cap 1 := by unfold HalfPath.cap; rw [vp_data]
  rw [h3, F.cap]; exact F.pos

/-- The tip lies between the two edges. -/
theorem mem : A.endImage .left ≤ b.W T ∧ b.W T ≤ A.endImage .right := by
  obtain ⟨l, r, S, R, L⟩ := F.exists_max
  have h3 : b.toDrive.realDriver T = b.W T := by show b.W (T : ℝ).toNNReal = _; rw [Real.toNNReal_coe]
  rw [F.left, F.right, L.low L.nn, R.low R.nn, ← h3]
  exact ⟨L.lo_le, R.le_hi⟩

/-- **The word.** -/
theorem word {K : ℝ} {B : ℝ≥0 → ℝ} (hp : InteractingSLE.IsIntegratedSLEPath K (criticalPair K).xL (criticalPair K).xR (criticalPair K).ρL
    (criticalPair K).ρR b.W (fun i => b.toDrive.left (criticalPair K) i) (fun j => b.toDrive.right (criticalPair K) j) B b.life) :
    b.reword (criticalPair K) T = ⟨[(A.endImage .left - b.W T, crit K)], [(A.endImage .right - b.W T, crit K)]⟩ := by
  obtain ⟨hR, hL⟩ := N4_6ForwardMarks.force_images_actual F.good.2.2.1.1 hp (t := T) (by rw [F.good.2.1]; exact ENNReal.coe_lt_top)
  have h1 : b.toDrive.right (criticalPair K) (0 : Fin 1) T = A.endImage .right := by rw [F.right]; exact hR (0 : Fin 1)
  have h2 : b.toDrive.left (criticalPair K) (0 : Fin 1) T = A.endImage .left := by rw [F.left]; exact hL (0 : Fin 1)
  rw [← h1, ← h2]
  rfl

end Fits
end IGBlueprint.Lib.N50_2Fin
