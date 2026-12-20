import IGBlueprint.Lib.N4_1RecordForceGeometry
import InteractingSLE.Spec.Sec5.CrossCond
import InteractingSLE.Spec.Coupling.WholeField8Trace
import InteractingSLE.Spec.Coupling.CompactTransfer
import InteractingSLE.Spec.Exist.TransferFilt

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N62_4
open InteractingSLE N4_1

/-- For a killed driver with almost surely continuous live prefixes, adding
its actual geometric force reads does not enlarge the usual driving
filtration. Almost sure equality of the given force coordinates suffices. -/
theorem drivingFiltration_eq_driver {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
    {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
    {ζ : Ω → ℝ≥0∞} (hX : IsMeasurableKilledDriving W VL VR ζ)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (W · ω) {u | (u : ℝ≥0∞)<ζ ω})
    (hforce : ∀ᵐ ω ∂P,∀ r : ℝ≥0, (r : ℝ≥0∞)<ζ ω →
      (∀ i, VL i r ω=recordLeft (xL i) (W · ω) r) ∧
      (∀ j, VR j r ω=recordRight (xR j) (W · ω) r)) :
    drivingFiltration P hX=drivingFiltration P (Sec5.Cond44Ref.isMeasurableKilledDriving_elim0 hX) := by
  classical
  let hX0 := Sec5.Cond44Ref.isMeasurableKilledDriving_elim0 hX
  let D := killedDrivingFiltration hX
  let D0 := killedDrivingFiltration hX0
  have hW := Coupling.adaptedBefore_killedDriving_W hX0
  obtain ⟨N,hNsub,hNm,hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hc)
  have hNc : ∀ᵐ ω ∂P, ω ∉ N := ae_iff.2 (by simpa using hN0)
  have hcont (ω : Ω) (hω : ω ∉ N) : ContinuousOn (W · ω) {u | (u : ℝ≥0∞)<ζ ω} := by
    by_contra hn
    exact hω (hNsub hn)
  unfold drivingFiltration
  apply Exist.usualAugmentation_eq_of_le_nullAugmented
  · intro t
    apply MeasurableSpace.generateFrom_le
    rintro E ⟨r,hr,A,hA,rfl⟩
    let G : Set Ω := {ω | (r : ℝ≥0∞)<ζ ω}
    have hG : MeasurableSet[D0 t] G := by
      have h := hW r univ MeasurableSet.univ
      exact D0.mono hr _ (by simpa [G] using h)
    let M := Ito.nullAugmented D0 P t
    have hNm' : MeasurableSet[M] N := Ito.measurableSet_nullAugmented_of_null hNm hN0 t
    have hG' : MeasurableSet[M] (G ∩ Nᶜ) := (Ito.le_nullAugmented D0 P t _ hG).inter hNm'.compl
    let X (u : ℝ≥0) (ω : Ω) : ℝ := if (r : ℝ≥0∞)<ζ ω ∧ ω ∉ N then W (min u r) ω else 0
    have hXm (u : ℝ≥0) : Measurable[M] (X u) := by
      have hkill := (WholeField.measurable_killedVal hW (min u r)).mono
        ((D0.mono ((min_le_right u r).trans hr)).trans (Ito.le_nullAugmented D0 P t)) le_rfl
      have he : X u = (G ∩ Nᶜ).indicator (fun ω => if ((min u r : ℝ≥0) : ℝ≥0∞)<ζ ω then W (min u r) ω else 0) := by
        funext ω
        by_cases h : (r : ℝ≥0∞)<ζ ω ∧ ω ∉ N
        · have hh := (ENNReal.coe_le_coe.2 (min_le_right u r)).trans_lt h.1
          simp [X,G,h,hh]
        · simp [X,G,h]
      rw [he]
      exact hkill.indicator hG'
    have hXc (ω : Ω) : Continuous (X · ω) := by
      by_cases h : (r : ℝ≥0∞)<ζ ω ∧ ω ∉ N
      · simp only [X,h,if_pos]
        exact (hcont ω h.2).comp_continuous (continuous_id.min continuous_const)
          fun u=>(ENNReal.coe_le_coe.2 (min_le_right u r)).trans_lt h.1
      · simp [X,h,continuous_const]
    let C : Filtration ℝ≥0 M := ⟨fun _=>M,monotone_const,fun _=>le_rfl⟩
    have hXa : Adapted C X := fun u => hXm u
    have hXL (i : Fin nL) : Measurable[M] (fun ω=>recordLeft (xL i) (X · ω) r) :=
      adapted_recordLeft (F := C) hXa hXc (xL i) r
    have hXR (j : Fin nR) : Measurable[M] (fun ω=>recordRight (xR j) (X · ω) r) :=
      adapted_recordRight (F := C) hXa hXc (xR j) r
    let E' : Set Ω := {ω | ω∈G ∧
      (X r ω, fun i=>recordLeft (xL i) (X · ω) r,fun j=>recordRight (xR j) (X · ω) r) ∈ A}
    have hE' : MeasurableSet[M] E' := by
      have hGm := Ito.le_nullAugmented D0 P t _ hG
      letI : MeasurableSpace Ω := M
      exact hGm.inter (((hXm r).prodMk ((measurable_pi_iff.2 hXL).prodMk (measurable_pi_iff.2 hXR))) hA)
    obtain ⟨E₀,hE₀,hEq₀⟩ := Ito.exists_ae_eq_of_measurableSet_nullAugmented hE'
    apply Coupling.measurableSet_nullAugmented_of_ae_eq (𝓕 := D0) (P := P) (u := t)
      (hX r A hA) hE₀
    apply EventuallyEq.trans _ hEq₀
    filter_upwards [hforce,hNc] with ω hω hn
    apply propext
    change ((r : ℝ≥0∞)<ζ ω ∧ (W r ω,(fun i=>VL i r ω),(fun j=>VR j r ω))∈A) ↔ ω∈E'
    by_cases hh : (r : ℝ≥0∞)<ζ ω
    · have hEq : EqOn (W · ω) (X · ω) (Icc 0 r) := by
        intro u hu
        simp [X,hh,hn,min_eq_left hu.2]
      have hL : (fun i=>VL i r ω) = fun i=>recordLeft (xL i) (X · ω) r :=
        funext fun i=> (hω r hh).1 i |>.trans (recordLeft_prefix (hXc ω) hEq _)
      have hR : (fun j=>VR j r ω) = fun j=>recordRight (xR j) (X · ω) r :=
        funext fun j=> (hω r hh).2 j |>.trans (recordRight_prefix (hXc ω) hEq _)
      simp [E',G,X,hh,hn,hL,hR]
    · simp [E',G,hh]
  · intro t
    exact (Sec5.CrossCond.killedDrivingSigma_elim0_le W VL VR ζ t).trans (Ito.le_nullAugmented D P t)

end IGBlueprint.Lib.N62_4
