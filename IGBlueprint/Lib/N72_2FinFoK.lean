import IGBlueprint.Lib.N72_2FinFoJ
import IGBlueprint.Lib.N24_1FinDrv

/-!
# Node 72.2, FollowStep: the chart driver on the coupled space

The killed driving data of the chart, its trace, and the announced exit clock, as in `N24_1FinDrv`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Set Topology Metric InteractingSLE
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N72_2Fin.Fo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.WinDet IGBlueprint.Lib.GapPath
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.N21_1Pair
open QuantumZipper (fwdMap fwdHull)
open InteractingSLE.MartChar.RealFlow (rightImg)
open IGBlueprint.Lib.N24_1Fin

open ProbabilityTheory
open QuantumZipper (H Hbar)
open InteractingSLE.Sec7.PocketTraversal InteractingSLE.Sec5.Aux61R45
open scoped Classical

variable {q μ : ℝ} {o : Wop} {J : Measure DiskPair}

/-- The chart driver on the coupled space. -/
def Wd (A : GSet q μ o J) (v : ℝ≥0) (x : DiskPair) : ℝ := Wc A v x.1

/-- The exit clock on the coupled space. -/
def ed (A : GSet q μ o J) (x : DiskPair) : ℝ≥0∞ := ec A x.1

section
variable (A : GSet q μ o J) (g : Geo o)

theorem Wd_of (x : DiskPair) (hx : x.1 ∈ A.G) (v : ℝ≥0) : Wd A v x = Do o x.1 v := ite_eq_left hx

theorem ed_of (x : DiskPair) (hx : x.1 ∈ A.G) : ed A x = ENNReal.ofReal (eo o x.1) := ite_eq_left hx

theorem ed_ne_top (x : DiskPair) : ed A x ≠ ⊤ := by
  show ec A x.1 ≠ ⊤
  unfold ec
  split_ifs
  · exact ENNReal.ofReal_ne_top
  · exact ENNReal.one_ne_top

include g

theorem Wd_zero (x : DiskPair) : Wd A 0 x = 0 := by
  by_cases hx : x.1 ∈ A.G
  · rw [Wd_of A x hx, NNReal.coe_zero]
    exact Do_zero (A.good _ hx).reg g
  · exact ite_eq_right hx

theorem Wd_cont (x : DiskPair) : Continuous (Wd A · x) := by
  by_cases hx : x.1 ∈ A.G
  · rw [show (Wd A · x) = fun v : ℝ≥0 => Do o x.1 v from funext (Wd_of A x hx)]
    exact (Do_cont (A.good _ hx).reg g).comp NNReal.continuous_coe
  · rw [show (Wd A · x) = fun _ => 0 from funext fun v => ite_eq_right hx]
    exact continuous_const

theorem Wd_frozen (x : DiskPair) (t : ℝ≥0) (ht : ed A x ≤ t) : Wd A t x = Wd A (ed A x).toNNReal x := by
  by_cases hx : x.1 ∈ A.G
  · have h := (A.good _ hx).reg
    obtain ⟨B, hB⟩ := (A.good _ hx).sol
    rw [ed_of A x hx] at ht ⊢
    have h1 : eo o x.1 ≤ t := by
      have := ENNReal.toReal_mono ENNReal.coe_ne_top ht
      rwa [ENNReal.coe_toReal, ENNReal.toReal_ofReal (h.eo_pos g).le] at this
    rw [Wd_of A x hx, Wd_of A x hx, h.Do_τo g hB, h.Do_τo g hB]
    have e : ((ENNReal.ofReal (eo o x.1)).toNNReal : ℝ) = eo o x.1 := by
      rw [ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_ofReal (h.eo_pos g).le]
    have : τo o x.1 t = τo o x.1 (ENNReal.ofReal (eo o x.1)).toNNReal := by
      unfold τo
      rw [e, min_eq_right h1, min_self]
    rw [this]
  · rw [show Wd A t x = 0 from ite_eq_right hx, show Wd A _ x = 0 from ite_eq_right hx]

omit g in
/-- The raw history of the chart driver and its clock. -/
def GG (_ : Geo o) : Filtration ℝ≥0 (inferInstance : MeasurableSpace DiskPair) where
  seq v := ⨆ (u : ℝ≥0) (_ : u ≤ v), (MeasurableSpace.comap (Wd A u) inferInstance ⊔
    MeasurableSpace.generateFrom {{x | (u : ℝ≥0∞) < ed A x}})
  mono' s t hst := iSup₂_le fun u hu => le_iSup₂_of_le u (hu.trans hst) le_rfl
  le' v := iSup₂_le fun u _ => sup_le
    (measurable_iff_comap_le.1 ((measurable_Wc A ‹Geo o› u).comp measurable_fst))
    (MeasurableSpace.generateFrom_le fun B hB => by
      rw [mem_singleton_iff.1 hB]
      exact measurable_fst (measurableSet_lt_ec A ‹Geo o› u))

theorem GG_le (v : ℝ≥0) : GG A g v ≤ MM A g v :=
  iSup₂_le fun u hu => sup_le (measurable_iff_comap_le.1 (meas_Wc A g hu))
    (MeasurableSpace.generateFrom_le fun B hB => by
      rw [mem_singleton_iff.1 hB]; exact meas_lt_ec A g hu)

theorem adapted_Wd : StronglyAdapted (GG A g) (Wd A) := fun v => by
  have h1 : Measurable[GG A g v] (Wd A v) := measurable_iff_comap_le.2
    (le_sup_left.trans (le_iSup₂_of_le (f := fun (u : ℝ≥0) (_ : u ≤ v) =>
      (MeasurableSpace.comap (Wd A u) inferInstance ⊔
        MeasurableSpace.generateFrom {{x | (u : ℝ≥0∞) < ed A x}})) v le_rfl le_rfl))
  exact h1.stronglyMeasurable

theorem stopping_ed : IsStoppingTime (GG A g) (fun x => (ed A x : WithTop ℝ≥0)) := fun v => by
  have h1 : MeasurableSet[GG A g v] {x | (v : ℝ≥0∞) < ed A x} :=
    (le_sup_right.trans (le_iSup₂_of_le (f := fun (u : ℝ≥0) (_ : u ≤ v) =>
      (MeasurableSpace.comap (Wd A u) inferInstance ⊔
        MeasurableSpace.generateFrom {{x | (u : ℝ≥0∞) < ed A x}})) v le_rfl le_rfl)) _
      (MeasurableSpace.measurableSet_generateFrom (mem_singleton _))
  have h2 := h1.compl
  convert h2 using 1
  ext x
  simp only [mem_ofPred_eq, mem_compl_iff, not_lt]
  rfl

theorem before_Wd : AdaptedBefore (GG A g) (ed A) (Wd A) :=
  MartChar.adaptedBefore_of_stronglyAdapted (stopping_ed A g) (adapted_Wd A g)

theorem before_R (j : Fin o.word.right.length) :
    AdaptedBefore (GG A g) (ed A) (geomRW (Wd A) (fun _ => o.word.xR) j) :=
  MartChar.adaptedBefore_of_stronglyAdapted (stopping_ed A g)
    (stronglyAdapted_geomRW (adapted_Wd A g) (Wd_cont A g) measurable_const j)

theorem before_L (j : Fin o.word.left.length) :
    AdaptedBefore (GG A g) (ed A) (geomLW (Wd A) (fun _ => o.word.xL) j) :=
  MartChar.adaptedBefore_of_stronglyAdapted (stopping_ed A g)
    (stronglyAdapted_geomLW (adapted_Wd A g) (Wd_cont A g) measurable_const j)

theorem killed_Wd : IsMeasurableKilledDriving (Wd A) (geomLW (Wd A) fun _ => o.word.xL)
    (geomRW (Wd A) fun _ => o.word.xR) (ed A) :=
  Coupling.isMeasurableKilledDriving_of_adaptedBefore (before_Wd A g) (before_L A g) (before_R A g)

theorem kdf_le (v : ℝ≥0) : killedDrivingFiltration (killed_Wd A g) v ≤ MM A g v :=
  (Ito.killedDrivingFiltration_le (before_Wd A g) (before_L A g) (before_R A g) (killed_Wd A g) v).trans
    (GG_le A g v)

theorem null_le_MM (v : ℝ≥0) : Ito.nullSets J ≤ MM A g v :=
  MeasurableSpace.generateFrom_le fun N hN => IGBlueprint.Lib.N42_1Fin.readSigma_null N hN.1 hN.2

theorem raw_le (v : ℝ≥0) : Ito.nullAugmented (killedDrivingFiltration (killed_Wd A g)) J v ≤ MM A g v :=
  sup_le (kdf_le A g v) (null_le_MM A g v)

theorem aug_le {r s : ℝ≥0} (hrs : r < s) :
    usualAugmentation (killedDrivingFiltration (killed_Wd A g)) J r ≤ MM A g s :=
  (Restart.DomainMarkov.usualAugmentation_le_nullAugmented _ hrs).trans (raw_le A g s)

theorem ae_trace : ∀ᵐ x ∂J, IsGeneratingTrace (Wd A · x) (ed A x) (fun v => ηo o x.1 v) := by
  filter_upwards [A.ae] with x hx
  rw [ed_of A x hx]
  exact (A.good _ hx).reg.trace g (Wd_of A x hx)

theorem ae_inside : ∀ᵐ x ∂J, ∀ s : ℝ≥0, (s : ℝ≥0∞) < ed A x → ηo o x.1 s ∈ o.V := by
  filter_upwards [A.ae] with x hx s hs
  have h := (A.good _ hx).reg
  have h1 : (s : ℝ) < eo o x.1 := (lt_ec' A s hx).1 hs
  exact (h.ηo_mem g ⟨s.coe_nonneg, h1.le⟩).2 h1

theorem ae_exit : ∀ᵐ x ∂J, ηo o x.1 ((ed A x).toNNReal : ℝ≥0) ∉ o.V := by
  filter_upwards [A.ae] with x hx
  have h := (A.good _ hx).reg
  rw [ed_of A x hx, ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_ofReal (h.eo_pos g).le]
  exact h.ηo_exit g

theorem ae_threshold : ∀ᵐ x ∂J, ed A x ≤ MartChar.thresholdTime o.word.ρL o.word.ρR (Wd A · x)
    (fun i t => geomLW (Wd A) (fun _ => o.word.xL) i t x)
    (fun j t => geomRW (Wd A) (fun _ => o.word.xR) j t x) := by
  filter_upwards [A.ae] with x hx
  obtain ⟨B, hB⟩ := (A.good _ hx).sol
  rw [ed_of A x hx]
  exact (A.good _ hx).reg.le_thresholdTime g (Wd_of A x hx) hB

/-- **The exit clock is announced.** -/
theorem exists_announcing [IsProbabilityMeasure J] :
    ∃ T, Coupling.IsAnnouncingSeq (drivingFiltration J (killed_Wd A g)) J (ed A) T := by
  let D : ClockSource DiskPair :=
    { P := J
      prob := inferInstance
      y := 0
      U := ed A
      W₀ := Wd A
      Γ := fun x v => ηo o x.1 v
      killed := Coupling.isMeasurableKilledDriving_of_adaptedBefore (before_Wd A g)
        (fun i => i.elim0) (fun i => i.elim0)
      regular := ae_of_all _ fun x => ⟨(Wd_cont A g x).continuousOn, Wd_zero A g x⟩
      trace := (ae_trace A g).mono fun x hx => by simpa using hx }
  obtain ⟨Z, hZ0, hZc, hZm, hZe⟩ := D.exists_continuous_adapted_trace
  have : IsProbabilityMeasure D.P := D.prob
  have : D.driving.IsRightContinuous := by
    unfold ClockSource.driving drivingFiltration; infer_instance
  obtain ⟨T, hT⟩ := Restart.FlowStopIdentCMI.exists_isAnnouncingSeq_exitTime (P := D.P) (𝓖 := D.driving)
    hZm hZc (V := o.V) g.V_open g.V_ne (fun ω => by rw [hZ0]; simpa [D] using g.V_zero)
  refine ⟨T, D.announcing_reference (W := Wd A) (fun _ => le_rfl) (Wd_zero A g) (Wd_cont A g)
    (ae_of_all _ fun _ _ _ => rfl) (killed_Wd A g) ?_⟩
  have he : ∀ᵐ x ∂J, exitTime o.V (Z · x) = ed A x := by
    filter_upwards [hZe, ae_inside A g, ae_exit A g] with x h1 h2 h3
    have h1' : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ed A x → Z t x = ηo o x.1 t := h1
    have ht : ((ed A x).toNNReal : ℝ≥0∞) = ed A x := ENNReal.coe_toNNReal (ed_ne_top A x)
    apply le_antisymm
    · rw [← ht]
      refine exitTime_le_of_not_mem ?_
      show Z _ x ∉ _
      rw [h1' _ ht.le]
      exact h3
    · refine le_iInf₂ fun t htn => ?_
      by_contra hc
      rw [not_le] at hc
      refine htn ?_
      show Z t x ∈ _
      rw [h1' _ hc.le]
      exact h2 t hc
  refine ⟨hT.1, hT.2.1, fun n => ?_, ?_⟩
  · filter_upwards [hT.2.2.1 n, he] with x h1 h2
    exact h1.trans_eq h2
  · filter_upwards [hT.2.2.2, he] with x h1 h2 t ht
    exact h1 t (ht.trans_eq h2.symm)

end

end IGBlueprint.Lib.N72_2Fin.Fo
