import IGBlueprint.Lib.N79_1FomCon
import IGBlueprint.Lib.N27_1DiskCongr

/-!
# Node 79.1, `ForeMoveStep` from its open parts

`foreMoveStep_of`: given the coupling of the two paths, the conditional laws of the two fields given the paths differ by a Cameron-Martin shift off the disc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fom

open IGBlueprint IGBlueprint.Lib.N79_1F IGBlueprint.Lib.N37_4Fin IGBlueprint.Lib.N79_1Fof N21_1Pair
open InteractingSLE.GFF (testIncl coe_testIncl)

/-- The driver up to `T` at rational times, read from the record. -/
def recDrive (_T : ℝ≥0) (x : Rec) (r : ℚ) : ℝ := x.2.1.1 (r : ℝ).toNNReal

theorem recDrive_meas (T : ℝ≥0) : Measurable (recDrive T) :=
  Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_snd.fst.fst

theorem recDrive_eq (T : ℝ≥0) (a : CircleWord) (r : Radial) (x : ℚ) : recDrive T (r.record a T) x = r.W (min (x : ℝ).toNNReal T) := by
  show r.W (min T (x : ℝ).toNNReal) = _
  rw [min_comm]

/-- The event read from the record and the field. -/
def recSet (T : ℝ≥0) (V : Window) (S : Set ((ℚ → ℝ) × Fld V)) : Set (Rec × DiskField) := {p | (recDrive T p.1, restrictField V p.2) ∈ S}

theorem recSet_meas {T : ℝ≥0} {V : Window} (hV : V ≤ dWin) {S : Set ((ℚ → ℝ) × Fld V)} (hS : MeasurableSet S) : MeasurableSet (recSet T V S) :=
  (((recDrive_meas T).comp measurable_fst).prodMk ((N2_3R.measurable_restrictField hV).comp measurable_snd)) hS

/-- A law of pairs of continuous paths is almost standard. -/
theorem stdAe_two {J : Measure (Radial × Radial)} (h1 : ∀ᵐ z ∂J, z.1 ∈ N21_3.Cset) (h2 : ∀ᵐ z ∂J, z.2 ∈ N21_3.Cset) : N22_1Fin.StdAe J :=
  ⟨RadialCode × RadialCode, inferInstance, inferInstance, fun z => (encodeRadial z.1, encodeRadial z.2), fun c => (decodeRadial c.1, decodeRadial c.2),
    (measurable_encodeRadial.comp measurable_fst).prodMk (measurable_encodeRadial.comp measurable_snd),
    (measurable_decodeRadial.comp measurable_fst).prodMk (measurable_decodeRadial.comp measurable_snd), by
      filter_upwards [h1, h2] with z g1 g2
      exact Prod.ext (decodeRadial_encode g1) (decodeRadial_encode g2)⟩

/-- One pair of paths: the conditional law for `w` does not charge the event if the one for `w'` does not. -/
theorem fibre_null {A : Set ℂ} (hA : IsOpen A) (hAD : A ⊆ D) {V : Window} (hV : V ≤ dWin) {ν ν' : Measure DiskField} [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    {M M' : DiskField} (hc : Gau (win A) ν (fun T => T) M) (hc' : Gau (win A) ν' (fun T => T) M') {φ : ℕ → DiskTest}
    (hφ : ∃ c : ℝ, Tendsto (fun p : ℕ × ℕ => greenCov D (φ p.1) (φ p.2)) atTop (𝓝 c))
    (hm : ∀ c : LQGMetric.CoordJ, Tendsto (fun n => greenCov A (φ n) (testIncl V dWin (LQGMetric.comb V c))) atTop
      (𝓝 (M (testIncl V dWin (LQGMetric.comb V c)) - M' (testIncl V dWin (LQGMetric.comb V c)))))
    {S : Set ((ℚ → ℝ) × Fld V)} (hS : MeasurableSet S) (u : ℚ → ℝ) (h : ν' {g | (u, restrictField V g) ∈ S} = 0) :
    ν {g | (u, restrictField V g) ∈ S} = 0 := by
  obtain ⟨c, hφ⟩ := hφ
  have eA : points (win A) = A := hA.interior_eq
  have eD : points dWin = D := RadGen.isOpen_D.interior_eq
  rw [← eD] at hφ
  rw [← eA] at hm
  have hac := fld_ac diskWin_admissible (win_le hAD) hc hc' hφ hV hm
  have hSm : MeasurableSet {g : Fld V | (u, g) ∈ S} := measurable_prodMk_left hS
  have hrm : Measurable (restrictField V : DiskField → Fld V) := N2_3R.measurable_restrictField hV
  have e1 : (ν'.map (restrictField V)) {g : Fld V | (u, g) ∈ S} = 0 := by rw [Measure.map_apply hrm hSm]; exact h
  have e2 := hac e1
  rw [Measure.map_apply hrm hSm] at e2
  exact e2

theorem foreMoveStep_of (h1 : LayerStep) (h2 : PathMoveStep) (h3 : MeanMoveStep) : ForeMoveStep := by
  intro q C α β hq hα hβ L hL w w' v ε T hw hw' hε S hS h
  obtain ⟨φ, hφ⟩ := h1 q w w' ε hq.1 hε
  obtain ⟨J, hJ⟩ := h2 q α β hq hα hβ w w' v ε T hw hw' hε
  have ho := forceWord_ordered (α := α) (β := β) ⟨hw.1.le, hw.2.le⟩
  have ho' := forceWord_ordered (α := α) (β := β) ⟨hw'.1.le, hw'.2.le⟩
  have := hL.1.2 _ ho
  have := hL.1.2 _ ho'
  obtain ⟨M, κ, _, hM, hG, hP⟩ := cond_word hq.1 hL ho (ae_force hq hα hβ hw) T
  obtain ⟨M', κ', _, hM', hG', hP'⟩ := cond_word hq.1 hL ho' (ae_force hq hα hβ hw') T
  have hV : win (D \ closedBall (cis w) ε) ≤ dWin := off_le _
  have hB := recSet_meas (T := T) hV hS
  have hH : ∀ a : CircleWord, Measurable fun y : DiskPair => (y.1.record a T : Rec) := fun a => (measurable_rec a T).comp measurable_fst
  have hrd : ∀ (a : CircleWord) (y : DiskPair), ((y.1.record a T : Rec), y.2) ∈ recSet T _ S ↔ cutRead T (closedBall (cis w) ε) y ∈ S := by
    intro a y
    have e : (recDrive T (y.1.record a T), restrictField (win (D \ closedBall (cis w) ε)) y.2) = cutRead T (closedBall (cis w) ε) y :=
      Prod.ext (funext fun x => recDrive_eq T a y.1 x) rfl
    show (recDrive T (y.1.record a T), restrictField (win (D \ closedBall (cis w) ε)) y.2) ∈ S ↔ _
    rw [e]
  -- the conditional law for the moved word does not charge the event
  have k1 : ∀ᵐ r ∂radial q 0 (forceWord w' v α β), κ' (r.record (forceWord w' v α β) T) (Prod.mk (r.record (forceWord w' v α β) T : Rec) ⁻¹' recSet T _ S) = 0 := by
    refine ae_fst hq.1 hL ho' ?_
    have e1 : ((L (forceWord w' v α β)).map fun y : DiskPair => ((y.1.record (forceWord w' v α β) T : Rec), y.2)) (recSet T _ S) = 0 := by
      rw [Measure.map_apply ((hH _).prodMk measurable_snd) hB]
      refine measure_mono_null (fun y hy => ?_) (ae_iff.1 h)
      exact not_not.2 ((hrd _ y).1 hy)
    rw [hP', Measure.compProd_apply hB, lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hB)] at e1
    exact ae_of_ae_map (hH _).aemeasurable e1
  -- both words in the coupling
  have j1 : ∀ {P : Radial → Prop}, (∀ᵐ r ∂radial q 0 (forceWord w v α β), P r) → ∀ᵐ z ∂J, P z.1 := fun {P} hp => by
    rw [← hJ.fst] at hp; exact ae_of_ae_map measurable_fst.aemeasurable hp
  have j2 : ∀ {P : Radial → Prop}, (∀ᵐ r ∂radial q 0 (forceWord w' v α β), P r) → ∀ᵐ z ∂J, P z.2 := fun {P} hp =>
    ae_of_ae_map measurable_snd.aemeasurable (hJ.snd.ae_le hp)
  have := hJ.prob
  have hd : ∀ χ : Test (win (D \ closedBall (cis w) ε)), Disjoint (tsupport (testIncl _ dWin χ)) (closedBall (cis w) ε) := fun χ => by
    rw [coe_testIncl hV]
    exact disjoint_left.2 fun z hz hz' => (interior_subset (χ.tsupport_subset hz)).2 hz'
  have hc : ∀ᵐ z ∂J, ∀ c : LQGMetric.CoordJ, Off z.1.W w ε T → Tendsto (fun n => greenCov (z.1.residual T) (φ n) (testIncl _ dWin (LQGMetric.comb (win (D \ closedBall (cis w) ε)) c))) atTop
      (𝓝 (M z.1 (testIncl _ dWin (LQGMetric.comb _ c)) - M' z.2 (testIncl _ dWin (LQGMetric.comb _ c)))) :=
    ae_all_iff.2 fun c => h3 q C α β hq hα hβ w w' v ε T hw hw' hε φ hφ J hJ M M' hM hM' _ (hd _)
  have k2 : ∀ᵐ z ∂J, Off z.1.W w ε T →
      κ (z.1.record (forceWord w v α β) T) (Prod.mk (z.1.record (forceWord w v α β) T : Rec) ⁻¹' recSet T _ S) = 0 := by
    filter_upwards [j1 hG, j2 hG', j2 k1, hJ.same, hc] with z g1 g2 g3 g4 g5 hoff
    have hs : EqOn z.1.W z.2.W (Iic T) := fun t ht => g4 hoff t ht
    have hr : z.2.residual T = z.1.residual T := by
      show D \ radialTip z.2.W '' Icc 0 T = D \ radialTip z.1.W '' Icc 0 T
      rw [image_congr fun u hu => (N27_1.DiskCongr.radialTip_congr hs hu.2).symm]
    have hu : recDrive T (z.2.record (forceWord w' v α β) T) = recDrive T (z.1.record (forceWord w v α β) T) := funext fun x => by
      rw [recDrive_eq, recDrive_eq]; exact (hs (min_le_right _ T)).symm
    rw [hr] at g2
    have g3' : κ' (z.2.record (forceWord w' v α β) T) {g : DiskField | (recDrive T (z.2.record (forceWord w' v α β) T), restrictField _ g) ∈ S} = 0 := g3
    rw [hu] at g3'
    exact fibre_null g1.1.1 g1.1.2 hV g1.2 g2.2 hφ.cauchy (fun c => g5 c hoff) hS _ g3'
  -- back to the coupling with the field
  have k3 : ∀ᵐ r ∂radial q 0 (forceWord w v α β), Off r.W w ε T →
      κ (r.record (forceWord w v α β) T) (Prod.mk (r.record (forceWord w v α β) T : Rec) ⁻¹' recSet T _ S) = 0 := by
    rw [← hJ.fst]
    have hcont : ∀ᵐ r ∂J.map Prod.fst, r ∈ N21_3.Cset := by rw [hJ.fst]; exact RepDisk.ae_cont (μ := 0) hq.1 ho
    exact N22_1Fin.ae_map_of_ae' measurable_fst (stdAe_two (j1 (RepDisk.ae_cont (μ := 0) hq.1 ho)) (j2 (RepDisk.ae_cont (μ := 0) hq.1 ho')))
      (N24_2Fin.stdAe_radial hcont) k2
  have hN : MeasurableSet {x : Rec | κ x (Prod.mk x ⁻¹' recSet T _ S) = 0} := Kernel.measurable_kernel_prodMk_left hB (measurableSet_singleton 0)
  have k4 : ∀ᵐ y ∂L (forceWord w v α β), ¬ (κ (y.1.record (forceWord w v α β) T) (Prod.mk (y.1.record (forceWord w v α β) T : Rec) ⁻¹' recSet T _ S) = 0 ∧
      ((y.1.record (forceWord w v α β) T : Rec), y.2) ∈ recSet T _ S) := by
    have e3 : ((L (forceWord w v α β)).map fun y : DiskPair => ((y.1.record (forceWord w v α β) T : Rec), y.2))
        ({p | κ p.1 (Prod.mk p.1 ⁻¹' recSet T _ S) = 0} ∩ recSet T _ S) = 0 := by
      have hN' : MeasurableSet {p : Rec × DiskField | κ p.1 (Prod.mk p.1 ⁻¹' recSet T _ S) = 0} := measurable_fst hN
      rw [hP, Measure.compProd_apply (hN'.inter hB), lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left (hN'.inter hB))]
      refine ae_of_all _ fun x => ?_
      by_cases hx : κ x (Prod.mk x ⁻¹' recSet T _ S) = 0
      · exact measure_mono_null (fun g hg => hg.2) hx
      · refine measure_mono_null (fun g hg => (hx hg.1).elim) (measure_empty (μ := κ x))
    have hN' : MeasurableSet {p : Rec × DiskField | κ p.1 (Prod.mk p.1 ⁻¹' recSet T _ S) = 0} := measurable_fst hN
    rw [Measure.map_apply ((hH _).prodMk measurable_snd) (hN'.inter hB)] at e3
    exact measure_eq_zero_iff_ae_notMem.1 e3
  filter_upwards [k4, fst_ae hL ho k3] with y h4 h5 hoff hy
  exact h4 ⟨h5 hoff, (hrd _ y).2 hy⟩

end IGBlueprint.Lib.N79_1Fom
