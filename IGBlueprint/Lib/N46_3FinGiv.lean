import IGBlueprint.Lib.N30_4FinCurChr
import IGBlueprint.Lib.N34_5FinDskLaw
import IGBlueprint.Lib.N34_5FinAsmG
import IGBlueprint.Lib.N37_4FinLawPul
import IGBlueprint.Lib.N48_2FinChr

/-!
# Node 46.3: the conditional law of the plane field in the disk chart of a random domain

`fib_plane_law`: the law in a fibre of the field in the random domain. `given_disk`: if the conditional mean, seen in a random chart from the
disk, is the harmonic function of a word, then the field in the chart is the free field with this mean, given each record which reads the word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real
open SupercriticalConformalCovariance (IsConformalBijection)
open LQGMetric (ZBAdmissible measurable_distOn_apply)

namespace IGBlueprint.Lib.N46_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N34_5Fin (Rcp meas_rcp kern_gff)
open IGBlueprint.Lib.N34_5FinDsk (mob bom bb bij_bb bb_mob neg_law gff_congr)

section Fibre

variable {Ω X S : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace S] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The law of the plane field in the random domain, in a fibre.** -/
theorem fib_plane_law {F : Ω → X} {K : X → Measure PlaneField} {h M : Ω → PlaneField} (hK : Given P F h K) {A : Ω → Window}
    (hA : ∀ᵐ x ∂P, ZBAdmissible (A x) ∧ (points (A x)).Nonempty) (hG : GreenGiven P (readSigma P F) h M (points ∘ A)) :
    ∀ᵐ x ∂P, ∀ m : ℂ → ℝ, LocallyIntegrableOn m (points (A x)) → Represents (M x) (points (A x)) m →
      (K (F x)).map (restrictField (A x)) = gffLaw (A x) m := by
  have hp : ∀ᵐ x ∂P, IsProbabilityMeasure (K (F x)) := ae_of_ae_map hK.1 hK.2.2.2.1
  filter_upwards [N30_4Fin.fib_plane hK hA hG, hA, hp] with x h1 h2 h3 m hm hM
  have hWU : A x ≤ ⊤ := le_top
  refine N27_1Fin.map_eq_gff h2.1 hm (N26_1Fin.gff_of_char h2.1 hm (N2_3R.measurable_restrictField hWU) fun φ => ?_)
  have e : (asTest ⊤ φ : ℂ → ℝ) = φ := N2_3.coe_asTest φ (φ.tsupport_subset.trans hWU)
  have h4 := h1 (asTest ⊤ φ)
  rw [hM _ (by rw [e]; exact φ.tsupport_subset), e] at h4
  rw [← h4]
  refine integral_congr_ae (ae_of_all _ fun T => ?_)
  show cis (restrictField (A x) T φ) = _
  rw [N2_3R.restrictField_apply hWU]

omit [IsProbabilityMeasure P] in
theorem given_ker {Y : Type} [MeasurableSpace Y] {F : Ω → X} {G : Ω → Y} {K K' : X → Measure Y} (h : Given P F G K) (hK : Measurable K')
    (e : ∀ᵐ x ∂P, K (F x) = K' (F x)) : Given P F G K' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hs : MeasurableSet {y | IsProbabilityMeasure (K' y)} := by
    have h1 : {y | IsProbabilityMeasure (K' y)} = (fun y => K' y univ) ⁻¹' {1} := by
      ext x; exact ⟨fun h => h.measure_univ, fun h => ⟨h⟩⟩
    rw [h1]
    exact ((Measure.measurable_coe MeasurableSet.univ).comp hK) (measurableSet_singleton _)
  refine ⟨h1, h2, hK.aemeasurable, (ae_map_iff h1 hs).2 ?_, fun A B hA hB => ?_⟩
  · filter_upwards [e, ae_of_ae_map h1 h4] with x a b
    rw [← a]; exact b
  · rw [h5 A B hA hB]
    exact lintegral_congr_ae (ae_restrict_of_ae (e.mono fun x hx => by simp only [hx]))

omit [IsProbabilityMeasure P] in
theorem given_push {Y Y' : Type} [MeasurableSpace Y] [MeasurableSpace Y'] {F : Ω → X} {G : Ω → Y} {K : X → Measure Y} (h : Given P F G K)
    {Φ : Y → Y'} (hΦ : Measurable Φ) : Given P F (fun x => Φ (G x)) fun y => (K y).map Φ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, hΦ.comp_aemeasurable h2, (Measure.measurable_map Φ hΦ).comp_aemeasurable h3,
    h4.mono fun y hy => (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).2 hy, fun A B hA hB => ?_⟩
  rw [show {ω | F ω ∈ A ∧ Φ (G ω) ∈ B} = {ω | F ω ∈ A ∧ G ω ∈ Φ ⁻¹' B} from rfl, h5 A _ hA (hΦ hB)]
  refine lintegral_congr fun x => ?_
  rw [Measure.map_apply hΦ hB]

end Fibre

/-! ### The fixed map from the half plane to the disk -/

theorem I_mem : Complex.I ∈ H := by show (0 : ℝ) < Complex.I.im; simp

def cy (ζ : ℂ) : ℂ := cis 0 * mob Complex.I ζ
def cb : ℂ → ℂ := bb Complex.I 0

theorem dpts : points dWin = D := N21_1Pair.points_diskWin

theorem cb_bij : IsConformalBijection cb (points dWin) (points hWin) := by rw [dpts]; exact bij_bb I_mem

theorem cy_cb {w : ℂ} (hw : w ∈ D) : cy (cb w) = w := bb_mob I_mem hw

theorem cb_cy {ζ : ℂ} (h : ζ ∈ H) : cy ζ ∈ D ∧ cb (cy ζ) = ζ := by
  obtain ⟨w, hw, rfl⟩ := (bij_bb (θ := 0) I_mem).2.surjOn h
  have h1 : cy (bb Complex.I 0 w) = w := cy_cb hw
  rw [h1]; exact ⟨hw, rfl⟩

theorem cy_bij : IsConformalBijection cy (points hWin) (points dWin) := by
  rw [dpts]
  refine ⟨fun ζ hζ => ?_, fun ζ hζ => (cb_cy hζ).1, fun ζ hζ ζ' hζ' h => ?_, fun w hw => ⟨cb w, (bij_bb I_mem).2.mapsTo hw, cy_cb hw⟩⟩
  · have h1 : DifferentiableAt ℂ (mob Complex.I) ζ := (N34_5FinDsk.hasDeriv_mob I_mem (le_of_lt hζ)).differentiableAt
    exact (h1.const_mul _).differentiableWithinAt
  · rw [← (cb_cy hζ).2, h, (cb_cy hζ').2]

/-- The field in the half plane, from the field in the disk, and back. -/
def toH (T : DiskField) : HField := pullAdd hWin cy (fun _ => 0) (-T)
def toD (T : HField) : DiskField := -(pullAdd dWin cb (fun _ => 0) T)

theorem meas_neg {U : Window} : Measurable fun T : Fld U => -T := N25_2.measurable_fld_iff.2 fun φ => (N25_2.measurable_eval φ).neg

theorem meas_toH : Measurable toH := (N9_5Fin.meas_pull cy_bij continuousOn_const).comp meas_neg

theorem meas_toD : Measurable toD := meas_neg.comp (N9_5Fin.meas_pull cb_bij continuousOn_const)

theorem law_toH {m : ℂ → ℝ} (hm : ContinuousOn m D) : (gffLaw dWin m).map toH = gffLaw hWin fun ζ => -m (cy ζ) := by
  have hm' : ContinuousOn m (points dWin) := by rw [dpts]; exact hm
  have e : (gffLaw dWin m).map toH = ((gffLaw dWin m).map fun T => -T).map (pullAdd hWin cy fun _ => 0) := by
    rw [Measure.map_map (N9_5Fin.meas_pull cy_bij continuousOn_const) meas_neg]; rfl
  rw [e, neg_law N31_1Fin.dwin_adm hm', N9_5Fin.pull_law (m := fun x => -m x) N31_1Fin.dwin_adm N7_1F.hWin_adm cy_bij hm'.neg continuousOn_const]
  simp only [add_zero]

theorem law_toD {m : ℂ → ℝ} (hm : ContinuousOn m D) : (gffLaw hWin fun ζ => -m (cy ζ)).map toD = gffLaw dWin m := by
  have hm' : ContinuousOn m (points dWin) := by rw [dpts]; exact hm
  have h1 : ContinuousOn (fun ζ => -m (cy ζ)) (points hWin) := (hm'.comp cy_bij.1.continuousOn cy_bij.2.mapsTo).neg
  have h2 : ContinuousOn (fun w => -m (cy (cb w)) + 0) (points dWin) := (h1.comp cb_bij.1.continuousOn cb_bij.2.mapsTo).add continuousOn_const
  have e : (gffLaw hWin fun ζ => -m (cy ζ)).map toD = ((gffLaw hWin fun ζ => -m (cy ζ)).map (pullAdd dWin cb fun _ => 0)).map fun T => -T := by
    rw [Measure.map_map meas_neg (N9_5Fin.meas_pull cb_bij continuousOn_const)]; rfl
  rw [e, N9_5Fin.pull_law (m := fun ζ => -m (cy ζ)) N7_1F.hWin_adm N31_1Fin.dwin_adm cb_bij h1 continuousOn_const, neg_law N31_1Fin.dwin_adm h2]
  refine gff_congr N31_1Fin.dwin_adm h2.neg fun w hw => ?_
  rw [dpts] at hw
  show -(-m (cy (cb w)) + 0) = m w
  rw [cy_cb hw]; ring

/-- The field in a chart from the disk, through the half plane. -/
theorem toD_pull {F : ℂ → ℂ} {β : ℂ → ℝ} {A : Window} (hF : IsConformalBijection F D (points A)) (hβ : ContinuousOn β D) (T : PlaneField) :
    toD (pullAdd hWin (F ∘ cy) (fun ζ => -β (cy ζ)) T) = pullAdd dWin F β (-T) := by
  have hF' : IsConformalBijection F (points dWin) (points A) := by rw [dpts]; exact hF
  have hβ' : ContinuousOn β (points dWin) := by rw [dpts]; exact hβ
  have h1 := hF'.1.comp cy_bij.1 cy_bij.2.mapsTo
  have h2 := hF'.2.injOn.comp cy_bij.2.injOn cy_bij.2.mapsTo
  have h3 : ContinuousOn (fun ζ => -β (cy ζ)) (points hWin) := (hβ'.comp cy_bij.1.continuousOn cy_bij.2.mapsTo).neg
  unfold toD
  rw [N4_6FieldCompose.pullAdd_comp (U := ⊤) h1 h2 (mapsTo_univ _ _) h3 cb_bij.1 cb_bij.2.injOn cb_bij.2.mapsTo continuousOn_const]
  rw [N21_2Fin.pullAdd_congr_window (f := (F ∘ cy) ∘ cb) (g := F) (b := fun w => -β w) T
    (fun w hw => congrArg F (cy_cb (dpts ▸ hw))) (fun w hw => by
      show -β (cy (cb w)) + 0 = -β w
      rw [cy_cb (dpts ▸ hw), add_zero])]
  obtain ⟨Q, hQ, -, hQ2⟩ := PlaneTurn.pullAdd_formula_with_testValues (U := ⊤) (V := dWin) hF'.1 hF'.2.injOn (mapsTo_univ _ _)
  refine N25_2.fld_ext fun φ => ?_
  show -(pullAdd dWin F (fun w => -β w) T φ) = _
  rw [hQ2 (fun w => -β w) hβ'.neg, hQ2 _ hβ']
  show -(T (Q φ) + _) = -(T (Q φ)) + _
  simp only [neg_mul, integral_neg]
  ring

section Main

variable {Ω X S : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace S] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The field in the disk chart, given a record.** -/
theorem given_disk {D₀ M : Ω → PlaneField} (hD : AEMeasurable D₀ P) {Z : Ω → X} (hZ : AEMeasurable Z P) {A : Ω → Window}
    (hA : ∀ᵐ x ∂P, ZBAdmissible (A x) ∧ (points (A x)).Nonempty) (hG : GreenGiven P (readSigma P Z) D₀ M (points ∘ A))
    (hH : ∀ᵐ x ∂P, HarmonicDist (M x) (points (A x))) {F : Ω → ℂ → ℂ} {β : Ω → ℂ → ℝ}
    (hF : ∀ᵐ x ∂P, IsConformalBijection (F x) D (points (A x)) ∧ ContinuousOn (β x) D) (r1 : ∀ w ∈ D, Recovers P Z fun x => F x w)
    (r2 : ∀ w ∈ D, Recovers P Z fun x => β x w) {s : Ω → S} (hs : Recovers P Z s) {a : S → CircleWord} (ha : Measurable a) {q C ρ : ℝ}
    (hq : 0 < q) (hw : ∀ᵐ x ∂P, a (s x) ∈ Rcp ρ)
    (hm : ∀ᵐ x ∂P, ∀ ζ ∈ D, -hvalue (M x) (F x ζ) + β x ζ = (a (s x)).harmonic q C ζ) :
    Given P s (fun x => pullAdd dWin (F x) (β x) (-(D₀ x))) fun y => gffLaw dWin ((a y).harmonic q C) := by
  classical
  have i1 : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn (⊤ : Window)
  have i2 : Nonempty PlaneField := ⟨0⟩
  have hK := N22_1Fin.given_condDistrib (P := P) hZ hD
  set K := ProbabilityTheory.condDistrib D₀ Z P with hKd
  have hcyD : ∀ {ζ : ℂ}, ζ ∈ H → cy ζ ∈ D := fun h => (cb_cy h).1
  have hcc : ContinuousOn cy H := cy_bij.1.continuousOn
  have hkg : Measurable fun y : S => gffLaw dWin ((a y).harmonic q C) := (N21_1Pair.measurable_diskGffLaw q C).comp ha
  let κ : S → Measure HField := fun y => if a y ∈ Rcp ρ then (gffLaw dWin ((a y).harmonic q C)).map toH else Measure.dirac 0
  have hκ : Measurable κ := Measurable.ite (ha (meas_rcp ρ)) ((Measure.measurable_map _ meas_toH).comp hkg) measurable_const
  have hκp : ∀ y, IsProbabilityMeasure (κ y) := fun y => by
    by_cases h : a y ∈ Rcp ρ
    · have h1 : IsProbabilityMeasure (gffLaw dWin ((a y).harmonic q C)) := (kern_gff q C ρ hq).2 _ h
      simp only [κ, ite_eq_left h]
      exact (Measure.isProbabilityMeasure_map_iff meas_toH.aemeasurable).2 h1
    · simp only [κ, ite_eq_right h]; infer_instance
  have hru : P.restrict univ = P := Measure.restrict_univ
  -- the harmonic function of the word is continuous
  have hcont : ∀ᵐ x ∂P, ContinuousOn ((a (s x)).harmonic q C) D := by
    filter_upwards [hH, hF, hm] with x ⟨m, h1, h2⟩ h3 h4
    have h5 : ContinuousOn (fun ζ => -m (F x ζ) + β x ζ) D := by
      have h6 : ContinuousOn m (points (A x)) := fun w hw => (h1 w hw).1.continuousAt.continuousWithinAt
      exact (h6.comp h3.1.1.continuousOn h3.1.2.mapsTo).neg.add h3.2
    refine h5.congr fun ζ hζ => ?_
    rw [← h4 ζ hζ, N26_2.hvalue_eq (A x).isOpen (subset_univ _) h1 h2 (h3.1.2.mapsTo hζ)]
  have key := N48_2Fin.given_chart (E := univ) (ψ := fun x => F x ∘ cy) (β := fun x ζ => -β x (cy ζ)) hK
    ⟨univ, @MeasurableSet.univ _ (readSigma P Z), ae_of_all _ fun _ => Iff.rfl⟩ MeasurableSet.univ.nullMeasurableSet
    (hF.mono fun x h _ => ⟨h.1.1.comp cy_bij.1 fun _ => hcyD, h.1.2.injOn.comp cy_bij.2.injOn fun _ => hcyD,
      (h.2.comp hcc fun _ => hcyD).neg⟩)
    (fun w hw => by rw [hru]; exact r1 _ (hcyD hw)) (fun w hw => by
      rw [hru]
      obtain ⟨b1, f, b2, b3⟩ := r2 _ (hcyD hw)
      exact ⟨b1, fun y => -f y, b2.neg, b3.mono fun x h => congrArg Neg.neg h⟩)
    (S := S) (s := s) (by rw [hru]; exact hs) hκ hκp (by
      filter_upwards [fib_plane_law hK hA hG, hH, hF, hm, hA, hw, hcont] with x h1 ⟨m, m1, m2⟩ h3 h4 h5 h6 h7 _ φ
      have hc : ContinuousOn m (points (A x)) := fun w hw => (m1 w hw).1.continuousAt.continuousWithinAt
      have h8 := h1 m (hc.locallyIntegrableOn (A x).isOpen.measurableSet) m2
      have b1 : IsConformalBijection (F x ∘ cy) (points hWin) (points (A x)) := by
        have := cy_bij; rw [dpts] at this
        exact ⟨h3.1.1.comp this.1 this.2.mapsTo, h3.1.2.comp this.2⟩
      have b2 : ContinuousOn (fun ζ => -β x (cy ζ)) (points hWin) := (h3.2.comp hcc fun _ => hcyD).neg
      have e1 : (fun T : PlaneField => pullAdd hWin (F x ∘ cy) (fun ζ => -β x (cy ζ)) T) =
          (pullAdd hWin (F x ∘ cy) fun ζ => -β x (cy ζ)) ∘ restrictField (A x) := funext fun T =>
        N37_4Fin.pull_restrict b1.1 b1.2.injOn b2 le_top b1.2.mapsTo T
      have m3 := N9_5Fin.meas_pull b1 b2
      have m4 := N25_2.measurable_restrictField (le_top : A x ≤ ⊤)
      have e2 : (K (Z x)).map (fun T : PlaneField => pullAdd hWin (F x ∘ cy) (fun ζ => -β x (cy ζ)) T) = κ (s x) := by
        rw [e1, ← Measure.map_map m3 m4, h8, N9_5Fin.pull_law h5.1 N7_1F.hWin_adm b1 hc b2]
        simp only [κ, ite_eq_left h6]
        rw [law_toH h7]
        refine gff_congr N7_1F.hWin_adm ((hc.comp b1.1.continuousOn b1.2.mapsTo).add b2) fun ζ hζ => ?_
        show m (F x (cy ζ)) + -β x (cy ζ) = -(a (s x)).harmonic q C (cy ζ)
        rw [← h4 _ (hcyD hζ), N26_2.hvalue_eq (A x).isOpen (subset_univ _) m1 m2 (h3.1.2.mapsTo (hcyD hζ))]
        ring
      have m5 : Measurable fun T : PlaneField => pullAdd hWin (F x ∘ cy) (fun ζ => -β x (cy ζ)) T := by rw [e1]; exact m3.comp m4
      rw [← e2, integral_map m5.aemeasurable (N48_2Fin.meas_cis_apply φ).aestronglyMeasurable])
  rw [hru] at key
  have h1 := given_ker (given_push key meas_toD) hkg (K' := fun y => gffLaw dWin ((a y).harmonic q C)) (by
    filter_upwards [hw, hcont] with x h1 h2
    simp only [κ, ite_eq_left h1]
    rw [law_toH h2, law_toD h2])
  refine RMk.given_congr h1 (ae_of_all _ fun _ => rfl) (hF.mono fun x h => ?_)
  exact toD_pull h.1 h.2 (D₀ x)

end Main

end IGBlueprint.Lib.N46_3Fin
