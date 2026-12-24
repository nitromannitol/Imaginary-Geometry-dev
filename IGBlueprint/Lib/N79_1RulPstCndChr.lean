import IGBlueprint.Lib.N79_1RulPstCndFib
import IGBlueprint.Lib.N79_1RulPstSet
import IGBlueprint.Lib.N79_1RulLawCnd

/-!
# `CondStep`: characters off the two lines

`mul_char`: a local set `A` with mean `M`: on an event of the window the field at `χ` can be replaced by its mean and variance given the rest, also in the
presence of a second test `ψ`. `pair_char`: this for the held line and the stopped line, on an event of the pair.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulPst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Law LQGMetric
open IGBlueprint.Lib.N25_3Fin (wt mean_char norm_wt aesm_mean ae_wt)
open IGBlueprint.Lib.N25_1Fin (egau)

attribute [local instance] LQGMetric.standardBorelSpace_distOn

variable {p : PairParameters} {I : AnnularCut} {second : Bool}

/-- The factor of the test `χ` in the presence of `ψ`: the change of the variance. -/
def ev2 {U : Window} (V : Window) (χ ψ : Test U) : ℂ :=
  egau (greenCov (points V) (χ + ψ : Test U) (χ + ψ : Test U) - greenCov (points V) ψ ψ)

theorem egau_add (s t : ℝ) : egau (s + t) = egau s * egau t := by
  unfold egau
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  congr 2; ring

theorem norm_egau (s : ℝ) : ‖egau s‖ = Real.exp (-(s / 2)) := by
  unfold egau; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

theorem continuous_egau : Continuous egau := by unfold egau; fun_prop

/-- The bound of the factor. -/
def top2 (I : AnnularCut) (ψ : Test I.window) : ℝ := Real.exp (greenCov (points I.window) ψ ψ / 2)

theorem norm_ev2 (hI : I.marked) {V : Window} (hV : V ≤ I.window) (χ ψ : Test I.window) : ‖ev2 V χ ψ‖ ≤ top2 I ψ := by
  unfold ev2 top2
  rw [norm_egau]
  refine Real.exp_le_exp.2 ?_
  have hU := (N79_1PosSta.greenian_window hI).2
  have h1 := N26_1Fin.greenCov_nonneg hU hV (χ + ψ)
  have h2 := N26_1Fin.greenCov_le hU hV ψ
  linarith

theorem one_le_top2 (hI : I.marked) (ψ : Test I.window) : 1 ≤ top2 I ψ := by
  have h1 := N26_1Fin.greenCov_nonneg (N79_1PosSta.greenian_window hI).2 le_rfl ψ
  exact Real.one_le_exp (by positivity)

theorem measurable_ev2 {U : Window} (χ ψ : Test U) : Measurable fun V : Window => ev2 V χ ψ :=
  continuous_egau.measurable.comp ((N25_4Fin.measurable_gc _).sub (N25_4Fin.measurable_gc _))

theorem cis_add' (a b : ℝ) : cis (a + b) = cis a * cis b := by
  unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem norm_cis1 (a : ℝ) : ‖cis a‖ = 1 := N29_8Fin.norm_cis a

/-- **The field at one test, given the rest.** -/
theorem mul_char [IsProbabilityMeasure (I.gaussian p)] (hI : I.marked) {A : Fld I.window → Window} {M : Fld I.window → Fld I.window}
    (hM : LocalMean (bg p I) (I.gaussian p) (fun h => h) A M) (hle : ∀ h, A h ≤ I.window) (χ ψ : Test I.window) {B : Set Window} (hB : MeasurableSet B) :
    ∫ h, wt (A ⁻¹' B) h * cis (h (χ + ψ)) ∂I.gaussian p =
      ∫ h, wt (A ⁻¹' B) h * (cis (M h χ) * ev2 (A h) χ ψ * cis (h ψ)) ∂I.gaussian p := by
  set P := I.gaussian p with hP
  have hbv := bg_valid (p := p) hI
  have h0 := mean_char (Ω := Fld I.window) (P := P) (b := bg p I) hbv aemeasurable_id hM (φ := χ + ψ) trivial hB
  obtain ⟨hA, hMm, hpM, -, hG⟩ := hM
  set F : Fld I.window → Window × Fld (bg p I).U := fun x => (A x, (bg p I).gauge.pin (M x)) with hF
  have hle' := N21_3.readSigma_le P F
  obtain ⟨C, hC, hCE⟩ := ae_wt (hA.2 B hB)
  have hev : ∀ φ : Test I.window, Measurable fun g : Fld I.window => g φ := fun φ => measurable_distOn_apply φ
  have m1 : AEStronglyMeasurable[readSigma P F] (wt (A ⁻¹' B)) P := by
    have h1 : StronglyMeasurable[readSigma P F] (wt C) :=
      Complex.continuous_ofReal.comp_stronglyMeasurable (stronglyMeasurable_one.indicator hC)
    exact h1.aestronglyMeasurable.congr hCE.symm
  have m2 : AEStronglyMeasurable[readSigma P F] (fun h => ev2 (A h) χ ψ) P := by
    have h1 : Measurable fun V : Window => greenCov (points V) (χ + ψ : Test I.window) (χ + ψ : Test I.window) - greenCov (points V) ψ ψ :=
      (N25_4Fin.measurable_gc _).sub (N25_4Fin.measurable_gc _)
    have h2 : AEStronglyMeasurable[readSigma P F] (fun h => greenCov (points (A h)) (χ + ψ : Test I.window) (χ + ψ : Test I.window) -
        greenCov (points (A h)) ψ ψ) P :=
      N22_1Fin.aesm_of_known (h1.comp_aemeasurable hA.1) fun D hD => hA.2 _ (h1 hD)
    exact continuous_egau.comp_aestronglyMeasurable h2
  have m3 := fun φ : Test I.window => aesm_mean (b := bg p I) hbv hpM (φ := φ) trivial
  set W : Fld I.window → ℂ := fun h => wt (A ⁻¹' B) h * (cis (M h χ) * ev2 (A h) χ ψ) * cis (M h ψ) with hW
  have hWm : AEStronglyMeasurable[readSigma P F] W P := (m1.mul ((m3 χ).mul m2)).mul (m3 ψ)
  have hWb : ∀ h, ‖W h‖ ≤ top2 I ψ := fun h => by
    simp only [hW, norm_mul, norm_cis1, one_mul, mul_one]
    calc _ ≤ 1 * top2 I ψ := mul_le_mul (norm_wt _ _) (norm_ev2 hI (hle h) χ ψ) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hd : AEMeasurable (fun h : Fld I.window => h ψ - M h ψ) P := ((hev ψ).aemeasurable).sub ((hev ψ).comp_aemeasurable hMm)
  have h2 := N25_1Fin.integral_mul_condExp hle' hWm hWb (N25_1Fin.integrable_cis hd)
  have e1 : ∫ h, wt (A ⁻¹' B) h * (cis (M h χ) * ev2 (A h) χ ψ * cis (h ψ)) ∂P = ∫ h, W h * cis (h ψ - M h ψ) ∂P := by
    refine integral_congr_ae (ae_of_all _ fun h => ?_)
    show _ = wt (A ⁻¹' B) h * (cis (M h χ) * ev2 (A h) χ ψ) * cis (M h ψ) * cis (h ψ - M h ψ)
    rw [mul_assoc _ (cis (M h ψ)), ← cis_add', add_sub_cancel]; ring
  rw [e1, h2]
  refine h0.trans (integral_congr_ae ?_)
  filter_upwards [hG.2.2 ψ] with h hh
  have hh' : (P[fun h : Fld I.window => cis (h ψ - M h ψ) | readSigma P F]) h = charGaussian 0 (greenCov (points (A h)) ψ ψ) := hh
  rw [hh', N25_1Fin.charGaussian_zero]
  show _ = wt (A ⁻¹' B) h * (cis (M h χ) * ev2 (A h) χ ψ) * cis (M h ψ) * egau _
  have e2 : egau (greenCov (points (A h)) (χ + ψ : Test I.window) (χ + ψ : Test I.window)) = ev2 (A h) χ ψ * egau (greenCov (points (A h)) ψ ψ) := by
    unfold ev2; rw [← egau_add, sub_add_cancel]
  have e3 : cis (M h (χ + ψ)) = cis (M h χ) * cis (M h ψ) := by rw [map_add, cis_add']
  refine (congrArg (wt (A ⁻¹' B) h * ·) (congrArg₂ (· * ·) e3 e2)).trans ?_
  ring

/-- The two lines leave the test free. -/
def free2 (p : PairParameters) (I : AnnularCut) (second : Bool) (n i : ℕ) (χ : Test I.window) : Set (Fld I.window) :=
  {h | tsupport (χ : ℂ → ℝ) ⊆ points (offTwo I (line p I second h) (stopAt p I second n i h))}

/-- **The two lines**, on an event of the pair. -/
theorem pair_char [IsProbabilityMeasure (I.gaussian p)] (hI : I.marked) {n i : ℕ} {E : Set (Curve × Curve)} {M : Fld I.window → Fld I.window}
    (hM : PairMean p I second n i E M) (hℓ : AEMeasurable (line p I second) (I.gaussian p)) {χ : Test I.window} (hχ : (tsupport (χ : ℂ → ℝ)).Nonempty) (ψ : Test I.window) :
    ∫ h in {h | (line p I second h, stopAt p I second n i h) ∈ E} ∩ free2 p I second n i χ, cis (h (χ + ψ)) ∂onHeld p I second =
      ∫ h in {h | (line p I second h, stopAt p I second n i h) ∈ E} ∩ free2 p I second n i χ,
        cis (M h χ) * ev2 (offTwo I (line p I second h) (stopAt p I second n i h)) χ ψ * cis (h ψ) ∂onHeld p I second := by
  set P := I.gaussian p with hP
  set A : Fld I.window → Window := fun h => seenTwo I second E (line p I second h) (stopAt p I second n i h) with hA
  set L : Set (Fld I.window) := {h | line p I second h ∈ Law.lands I second} with hL
  let B : Set Window := {V | tsupport (χ : ℂ → ℝ) ⊆ points V}
  have hB : MeasurableSet B := N2_3.measurableSet_subset_window χ.hasCompactSupport.isCompact
  set R := {h | (line p I second h, stopAt p I second n i h) ∈ E} ∩ free2 p I second n i χ with hR
  have hS : A ⁻¹' B = R ∩ L := by
    ext h
    show tsupport (χ : ℂ → ℝ) ⊆ points (seenTwo I second E (line p I second h) (stopAt p I second n i h)) ↔ _
    unfold seenTwo
    split_ifs with h1
    · exact ⟨fun h2 => ⟨⟨h1.1, h2⟩, h1.2⟩, fun h2 => h2.1.2⟩
    · refine ⟨fun h2 => ?_, fun h2 => absurd ⟨h2.1.1, h2.2⟩ h1⟩
      obtain ⟨z, hz⟩ := hχ
      exact (h2 hz).elim
  have hAm : AEMeasurable A P := hM.1.1
  have hn : NullMeasurableSet (R ∩ L) P := hS ▸ hAm.nullMeasurableSet_preimage hB
  have hQ : onHeld p I second = P.restrict L := rfl
  have key := mul_char (p := p) hI hM (fun h => seenTwo_le E _ _) χ ψ hB
  have cut : ∀ g : Fld I.window → ℂ, ∫ h in R, g h ∂onHeld p I second = ∫ h, wt (R ∩ L) h * g h ∂P := fun g => by
    rw [← wt_integral hn inter_subset_right, ← hQ]
    refine setIntegral_congr_set ?_
    have h1 : ∀ᵐ h ∂onHeld p I second, h ∈ L := by
      rw [hQ]
      exact ae_restrict_mem₀ (hℓ.nullMeasurableSet_preimage (Loc.measurableSet_lands hI second))
    filter_upwards [h1] with h h2
    exact propext ⟨fun h3 => ⟨h3, h2⟩, fun h3 => h3.1⟩
  rw [cut, cut, ← hS]
  refine key.trans (integral_congr_ae (ae_of_all _ fun h => ?_))
  show wt (A ⁻¹' B) h * _ = wt (A ⁻¹' B) h * _
  by_cases h1 : h ∈ A ⁻¹' B
  · have h2 : h ∈ R ∩ L := hS ▸ h1
    have h3 : seenTwo I second E (line p I second h) (stopAt p I second n i h) = offTwo I (line p I second h) (stopAt p I second n i h) :=
      ite_eq_left ⟨h2.1.1, h2.2⟩
    rw [h3]
  · have : wt (A ⁻¹' B) h = 0 := by unfold wt; rw [indicator_of_notMem h1]; simp
    rw [this, zero_mul, zero_mul]

end IGBlueprint.Lib.N79_1RulPst
