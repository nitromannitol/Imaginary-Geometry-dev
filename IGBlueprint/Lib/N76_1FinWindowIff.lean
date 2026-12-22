import IGBlueprint.Lib.N76_1FinDefs
import IGBlueprint.Lib.N76_1FinDiffuse
import IGBlueprint.Lib.N76_1FreeWindowCore

/-!
# Node 76.1: the window property as local vague limits of countably many measures

`HasWindowProperty` asks for limits of integrals of window suprema and infima. For a measurable
process they are local vague limits of the measures `supMeas`, `infMeas`, whose densities are countable
suprema and infima over rational radii (`window_iff`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N76_1Fin

open N76_1VagueLocal N76_1FreeWindowCore QuantumZipper.E6

variable {X : Type} [MetricSpace X] [ProperSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- The measure with density `C g` on `D`. -/
def dMeas (vol : Measure X) (D : Set X) (C : ℝ) (g : X → ℝ≥0∞) : Measure X :=
  (vol.restrict D).withDensity fun x => ENNReal.ofReal C * g x

theorem lintegral_dMeas {vol : Measure X} {D : Set X} {C : ℝ} {g : X → ℝ≥0∞} (hg : Measurable g)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂dMeas vol D C g = ENNReal.ofReal C * ∫⁻ x in D, g x * f x ∂vol := by
  unfold dMeas
  rw [lintegral_withDensity_eq_lintegral_mul _ (hg.const_mul _) hf,
    ← lintegral_const_mul (μ := vol.restrict D) (ENNReal.ofReal C)
      (f := fun x => g x * f x) (hg.mul hf)]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply]
  ring

/-- Limits against nonnegative tests in `ℝ≥0∞` and local vague limits are the same. -/
theorem localVague_dMeas_iff {vol : Measure X} {D : Set X} {C : ℝ} {g : ℕ → X → ℝ≥0∞}
    (hg : ∀ j, Measurable (g j)) (hfin : ∀ K ⊆ D, IsCompact K → ∀ j, dMeas vol D C (g j) K < ⊤)
    {μ : Measure X} (hμD : μ Dᶜ = 0) (hμK : ∀ K ⊆ D, IsCompact K → μ K < ⊤) :
    LocalVague D (fun j => dMeas vol D C (g j)) μ ↔
      ∀ f : X → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ D → (∀ x, 0 ≤ f x) →
        Tendsto (fun j => ENNReal.ofReal C * ∫⁻ x in D, g j x * ENNReal.ofReal (f x) ∂vol) atTop
          (𝓝 (ENNReal.ofReal (∫ x, f x ∂μ))) := by
  have key : ∀ f : X → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ D → (∀ x, 0 ≤ f x) →
      ∀ j, ENNReal.ofReal C * ∫⁻ x in D, g j x * ENNReal.ofReal (f x) ∂vol =
        ENNReal.ofReal (∫ x, f x ∂dMeas vol D C (g j)) := by
    intro f hf hfc hfD hf0 j
    rw [← lintegral_dMeas (hg j) hf.measurable.ennreal_ofReal, ofReal_integral_eq_lintegral_ofReal
      (integrable_of_testFun hf hfc (hfin _ hfD hfc j)) (ae_of_all _ hf0)]
  constructor
  · rintro ⟨-, -, -, h⟩ f hf hfc hfD hf0
    exact (ENNReal.tendsto_ofReal (h f hf hfc hfD)).congr fun j => (key f hf hfc hfD hf0 j).symm
  · intro h
    refine ⟨hμD, hμK, fun K hK hKc => Eventually.of_forall fun j => hfin K hK hKc j,
      fun f hf hfc hfD => ?_⟩
    have hreal : ∀ f : X → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ D →
        (∀ x, 0 ≤ f x) → Tendsto (fun j => ∫ x, f x ∂dMeas vol D C (g j)) atTop
          (𝓝 (∫ x, f x ∂μ)) := by
      intro f hf hfc hfD hf0
      have h1 := (h f hf hfc hfD hf0).congr fun j => key f hf hfc hfD hf0 j
      have h2 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h1
      rw [ENNReal.toReal_ofReal (integral_nonneg hf0)] at h2
      exact h2.congr fun j => ENNReal.toReal_ofReal (integral_nonneg hf0)
    have hs : ∀ s : ℝ → ℝ, Continuous s → s 0 = 0 → Continuous (fun x => s (f x)) ∧
        HasCompactSupport (fun x => s (f x)) ∧ tsupport (fun x => s (f x)) ⊆ D := by
      intro s hsc hs0
      have hsub : tsupport (fun x => s (f x)) ⊆ tsupport f :=
        closure_mono fun x hx hfx => hx (by simp only [hfx, hs0])
      exact ⟨hsc.comp hf, hfc.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans hfD⟩
    obtain ⟨p1, p2, p3⟩ := hs (fun t => max t 0) (continuous_id.max continuous_const) (max_self 0)
    obtain ⟨q1, q2, q3⟩ := hs (fun t => max (-t) 0) (continuous_neg.max continuous_const) (by simp)
    have hsplit : ∀ x, f x = max (f x) 0 - max (-f x) 0 := fun x => by
      rcases le_total (f x) 0 with hx | hx
      · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
      · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
    have hint : ∀ m : Measure X, (∀ K ⊆ D, IsCompact K → m K < ⊤) →
        ∫ x, f x ∂m = ∫ x, max (f x) 0 ∂m - ∫ x, max (-f x) 0 ∂m := by
      intro m hm
      rw [← integral_sub (integrable_of_testFun p1 p2 (hm _ p3 p2))
        (integrable_of_testFun q1 q2 (hm _ q3 q2))]
      exact integral_congr_ae (ae_of_all _ hsplit)
    rw [hint μ hμK]
    exact ((hreal _ p1 p2 p3 fun _ => le_max_right _ _).sub
      (hreal _ q1 q2 q3 fun _ => le_max_right _ _)).congr
      fun j => (hint _ fun K hK hKc => hfin K hK hKc j).symm

/-! ### Rational windows -/

def supDens (a b : ℝ) (Z : X → ℝ → ℝ) (N j : ℕ) (x : X) : ℝ≥0∞ :=
  ⨆ (q : ℚ) (_ : (q : ℝ) ∈ Icc (winLo N j) (winHi N j)), ENNReal.ofReal (qDens a b Z (q : ℝ) x)

def infDens (a b : ℝ) (Z : X → ℝ → ℝ) (N j : ℕ) (x : X) : ℝ≥0∞ :=
  ⨅ (q : ℚ) (_ : (q : ℝ) ∈ Icc (winLo N j) (winHi N j)), ENNReal.ofReal (qDens a b Z (q : ℝ) x)

theorem measurable_supDens {A : Type} [MeasurableSpace A] {Z : A → X → ℝ → ℝ}
    (hZ : Measurable fun p : A × X × ℝ => Z p.1 p.2.1 p.2.2) (a b : ℝ) (N j : ℕ) :
    Measurable fun p : A × X => supDens a b (Z p.1) N j p.2 := by
  unfold supDens qDens
  refine Measurable.iSup fun q => Measurable.iSup fun _ => ENNReal.measurable_ofReal.comp ?_
  exact measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul
    (hZ.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))))

theorem measurable_infDens {A : Type} [MeasurableSpace A] {Z : A → X → ℝ → ℝ}
    (hZ : Measurable fun p : A × X × ℝ => Z p.1 p.2.1 p.2.2) (a b : ℝ) (N j : ℕ) :
    Measurable fun p : A × X => infDens a b (Z p.1) N j p.2 := by
  unfold infDens qDens
  refine Measurable.iInf fun q => Measurable.iInf fun _ => ENNReal.measurable_ofReal.comp ?_
  exact measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul
    (hZ.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))))

theorem supDens_fin {vol : Measure X} [IsFiniteMeasureOnCompacts vol] {D : Set X} {a b C : ℝ}
    {Z : X → ℝ → ℝ} (hZc : ContinuousOn (fun p : X × ℝ => Z p.1 p.2) (D ×ˢ Ioi 0)) (N j : ℕ)
    {K : Set X} (hKD : K ⊆ D) (hK : IsCompact K) :
    dMeas vol D C (supDens a b Z N j) K < ⊤ := by
  obtain ⟨M, hM⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn
    ((continuousOn_qDens (a := a) (b := b) hZc).mono
      (prod_mono hKD (fun r (hr : r ∈ Icc (winLo N j) (winHi N j)) => (QuantumZipper.E6.winLo_pos N j).trans_le hr.1)))
  have hb : ∀ x ∈ K, supDens a b Z N j x ≤ ENNReal.ofReal M := fun x hx => by
    refine iSup₂_le fun q hq => ENNReal.ofReal_le_ofReal ((le_abs_self _).trans ?_)
    exact hM (x, (q : ℝ)) ⟨hx, hq⟩
  unfold dMeas
  rw [withDensity_apply _ hK.isClosed.measurableSet]
  calc ∫⁻ x in K, ENNReal.ofReal C * supDens a b Z N j x ∂vol.restrict D
      ≤ ∫⁻ _ in K, ENNReal.ofReal C * ENNReal.ofReal M ∂vol.restrict D :=
        setLIntegral_mono' hK.isClosed.measurableSet fun x hx => by gcongr; exact hb x hx
    _ = ENNReal.ofReal C * ENNReal.ofReal M * vol.restrict D K := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal M * vol K := by gcongr; exact Measure.restrict_le_self
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
        hK.measure_lt_top

theorem infDens_le_supDens {a b : ℝ} {Z : X → ℝ → ℝ} {N : ℕ} (hN : 1 ≤ N) (j : ℕ) (x : X) :
    infDens a b Z N j x ≤ supDens a b Z N j x := by
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (winLo_lt_winHi hN j)
  exact (iInf₂_le q ⟨hq1.le, hq2.le⟩).trans
    (le_iSup₂ (f := fun (q : ℚ) (_ : (q : ℝ) ∈ Icc (winLo N j) (winHi N j)) =>
      ENNReal.ofReal (qDens a b Z (q : ℝ) x)) q ⟨hq1.le, hq2.le⟩)

theorem infDens_fin {vol : Measure X} [IsFiniteMeasureOnCompacts vol] {D : Set X} {a b C : ℝ}
    {Z : X → ℝ → ℝ} (hZc : ContinuousOn (fun p : X × ℝ => Z p.1 p.2) (D ×ˢ Ioi 0)) {N : ℕ}
    (hN : 1 ≤ N) (j : ℕ) {K : Set X} (hKD : K ⊆ D) (hK : IsCompact K) :
    dMeas vol D C (infDens a b Z N j) K < ⊤ := by
  have h := supDens_fin (vol := vol) (C := C) (a := a) (b := b) hZc N j hKD hK
  refine lt_of_le_of_lt ?_ h
  refine (withDensity_mono (ae_of_all _ fun x => ?_)) K
  show ENNReal.ofReal C * _ ≤ ENNReal.ofReal C * _
  gcongr
  exact infDens_le_supDens hN j x

theorem measurable_supDens_one {Z : X → ℝ → ℝ} (hZ : Measurable fun p : X × ℝ => Z p.1 p.2)
    (a b : ℝ) (N j : ℕ) : Measurable (supDens a b Z N j) := by
  unfold supDens qDens
  refine Measurable.iSup fun q => Measurable.iSup fun _ => ENNReal.measurable_ofReal.comp ?_
  exact measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul
    (hZ.comp (measurable_id.prodMk measurable_const))))

theorem measurable_infDens_one {Z : X → ℝ → ℝ} (hZ : Measurable fun p : X × ℝ => Z p.1 p.2)
    (a b : ℝ) (N j : ℕ) : Measurable (infDens a b Z N j) := by
  unfold infDens qDens
  refine Measurable.iInf fun q => Measurable.iInf fun _ => ENNReal.measurable_ofReal.comp ?_
  exact measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul
    (hZ.comp (measurable_id.prodMk measurable_const))))

theorem lintegral_sup_eq {vol : Measure X} {D : Set X} (hDo : IsOpen D) {a b : ℝ} {Z : X → ℝ → ℝ}
    (hZc : ContinuousOn (fun p : X × ℝ => Z p.1 p.2) (D ×ˢ Ioi 0)) {N : ℕ} (hN : 1 ≤ N) (j : ℕ)
    (f : X → ℝ) : ∫⁻ x in D, qSupWinENN a b Z N j x * ENNReal.ofReal (f x) ∂vol =
      ∫⁻ x in D, supDens a b Z N j x * ENNReal.ofReal (f x) ∂vol := by
  refine setLIntegral_congr_fun hDo.measurableSet fun x hx => ?_
  have := qSupWinENN_eq_iSup_rat (a := a) (b := b) hZc hN j hx
  simp only [this, supDens]

theorem lintegral_inf_eq {vol : Measure X} {D : Set X} (hDo : IsOpen D) {a b : ℝ} {Z : X → ℝ → ℝ}
    (hZc : ContinuousOn (fun p : X × ℝ => Z p.1 p.2) (D ×ˢ Ioi 0)) {N : ℕ} (hN : 1 ≤ N) (j : ℕ)
    (f : X → ℝ) : ∫⁻ x in D, qInfWinENN a b Z N j x * ENNReal.ofReal (f x) ∂vol =
      ∫⁻ x in D, infDens a b Z N j x * ENNReal.ofReal (f x) ∂vol := by
  refine setLIntegral_congr_fun hDo.measurableSet fun x hx => ?_
  have := qInfWinENN_eq_iInf_rat (a := a) (b := b) hZc hN j hx
  simp only [this, infDens]

/-- The window property through local vague limits. -/
theorem window_iff {vol : Measure X} [IsFiniteMeasureOnCompacts vol] {D : Set X}
    (hDo : IsOpen D) {a b : ℝ} {c c' : ℕ → ℝ} {Z : X → ℝ → ℝ}
    (hZc : ContinuousOn (fun p : X × ℝ => Z p.1 p.2) (D ×ˢ Ioi 0))
    (hZm : Measurable fun p : X × ℝ => Z p.1 p.2) (μ : Measure X) :
    HasWindowProperty vol D a b c c' Z μ ↔
      diffuseSupport D μ ∧ LocalVague D (fun n => qMeasure vol D a b Z ((2 : ℝ) ^ n)⁻¹) μ ∧
      ∀ N : ℕ, 1 ≤ N → LocalVague D (fun j => dMeas vol D (c N) (supDens a b Z N j)) μ ∧
        LocalVague D (fun j => dMeas vol D (c' N) (infDens a b Z N j)) μ := by
  have hs := fun N j => measurable_supDens_one hZm a b N j
  have hi := fun N j => measurable_infDens_one hZm a b N j
  constructor
  · rintro ⟨-, hd, hdiff, hw⟩
    refine ⟨hdiff, hd, fun N hN => ⟨?_, ?_⟩⟩
    · refine (localVague_dMeas_iff (hs N) (fun K hK hKc j => supDens_fin hZc N j hK hKc)
        hd.1 hd.2.1).2 fun f hf hfc hfD hf0 => ?_
      exact (hw N hN f hf hfc hfD hf0).1.congr fun j => by
        rw [lintegral_sup_eq hDo hZc hN j f]
    · refine (localVague_dMeas_iff (hi N) (fun K hK hKc j => infDens_fin hZc hN j hK hKc)
        hd.1 hd.2.1).2 fun f hf hfc hfD hf0 => ?_
      exact (hw N hN f hf hfc hfD hf0).2.congr fun j => by
        rw [lintegral_inf_eq hDo hZc hN j f]
  · rintro ⟨hdiff, hd, hw⟩
    refine ⟨hZc, hd, hdiff, fun N hN f hf hfc hfD hf0 => ⟨?_, ?_⟩⟩
    · exact (((localVague_dMeas_iff (hs N) (fun K hK hKc j => supDens_fin hZc N j hK hKc)
        hd.1 hd.2.1).1 (hw N hN).1) f hf hfc hfD hf0).congr fun j => by
        rw [lintegral_sup_eq hDo hZc hN j f]
    · exact (((localVague_dMeas_iff (hi N) (fun K hK hKc j => infDens_fin hZc hN j hK hKc)
        hd.1 hd.2.1).1 (hw N hN).2) f hf hfc hfD hf0).congr fun j => by
        rw [lintegral_inf_eq hDo hZc hN j f]

end IGBlueprint.Lib.N76_1Fin
