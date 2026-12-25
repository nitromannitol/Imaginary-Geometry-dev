import MoTWeld.JumpLaw
import MoTWeld.PoissonFunctional
import MoTWeld.WedgePoisson

/-!
# The characteristic function of the two total lengths of the beads before a time

`lengthExponent`: the left and right lengths of the beads with label below `T` have the characteristic function `exp (-T ∫ (1 - e^{iξ·z}) dΛ)`, where
`Λ` is the jump measure of the two lengths of one bead. The input is that `Λ` integrates `min(1, L + R)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Weld.WedgePoisson

open MoT.Anc

/-- The length of one shore. -/
def len (γ : ℝ) (s : Side) (k : Fld quantumStrip) : ℝ≥0∞ := stripLengthLimit γ (stripShore k s) univ

theorem measurable_len (γ : ℝ) (s : Side) : Measurable (len γ s) := by
  have q := Lib.N76_1Readings.quantumReadingsMeasurable γ
  exact (Measure.measurable_coe MeasurableSet.univ).comp ((Lib.N76_1Readings.measurable_stripLengthLimit γ).comp (q.2.2.1 s))

theorem measurable_lens (γ : ℝ) : Measurable (lens γ) :=
  (measurable_len γ .left).ennreal_toReal.prodMk (measurable_len γ .right).ennreal_toReal

/-- The labels before `T`. -/
def early (T : ℝ) : Set (ℝ × Fld quantumStrip) := Prod.fst ⁻¹' Ioo 0 T

theorem measurableSet_early (T : ℝ) : MeasurableSet (early T) := measurable_fst measurableSet_Ioo

theorem measurable_mass (γ T : ℝ) (s : Side) : Measurable ((early T).indicator fun p => len γ s p.2) :=
  ((measurable_len γ s).comp measurable_snd).indicator (measurableSet_early T)

/-- The total length is an integral over the collection. -/
theorem sideMass_eq (γ T : ℝ) (D : BeadSequence) (s : Side) :
    sideMass γ D s (Ioo 0 T) = ∫⁻ p, (early T).indicator (fun p => len γ s p.2) p ∂points₇₆ D := by
  unfold points₇₆
  rw [lintegral_sum_measure]
  refine tsum_congr fun n => ?_
  rw [lintegral_dirac' _ (measurable_mass γ T s)]
  rfl

theorem measurable_sideMass (γ T : ℝ) (s : Side) : Measurable fun D => sideMass γ D s (Ioo 0 T) := by
  simp_rw [sideMass_eq]
  exact (Measure.measurable_lintegral (measurable_mass γ T s)).comp measurable_points

theorem measurable_beadTotals (γ T : ℝ) : Measurable fun D => beadTotals γ D (Ioo 0 T) :=
  (measurable_sideMass γ T .left).ennreal_toReal.prodMk (measurable_sideMass γ T .right).ennreal_toReal

/-- What is integrated for the test vector `ξ`. -/
def tst (γ T : ℝ) (ξ : ℝ × ℝ) : ℝ × Fld quantumStrip → ℝ := (early T).indicator fun p => dot ξ (lens γ p.2)

theorem measurable_dot (ξ : ℝ × ℝ) : Measurable (dot ξ) := by unfold dot; fun_prop

theorem measurable_tst (γ T : ℝ) (ξ : ℝ × ℝ) : Measurable (tst γ T ξ) :=
  ((measurable_dot ξ).comp ((measurable_lens γ).comp measurable_snd)).indicator (measurableSet_early T)

theorem min_dot_le (γ : ℝ) (ξ : ℝ × ℝ) (k : Fld quantumStrip) :
    min 1 |dot ξ (lens γ k)| ≤ (1 + |ξ.1| + |ξ.2|) * min 1 ((lens γ k).1 + (lens γ k).2) := by
  have a : 0 ≤ (lens γ k).1 := ENNReal.toReal_nonneg
  have b : 0 ≤ (lens γ k).2 := ENNReal.toReal_nonneg
  have c1 := abs_nonneg ξ.1
  have c2 := abs_nonneg ξ.2
  rcases min_cases (1 : ℝ) ((lens γ k).1 + (lens γ k).2) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · exact (min_le_left _ _).trans (by linarith)
  · refine (min_le_right _ _).trans ((abs_add_le _ _).trans ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg a, abs_of_nonneg b]
    nlinarith [mul_nonneg c1 b, mul_nonneg c2 a]

theorem small_tst {γ T : ℝ} {N : Measure (Fld quantumStrip)} [SigmaFinite N]
    (hs : ∫⁻ k, ENNReal.ofReal (min 1 ((lens γ k).1 + (lens γ k).2)) ∂N < ⊤) (ξ : ℝ × ℝ) :
    ∫⁻ p, ENNReal.ofReal (min 1 |tst γ T ξ p|) ∂(volume.restrict (Ioi 0)).prod N < ⊤ := by
  let C : ℝ := 1 + |ξ.1| + |ξ.2|
  have hC : 0 ≤ C := by positivity
  have m1 : Measurable fun k => ENNReal.ofReal (min 1 ((lens γ k).1 + (lens γ k).2)) := by
    have a := (measurable_lens γ).fst
    have b := (measurable_lens γ).snd
    exact (measurable_const.min (a.add b)).ennreal_ofReal
  have m2 : Measurable ((Ioo 0 T).indicator fun _ : ℝ => ENNReal.ofReal C) := measurable_const.indicator measurableSet_Ioo
  calc _ ≤ ∫⁻ p : ℝ × Fld quantumStrip, (Ioo 0 T).indicator (fun _ : ℝ => ENNReal.ofReal C) p.1 *
        ENNReal.ofReal (min 1 ((lens γ p.2).1 + (lens γ p.2).2)) ∂(volume.restrict (Ioi 0)).prod N := by
        refine lintegral_mono fun p => ?_
        by_cases hp : p.1 ∈ Ioo 0 T
        · rw [indicator_of_mem hp, ← ENNReal.ofReal_mul hC]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [tst, indicator_of_mem (show p ∈ early T from hp)]
          exact min_dot_le γ ξ p.2
        · rw [tst, indicator_of_notMem (show p ∉ early T from hp)]
          simp
    _ < ⊤ := by
        rw [lintegral_prod_mul m2.aemeasurable m1.aemeasurable, lintegral_indicator measurableSet_Ioo, setLIntegral_const]
        refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_) hs
        exact (Measure.restrict_apply_le _ _).trans_lt (by simp)

theorem time_mass {T : ℝ} (hT : 0 < T) : (volume.restrict (Ioi 0)).real (Ioo 0 T) = T := by
  rw [measureReal_def, Measure.restrict_apply measurableSet_Ioo, inter_eq_left.2 fun x hx => hx.1, Real.volume_Ioo]
  simp [hT.le]

/-- The exponent of the collection. -/
theorem exponent_eq {γ T : ℝ} (hT : 0 < T) {N : Measure (Fld quantumStrip)} [SigmaFinite N] (ξ : ℝ × ℝ) :
    ∫ p, (1 - e (tst γ T ξ p)) ∂(volume.restrict (Ioi 0)).prod N = T * ∫ z, (1 - cis (dot ξ z)) ∂N.map (lens γ) := by
  have mc : Measurable fun z => 1 - cis (dot ξ z) := (continuous_const.sub continuous_e).measurable.comp (measurable_dot ξ)
  rw [integral_map (measurable_lens γ).aemeasurable mc.aestronglyMeasurable]
  have a : ∀ p : ℝ × Fld quantumStrip, 1 - e (tst γ T ξ p) =
      (Ioo 0 T).indicator (fun _ : ℝ => (1 : ℂ)) p.1 * (1 - cis (dot ξ (lens γ p.2))) := by
    intro p
    by_cases hp : p.1 ∈ Ioo 0 T
    · rw [tst, indicator_of_mem (show p ∈ early T from hp), indicator_of_mem hp, one_mul]; rfl
    · rw [tst, indicator_of_notMem (show p ∉ early T from hp), indicator_of_notMem hp, e_zero]; simp
  simp_rw [a]
  rw [integral_prod_mul (fun t : ℝ => (Ioo 0 T).indicator (fun _ : ℝ => (1 : ℂ)) t) fun k => 1 - cis (dot ξ (lens γ k)),
    integral_indicator measurableSet_Ioo, setIntegral_const, time_mass hT]
  simp

/-- **The characteristic function from three properties of the intensity**: `N` is σ-finite, the lengths are finite, and the small jumps are
integrable. -/
theorem exponent_core {γ : ℝ} {N : Measure (Fld quantumStrip)} {M : Measure BeadSequence} [SigmaFinite N]
    (hf : ∀ᵐ k ∂N, ∀ s, len γ s k ≠ ⊤) (hs : ∫⁻ k, ENNReal.ofReal (min 1 ((lens γ k).1 + (lens γ k).2)) ∂N < ⊤)
    (h : Lev.IsPoisson points₇₆ ((volume.restrict (Ioi 0)).prod N) M) {T : ℝ} (hT : 0 < T) (ξ : ℝ × ℝ) :
    ∫ D, cis (dot ξ (beadTotals γ D (Ioo 0 T))) ∂M = Complex.exp (-(T * ∫ z, (1 - cis (dot ξ z)) ∂N.map (lens γ))) := by
  have key := fun ξ => char_functional h (measurable_tst γ T ξ) (small_tst hs ξ)
  -- no bead of the collection has an infinite length
  have mb : MeasurableSet {p : ℝ × Fld quantumStrip | ∀ s, len γ s p.2 ≠ ⊤} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun s => ((measurable_len γ s).comp measurable_snd) (measurableSet_singleton ⊤).compl
  have hb : ∀ᵐ D ∂M, ∀ᵐ p ∂points₇₆ D, ∀ s, len γ s p.2 ≠ ⊤ := by
    have z : ((volume.restrict (Ioi 0)).prod N) {p : ℝ × Fld quantumStrip | ∀ s, len γ s p.2 ≠ ⊤}ᶜ = 0 :=
      Measure.quasiMeasurePreserving_snd.ae hf
    have a := POIA.lintegral_lintegral h (measurable_one.indicator mb.compl)
    simp_rw [lintegral_indicator_one mb.compl] at a
    replace a := a.trans z
    have mz : AEMeasurable (fun D => points₇₆ D {p : ℝ × Fld quantumStrip | ∀ s, len γ s p.2 ≠ ⊤}ᶜ) M :=
      ((Measure.measurable_coe mb.compl).comp measurable_points).aemeasurable
    filter_upwards [(lintegral_eq_zero_iff' mz).1 a] with D hD using hD
  have hsum : ∀ᵐ D ∂M, dot ξ (beadTotals γ D (Ioo 0 T)) = ∫ p, tst γ T ξ p ∂points₇₆ D := by
    filter_upwards [hb, (key (1, 0)).1, (key (0, 1)).1] with D h0 h1 h2
    have tot : ∀ s, (sideMass γ D s (Ioo 0 T)).toReal = ∫ p, (early T).indicator (fun p => (len γ s p.2).toReal) p ∂points₇₆ D := by
      intro s
      rw [sideMass_eq, ← integral_toReal (measurable_mass γ T s).aemeasurable]
      · refine integral_congr_ae (ae_of_all _ fun p => ?_)
        by_cases hp : p ∈ early T <;> simp [hp]
      · filter_upwards [h0] with p hp
        by_cases hq : p ∈ early T
        · rw [indicator_of_mem hq]; exact (hp s).lt_top
        · rw [indicator_of_notMem hq]; exact ENNReal.zero_lt_top
    have e1 : tst γ T (1, 0) = (early T).indicator fun p => (len γ .left p.2).toReal := by
      unfold tst dot lens len; simp
    have e2 : tst γ T (0, 1) = (early T).indicator fun p => (len γ .right p.2).toReal := by
      unfold tst dot lens len; simp
    have e3 : ∀ p, tst γ T ξ p = ξ.1 * tst γ T (1, 0) p + ξ.2 * tst γ T (0, 1) p := by
      intro p
      by_cases hp : p ∈ early T <;> simp [tst, dot, hp]
    simp_rw [e3]
    rw [integral_add (h1.const_mul _) (h2.const_mul _), integral_const_mul, integral_const_mul, e1, e2, ← tot, ← tot]
    rfl
  have e4 : ∫ D, cis (dot ξ (beadTotals γ D (Ioo 0 T))) ∂M = ∫ D, e (∫ p, tst γ T ξ p ∂points₇₆ D) ∂M := by
    refine integral_congr_ae ?_
    filter_upwards [hsum] with D hD
    rw [hD]; rfl
  rw [e4, (key ξ).2, exponent_eq hT]

/-- A measure with an integrable positive function is σ-finite. -/
theorem sigmaFinite_of_pos {X : Type*} [MeasurableSpace X] {μ : Measure X} {w : X → ℝ≥0∞} (hw : Measurable w)
    (h0 : ∀ᵐ x ∂μ, 0 < w x) (h : ∫⁻ x, w x ∂μ < ⊤) : SigmaFinite μ := by
  let S : Option ℕ → Set X := fun o => o.elim {x | w x = 0} fun n => {x | ((n : ℝ≥0∞) + 1)⁻¹ ≤ w x}
  refine Measure.sigmaFinite_of_countable (countable_range S) ?_ ?_
  · rintro _ ⟨o, rfl⟩
    cases o with
    | none =>
      have : μ {x | w x = 0} = 0 := by simpa [ae_iff] using h0
      exact this.trans_lt ENNReal.zero_lt_top
    | some n =>
      have a : ((n : ℝ≥0∞) + 1)⁻¹ ≠ 0 := by simp
      exact (meas_ge_le_lintegral_div hw.aemeasurable a (by simp)).trans_lt (ENNReal.div_lt_top h.ne a)
  · refine eq_univ_of_forall fun x => ?_
    by_cases hx : w x = 0
    · exact ⟨_, ⟨none, rfl⟩, hx⟩
    · obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hx
      exact ⟨_, ⟨some n, rfl⟩, (ENNReal.inv_le_inv.2 le_self_add).trans hn.le⟩

/-- **The characteristic function of the two total lengths** of the beads with label below `T`. -/
theorem lengthExponent :
    ∀ (γ W : ℝ) (N : Measure (Fld quantumStrip)) (M : Measure BeadSequence), Rng γ W → diskHeightLaw γ W N →
    Lev.IsPoisson points₇₆ ((volume.restrict (Ioi 0)).prod N) M → ∀ T > 0,
      AEMeasurable (fun D => beadTotals γ D (Ioo 0 T)) M ∧ ∀ ξ : ℝ × ℝ,
        ∫ D, cis (dot ξ (beadTotals γ D (Ioo 0 T))) ∂M = Complex.exp (-(T * ∫ z, (1 - cis (dot ξ z)) ∂N.map (lens γ))) := by
  intro γ W N M hr hN h T hT
  have J := JumpLaw.jumpLaw γ W N hr hN
  have ml := measurable_lens γ
  have mw : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (min 1 (z.1 + z.2)) := by fun_prop
  have s1 : SigmaFinite (N.map (lens γ)) := by
    refine sigmaFinite_of_pos mw ?_ J.small
    filter_upwards [J.pos] with z hz
    exact ENNReal.ofReal_pos.2 (lt_min one_pos (add_pos hz.1 hz.2))
  have s2 : SigmaFinite N := SigmaFinite.of_map N ml.aemeasurable s1
  have hf : ∀ᵐ k ∂N, ∀ s, len γ s k ≠ ⊤ := by
    filter_upwards [ae_of_ae_map ml.aemeasurable J.pos] with k hk s c
    cases s
    · exact hk.1.ne' (show (len γ .left k).toReal = 0 by rw [c]; rfl)
    · exact hk.2.ne' (show (len γ .right k).toReal = 0 by rw [c]; rfl)
  have hs := J.small
  rw [lintegral_map mw ml] at hs
  exact ⟨(measurable_beadTotals γ T).aemeasurable, fun ξ => exponent_core hf hs h hT ξ⟩

end MoT.Weld.WedgePoisson
