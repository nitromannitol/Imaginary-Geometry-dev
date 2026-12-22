import IGBlueprint.Lib.N7_4FinO

/-!
# Node 7.4: the value of a pass, jointly measurable in its state and a parameter

`VV k s F n (z, x)` is the mean of `F (z, arc)` over the passes started from the state `x` that end within
`n` pieces. It is measurable in `(z, x)`, and its one-piece rules are those of the pass.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N7_3Fin (Cst smp lst narc nwd nst WK WK_eq measurable_smp measurableSet_lst
  measurable_narc measurable_nst Fit Facts)

variable {Z : Type} [MeasurableSpace Z] {k : ℝ} {s : Side}

/-- One piece: the final payoff at a last piece, the next value otherwise. -/
def pay (k : ℝ) (s : Side) (F : Z × Curve → ℝ≥0∞) (V : Z × Cst → ℝ≥0∞) (p : (Z × Cst) × Stage) : ℝ≥0∞ :=
  if (p.1.2, p.2) ∈ lst s then F (p.1.1, narc s (p.1.2, p.2)) else V (p.1.1, nst k s (p.1.2, p.2))

/-- The value of a pass within `n` pieces. -/
def VV (k : ℝ) (s : Side) (F : Z × Curve → ℝ≥0∞) : ℕ → Z × Cst → ℝ≥0∞
  | 0, _ => 0
  | n + 1, p => ∫⁻ h, pay k s F (VV k s F n) (p, smp k (p.2.2.1, h)) ∂WK k p.2.2.1

theorem measurable_pay {F : Z × Curve → ℝ≥0∞} (hF : Measurable F) {V : Z × Cst → ℝ≥0∞} (hV : Measurable V) :
    Measurable (pay k s F V) := by
  have h1 : Measurable fun p : (Z × Cst) × Stage => (p.1.2, p.2) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have h2 : Measurable fun p : (Z × Cst) × Stage => p.1.1 := measurable_fst.comp measurable_fst
  exact Measurable.ite (h1 (measurableSet_lst s)) (hF.comp (h2.prodMk ((measurable_narc s).comp h1)))
    (hV.comp (h2.prodMk ((measurable_nst k s).comp h1)))

theorem measurable_wrd : Measurable fun p : Z × Cst => p.2.2.1 :=
  measurable_fst.comp (measurable_snd.comp measurable_snd)

theorem measurable_VV {F : Z × Curve → ℝ≥0∞} (hF : Measurable F) (n : ℕ) : Measurable (VV k s F n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have h1 : Measurable fun q : (Z × Cst) × HField => pay k s F (VV k s F n) (q.1, smp k (q.1.2.2.1, q.2)) :=
      (measurable_pay hF ih).comp (measurable_fst.prodMk ((measurable_smp k).comp
        ((measurable_wrd.comp measurable_fst).prodMk measurable_snd)))
    exact Measurable.lintegral_kernel_prod_right' (κ := (WK k).comap (fun p : Z × Cst => p.2.2.1) measurable_wrd) h1

theorem pay_stage {F : Z × Curve → ℝ≥0∞} (hF : Measurable F) {V : Z × Cst → ℝ≥0∞} (hV : Measurable V)
    (p : Z × Cst) : Measurable fun a => pay k s F V (p, a) :=
  (measurable_pay hF hV).comp measurable_prodMk_left

/-- **A piece from a ready word**, read from the chord. -/
theorem VV_ready (hk : ordinary k) {F : Z × Curve → ℝ≥0∞} (hF : Measurable F) (n : ℕ) {z : Z} {x : Cst}
    (hr : x.2.1.ready) :
    AEMeasurable (fun c => pay k s F (VV k s F n) ((z, x), N8_1Fin.rdr k x.2.1 c)) (chordal k x.2.1) ∧
    VV k s F (n + 1) (z, x) =
      ∫⁻ c, pay k s F (VV k s F n) ((z, x), N8_1Fin.rdr k x.2.1 c) ∂chordal k x.2.1 := by
  have h1 := pay_stage (k := k) (s := s) hF (measurable_VV (k := k) (s := s) hF n) (z, x)
  have h2 : Measurable fun h => sampleStage (k, x.2.1, h) :=
    N42_1Fin.sampler.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  obtain ⟨h3, h4⟩ := N8_1Fin.lintegral_rdr (Λ := fun a => pay k s F (VV k s F n) ((z, x), a)) N42_1Fin.sampler
    hk hr (h1.comp h2).aemeasurable
  refine ⟨h3, Eq.trans ?_ h4⟩
  show ∫⁻ h, _ ∂WK k x.2.1 = _
  rw [WK_eq hk hr.1]
  refine lintegral_congr fun h => ?_
  rw [show smp k (x.2.1, h) = sampleStage (k, x.2.1, h) from ite_eq_left hr]

omit [MeasurableSpace Z] in
/-- A piece from a word that is not ready. -/
theorem VV_wait (hk : ordinary k) {F : Z × Curve → ℝ≥0∞} (n : ℕ) {z : Z} {x : Cst}
    (ho : x.2.1.ordered) (hr : ¬ x.2.1.ready) :
    VV k s F (n + 1) (z, x) = pay k s F (VV k s F n) ((z, x), default) := by
  have hp : IsProbabilityMeasure (x.2.1.field k) := N7_1F.isProb_word k _
  show ∫⁻ h, _ ∂WK k x.2.1 = _
  rw [WK_eq hk ho]
  have h1 : ∀ h, smp k (x.2.1, h) = default := fun h => ite_eq_right hr
  simp only [h1, lintegral_const, measure_univ, mul_one]

omit [MeasurableSpace Z] in
theorem VV_mono (F : Z × Curve → ℝ≥0∞) (n : ℕ) (p : Z × Cst) : VV k s F n p ≤ VV k s F (n + 1) p := by
  induction n generalizing p with
  | zero => exact zero_le
  | succ n ih =>
    refine lintegral_mono fun h => ?_
    unfold pay
    split_ifs
    · exact le_rfl
    · exact ih _

omit [MeasurableSpace Z] in
/-- The value moves with a change of the parameter and the payoff. -/
theorem VV_comap {Y : Type} (F : Z × Curve → ℝ≥0∞) (g : Y → Z) (n : ℕ) (y : Y) (x : Cst) :
    VV k s F n (g y, x) = VV k s (fun p : Y × Curve => F (g p.1, p.2)) n (y, x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    refine lintegral_congr fun h => ?_
    unfold pay
    split_ifs
    · rfl
    · exact ih _

end IGBlueprint.Lib.N7_4Fin
