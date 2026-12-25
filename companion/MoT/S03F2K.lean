import MoT.S03F2J

/-!
# F2, part K: a pin far away; the splitting for any additive constant
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F2

open MoT.S03F1

/-- the unit circle law moved to the centre `a` -/
def farPin (a : ℂ) : Measure ℂ := circ.map (· + a)

theorem emb_add (a : ℂ) : MeasurableEmbedding fun w : ℂ => w + a :=
  (Homeomorph.addRight a).measurableEmbedding

theorem ae_far (a : ℂ) : ∀ᵐ w ∂(farPin a), ‖w - a‖ = 1 := by
  refine (ae_map_iff (emb_add a).measurable.aemeasurable
    (measurableSet_eq_fun (by fun_prop) measurable_const)).2 ?_
  filter_upwards [ae_circ] with w hw
  rw [add_sub_cancel_right, hw]

theorem far_isPin {U : Window} {K : ℂ → ℂ → ℝ} (hM : Flat U K) {a : ℂ} (ha : 1 < a.im) :
    IsPin U (farPin a) := by
  have hk : ∀ z w, kerC z (w + a) = kerC (z - a) w := fun z w => by
    unfold kerC; congr 3; ring
  have hp : pot kerC (farPin a) = fun z => pot kerC circ (z - a) := funext fun z => by
    unfold pot
    rw [farPin, (emb_add a).integral_map]
    simp only [hk]
  have hpr : IsProbabilityMeasure (farPin a) :=
    (Measure.isProbabilityMeasure_map_iff (emb_add a).measurable.aemeasurable).2 inferInstance
  refine ⟨hpr, ⟨1 + ‖a‖, ?_⟩, ?_, fun z => ?_, ?_⟩
  · filter_upwards [ae_far a] with w hw
    calc ‖w‖ = ‖(w - a) + a‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - a‖ + ‖a‖ := norm_add_le _ _
      _ = 1 + ‖a‖ := by rw [hw]
  · filter_upwards [ae_far a] with w hw
    refine subset_closure ?_
    cases hM with
    | plane => exact mem_univ w
    | half =>
      have h1 := (Complex.abs_im_le_norm (w - a)).trans hw.le
      rw [Complex.sub_im, abs_le] at h1
      change 0 < w.im
      linarith
  · refine ((emb_add a).integrable_map_iff).2 ?_
    exact (int_circ (z - a)).congr (Eventually.of_forall fun w => (hk z w).symm)
  · rw [hp]; exact circ_isPin.cont.comp (by fun_prop)

theorem exists_far {U : Window} {K : ℂ → ℂ → ℝ} (hM : Flat U K) {ι : Type} [Finite ι] (C : ι → Cell) :
    ∃ σ : Measure ℂ, IsPin U σ ∧ ∀ i, σ (points (C i).full) = 0 := by
  have hb : ∀ i, Bornology.IsBounded ((C i).full : Set ℂ) := fun i => by
    cases C i <;> exact ball_bdd _ _
  obtain ⟨R, hR⟩ := (Bornology.isBounded_iUnion.2 hb).subset_closedBall 0
  set M : ℝ := |R| + 2
  have hM0 : 0 < M := by positivity
  have hM1 : 1 < M := by have := abs_nonneg R; simp only [M]; linarith
  refine ⟨farPin ((M : ℂ) * Complex.I), far_isPin hM (by simpa using hM1), fun i => ?_⟩
  have h1 : ∀ᵐ w ∂(farPin ((M : ℂ) * Complex.I)), w ∉ (points (C i).full) := by
    filter_upwards [ae_far ((M : ℂ) * Complex.I)] with w hw hw'
    have h2 := hR (mem_iUnion.2 ⟨i, hw'⟩)
    rw [mem_closedBall_zero_iff] at h2
    have h3 : ‖(M : ℂ) * Complex.I‖ = M := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM0]
    have h4 : ‖(M : ℂ) * Complex.I‖ ≤ ‖w - (M : ℂ) * Complex.I‖ + ‖w‖ := by
      rw [norm_sub_rev]
      calc _ = ‖((M : ℂ) * Complex.I - w) + w‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    rw [h3, hw] at h4
    have h5 := le_abs_self R
    simp only [M] at h4; linarith
  exact compl_mem_ae_iff.1 h1

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {K : ℂ → ℂ → ℝ}

theorem split_free_aux (hM : Flat U K) {h : Ω → Fld U} (hh : IsFree U K P h) {ι : Type} [Finite ι]
    (C : ι → Cell) (hC : ∀ i, (C i).Fits U)
    (hd : Pairwise fun i j => Disjoint (points (C i).dom) (points (C j).dom)) :
    ∃ (c : Ω → ℝ) (Z : ∀ i, Ω → Fld (C i).dom) (R : Ω → Fld U), AEMeasurable c P ∧
      Splits P (fun ω => shift (h ω) (-c ω)) C Z R := by
  obtain ⟨σ, hσ, h0⟩ := exists_far hM C
  obtain ⟨-, X, hX, hG⟩ := free_pin_aux hM hσ hh
  obtain ⟨Z, R, H⟩ := split_aux hM hσ hG C hC hd h0
  exact ⟨X, Z, R, hX.meas, H⟩

end MoT.S03F2
