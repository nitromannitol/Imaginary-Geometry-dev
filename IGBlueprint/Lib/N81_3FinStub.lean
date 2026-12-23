import IGBlueprint.Lib.N73_1FinLift
import IGBlueprint.Lib.N81_3FinEqv
import IGBlueprint.Lib.N81_3FinRec
import IGBlueprint.Lib.CurveBorel

/-! # Node 81.3: the stubs are read from the circle data

`exists_read`: a Borel function reads the two stubs and the integer from the circle data `psi`. `transport`: at level `0`, where the displacement of the
process degenerates, a Borel function of the tail with any given law. `low` passes from the circle data of one level to a lower one. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N81_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_0 QuantumZipper.RS RadTransfer

theorem wp_prob {q ρ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (μ : ℝ) : IsProbabilityMeasure (wpLaw q ρ μ) := (N38_6Fin.wp_law' μ hq hρ).1

/-- The law of two rays and an integer. -/
abbrev two (q ρ μ μ' : ℝ) : Measure ((PlaneRay × PlaneRay) × ℤ) := ((wpLaw q ρ μ).prod (wpLaw q ρ μ')).prod integerReference

theorem two_prob {q ρ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (μ μ' : ℝ) : IsProbabilityMeasure (two q ρ μ μ') := by
  have := wp_prob hq hρ μ
  have := wp_prob hq hρ μ'
  have := ref_prob
  infer_instance

theorem two_fst {q ρ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (μ μ' : ℝ) {A : PlaneRay → Prop} (h : ∀ᵐ e ∂wpLaw q ρ μ, A e) : ∀ᵐ x ∂two q ρ μ μ', A x.1.1 := by
  have := wp_prob hq hρ μ'
  have := wp_prob hq hρ μ
  have := ref_prob
  exact Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae h)

theorem two_snd {q ρ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (μ μ' : ℝ) {A : PlaneRay → Prop} (h : ∀ᵐ e ∂wpLaw q ρ μ', A e) : ∀ᵐ x ∂two q ρ μ μ', A x.1.2 := by
  have := wp_prob hq hρ μ'
  have := wp_prob hq hρ μ
  have := ref_prob
  exact Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae h)

/-- **The stubs and the integer are read from the circle data.** -/
theorem exists_read (p : PairParameters) (hq : 0 < p.q) (hρ : -2 < p.ρ) (μ μ' : ℝ) (n : ℕ) : ∃ F : Tl → Curve × Curve × ℤ, Measurable F ∧
    ∀ᵐ x ∂two p.q p.ρ μ μ', F (psi p.ρ n x) = stubWithInteger p n x := by
  obtain ⟨F₁, m1, h1⟩ := read_stub μ (-(n : ℝ)) hq hρ
  obtain ⟨F₂, m2, h2⟩ := read_stub μ' (-(n : ℝ)) hq hρ
  let G : ((Curve × ℝ) × ℝ) × ((Curve × ℝ) × ℝ) × ℝ → Curve × Curve × ℤ := fun y =>
    (y.1.1.1, y.2.1.1.1, ⌊(y.2.2 - y.1.1.2 - y.2.1.1.2 + y.1.2 + y.2.1.2)/fullTurn⌋)
  have hG : Measurable G := by
    refine (measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk ((measurable_fst.comp (measurable_fst.comp (measurable_fst.comp measurable_snd))).prodMk ?_)
    exact Int.measurable_floor.comp (by fun_prop)
  refine ⟨fun z => G (F₁ z.1, F₂ z.2.1, z.2.2), hG.comp ((m1.comp measurable_fst).prodMk ((m2.comp (measurable_fst.comp measurable_snd)).prodMk
    (measurable_snd.comp measurable_snd))), ?_⟩
  filter_upwards [two_fst hq hρ μ μ' h1, two_snd hq hρ μ μ' h2] with x h1 h2
  have e1 : (psi p.ρ n x).1 = fun s => cis (ph p.ρ x.1.1 (min (-(n : ℝ)) s)) := funext fun s => by
    show cis (ph p.ρ x.1.1 (min s (-(n : ℝ)))) = _
    rw [min_comm]
  have e2 : (psi p.ρ n x).2.1 = fun s => cis (ph p.ρ x.1.2 (min (-(n : ℝ)) s)) := funext fun s => by
    show cis (ph p.ρ x.1.2 (min s (-(n : ℝ)))) = _
    rw [min_comm]
  show G (F₁ (psi p.ρ n x).1, F₂ (psi p.ρ n x).2.1, (psi p.ρ n x).2.2) = _
  rw [e1, e2, h1, h2]
  rfl

/-- A uniform phase gives a uniform point of the unit interval. -/
theorem unit_phase : ∃ g : ℂ → unitInterval, Measurable g ∧ uniformPhase.map g = volume := by
  have hT := fullTurn_pos
  have hc := N73_1Fin.measurable_cis
  let r : ℂ → ℝ := fun z => Int.fract (z.arg/fullTurn)
  have hr : Measurable r := measurable_fract.comp (Complex.measurable_arg.div_const _)
  have hrI : ∀ z, r z ∈ Icc (0 : ℝ) 1 := fun z => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  refine ⟨fun z => ⟨r z, hrI z⟩, hr.subtype_mk, ?_⟩
  have hrc : ∀ h ∈ Ico (0 : ℝ) fullTurn, r (cis h) = fullTurn⁻¹ * h := fun h hh => by
    show Int.fract ((cis h).arg/fullTurn) = _
    unfold cis
    rw [Complex.arg_exp_mul_I, toIocMod, sub_div, zsmul_eq_mul]
    generalize toIocDiv Real.two_pi_pos (-π) h = k
    rw [show (2 * π) = fullTurn from rfl, mul_div_assoc, div_self hT.ne', mul_one, Int.fract_sub_intCast, div_eq_inv_mul]
    refine Int.fract_eq_self.2 ⟨mul_nonneg (inv_nonneg.2 hT.le) hh.1, ?_⟩
    rw [inv_mul_lt_iff₀ hT, mul_one]; exact hh.2
  have key : uniformPhase.map r = volume.restrict (Icc 0 1) := by
    rw [uniform_eq, Measure.map_map hr hc]
    unfold turnLaw normalize
    rw [turn_univ, Measure.map_smul _ (hr.comp hc).aemeasurable]
    have e1 : (volume.restrict (Ico 0 fullTurn)).map (r ∘ cis) = (volume.restrict (Ico 0 fullTurn)).map (fun h => fullTurn⁻¹ * h) :=
      Measure.map_congr ((ae_restrict_iff' measurableSet_Ico).2 (ae_of_all _ hrc))
    have hpre : Ico (0 : ℝ) fullTurn = (fun h => fullTurn⁻¹ * h) ⁻¹' Ico 0 1 := by
      ext h
      show _ ↔ 0 ≤ fullTurn⁻¹ * h ∧ fullTurn⁻¹ * h < 1
      rw [inv_mul_lt_iff₀ hT, mul_one, mul_nonneg_iff_of_pos_left (inv_pos.2 hT)]; rfl
    rw [e1, hpre, ← Measure.restrict_map (by fun_prop) measurableSet_Ico, Real.map_volume_mul_left (inv_ne_zero hT.ne'), inv_inv, abs_of_pos hT,
      Measure.restrict_smul, smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hT).ne' ENNReal.ofReal_ne_top, one_smul, restrict_Ico_eq_restrict_Icc]
  have hg : Measurable fun z => (⟨r z, hrI z⟩ : unitInterval) := hr.subtype_mk
  have h2 : (uniformPhase.map fun z => (⟨r z, hrI z⟩ : unitInterval)).map Subtype.val = (volume : Measure unitInterval).map Subtype.val := by
    rw [Measure.map_map measurable_subtype_coe hg, unitInterval.measurePreserving_coe.map_eq]
    exact key
  ext s hs
  have h3 := congrArg (fun P => P (Subtype.val '' s)) h2
  have hv := unitInterval.measurableEmbedding_coe
  simp only [hv.map_apply, preimage_image_eq _ hv.injective] at h3
  exact h3

/-- **Transport at level `0`**: the tail at any level has functions with every given law. -/
theorem transport {v m₀ m₁ : ℝ} (n : ℕ) {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] :
    ∃ F : Tl → Y, Measurable F ∧ ((Q0.map (pr v m₀ m₁)).map (circleTails n)).map F = ν := by
  obtain ⟨g, hg, hg'⟩ := unit_phase
  have hne : Nonempty Y := nonempty_of_isProbabilityMeasure ν
  obtain ⟨f, hf, hf'⟩ := Kernel.exists_measurable_map_eq_unitInterval (Kernel.const Unit ν)
  have hf1 : Measurable (f ()) := hf.comp measurable_prodMk_left
  have hp := pr_measurable (v := v) (m₀ := m₀) (m₁ := m₁)
  have he : Measurable fun z : Tl => z.1 (-(n : ℝ)) := (measurable_pi_apply _).comp measurable_fst
  refine ⟨fun z => f () (g (z.1 (-(n : ℝ)))), hf1.comp (hg.comp he), ?_⟩
  have e : (fun z : Tl => f () (g (z.1 (-(n : ℝ))))) ∘ circleTails n ∘ pr v m₀ m₁ = f () ∘ g ∘ fun x => cis (pr v m₀ m₁ x (-(n : ℝ))) := funext fun x => by
    show f () (g (cis (pr v m₀ m₁ x (min (-(n : ℝ)) (-(n : ℝ)))))) = _
    rw [min_self]; rfl
  have hc : Measurable fun x => cis (pr v m₀ m₁ x (-(n : ℝ))) := N73_1Fin.measurable_cis.comp ((measurable_pi_apply _).comp hp)
  have hF : Measurable fun z : Tl => f () (g (z.1 (-(n : ℝ)))) := hf1.comp (hg.comp he)
  rw [Measure.map_map (tails_measurable n) hp, Measure.map_map hF ((tails_measurable n).comp hp), e,
    ← Measure.map_map hf1 (hg.comp hc), ← Measure.map_map hg hc, pr_phase, hg', hf' (), Kernel.const_apply]

/-- From the circle data of level `m` to those of level `n ≥ m`. -/
def low (m n : ℕ) (y : Tl) : Tl :=
  (fun t => y.1 (min t (-(n : ℝ))), fun t => y.2.1 (min t (-(n : ℝ))),
    y.2.2 + N21_2Fin.liftInc y.1 (-(n : ℝ)) (-(m : ℝ)) + N21_2Fin.liftInc y.2.1 (-(n : ℝ)) (-(m : ℝ)))

theorem low_measurable (m n : ℕ) : Measurable (low m n) := by
  have h1 : Measurable fun y : Tl => y.2.1 := measurable_fst.comp measurable_snd
  have h2 := N21_2Fin.measurable_liftInc (-(n : ℝ)) (-(m : ℝ))
  refine (measurable_pi_iff.2 fun _ => (measurable_pi_apply _).comp measurable_fst).prodMk
    ((measurable_pi_iff.2 fun _ => (measurable_pi_apply _).comp h1).prodMk ?_)
  exact ((measurable_snd.comp measurable_snd).add (h2.comp measurable_fst)).add (h2.comp h1)

/-- The common form of both kinds of circle data. -/
theorem low_eq {A B : ℝ → ℝ} (hA : Continuous A) (hB : Continuous B) (K : ℝ) {m n : ℕ} (h : m ≤ n) :
    low m n (fun t => cis (A (min t (-(m : ℝ)))), fun t => cis (B (min t (-(m : ℝ)))), K - A (-(m : ℝ)) - B (-(m : ℝ))) =
      (fun t => cis (A (min t (-(n : ℝ)))), fun t => cis (B (min t (-(n : ℝ)))), K - A (-(n : ℝ)) - B (-(n : ℝ))) := by
  have hmn : -(n : ℝ) ≤ -(m : ℝ) := by have : (m : ℝ) ≤ n := Nat.cast_le.2 h; linarith
  have hl : ∀ {f : ℝ → ℝ}, Continuous f → N21_2Fin.liftInc (fun t => cis (f (min t (-(m : ℝ))))) (-(n : ℝ)) (-(m : ℝ)) = f (-(m : ℝ)) - f (-(n : ℝ)) :=
    fun {f} hf => by rw [N21_2Fin.liftInc_cis (u := fun t => f (min t (-(m : ℝ)))) (by fun_prop), min_self, min_eq_left hmn]
  unfold low
  refine Prod.ext (funext fun t => ?_) (Prod.ext (funext fun t => ?_) ?_)
  · show cis (A (min (min t (-(n : ℝ))) (-(m : ℝ)))) = _
    rw [min_eq_left ((min_le_right _ _).trans hmn)]
  · show cis (B (min (min t (-(n : ℝ))) (-(m : ℝ)))) = _
    rw [min_eq_left ((min_le_right _ _).trans hmn)]
  · show K - A (-(m : ℝ)) - B (-(m : ℝ)) + N21_2Fin.liftInc _ _ _ + N21_2Fin.liftInc _ _ _ = _
    rw [hl hA, hl hB]; ring

theorem low_psi {ρ : ℝ} {x : (PlaneRay × PlaneRay) × ℤ} (h1 : Continuous (ph ρ x.1.1)) (h2 : Continuous (ph ρ x.1.2)) {m n : ℕ} (h : m ≤ n) :
    low m n (psi ρ m x) = psi ρ n x := low_eq h1 h2 _ h

theorem tails_form (n : ℕ) (X : ℝ → ℝ) : circleTails n X =
    (fun t => cis (X (min t (-(n : ℝ)))), fun t => cis (-X (-(min t (-(n : ℝ))))), 0 - X (-(n : ℝ)) - -X (-(-(n : ℝ)))) := by
  unfold circleTails
  refine Prod.ext rfl (Prod.ext (funext fun t => ?_) ?_)
  · show cis (-X (max (-t) n)) = cis (-X (-(min t (-(n : ℝ)))))
    rw [← max_neg_neg, neg_neg]
  · show X n - X (-(n : ℝ)) = _
    rw [neg_neg]; ring

theorem low_tails {X : ℝ → ℝ} (hX : Continuous X) {m n : ℕ} (h : m ≤ n) : low m n (circleTails m X) = circleTails n X := by
  rw [tails_form, tails_form]
  exact low_eq (A := X) (B := fun t => -X (-t)) hX (by fun_prop) 0 h

end IGBlueprint.Lib.N81_3Fin
