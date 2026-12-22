import IGBlueprint.Lib.N25_7FinInv
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.SetAlgebra

/-!
# Node 25.7: convergence at infinity is a measurable property of the law

The parts of a field modulo `r` have a countably generated σ-algebra, so the total variation of two
finite laws is a supremum over a countable algebra (`tv_le_of_algebra`). Since the variation of the
parts outside `B(0, R)` decreases in `R`, the convergence in node 25.7 is a measurable condition on
the law (`exists_tail_set`). This is needed because the record of a ray takes its values in an
uncountable product.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MeasurableSpace
open scoped NNReal ENNReal Real symmDiff

namespace IGBlueprint.Lib.N25_7Fin

open N21_2Fin

/-- The variation is controlled on a generating algebra. -/
theorem tv_le_of_algebra {X : Type} [mX : MeasurableSpace X] {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {C : Set (Set X)} (hC : IsSetAlgebra C) (hg : mX = generateFrom C) {c : ℝ}
    (h : ∀ A ∈ C, |(μ A).toReal - (ν A).toReal| ≤ c) : tv μ ν ≤ c := by
  refine N25_2.tv_le fun A hA => le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨B, hB, hBA⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := μ + ν)
    hC.isSetRing ⟨{univ}, countable_singleton _, by simpa using hC.univ_mem, by simp⟩ hg hA
    (ε := ENNReal.ofReal (ε / 2)) (by simpa using hε)
  have hBm : MeasurableSet B := by rw [hg]; exact measurableSet_generateFrom hB
  have key : ∀ (ρ : Measure X) [IsFiniteMeasure ρ], ρ (B ∆ A) ≤ (μ + ν) (B ∆ A) →
      |(ρ B).toReal - (ρ A).toReal| ≤ ε / 2 := fun ρ _ hρ => by
    have h1 : |ρ.real B - ρ.real A| ≤ ρ.real (B ∆ A) :=
      abs_measureReal_sub_le_measureReal_symmDiff hBm.nullMeasurableSet hA.nullMeasurableSet
    refine h1.trans ?_
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hρ.trans hBA.le)
  have h1 := key μ (by rw [Measure.add_apply]; exact le_self_add)
  have h2 := key ν (by rw [Measure.add_apply]; exact le_add_self)
  have h3 := h B hB
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- The fields modulo `r` in a window have a countable generating algebra. -/
theorem exists_algebra {r : ℝ} (hr : 0 < r) {O : Window} (hO : (points O).Nonempty) :
    ∃ C : Set (Set (ModField O r)), C.Countable ∧ IsSetAlgebra C ∧
      (inferInstance : MeasurableSpace (ModField O r)) = generateFrom C := by
  have : Fact (points O).Nonempty := ⟨hO⟩
  have : StandardBorelSpace (Fld O) := LQGMetric.standardBorelSpace_distOn O
  have h1 : (inferInstance : MeasurableSpace (ModField O r)) =
      MeasurableSpace.comap (ModField.rep : ModField O r → Fld O) inferInstance := by
    refine le_antisymm (fun B hB => ⟨reduceField r ⁻¹' B, hB, ?_⟩) (measurable_rep hr).comap_le
    ext x
    show reduceField r x.rep ∈ B ↔ x ∈ B
    rw [reduce_rep hr]
  have h2 : @CountablyGenerated (ModField O r) inferInstance := by
    rw [h1]; exact CountablyGenerated.comap _
  obtain ⟨b, hb, he⟩ := h2.isCountablyGenerated
  refine ⟨generateSetAlgebra b, countable_generateSetAlgebra hb, isSetAlgebra_generateSetAlgebra, ?_⟩
  rw [generateFrom_generateSetAlgebra_eq]
  exact he

theorem remote_mono {R R' : ℝ} (h : R ≤ R') : remote R' ≤ remote R := fun z hz => by
  have hz' : z ∈ points (remote R') := hz
  show z ∈ points (remote R)
  rw [points_remote] at hz' ⊢
  exact h.trans_lt hz'

/-- The part in a smaller window is read from the part in a larger window. -/
theorem part_part {r : ℝ} {O O' : Window} (h : O' ≤ O) :
    ∃ f : ModField O r → ModField O' r, Measurable f ∧ ∀ x : WPField r, x.part O' = f (x.part O) := by
  refine ⟨N22_1Fin.partMap r h, N22_1Fin.measurable_partMap r h, fun x => ?_⟩
  unfold ModField.part
  rw [N22_1Fin.partMap_reduce]
  congr 1
  refine N25_2.fld_ext fun φ => ?_
  have e1 := restrict_eval le_top x.rep φ (liftTest φ) rfl
  let φ' : Test O := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans h⟩
  rw [restrict_eval h (restrictField O x.rep) φ φ' rfl,
    restrict_eval le_top x.rep φ' (liftTest φ) rfl, e1]

/-- The convergence at infinity to a law `W`. -/
def Tail (r : ℝ) (W μ : Measure (WPField r)) : Prop :=
  Tendsto (fun R : ℝ => tv (μ.map fun x => x.part (remote R)) (W.map fun x => x.part (remote R)))
    atTop (𝓝 0)

/-- **Convergence at infinity is a measurable condition on the law.** -/
theorem exists_tail_set {r : ℝ} (hr : 0 < r) (W : Measure (WPField r)) [IsFiniteMeasure W] :
    ∃ T : Set (Measure (WPField r)), MeasurableSet T ∧
      ∀ μ : Measure (WPField r), IsFiniteMeasure μ → (μ ∈ T ↔ Tail r W μ) := by
  choose C hCc hCa hCg using fun n : ℕ => exists_algebra hr (remote_ne (n : ℝ))
  have hpm : ∀ R : ℝ, Measurable fun x : WPField r => x.part (remote R) := fun R =>
    measurable_part hr _
  have hCm : ∀ n, ∀ A ∈ C n, MeasurableSet A := fun n A hA => by
    have := measurableSet_generateFrom hA
    rwa [← hCg n] at this
  let S : ℕ → ℕ → Set (Measure (WPField r)) := fun k n => ⋂ A ∈ C n,
    {μ | |((μ.map fun x => x.part (remote n)) A).toReal -
      ((W.map fun x => x.part (remote n)) A).toReal| ≤ 1 / ((k : ℝ) + 1)}
  have hS : ∀ k n, MeasurableSet (S k n) := fun k n => by
    refine MeasurableSet.biInter (hCc n) fun A hA => ?_
    have h1 : Measurable fun μ : Measure (WPField r) => (μ.map fun x => x.part (remote n)) A :=
      (Measure.measurable_coe (hCm n A hA)).comp (Measure.measurable_map _ (hpm n))
    exact measurableSet_le ((h1.ennreal_toReal.sub_const _).abs) measurable_const
  refine ⟨⋂ k, ⋃ n, S k n, .iInter fun k => .iUnion fun n => hS k n, fun μ hμ => ?_⟩
  have hSt : ∀ k n, μ ∈ S k n ↔ tv (μ.map fun x => x.part (remote n))
      (W.map fun x => x.part (remote n)) ≤ 1 / ((k : ℝ) + 1) := fun k n => by
    constructor
    · intro h
      exact tv_le_of_algebra (hCa n) (hCg n) fun A hA => mem_iInter₂.1 h A hA
    · exact fun h => mem_iInter₂.2 fun A hA => (N25_2.le_tv (hCm n A hA)).trans h
  have hmono : ∀ {R R' : ℝ}, R ≤ R' → tv (μ.map fun x => x.part (remote R'))
      (W.map fun x => x.part (remote R')) ≤ tv (μ.map fun x => x.part (remote R))
      (W.map fun x => x.part (remote R)) := fun {R R'} h => by
    obtain ⟨f, hf, he⟩ := part_part (r := r) (remote_mono h)
    have e1 : ∀ ρ : Measure (WPField r), (ρ.map fun x => x.part (remote R')) =
        (ρ.map fun x => x.part (remote R)).map f := fun ρ => by
      rw [Measure.map_map hf (hpm R)]
      exact congrArg (fun g => ρ.map g) (funext he)
    rw [e1, e1]
    exact N25_2.tv_map_le hf
  simp only [mem_iInter, mem_iUnion, hSt]
  unfold Tail
  constructor
  · intro h
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨n, hn⟩ := h k
    refine ⟨n, fun R hR => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg N25_2.tv_nonneg]
    exact ((hmono hR).trans hn).trans_lt hk
  · intro h k
    have h1 := (h.comp tendsto_natCast_atTop_atTop).eventually_le_const
      (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity)
    exact h1.exists

end IGBlueprint.Lib.N25_7Fin
