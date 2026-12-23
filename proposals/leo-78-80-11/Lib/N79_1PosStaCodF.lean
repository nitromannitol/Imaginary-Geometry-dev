import IGBlueprint.Lib.N43_3FinChoHit
import IGBlueprint.Lib.N79_1TwoGraphs
import IGBlueprint.Lib.N1_1RestartJoin
import IGBlueprint.Lib.N62_6FinQCTol
import IGBlueprint.Lib.N79_1PosLanGeo

/-!
# Step 1a of 79.1, `CodeStep`: landing is a Borel event of curves
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N79_1PosSta

open IGBlueprint

/-- The points of the inner times are in the intersection of a closed set and an open set. -/
theorem meas_open {C O : Set Sph} (hC : IsClosed C) (hO : IsOpen O) : MeasurableSet {A : Curve | A.openTrace ⊆ C ∩ O} := by
  let a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  have ha : ∀ n, 0 < a n ∧ a n ≤ 1 / 2 := fun n => ⟨by positivity, by
    show 1 / ((n : ℝ) + 2) ≤ 1 / 2
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])⟩
  have e : {A : Curve | A.openTrace ⊆ C ∩ O} = ⋂ n, (fun A : Curve => A.part (a n) (1 - a n)) ⁻¹'
      ({A | A.trace ⊆ C} ∩ {A | (A.trace ∩ Oᶜ).Nonempty}ᶜ) := by
    ext A
    have ht : ∀ n, (A.part (a n) (1 - a n)).trace = A.run '' Icc (a n) (1 - a n) := fun n =>
      N15_1.trace_part A (ha n).1.le (by linarith [(ha n).2]) (by linarith [(ha n).1])
    simp only [mem_iInter, mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_compl_iff, ht]
    constructor
    · intro h n
      have h1 : A.run '' Icc (a n) (1 - a n) ⊆ C ∩ O :=
        (image_mono (Icc_subset_Ioo (ha n).1 (by linarith [(ha n).1]))).trans h
      exact ⟨h1.trans inter_subset_left, fun ⟨x, h2, h3⟩ => h3 (h1 h2).2⟩
    · rintro h _ ⟨t, ht, rfl⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min ht.1 (sub_pos.2 ht.2))
      have h1 : a n < min t (1 - t) := lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hn
      have h2 : A.run t ∈ A.run '' Icc (a n) (1 - a n) :=
        ⟨t, ⟨(h1.trans_le (min_le_left _ _)).le, by linarith [min_le_right t (1 - t)]⟩, rfl⟩
      exact ⟨(h n).1 h2, not_not.1 fun h3 => (h n).2 ⟨_, h2, h3⟩⟩
  rw [e]
  exact .iInter fun n => (N62_6Fin.QC.meas_cut _ _) ((N79_1Graphs.measurableSet_trace_subset hC).inter
    (N43_3Fin.Cho.measurableSet_meets hO.isClosed_compl).compl)

variable {I : AnnularCut} {m : Bool → ℝ} {η : ℝ}

theorem borelSph : BorelSpace Sph := ⟨rfl⟩

theorem isOpen_hg (δ : ℝ) (j : Bool) : IsOpen (pt '' {w : ℂ | w.re < I.modulus ∧ |N79_1PosLan.hg I m j w| < δ}) :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _ ((isOpen_lt Complex.continuous_re continuous_const).inter
    (isOpen_lt N79_1PosLan.hg_cont.abs continuous_const))

/-- **Landing is a Borel event.** -/
theorem meas_lands (I : AnnularCut) (m : Bool → ℝ) (η : ℝ) (j : Bool) : MeasurableSet {A : Curve | N79_1Pos.Lands I m η j A} := by
  have := borelSph
  have h1 : MeasurableSet {A : Curve | A.start = I.start j} := N1_1.measurable_start (measurableSet_singleton _)
  have h2 : MeasurableSet {A : Curve | A.openTrace ⊆ pt '' (if j then N79_1Pos.mouth I m j η else N79_1Pos.band I m j η)} := by
    cases j with
    | false =>
      rw [ite_eq_right (by simp)]
      have := meas_open (C := univ) isClosed_univ (OnePoint.isOpenEmbedding_coe.isOpenMap _ (N79_1PosLan.band_open (I := I) (m := m) (j := false) (δ := η)))
      rwa [univ_inter] at this
    | true =>
      rw [ite_eq_left rfl]
      have e : pt '' N79_1Pos.mouth I m true η = pt '' N79_1PosLan.cban I m true η ∩ pt '' {w : ℂ | w.re < I.modulus ∧ |N79_1PosLan.hg I m true w| < η * I.modulus} := by
        rw [show pt = ((↑) : ℂ → Sph) from rfl, ← image_inter OnePoint.coe_injective]
        refine congrArg _ (ext fun w => ⟨fun h => ⟨⟨⟨h.1.1, h.1.2.le⟩, le_of_lt h.2⟩, h.1.2, h.2⟩, fun h => ⟨⟨h.1.1.1, h.2.1⟩, h.2.2⟩⟩)
      rw [e]
      exact meas_open (N79_1PosLan.cban_compact.image OnePoint.continuous_coe).isClosed (isOpen_hg _ _)
  have h3 : MeasurableSet {A : Curve | ∃ y : ℝ, A.finish = pt ((I.modulus : ℂ) + y * Complex.I) ∧ |y - N79_1Pos.goal I m j| ≤ η * I.modulus} := by
    have hK : IsCompact ((fun y : ℝ => pt ((I.modulus : ℂ) + y * Complex.I)) '' Metric.closedBall (N79_1Pos.goal I m j) (η * I.modulus)) :=
      (isCompact_closedBall _ _).image (OnePoint.continuous_coe.comp (by fun_prop))
    have e : {A : Curve | ∃ y : ℝ, A.finish = pt ((I.modulus : ℂ) + y * Complex.I) ∧ |y - N79_1Pos.goal I m j| ≤ η * I.modulus} =
        (fun A : Curve => A.finish) ⁻¹' ((fun y : ℝ => pt ((I.modulus : ℂ) + y * Complex.I)) '' Metric.closedBall (N79_1Pos.goal I m j) (η * I.modulus)) := by
      ext A
      exact ⟨fun ⟨y, a, b⟩ => ⟨y, by rwa [Metric.mem_closedBall, Real.dist_eq], a.symm⟩,
        fun ⟨y, a, b⟩ => ⟨y, b.symm, by rwa [Metric.mem_closedBall, Real.dist_eq] at a⟩⟩
    rw [e]
    exact N1_1.measurable_finish hK.isClosed.measurableSet
  exact h1.inter (h2.inter h3)

end IGBlueprint.Lib.N79_1PosSta
