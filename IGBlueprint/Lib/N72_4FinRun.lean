import IGBlueprint.Lib.N72_4FinUnq
import IGBlueprint.Lib.N72_3FinRooRea
import IGBlueprint.Lib.N62_5FinEnd

/-!
# Node 72.4, `SeenStep`: the band of the path from the root is unique

`root_uniq`: two bands (`Root`) of the same path have the same foot and the same walls.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.N72_4Fin.Run

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Root filled)

variable {K : ℝ} {e e' : Prop} {r : Radial} {Y Y' : Curve} {Z Z' : BankPair} {q q' : ℝ} {V V' : Chamber}

theorem pole_half : pole ∉ half := by rintro ⟨z, -, h⟩; exact OnePoint.coe_ne_infty _ h

theorem real_half (x : ℝ) : realPt x ∉ half := by
  rintro ⟨z, hz, h⟩
  have h1 : z = (x : ℂ) := OnePoint.coe_injective h
  rw [h1] at hz
  have : 0 < ((x : ℂ)).im := hz
  simp at this

theorem seg_trace (a b : ℝ) (h : a ≤ b) : (linePiece a b).trace = realPt '' Icc a b ∧ (linePiece a b).start = realPt a ∧ (linePiece a b).finish = realPt b := by
  have hc : ContinuousOn (fun t : ℝ => realPt (a + t * (b - a))) (Icc 0 1) :=
    (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop : Continuous fun t : ℝ => a + t * (b - a)))).continuousOn
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hc
  refine ⟨?_, ?_, ?_⟩
  · show (Curve.ofFun fun t => realPt (a + t * (b - a))).trace = _
    rw [hφ.trace]
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      rcases h.eq_or_lt with h1 | h1
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by show realPt _ = realPt _; congr 1; rw [h1] at hy ⊢; linarith [hy.1, hy.2]⟩
      · have h2 : 0 < b - a := sub_pos.2 h1
        refine ⟨(y - a) / (b - a), ⟨div_nonneg (by linarith [hy.1]) h2.le, (div_le_one h2).2 (by linarith [hy.2])⟩, ?_⟩
        show realPt _ = realPt _
        congr 1; field_simp; ring
  · show (Curve.ofFun fun t => realPt (a + t * (b - a))).start = _
    rw [hφ.start]; congr 1; ring
  · show (Curve.ofFun fun t => realPt (a + t * (b - a))).finish = _
    rw [hφ.finish]; congr 1; ring

variable (h : Root K e r Y Z q V)
include h

theorem fr : (filled Z q .right).trace = (Z .right).trace ∪ realPt '' Icc q 0 := by
  have h1 := seg_trace q 0 h.foot.2.le
  show ((Z .right).join (linePiece q 0)).trace = _
  rw [N7_3Fin.trace_join (by rw [h.endR, h1.2.1]), h1.1]

theorem ends (s : Side) : (filled Z q s).start = pole ∧ (filled Z q s).finish = realPt 0 := by
  have h1 := seg_trace q 0 h.foot.2.le
  cases s
  · exact ⟨(h.walls .left).1, h.endL⟩
  · have h2 : (Z .right).finish = (linePiece q 0).start := by rw [h.endR, h1.2.1]
    exact ⟨(N62_5Fin.start_join h2).trans (h.walls .right).1, (N72_3Fin.finish_join h2).trans h1.2.2⟩

theorem rim_eq : (filled Z q).rim = (Z .left).trace ∪ (Z .right).trace ∪ realPt '' Icc q 0 := by
  show (filled Z q .left).trace ∪ (filled Z q .right).trace = _
  rw [fr h, ← union_assoc]; rfl

/-- The lowest real point of the path is the foot. -/
theorem low (x : ℝ) (hx : realPt x ∈ Y.trace) : q ≤ x := by
  have hZ : ∀ s, realPt x ∈ (Z s).trace → q ≤ x := by
    rintro s ⟨t, ht, e1⟩
    rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0] at e1
      exact absurd (e1.symm.trans (h.walls s).1) (OnePoint.coe_ne_infty _)
    rcases ht.2.eq_or_lt with h1 | h1
    · rw [h1] at e1
      cases s
      · have h2 : realPt x = realPt 0 := e1.symm.trans h.endL
        have h3 : x = 0 := Complex.ofReal_injective (OnePoint.coe_injective h2)
        rw [h3]; exact h.foot.2.le
      · have h2 : realPt x = realPt q := e1.symm.trans h.endR
        exact (Complex.ofReal_injective (OnePoint.coe_injective h2)).ge
    · rcases h.real s t ⟨h0, h1⟩ (e1 ▸ ⟨x, rfl⟩) with ⟨j, hj, y, hy, e2⟩ | ⟨-, -, h2⟩
      · have h3 : y = x := Complex.ofReal_injective (OnePoint.coe_injective (e2.trans e1))
        have : (1 : ℝ) ≤ j := by exact_mod_cast hj
        linarith [hy.1, h.foot.2]
      · rw [e1] at h2
        have h3 : (value (realPt x)).re = x := by show (value (pt _)).re = _; rw [N59_2Fin.value_pt]; simp
        rw [h3] at h2; linarith [h2.1, h.foot.2]
  rcases h.cover hx with h1 | h1
  · obtain ⟨C, hC, h2⟩ := mem_iUnion₂.1 h1
    exact absurd (h.disks C hC h2) (real_half x)
  · have h2 : realPt x ∈ (filled Z q).rim := h1
    rw [rim_eq h] at h2
    rcases h2 with (h2 | h2) | ⟨y, hy, h2⟩
    · exact hZ _ h2
    · exact hZ _ h2
    · rw [← Complex.ofReal_injective (OnePoint.coe_injective h2)]; exact hy.1

theorem foot_on : realPt q ∈ Y.trace := (h.walls .right).2.2.1 (h.endR ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)

theorem closed_ne : (filled Z q).closed ≠ univ := fun h1 =>
  N57_2Fin.south_out (h.inside (h1 ▸ mem_univ _))

theorem closed_eq : (filled Z q).closed = coverFill (Y.trace ∪ realPt '' Icc q 0) := by
  refine N57_2Fin.fill_cover (N57_2Fin.band_closed _) h.conn (fun h1 => N57_2Fin.south_out (h.inside h1)) ?_ ?_
  · refine union_subset h.cover fun x hx => Or.inr ?_
    show x ∈ (filled Z q).rim
    rw [rim_eq h]; exact Or.inr hx
  · rw [h.weak.front (closed_ne h), rim_eq h]
    exact union_subset_union_left _ (union_subset (h.walls .left).2.2.1 (h.walls .right).2.2.1)

theorem wk (X : Curve) (h0 : X.start = realPt 0) (h1 : X.finish = pole) : Uq.Wk (filled Z q) X := by
  have hw := h.weak
  refine ⟨fun s => ⟨hw.simple s, (ends h s).1.trans h1.symm, (ends h s).2.trans h0.symm⟩, hw.order, trivial, fun s z hz => ?_,
    fun C hC B hB hne => hw.apart hC hB hne, trivial, trivial, trivial, trivial, trivial, trivial, trivial, hw.front (closed_ne h)⟩
  obtain ⟨C, hC, hu⟩ := hw.tiled s z hz
  exact ⟨C, hC, hu⟩

theorem right_trace : (Z .right).trace = (filled Z q .right).trace \ realPt '' Ioc q 0 := by
  rw [fr h]
  ext x
  constructor
  · refine fun hx => ⟨Or.inl hx, ?_⟩
    rintro ⟨y, hy, rfl⟩
    obtain ⟨t, ht, e1⟩ := hx
    rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0] at e1
      exact absurd (e1.symm.trans (h.walls _).1) (OnePoint.coe_ne_infty _)
    rcases ht.2.eq_or_lt with h1 | h1
    · rw [h1] at e1
      have h2 : realPt y = realPt q := e1.symm.trans h.endR
      exact hy.1.ne' (Complex.ofReal_injective (OnePoint.coe_injective h2))
    · rcases h.real .right t ⟨h0, h1⟩ (e1 ▸ ⟨y, rfl⟩) with ⟨j, hj, z, hz, e2⟩ | ⟨-, h2, -⟩
      · have h3 : z = y := Complex.ofReal_injective (OnePoint.coe_injective (e2.trans e1))
        have : (1 : ℝ) ≤ j := by exact_mod_cast hj
        linarith [hz.1, hy.2]
      · cases h2
  · rintro ⟨hx | ⟨y, hy, rfl⟩, hn⟩
    · exact hx
    · rcases hy.1.eq_or_lt with h1 | h1
      · rw [← h1, ← h.endR]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
      · exact absurd ⟨y, ⟨h1, hy.2⟩, rfl⟩ hn

/-- **Two bands of one trace are equal.** -/
theorem uniq_of_trace (h' : Root K e' r Y' Z' q' V') (ht : Y.trace = Y'.trace) : q = q' ∧ Z = Z' := by
  have hq : q = q' := le_antisymm (low h q' (ht ▸ foot_on h')) (low h' q (ht ▸ foot_on h))
  subst hq
  refine ⟨rfl, ?_⟩
  have hr : (Z .left).rev.start = realPt 0 ∧ (Z .left).rev.finish = pole :=
    ⟨(N6_3.start_rev _).trans h.endL, (N9_4Fin.finish_rev' _).trans (h.walls .left).1⟩
  have hf : filled Z q = filled Z' q := Uq.banks_eq' (wk h _ hr.1 hr.2) (wk h' _ hr.1 hr.2) rfl rfl (fun C hC h1 => pole_half (h.disks C hC h1))
    (by rw [closed_eq h, closed_eq h', ht])
  funext s
  cases s
  · exact congrFun hf .left
  · exact N9_4Fin.simple_eq (h.walls _).2.1 (h'.walls _).2.1 (by rw [right_trace h, right_trace h', hf])
      ((h.walls _).1.trans (h'.walls _).1.symm) (h.endR.trans h'.endR.symm)

/-- **The band of a path is unique.** -/
theorem root_uniq (hw : N47_2Fin.Whole r) (hA : N23_1Fin.AllGen r.W) (h' : Root K e' r Y' Z' q' V') : q = q' ∧ Z = Z' := by
  refine uniq_of_trace h h' ?_
  have key : ∀ {e : Prop} {Y : Curve} {Z : BankPair} {q : ℝ} {V : Chamber}, Root K e r Y Z q V →
      Y.trace = insert pole (range fun t => pt (N72_3Fin.Roo.cv r t)) := fun {e Y Z q V} h => by
    obtain ⟨h1, h2⟩ := N72_3Fin.Roo.root_cv hw hA h
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      rcases hv.2.eq_or_lt with h3 | h3
      · rw [h3]; exact Or.inl h.finish
      · obtain ⟨t, ht⟩ := h1 v ⟨hv.1, h3⟩
        exact Or.inr ⟨t, ht.symm⟩
    · rintro (rfl | ⟨t, rfl⟩)
      · exact ⟨1, ⟨zero_le_one, le_rfl⟩, h.finish⟩
      · obtain ⟨v, hv, e1⟩ := h2 t
        exact ⟨v, ⟨hv.1, hv.2.le⟩, e1⟩
  rw [key h, key h']

end IGBlueprint.Lib.N72_4Fin.Run
