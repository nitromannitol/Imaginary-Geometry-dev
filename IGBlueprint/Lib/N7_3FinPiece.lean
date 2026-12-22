import IGBlueprint.Lib.N7_3FinLast

/-!
# Node 7.3: connectors

The translation that crosses a real interval, and the ray that ends a pass at a threshold.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N7_3Fin

open IGBlueprint
open N17_2Chart (aff)

theorem translate_eq (x : ℝ) : translate (x : ℂ) = aff 1 x := by
  unfold translate atInfinity N17_2Chart.aff
  simp

theorem translate_realPt (x y : ℝ) : translate (x : ℂ) (realPt y) = realPt (y + x) := by
  show pt ((y : ℂ) + x) = pt ((y + x : ℝ) : ℂ)
  rw [Complex.ofReal_add]

def lineRaw (x : ℝ) : RawCurve :=
  ⟨fun t => realPt (t * x), OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp
    (continuous_subtype_val.mul continuous_const))⟩

theorem linePiece_eq (x : ℝ) : linePiece 0 x = Curve.ofRaw (lineRaw x) :=
  N17_2Chart.ofFun_eq fun u => by
    show realPt (u * x) = realPt (0 + u * (x - 0))
    rw [zero_add, sub_zero]

theorem trav_translate {s : Side} {x : ℝ} (hx : 0 < s.sign * x) :
    Trav s (translate (x : ℂ)) (linePiece 0 x) ∧ (linePiece 0 x).Simple ∧
      (linePiece 0 x).trace = realPt '' {y | 0 ≤ s.sign * y ∧ s.sign * y ≤ s.sign * x} := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have htr : (linePiece 0 x).trace =
      realPt '' {y | 0 ≤ s.sign * y ∧ s.sign * y ≤ s.sign * x} := by
    rw [linePiece_eq, N19_2.trace_ofRaw]
    ext p
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨u * x, ⟨?_, ?_⟩, rfl⟩
      · rw [← mul_assoc, mul_comm s.sign, mul_assoc]
        exact mul_nonneg u.2.1 hx.le
      · rw [← mul_assoc, mul_comm s.sign, mul_assoc]
        exact mul_le_of_le_one_left hx.le u.2.2
    · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
      have h3 : y / x = (s.sign * y) / (s.sign * x) := by
        rw [mul_div_mul_left _ _ (sign_ne s)]
      refine ⟨⟨y / x, ?_, ?_⟩, ?_⟩
      · rw [h3]; exact div_nonneg h1 hx.le
      · rw [h3]; exact (div_le_one hx).2 h2
      · show realPt (y / x * x) = realPt y
        rw [div_mul_cancel₀ _ hx0]
  have hs : (linePiece 0 x).Simple := by
    rw [linePiece_eq]
    refine N4_5B.simple_ofRaw fun u v h => ?_
    exact Subtype.ext (mul_right_cancel₀ hx0 (realPt_inj h))
  refine ⟨⟨⟨?_, ?_, ?_⟩, Or.inl hs, ?_, ?_, ?_, ?_⟩, hs, htr⟩
  · rw [linePiece_eq, N4_3Rep.start_ofRaw]
    show realPt (0 * x) = pt 0
    rw [zero_mul, realPt_zero]
  · rw [htr]
    rintro _ ⟨y, -, rfl⟩
    exact realPt_mem y
  · rw [htr]
    refine disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ hm
    have := mem_opp.1 hm
    linarith [hy.1]
  · rw [translate_eq]
    exact Emb.aff one_pos x
  · exact ⟨fun y => y + x, fun y _ => translate_realPt x y, fun a _ b _ h => by
      show a + x < b + x
      linarith⟩
  · rw [htr]
    ext p
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have hy' : s.sign * y ≤ 0 := hy
      rw [translate_realPt]
      by_cases h : s.sign * (y + x) < 0
      · exact Or.inl (mem_opp.2 h)
      · refine Or.inr ⟨y + x, ⟨not_lt.1 h, ?_⟩, rfl⟩
        rw [mul_add]
        linarith
    · intro hp
      have : ∃ z : ℝ, p = realPt z ∧ s.sign * z ≤ s.sign * x := by
        rcases hp with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
        · exact ⟨z, rfl, by linarith [mem_opp.1 ⟨z, hz, rfl⟩]⟩
        · exact ⟨z, rfl, hz.2⟩
      obtain ⟨z, rfl, hz⟩ := this
      refine ⟨realPt (z - x), ⟨z - x, ?_, rfl⟩, ?_⟩
      · show s.sign * (z - x) ≤ 0
        rw [mul_sub]
        linarith
      · rw [translate_realPt, sub_add_cancel]
  · rw [linePiece_eq, N4_3Rep.finish_ofRaw, ← realPt_zero, translate_realPt, zero_add]
    show realPt (1 * x) = realPt x
    rw [one_mul]

theorem alongRay_simple (s : Side) : (alongRay s).Simple := by
  rw [N14_1.alongRay_eq]
  exact N4_5B.simple_ofRaw (N14_1.injective_rayRaw s)

theorem alongRay_trace (s : Side) :
    (alongRay s).trace = insert pole (realPt '' {x | 0 ≤ s.sign * x}) := by
  have h : (alongRay s).trace = {(alongRay s).start, (alongRay s).finish} ∪
      (alongRay s).openTrace := by
    ext p
    constructor
    · rintro ⟨t, ht, rfl⟩
      rcases ht.1.eq_or_lt with h | h
      · exact Or.inl (Or.inl (by rw [← h]; rfl))
      rcases ht.2.eq_or_lt with h' | h'
      · exact Or.inl (Or.inr (by rw [h']; rfl))
      · exact Or.inr ⟨t, ⟨h, h'⟩, rfl⟩
    · rintro ((rfl | rfl) | ⟨t, ht, rfl⟩)
      · exact start_mem _
      · exact finish_mem _
      · exact ⟨t, Ioo_subset_Icc_self ht, rfl⟩
  rw [h, N14_1.alongRay_start, N14_1.alongRay_finish, N14_1.alongRay_openTrace]
  ext p
  constructor
  · rintro ((rfl | rfl) | ⟨x, hx, rfl⟩)
    · exact Or.inr ⟨0, by simp, realPt_zero⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨x, (show 0 < s.sign * x from hx).le, rfl⟩
  · rintro (rfl | ⟨x, hx, rfl⟩)
    · exact Or.inl (Or.inr rfl)
    · rcases (show 0 ≤ s.sign * x from hx).eq_or_lt with h0 | h0
      · have : x = 0 := (mul_eq_zero.1 h0.symm).resolve_left (sign_ne s)
        rw [this, realPt_zero]
        exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨x, h0, rfl⟩

theorem last_alongRay (s : Side) : Last s id (alongRay s) where
  walk := by
    refine ⟨N14_1.alongRay_start s, ?_, ?_⟩
    · rw [alongRay_trace]
      rintro _ (rfl | ⟨x, -, rfl⟩)
      · exact N17_2Chart.pole_mem
      · exact realPt_mem x
    · rw [alongRay_trace]
      refine disjoint_left.2 ?_
      rintro _ (rfl | ⟨x, hx, rfl⟩) hm
      · obtain ⟨y, -, hy⟩ := hm
        exact OnePoint.coe_ne_infty _ hy
      · have := mem_opp.1 hm
        linarith [show 0 ≤ s.sign * x from hx]
  simple := alongRay_simple s
  fin := N14_1.alongRay_finish s
  emb := Emb.id
  left := image_id _
  right := fun x hx => by
    rw [alongRay_trace]
    exact Or.inr ⟨x, hx, rfl⟩
  disj := by
    rintro p hp hm
    rw [alongRay_trace] at hm
    rcases hm with rfl | ⟨x, -, e⟩
    · obtain ⟨y, -, hy⟩ := hp
      exact OnePoint.coe_ne_infty _ hy
    · exact realPt_not_half x (e ▸ hp)

end IGBlueprint.Lib.N7_3Fin
