import IGBlueprint.Lib.N79_1PosPts
import IGBlueprint.Lib.N79_1PosLanLin

/-!
# Step 1a of 79.1: `TopStep`

Two simple curves which stay in the two bands and land there form an admissible crossing. The line through each curve stays within
`η * modulus` of the middle line of its band (`ext_near`), so the two lines and all their translates are separated (`N79_1PosLanLin`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1PosLan

open IGBlueprint
open IGBlueprint.Lib.N80_3Fin (RibbonFits)
open IGBlueprint.Lib.N79_1Pos
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N79_1Cross (Good pt_injective value_pt pt_ne)

variable {I : AnnularCut} {m : Bool → ℝ} {η : ℝ} {j : Bool} {A : Curve}

/-- Height of the middle line of band `j`, constant beyond the strip. -/
def mid (I : AnnularCut) (m : Bool → ℝ) (j : Bool) (x : ℝ) : ℝ := mark I j + m j * max 0 (min x I.modulus)

theorem mid_of {x : ℝ} (h : x ∈ Icc 0 I.modulus) : mid I m j x = mark I j + m j * x := by
  unfold mid; rw [min_eq_left h.2, max_eq_right h.1]

theorem goal_eq : goal I m j = mark I j + m j * I.modulus := rfl

/-- The middle lines have the distance of the bands. -/
theorem mid_gap (hI : 0 < I.modulus) (hR : RibbonFits I m η) (x : ℝ) :
    mid I m true x - mid I m false x ∈ Icc (5 * η * I.modulus) (fullTurn - 5 * η * I.modulus) := by
  obtain ⟨-, h1, h2⟩ := hR
  set u := max 0 (min x I.modulus) with hu
  have hu0 : 0 ≤ u := le_max_left _ _
  have hu1 : u ≤ I.modulus := max_le hI.le (min_le_right _ _)
  have e : mid I m true x - mid I m false x = I.force - I.driver + (m true - m false) * u := by
    simp only [mid, mark, ← hu, ite_true, Bool.false_eq_true, ite_false]; ring
  have e2 : N80_3Fin.landing I m true - N80_3Fin.landing I m false = I.force - I.driver + (m true - m false) * I.modulus := by
    simp only [N80_3Fin.landing, ite_true, Bool.false_eq_true, ite_false]; ring
  rw [e2] at h2
  rw [e]
  have h3 : I.modulus * (I.force - I.driver + (m true - m false) * u) =
      (I.modulus - u) * (I.force - I.driver) + u * (I.force - I.driver + (m true - m false) * I.modulus) := by ring
  have h4 : 0 ≤ I.modulus - u := by linarith
  constructor
  · refine le_of_mul_le_mul_left ?_ hI
    rw [h3]
    nlinarith [mul_le_mul_of_nonneg_left h1.1 h4, mul_le_mul_of_nonneg_left h2.1 hu0]
  · refine le_of_mul_le_mul_left ?_ hI
    rw [h3]
    nlinarith [mul_le_mul_of_nonneg_left h1.2 h4, mul_le_mul_of_nonneg_left h2.2 hu0]

theorem start_eq : I.start j = pt (mark I j * Complex.I) := by
  cases j <;> simp [AnnularCut.start, mark]

/-- Every point of the curve is finite, in the closed strip, and near the middle line. -/
theorem run_near (hI : 0 < I.modulus) (hη : 0 < η) (hA : Lands I m η j A) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ z : ℂ, A.run t = pt z ∧ z.re ∈ Icc 0 I.modulus ∧ |z.im - mid I m j z.re| ≤ η * I.modulus ∧ (z.re = I.modulus → t = 1) ∧
      (0 < t → z.re = 0 → j = true) := by
  obtain ⟨h0, h1, y, h2, h3⟩ := hA
  have hpos : 0 < η * I.modulus := mul_pos hη hI
  rcases ht.1.eq_or_lt with e | e
  · refine ⟨mark I j * Complex.I, ?_, by simp [hI.le], ?_, ?_, fun h => absurd h (by rw [← e]; exact lt_irrefl _)⟩
    · rw [← e, ← start_eq]; exact h0
    · rw [mid_of (by simp [hI.le])]; simp [hpos.le]
    · intro h; simp at h; linarith
  rcases ht.2.eq_or_lt with e' | e'
  · refine ⟨(I.modulus : ℂ) + y * Complex.I, by rw [e']; exact h2, by simp [hI.le], ?_, fun _ => e', ?_⟩
    · rw [mid_of (by simp [hI.le])]; simpa [goal_eq] using h3
    · intro _ h; simp at h; linarith
  · obtain ⟨z, hz, e2⟩ := h1 ⟨t, ⟨e, e'⟩, rfl⟩
    have hz' : z.re ∈ Ico 0 I.modulus ∧ |z.im - (mark I j + m j * z.re)| < η * I.modulus ∧ (z.re = 0 → j = true) := by
      cases j
      · exact ⟨⟨hz.1.1.le, hz.1.2⟩, hz.2, fun h => absurd h hz.1.1.ne'⟩
      · exact ⟨hz.1, hz.2, fun _ => rfl⟩
    refine ⟨z, e2.symm, ⟨hz'.1.1, hz'.1.2.le⟩, ?_, fun h => absurd h hz'.1.2.ne, fun _ => hz'.2.2⟩
    rw [mid_of ⟨hz'.1.1, hz'.1.2.le⟩]; exact hz'.2.1.le

theorem good_of (hI : 0 < I.modulus) (hη : 0 < η) (hs : A.Simple) (hA : Lands I m η j A) : Good I.modulus A := by
  obtain ⟨y, h2, h3⟩ := hA.2.2
  refine ⟨hs, by rw [hA.1]; exact pt_ne _, by rw [h2]; exact pt_ne _, by rw [hA.1, start_eq, value_pt]; simp,
    by rw [h2, value_pt]; simp, hI.le, fun t ht _ => ?_⟩
  obtain ⟨z, e, h, -⟩ := run_near hI hη hA ht
  rw [e]; exact h

theorem no_infty (hI : 0 < I.modulus) (hη : 0 < η) (hA : Lands I m η j A) : (OnePoint.infty : Sph) ∉ A.trace := by
  rintro ⟨t, ht, e⟩
  obtain ⟨z, e', -⟩ := run_near hI hη hA ht
  exact pt_ne z (e'.symm.trans e)

theorem line_proper (hI : 0 < I.modulus) (hη : 0 < η) (hs : A.Simple) (hA : Lands I m η j A) :
    ProperLine (I.extendedLine A).pos := ext_proper (good_of hI hη hs hA) (no_infty hI hη hA)

/-- **The whole line is near the middle line.** -/
theorem ext_near (hI : 0 < I.modulus) (hη : 0 < η) (hA : Lands I m η j A) (t : ℝ) :
    |((I.extendedLine A).pos t).im - mid I m j ((I.extendedLine A).pos t).re| ≤ η * I.modulus := by
  have hpos : 0 < η * I.modulus := mul_pos hη hI
  show |(N79_1Cross.ext A t).im - mid I m j (N79_1Cross.ext A t).re| ≤ _
  unfold N79_1Cross.ext
  split_ifs with h1 h2
  · rw [hA.1, start_eq, value_pt]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re, Complex.add_re,
      Complex.mul_re, mid]
    rw [max_eq_left ((min_le_left _ _).trans (by linarith))]
    simp [hpos.le]
  · obtain ⟨z, e, -, h, -⟩ := run_near hI hη hA ⟨not_lt.1 h1, h2⟩
    rw [e]; exact h
  · obtain ⟨y, e, h⟩ := hA.2.2
    rw [e, value_pt]
    have h3 : ((I.modulus : ℂ) + y * Complex.I + ((t - 1 : ℝ) : ℂ)).re = I.modulus + (t - 1) := by simp
    have h4 : ((I.modulus : ℂ) + y * Complex.I + ((t - 1 : ℝ) : ℂ)).im = y := by simp
    rw [h3, h4, mid, min_eq_right (by linarith [not_le.1 h2]), max_eq_right hI.le]
    exact h

theorem trans_im (a : Passage) (i : ℤ) (t : ℝ) : ((a.translate i).pos t).im = (a.pos t).im + fullTurn * i := by
  show (deck i (a.pos t)).im = _
  simp [deck]

theorem trans_re (a : Passage) (i : ℤ) (t : ℝ) : ((a.translate i).pos t).re = (a.pos t).re := by
  show (deck i (a.pos t)).re = _
  simp [deck]

end IGBlueprint.Lib.N79_1PosLan

namespace IGBlueprint.Lib.N79_1Pos

open IGBlueprint.Lib.N79_1PosLan
open IGBlueprint.Lib.N79_1Cross (Good pt_injective value_pt pt_ne)

/-- **`TopStep`.** -/
theorem topStep : TopStep := by
  intro I m η hm hsep hη hR A B hAs hBs hA hB
  have hI : 0 < I.modulus := hm.2.2.2.1
  have hpos : 0 < η * I.modulus := mul_pos hη hI
  have hgap := hR.2.1
  have hturn : 10 * (η * I.modulus) ≤ fullTurn := by linarith [hgap.1.trans hgap.2]
  have pa := line_proper hI hη hAs hA
  have pb := line_proper hI hη hBs hB
  have land : ∀ (j : Bool) (C : Curve), Lands I m η j C → C.finish ∈ I.receive j := by
    intro j C hC
    obtain ⟨y, e, h⟩ := hC.2.2
    refine ⟨by rw [e]; exact ⟨_, by simp, rfl⟩, ?_⟩
    rw [e, value_pt]
    have e2 : ((I.modulus : ℂ) + y * Complex.I).im = y := by simp
    rw [e2]
    exact hR.1 j y (h.trans (by linarith))
  -- the clauses for one curve
  have one : ∀ (j : Bool) (C : Curve), C.Simple → Lands I m η j C →
      C.Simple ∧ C.start = I.start j ∧ C.finish ∈ I.oneEdge ∧ C.trace ⊆ closure I.strip ∧ C.firstTime I.oneEdge = 1 ∧
        ∀ i : ℤ, ∀ e : Bool, pt (deck i (value (I.start e))) ∉ C.openTrace := by
    intro j C hCs hC
    refine ⟨hCs, hC.1, (land j C hC).1, ?_, ?_, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨z, e, h, -⟩ := run_near hI hη hC ht
      rw [e]
      exact (N79_1Cross.mem_closure_strip I.modulus _).2 ⟨hI, Or.inr h⟩
    · refine (N79_1Cross.firstTime_eq_one C _).2 fun t ht h => ?_
      obtain ⟨z, e, -, -, h1, -⟩ := run_near hI hη hC ht
      obtain ⟨w, hw, e2⟩ := h
      rw [e] at e2
      exact h1 (by rw [← pt_injective e2]; exact hw)
    · rintro i e ⟨t, ht, h⟩
      have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
      obtain ⟨z, e1, h1, h2, -, h4⟩ := run_near hI hη hC htI
      have e2 : z = deck i (mark I e * Complex.I) := by
        rw [e1, start_eq, value_pt] at h; exact pt_injective h
      have hre : z.re = 0 := by rw [e2]; simp [deck]
      have him : z.im = mark I e + fullTurn * i := by rw [e2]; simp [deck]
      have hj := h4 ht.1 hre
      subst hj
      rw [hre, mid_of ⟨le_rfl, hI.le⟩, him, mul_zero, add_zero] at h2
      have h5 := abs_le.1 h2
      cases e
      · simp only [mark, ite_true, Bool.false_eq_true, ite_false] at h5
        rcases le_or_gt i 0 with hi | hi
        · have : (i : ℝ) ≤ 0 := by exact_mod_cast hi
          nlinarith [hgap.1]
        · have : (1 : ℝ) ≤ i := by exact_mod_cast hi
          nlinarith [hgap.2]
      · simp only [mark, ite_true] at h5
        have hi0 : i = 0 := by
          rcases lt_trichotomy i 0 with hi | hi | hi
          · have : (i : ℝ) ≤ -1 := by exact_mod_cast (show i ≤ -1 by omega)
            nlinarith
          · exact hi
          · have : (1 : ℝ) ≤ i := by exact_mod_cast hi
            nlinarith
        subst hi0
        have h6 : C.run t = C.run 0 := by
          rw [show C.run 0 = I.start true from hC.1, h, start_eq, value_pt]
          simp [deck]
        exact ht.1.ne' (hCs htI ⟨le_rfl, zero_le_one⟩ h6)
  refine ⟨⟨fun s => ?_, ?_, fun i => ?_⟩, land false A hA, land true B hB⟩
  · cases s
    · exact one false A hAs hA
    · exact one true B hBs hB
  · rw [disjoint_left]
    rintro _ ⟨⟨t, ht, rfl⟩, h1⟩ ⟨_, ⟨y, -, rfl⟩, h2⟩
    obtain ⟨z, e, -, -, -, h4⟩ := run_near hI hη hA ht
    have e2 : z = y * Complex.I := by rw [e] at h2; exact (pt_injective h2).symm
    have h5 : 0 < t := lt_of_le_of_ne ht.1 fun h => h1 (by rw [← h]; rfl)
    have := h4 h5 (by rw [e2]; simp)
    exact absurd this (by simp)
  · have s1 : Sep ((I.extendedLine A).translate i) ((I.extendedLine B).translate i) := by
      intro s t h
      rw [trans_re, trans_re] at h
      rw [trans_im, trans_im]
      have h1 := abs_le.1 (ext_near hI hη hA s)
      have h2 := abs_le.1 (ext_near hI hη hB t)
      have h3 := mid_gap hI hR ((I.extendedLine A).pos s).re
      rw [← h] at h2
      linarith [h1.2, h2.1, h3.1]
    have s2 : Sep ((I.extendedLine B).translate i) ((I.extendedLine A).translate (i + 1)) := by
      intro s t h
      rw [trans_re, trans_re] at h
      rw [trans_im, trans_im]
      have h1 := abs_le.1 (ext_near hI hη hB s)
      have h2 := abs_le.1 (ext_near hI hη hA t)
      have h3 := mid_gap hI hR ((I.extendedLine B).pos s).re
      rw [← h] at h2
      push_cast
      linarith [h1.2, h2.1, h3.2]
    have qa := translate_proper pa
    have qb := translate_proper pb
    exact ⟨lower_of_sep (qa i) (qb i) s1, lower_of_sep (qb i) (qa (i + 1)) s2,
      not_shared (qa i).cont (qb i).cont s1.ne, not_shared (qb i).cont (qa (i + 1)).cont s2.ne⟩

end IGBlueprint.Lib.N79_1Pos
