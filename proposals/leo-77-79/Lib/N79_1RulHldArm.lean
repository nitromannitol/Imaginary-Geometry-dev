import IGBlueprint.Lib.N79_1RulHldCha
import IGBlueprint.Lib.N79_1PosLanLin
import IGBlueprint.Lib.N79_1RulFst
import IGBlueprint.Lib.ExtWangWuLevelFollow
import IGBlueprint.Lib.N34_3_LensShift

/-!
# Step 1b of 79.1, `HoldStep`: from curves to lines

`Arm A e M Y`: a simple curve in the closed strip from the height `e` of the left edge to the height `Y` of the right one, which meets the
right edge only at its end. `Arm.dev`: its line with a new beginning. `Arm.reads`: a segment of the left edge followed by a piece of `A`
is the part of that line in the closed strip.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N79_1RulHld

open IGBlueprint N29_1 N29_5Fin
open IGBlueprint.Lib.N79_1Cross (ext Good)

structure Arm (A : Curve) (e M Y : ℝ) : Prop where
  simple : A.Simple
  start : A.start = pt ((e : ℂ) * Complex.I)
  finish : A.finish = pt ((M : ℂ) + (Y : ℂ) * Complex.I)
  pole : pole ∉ A.trace
  re : ∀ t ∈ Icc (0 : ℝ) 1, (value (A.run t)).re ∈ Icc 0 M
  edge : ∀ t ∈ Icc (0 : ℝ) 1, (value (A.run t)).re = M → t = 1
  wide : 0 < M

variable {A : Curve} {e M Y H s₀ : ℝ}

namespace Arm

variable (P : Arm A e M Y)
include P

theorem run_pt {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : A.run t = pt (value (A.run t)) := by
  obtain ⟨z, hz⟩ := exists_pt (fun h => P.pole (h ▸ ⟨t, ht, rfl⟩) : A.run t ≠ IGBlueprint.pole)
  rw [hz]; rfl

omit P in
theorem ext_mid {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ext A t = value (A.run t) := by
  simp only [N79_1Cross.ext, if_neg (not_lt.2 ht.1), if_pos ht.2]

theorem ext_left {t : ℝ} (ht : t ≤ 0) : ext A t = (t : ℂ) + (e : ℂ) * Complex.I := by
  rcases ht.lt_or_eq with h | rfl
  · simp only [N79_1Cross.ext, if_pos h, P.start]; exact add_comm _ _
  · rw [ext_mid ⟨le_rfl, zero_le_one⟩, show A.run 0 = _ from P.start]
    simp [value, pt]

theorem ext_right {t : ℝ} (ht : 1 ≤ t) : ext A t = ((M + (t - 1) : ℝ) : ℂ) + (Y : ℂ) * Complex.I := by
  rcases ht.eq_or_lt with rfl | h
  · rw [ext_mid ⟨zero_le_one, le_rfl⟩, show A.run 1 = _ from P.finish]
    show (M : ℂ) + (Y : ℂ) * Complex.I = _
    simp
  · simp only [N79_1Cross.ext, if_neg (by linarith : ¬ t < 0), if_neg (not_le.2 h), P.finish]
    show (M : ℂ) + (Y : ℂ) * Complex.I + _ = _
    push_cast; ring

theorem good : Good M A := by
  refine ⟨P.simple, by rw [P.start]; exact OnePoint.coe_ne_infty _, by rw [P.finish]; exact OnePoint.coe_ne_infty _, ?_, ?_, P.wide.le,
    fun t ht _ => P.re t ht⟩
  · rw [P.start]; show ((e : ℂ) * Complex.I).re = 0; simp
  · rw [P.finish]; show ((M : ℂ) + (Y : ℂ) * Complex.I).re = M; simp

theorem proper : ProperLine (ext A) := N79_1PosLan.ext_proper P.good P.pole

theorem re_lt {t : ℝ} (ht : t < 1) : (ext A t).re < M := by
  rcases le_total t 0 with h | h
  · rw [P.ext_left h]; simp; linarith [P.wide]
  · have hI : t ∈ Icc (0 : ℝ) 1 := ⟨h, ht.le⟩
    rw [ext_mid hI]
    exact lt_of_le_of_ne (P.re t hI).2 fun h' => ht.ne (P.edge t hI h')

theorem re_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ (ext A t).re := by
  rcases le_total t 1 with h | h
  · rw [ext_mid ⟨ht, h⟩]; exact (P.re t ⟨ht, h⟩).1
  · rw [P.ext_right h]; simp; linarith [P.wide]

/-- The line of `A` as a set. -/
theorem range_iff {z : ℂ} : z ∈ range (ext A) ↔ (z.re ≤ 0 ∧ z.im = e) ∨ pt z ∈ A.trace ∨ (M ≤ z.re ∧ z.im = Y) := by
  constructor
  · rintro ⟨t, rfl⟩
    rcases le_total t 0 with h | h
    · left; rw [P.ext_left h]; simpa using h
    rcases le_total t 1 with h1 | h1
    · right; left; rw [ext_mid ⟨h, h1⟩, ← P.run_pt ⟨h, h1⟩]; exact ⟨t, ⟨h, h1⟩, rfl⟩
    · right; right; rw [P.ext_right h1]; simpa using h1
  · rintro (⟨h, h'⟩ | ⟨t, ht, h⟩ | ⟨h, h'⟩)
    · exact ⟨z.re, by rw [P.ext_left h]; apply Complex.ext <;> simp [h']⟩
    · exact ⟨t, by rw [ext_mid ht, h]; rfl⟩
    · exact ⟨z.re - M + 1, by rw [P.ext_right (by linarith)]; apply Complex.ext <;> simp [h']⟩

/-- The line with a new beginning at height `H` which joins `A` at time `s₀`. -/
theorem dev {h : ℝ} (hs : s₀ ∈ Icc (0 : ℝ) 1) (hh : A.run s₀ = pt ((h : ℂ) * Complex.I)) (hH : h ≠ H)
    (hoff : ∀ s ∈ Icc (0 : ℝ) 1, s₀ < s → ∀ y ∈ uIcc h H, A.run s ≠ pt ((y : ℂ) * Complex.I)) :
    Dev (ext A) e s₀ H ∧ (ext A s₀).im = h := by
  have h0 : ext A s₀ = (h : ℂ) * Complex.I := by rw [ext_mid hs, hh]; rfl
  have him : (ext A s₀).im = h := by rw [h0]; simp
  refine ⟨⟨P.proper, fun t ht => P.ext_left ht, fun t ht => P.re_nonneg ht, hs.1, by rw [h0]; simp, by rwa [him], ?_⟩, him⟩
  intro s hs' hre hmem
  rw [him] at hmem
  rcases le_total s 1 with h1 | h1
  · have hI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.trans hs'.le, h1⟩
    refine hoff s hI hs' _ hmem ?_
    rw [P.run_pt hI, ← ext_mid hI]; exact congrArg pt (eq_im hre)
  · rw [P.ext_right h1] at hre; simp at hre; linarith [P.wide]

theorem reads {h : ℝ} (hs : s₀ ∈ Icc (0 : ℝ) 1) (D : Dev (ext A) e s₀ H) (him : (ext A s₀).im = h) {B : Curve}
    (hB : ∀ x, x ∈ B.trace ↔ (∃ y ∈ uIcc h H, x = pt ((y : ℂ) * Complex.I)) ∨ ∃ s ∈ Icc s₀ 1, A.run s = x) :
    Reads B (N79_1RulHld.dev (ext A) s₀ H) M := by
  constructor
  · rw [hB]
    rintro (⟨y, -, h⟩ | ⟨s, hs', h⟩)
    · exact OnePoint.infty_ne_coe _ h
    · exact P.pole (h ▸ ⟨s, ⟨hs.1.trans hs'.1, hs'.2⟩, rfl⟩)
  · intro z
    rw [hB, D.range_iff, him]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨s, hs', h⟩)
      · have h := pt_emb.injective h
        subst h
        exact ⟨Or.inr (Or.inl ⟨by simp, by simpa using hy⟩), by simp [P.wide.le]⟩
      · have hI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.trans hs'.1, hs'.2⟩
        have e1 : ext A s = z := by rw [ext_mid hI, h]; rfl
        exact ⟨Or.inr (Or.inr ⟨s, hs'.1, e1⟩), by rw [← e1, ext_mid hI]; exact P.re s hI⟩
    · rintro ⟨⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨s, hs', h⟩, h3⟩
      · have h4 : z.re = 0 := le_antisymm h1 h3.1
        exact Or.inl ⟨z.im, by rw [h2]; exact right_mem_uIcc, congrArg pt (eq_im h4)⟩
      · exact Or.inl ⟨z.im, h2, congrArg pt (eq_im h1)⟩
      · right
        rcases le_total s 1 with h4 | h4
        · exact ⟨s, ⟨hs', h4⟩, by rw [P.run_pt ⟨hs.1.trans hs', h4⟩, ← ext_mid ⟨hs.1.trans hs', h4⟩, h]⟩
        · have h5 := h3.2
          rw [← h, P.ext_right h4] at h5
          simp at h5
          have h6 : s = 1 := by linarith
          subst h6
          exact ⟨1, ⟨hs', le_rfl⟩, by rw [P.run_pt ⟨zero_le_one, le_rfl⟩, ← ext_mid ⟨zero_le_one, le_rfl⟩, h]⟩

/-- Copies of an arm. -/
theorem shift (j : ℤ) : Arm (AnnularCut.liftShift A j) (e + fullTurn * j) M (Y + fullTurn * j) := by
  have hc := N79_1Rul.cont_deck j
  have hi : Function.Injective (atInfinity (deck j)) :=
    (Homeomorph.onePointCongr (Homeomorph.addRight (fullTurn * j * Complex.I))).injective
  obtain ⟨h1, h2, h3⟩ := ExtWangWuLevel.map_simple P.simple hc hi
  have hre : ∀ z : ℂ, (deck j z).re = z.re := fun z => by simp [deck]
  have key : ∀ t ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 1, (AnnularCut.liftShift A j).run t = pt (deck j (value (A.run u))) := by
    intro t ht
    have : (AnnularCut.liftShift A j).run t ∈ (AnnularCut.liftShift A j).trace := ⟨t, ht, rfl⟩
    rw [N79_1Rul.shift_trace] at this
    obtain ⟨_, ⟨u, hu, rfl⟩, he⟩ := this
    exact ⟨u, hu, by rw [← he]; conv_lhs => rw [P.run_pt hu]
                     rfl⟩
  refine ⟨h1, ?_, ?_, ?_, fun t ht => ?_, fun t ht hM => ?_, P.wide⟩
  · refine h2.trans ?_
    rw [show A.run 0 = _ from P.start]
    show pt (deck j _) = _
    congr 1; simp only [deck]; push_cast; ring
  · refine h3.trans ?_
    rw [show A.run 1 = _ from P.finish]
    show pt (deck j _) = _
    congr 1; simp only [deck]; push_cast; ring
  · rintro ⟨t, ht, he⟩
    obtain ⟨u, -, hu⟩ := key t ht
    exact OnePoint.coe_ne_infty _ (hu.symm.trans he)
  · obtain ⟨u, hu, he⟩ := key t ht
    rw [he]; show (deck j _).re ∈ _
    rw [hre]; exact P.re u hu
  · obtain ⟨u, hu, he⟩ := key t ht
    rw [he] at hM
    have h4 : (deck j (value (A.run u))).re = M := hM
    rw [hre] at h4
    have h5 := P.edge u hu h4
    refine h1 ht ⟨zero_le_one, le_rfl⟩ ?_
    refine he.trans (Eq.trans ?_ h3.symm)
    conv_rhs => rw [P.run_pt ⟨zero_le_one, le_rfl⟩]
    rw [h5]; rfl

theorem range_shift (j : ℤ) : range (ext (AnnularCut.liftShift A j)) = range (deck j ∘ ext A) := by
  ext z
  have h1 : z ∈ range (deck j ∘ ext A) ↔ z - fullTurn * j * Complex.I ∈ range (ext A) := by
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨t, by simp [deck]⟩
    · rintro ⟨t, ht⟩; exact ⟨t, by simp [deck, ht]⟩
  rw [h1, (P.shift j).range_iff, P.range_iff, N79_1Rul.shift_trace]
  have h2 : pt z ∈ atInfinity (deck j) '' A.trace ↔ pt (z - fullTurn * j * Complex.I) ∈ A.trace := by
    constructor
    · rintro ⟨x, hx, he⟩
      obtain ⟨w, rfl⟩ := exists_pt (fun h => P.pole (h ▸ hx) : x ≠ IGBlueprint.pole)
      have : deck j w = z := pt_emb.injective he
      rw [← this]; simpa [deck] using hx
    · intro h; exact ⟨_, h, congrArg pt (by simp [deck])⟩
  rw [h2]
  have h3 : (z - fullTurn * j * Complex.I).re = z.re := by simp
  have h4 : (z - fullTurn * j * Complex.I).im = z.im - fullTurn * j := by simp
  rw [h3, h4, sub_eq_iff_eq_add, sub_eq_iff_eq_add]

end Arm

/-- The vertical piece, exactly. -/
theorem line_trace (x y : ℝ) {p : Sph} : p ∈ ((linePiece x y).map (atInfinity fun z => z * Complex.I)).trace ↔
    ∃ t ∈ uIcc y x, p = pt ((t : ℂ) * Complex.I) := by
  have hc : ContinuousOn (fun t : ℝ => realPt (x + t * (y - x))) (Icc 0 1) :=
    (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))).continuousOn
  rw [N61_3Fin.map_trace N79_1Rul.cont_timesI.continuousOn]
  obtain ⟨φ, h⟩ := N62_7Fin.exists_clocked hc
  rw [show (linePiece x y).trace = _ from h.trace]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨x + t * (y - x), mid_uIcc ht.1 ht.2, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    rcases eq_or_ne y x with rfl | hne
    · refine ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, ?_⟩
      rw [uIcc_self] at hu
      have : u = y := hu
      simp [this]; rfl
    · obtain ⟨t, ht, rfl⟩ := uIcc_mid hne hu
      exact ⟨_, ⟨t, ht, rfl⟩, rfl⟩

end IGBlueprint.Lib.N79_1RulHld
