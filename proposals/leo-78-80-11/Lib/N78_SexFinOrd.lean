import IGBlueprint.Lib.N78_SexFinDefs
import IGBlueprint.Lib.N79_1PosLanLin
import IGBlueprint.Lib.N29_5Projection

/-!
# 78.1, the lift of the second path: the order of two lifts at the outer edge

`edge_order`: if the lines through two lifts are ordered as in a crossing pair, then the second one ends above the first and below its next copy.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N78_SexFin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N78_CrossPath (startPt mark Lifted Ordering liftCurve liftCurve_props)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

/-- A line which is straight at the height `y` beyond the abscissa `m`. -/
structure Straight (m y : ℝ) (p : Passage) : Prop where
  line : ProperLine p.pos
  tail : ∀ t : ℝ, 1 ≤ t → p.pos t = ((m + (t - 1) : ℝ) : ℂ) + (y : ℂ) * Complex.I
  far : ∀ t : ℝ, m < (p.pos t).re → (p.pos t).im = y

theorem tail_order {m y y' : ℝ} {p q : Passage} (hp : Straight m y p) (hq : Straight m y' q) (h : p.lower q)
    (hI : p.I = univ) (hI' : q.I = univ) (hs : ¬ p.sharedAny q) : y < y' := by
  by_contra hlt
  rcases (not_lt.1 hlt).eq_or_lt with e | hlt
  · refine hs ⟨1, by rw [hI]; trivial, 2, by rw [hI]; trivial, 1, by rw [hI']; trivial, 2, by rw [hI']; trivial, by norm_num, by norm_num, ?_⟩
    have : ∀ u : unitInterval, p.pos (1 + (2 - 1) * (u : ℝ)) = q.pos (1 + (2 - 1) * (u : ℝ)) := fun u => by
      have h1 : (1:ℝ) ≤ 1 + (2 - 1) * (u : ℝ) := by linarith [u.2.1]
      rw [hp.tail _ h1, hq.tail _ h1, e]
    unfold Passage.piece Curve.ofFun
    simp only [this]
  · set V : Set ℂ := {z | m < z.re ∧ z.im < y} with hV
    have hVo : IsOpen V := (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_im continuous_const)
    have h2 : q.pos 2 ∈ V := by
      rw [hq.tail 2 (by norm_num)]
      refine ⟨?_, ?_⟩
      · simp
      · simpa using hlt
    have h3 : q.pos 2 ∈ closure (upSet p.pos) := h.2.2.2 (mem_range_self 2)
    obtain ⟨z, hzV, hzu⟩ := mem_closure_iff.1 h3 V hVo h2
    have hzd : z ∈ downSet p.pos := by
      refine hp.line.mem_downSet_of_ray fun t ht ⟨r, hr⟩ => ?_
      have h4 := hp.far r (by rw [hr]; simpa using hzV.1)
      rw [hr] at h4
      have h5 := hzV.2
      simp at h4
      linarith
    exact disjoint_left.1 (N29_5.disjoint_up_down hp.line) hzu hzd

theorem straight_translate {m y : ℝ} {p : Passage} (h : Straight m y p) (j : ℤ) : Straight m (y + fullTurn * j) (p.translate j) := by
  have hpos : ∀ t, (p.translate j).pos t = p.pos t + ((fullTurn * j : ℝ) : ℂ) * Complex.I := fun t => by
    show deck j (p.pos t) = _
    simp [deck]
  refine ⟨N79_1PosLan.translate_proper h.line j, fun t ht => ?_, fun t ht => ?_⟩
  · rw [hpos, h.tail t ht]; push_cast; ring
  · rw [hpos] at ht ⊢
    have := h.far t (by simpa using ht)
    simp [this]

/-- The line through a lift is straight behind the outer edge. -/
theorem straight_lift {I : AnnularCut} (hm : 0 < I.modulus) {s : Bool} {X : Curve} {t₁ t₂ : ℝ} {β : ℝ → ℂ}
    (h : Lifted I s X t₁ t₂ β) : Straight I.modulus (β 1).im (I.extendedLine (liftCurve β)) := by
  obtain ⟨s1, st1, fin1, -, -, -, -, ran1⟩ := liftCurve_props hm h
  set B := liftCurve β with hB
  have hst : B.start = pt ((mark I s : ℂ) * Complex.I) := by rw [st1]; cases s <;> rfl
  have hrun : ∀ t ∈ Icc (0:ℝ) 1, ∃ z : ℂ, B.run t = pt z ∧ z.re ∈ Icc 0 I.modulus := fun t ht => by
    by_cases h0 : B.run t = B.start
    · exact ⟨_, h0.trans hst, by simp [hm.le]⟩
    · obtain ⟨u, hu, e⟩ := ran1 ⟨mem_image_of_mem _ ht, h0⟩
      exact ⟨β u, e.symm, h.closed u (Ioc_subset_Icc_self hu)⟩
  have hvf : value B.finish = β 1 := by rw [fin1]; rfl
  have hG : N79_1Cross.Good I.modulus B := by
    refine ⟨s1, by rw [hst]; exact OnePoint.coe_ne_infty _, by rw [fin1]; exact OnePoint.coe_ne_infty _, ?_, ?_, hm.le, fun t ht _ => ?_⟩
    · rw [hst]; show ((mark I s : ℂ) * Complex.I).re = 0; simp
    · rw [hvf]; exact h.finish
    · obtain ⟨z, e, hz⟩ := hrun t ht
      rw [e]; exact hz
  have hinf : (OnePoint.infty : Sph) ∉ B.trace := by
    rintro ⟨t, ht, e⟩
    obtain ⟨z, e', -⟩ := hrun t ht
    exact OnePoint.coe_ne_infty z (e'.symm.trans e)
  have hpos : ∀ t, (I.extendedLine B).pos t = if t < 0 then value B.start + t else if t ≤ 1 then value (B.run t)
      else value B.finish + ((t - 1 : ℝ) : ℂ) := fun t => rfl
  have hβ : β 1 = (I.modulus : ℂ) + ((β 1).im : ℂ) * Complex.I := by rw [← h.finish]; exact (re_add_im _).symm
  have htail : ∀ t : ℝ, 1 ≤ t → (I.extendedLine B).pos t = ((I.modulus + (t - 1) : ℝ) : ℂ) + ((β 1).im : ℂ) * Complex.I := by
    intro t ht
    rw [hpos, ite_eq_right (by linarith)]
    by_cases h1 : t ≤ 1
    · have : t = 1 := le_antisymm h1 ht
      subst this
      rw [ite_eq_left le_rfl, show B.run 1 = B.finish from rfl, hvf, sub_self, add_zero]; exact hβ
    · rw [ite_eq_right h1, hvf]
      nth_rewrite 1 [hβ]
      push_cast; ring
  refine ⟨N79_1PosLan.ext_proper hG hinf, htail, fun t ht => ?_⟩
  rcases lt_or_ge t 1 with h1 | h1
  · exfalso
    rw [hpos] at ht
    by_cases h0 : t < 0
    · rw [ite_eq_left h0, hst] at ht
      have : (value (pt ((mark I s : ℂ) * Complex.I)) + (t : ℂ)).re = t := by
        show ((mark I s : ℂ) * Complex.I + (t : ℂ)).re = t; simp
      rw [this] at ht; linarith
    · rw [ite_eq_right h0, ite_eq_left h1.le] at ht
      obtain ⟨z, e, hz⟩ := hrun t ⟨not_lt.1 h0, h1.le⟩
      rw [e] at ht
      exact absurd ht (not_lt.2 hz.2)
  · rw [htail t h1]; simp

/-- **The order at the outer edge.** -/
theorem edge_order {I : AnnularCut} (hm : 0 < I.modulus) {X₁ X₂ : Curve} {a₁ a₂ b₁ b₂ : ℝ} {β₁ β₂ : ℝ → ℂ}
    (h₁ : Lifted I false X₁ a₁ a₂ β₁) (h₂ : Lifted I true X₂ b₁ b₂ β₂) (ho : Ordering I β₁ β₂) :
    (β₂ 1).im - (β₁ 1).im ∈ Ioo 0 fullTurn := by
  have s1 := straight_lift hm h₁
  have s2 := straight_lift hm h₂
  obtain ⟨l1, l2, n1, n2⟩ := ho 0
  have e1 := tail_order (straight_translate s1 0) (straight_translate s2 0) l1 rfl rfl n1
  have e2 := tail_order (straight_translate s2 0) (straight_translate s1 (0 + 1)) l2 rfl rfl n2
  simp only [Int.cast_zero, mul_zero, add_zero, zero_add, Int.cast_one, mul_one] at e1 e2
  exact ⟨by linarith, by linarith⟩

end IGBlueprint.Lib.N78_SexFin
