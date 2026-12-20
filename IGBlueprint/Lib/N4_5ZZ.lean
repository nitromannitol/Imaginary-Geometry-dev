import IGBlueprint.Lib.N4_5I
import IGBlueprint.Lib.N4_5ZE

/-! The finite fresh-exit condition in pocket eligibility is a measurable chord event. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set
open IGBlueprint

namespace IGBlueprint.Lib.N4_5ZZ

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

private def endPairs (n : ℕ) : Set (ℝ × ℝ) :=
  Icc 0 (1 - 1 / ((n : ℝ) + 1)) ×ˢ {1}

private theorem endPairs_compact (n : ℕ) : IsCompact (endPairs n) :=
  isCompact_Icc.prod isCompact_singleton

private theorem exists_endPair {t : ℝ} (ht : t ∈ Ico 0 1) :
    ∃ n : ℕ, (t, 1) ∈ endPairs n := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 ht.2)
  exact ⟨n, ⟨ht.1, by linarith⟩, rfl⟩

private theorem first_mem_of_endPair {n : ℕ} {z : ℝ × ℝ} (hz : z ∈ endPairs n) :
    z.1 ∈ Ico 0 1 := by
  have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  exact ⟨hz.1.1, by linarith [hz.1.2]⟩

/-- No earlier parameter of the curve has the terminal value, on a measurable event. -/
theorem measurableSet_endNotVisited :
    MeasurableSet {c : Curve | ∀ t ∈ Ico (0 : ℝ) 1, c.run t ≠ c.run 1} := by
  have e : {c : Curve | ∀ t ∈ Ico (0 : ℝ) 1, c.run t ≠ c.run 1} =
      ⋂ n : ℕ, {c : Curve | ∃ z ∈ endPairs n, (c.run z.1, c.run z.2) ∈ diagonal Sph}ᶜ := by
    ext c
    simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff]
    constructor
    · rintro h n ⟨z, hz, he⟩
      have h1 : z.2 = 1 := hz.2
      exact h z.1 (first_mem_of_endPair hz) (h1 ▸ he)
    · intro h t ht he
      obtain ⟨n, hn⟩ := exists_endPair ht
      exact h n ⟨(t, 1), hn, he⟩
  rw [e]
  exact MeasurableSet.iInter fun n => (N4_5I.meas_exists (endPairs_compact n) isClosed_diagonal).compl

private theorem endSide_measurable (s : Side) : MeasurableSet {c : Curve | c.run 1 ∈ s.physicalRay} := by
  let b := fun c : Curve => (value (c.run 1)).re
  have hb : Measurable b := Complex.measurable_re.comp
    (N1_1.measurable_value.comp (N1_1.measurable_run 1))
  have e : {c : Curve | c.run 1 ∈ s.physicalRay} =
      {c : Curve | c.run 1 = realPt (b c)} ∩ {c : Curve | 0 < s.sign * b c} := by
    ext c
    constructor
    · rintro ⟨x, hx, hex⟩
      have hbx : b c = x := by unfold b; rw [← hex]; rfl
      refine ⟨?_, ?_⟩
      · change c.run 1 = realPt (b c)
        rw [hbx, hex]
      · change 0 < s.sign * b c
        rwa [hbx]
    · rintro ⟨he, hx⟩
      exact ⟨b c, hx, he.symm⟩
  rw [e]
  exact (measurableSet_eq_fun (N1_1.measurable_run 1)
    (N4_5ZE.continuous_realPt.measurable.comp hb)).inter
      (measurableSet_lt measurable_const (hb.const_mul _))

/-- A finite exit on a specified side is fresh when it avoids the marks and all prior visits
on that side lie strictly closer to the start. -/
theorem measurableSet_freshExit (w : Word) (s : Side) :
    MeasurableSet {c : Curve | c.run 1 ∈ s.physicalRay ∧ (value (c.run 1)).re ∉ w.marks ∧
      ∀ t ∈ Ico (0 : ℝ) 1, c.run t ≠ c.run 1 ∧
        ∀ x ∈ s.ray, c.run t = realPt x → |x| < |(value (c.run 1)).re|} := by
  let E := {c : Curve | c.run 1 ∈ s.physicalRay}
  let F := {c : Curve | (value (c.run 1)).re ∉ w.marks}
  let G := {c : Curve | ∀ t ∈ Ico (0 : ℝ) 1, c.run t ≠ c.run 1}
  let V := ⋂ n : ℕ, ⋂ m : ℕ,
    {c : Curve | ∃ z ∈ endPairs n, (c.run z.1, c.run z.2) ∈ N4_5I.Cr m}ᶜ
  have hF : MeasurableSet F :=
    (Complex.measurable_re.comp (N1_1.measurable_value.comp (N1_1.measurable_run 1)))
      ((N4_5J.marks_fin w).measurableSet.compl)
  have hV : MeasurableSet V :=
    MeasurableSet.iInter fun n => MeasurableSet.iInter fun m =>
      (N4_5I.meas_exists (endPairs_compact n) (N4_5I.isClosed_Cr m)).compl
  have e : {c : Curve | c.run 1 ∈ s.physicalRay ∧ (value (c.run 1)).re ∉ w.marks ∧
        ∀ t ∈ Ico (0 : ℝ) 1, c.run t ≠ c.run 1 ∧
          ∀ x ∈ s.ray, c.run t = realPt x → |x| < |(value (c.run 1)).re|} = E ∩ F ∩ G ∩ V := by
    ext c
    constructor
    · rintro ⟨hE, hF, h⟩
      refine ⟨⟨⟨hE, hF⟩, fun t ht => (h t ht).1⟩, ?_⟩
      obtain ⟨b, hb, hb1⟩ := hE
      simp only [V, mem_iInter, mem_compl_iff, mem_ofPred_eq]
      rintro n m ⟨z, hz, ⟨xy, hxy, he⟩⟩
      have h1 : z.2 = 1 := hz.2
      have hb' : xy.2 = b := N4_5D.realPt_inj (by
        have he2 := congrArg Prod.snd he
        simpa only [h1, ← hb1] using he2)
      have hxy1 := hxy.1
      have hxy2 := hxy.2.1
      rw [hb'] at hxy1 hxy2
      have hp : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      have hx : xy.1 ∈ s.ray := by
        change 0 < s.sign * b at hb
        change 0 < s.sign * xy.1
        have hpos := hp.trans_le hxy1
        cases s <;> simp only [Side.sign] at hb ⊢ <;> nlinarith
      have hl := (h z.1 (first_mem_of_endPair hz)).2 xy.1 hx (congrArg Prod.fst he).symm
      rw [← hb1] at hl
      exact (not_lt_of_ge hxy2) hl
    · rintro ⟨⟨⟨hE, hF⟩, hG⟩, hV⟩
      refine ⟨hE, hF, fun t ht => ⟨hG t ht, ?_⟩⟩
      obtain ⟨b, hb, hb1⟩ := hE
      intro x hx he
      rw [← hb1]
      change |x| < |b|
      by_contra hn
      push Not at hn
      have hprod : 0 < x * b := by
        change 0 < s.sign * x at hx
        change 0 < s.sign * b at hb
        cases s <;> simp only [Side.sign] at hx hb <;> nlinarith
      obtain ⟨n, hn'⟩ := exists_endPair ht
      obtain ⟨m, hm⟩ := exists_nat_gt (max |x| (x * b)⁻¹)
      have hmx : |x| ≤ (m : ℝ) + 1 := by
        linarith [le_max_left |x| ((x * b)⁻¹)]
      have hmi : (x * b)⁻¹ < (m : ℝ) + 1 := by
        linarith [le_max_right |x| ((x * b)⁻¹)]
      have hmprod : 1 / ((m : ℝ) + 1) ≤ x * b := by
        rw [one_div, inv_le_comm₀ (by positivity : 0 < (m : ℝ) + 1) hprod]
        exact hmi.le
      simp only [V, mem_iInter, mem_compl_iff, mem_ofPred_eq] at hV
      exact hV n m ⟨(t, 1), hn', (x, b),
        ⟨hmprod, hn, hmx⟩, Prod.ext he.symm hb1⟩
  rw [e]
  exact (((endSide_measurable s).inter hF).inter measurableSet_endNotVisited).inter hV

end IGBlueprint.Lib.N4_5ZZ
