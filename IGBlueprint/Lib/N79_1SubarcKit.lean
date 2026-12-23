import IGBlueprint.Lib.CurveMeas
import IGBlueprint.Lib.N22_1CurveParts
import IGBlueprint.S60ShoreData
import IGBlueprint.S73ChangesData
import IGBlueprint.Lib.N34_3_BranchEnds
import IGBlueprint.Lib.N5_2W
import IGBlueprint.Lib.N15_1Back
import IGBlueprint.Lib.N5_2FinU

/-!
# Subarcs: a rescaled window of a path, and measurability of the relation

A window of a continuous path is a subarc of the path, and `subarc` is a Borel relation on curves.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Real Classical

namespace IGBlueprint.Lib.N79_1SubarcKit

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.CurveMeas

attribute [local instance] CurveBorel.sphMetric

attribute [-instance] IGBlueprint.curveTopology

/-- A window of a continuous path is a subarc of the path. -/
theorem ofFun_window_subarc {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) {α β : ℝ} (hα : 0 ≤ α)
    (hab : α ≤ β) (hβ : β ≤ 1) :
    (Curve.ofFun fun u => F (α + (β - α) * u)).subarc (Curve.ofFun F) := by
  set p : RawCurve := ⟨fun u => F u, hF.domRestrict⟩ with hp
  have hmem : ∀ u ∈ unitInterval, α + (β - α) * u ∈ unitInterval := fun u hu =>
    ⟨add_nonneg hα (mul_nonneg (sub_nonneg.2 hab) hu.1), by
      nlinarith [mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.2 hab)]⟩
  have hpF : ∀ u : unitInterval, p u = F u := fun _ => rfl
  have e1 : Curve.ofFun F = Curve.ofRaw p := IGBlueprint.Lib.N17_2Chart.ofFun_eq hpF
  have e2 : (Curve.ofFun fun u => F (α + (β - α) * u)) =
      Curve.ofFun fun s => p (projIcc 0 1 zero_le_one (α + (β - α) * s)) := by
    set q : RawCurve := ⟨fun s => p (projIcc 0 1 zero_le_one (α + (β - α) * s)),
      p.continuous.comp (continuous_projIcc.comp
        (continuous_const.add (continuous_const.mul continuous_subtype_val)))⟩ with hq
    have h1 : (Curve.ofFun fun u => F (α + (β - α) * u)) = Curve.ofRaw q := by
      refine IGBlueprint.Lib.N17_2Chart.ofFun_eq fun u => ?_
      show F (projIcc 0 1 zero_le_one (α + (β - α) * u)) = _
      rw [projIcc_of_mem zero_le_one (hmem u u.2)]
    have h2 : (Curve.ofFun fun s => p (projIcc 0 1 zero_le_one (α + (β - α) * s))) = Curve.ofRaw q :=
      IGBlueprint.Lib.N17_2Chart.ofFun_eq fun _ => rfl
    rw [h1, h2]
  rw [e1, e2]
  by_cases hL : 0 < Curve.clock p 1
  · exact ⟨_, IGBlueprint.Lib.StrongMarkov.phr_mem p α, _,
      ⟨IGBlueprint.Lib.StrongMarkov.monotone_phr p hab, (IGBlueprint.Lib.StrongMarkov.phr_mem p β).2⟩,
      IGBlueprint.Lib.StrongMarkov.part_ofRaw hL ⟨hα, hab.trans hβ⟩ ⟨hα.trans hab, hβ⟩ hab⟩
  · have hc : ∀ u : unitInterval, p u = p 0 := fun u => by
      by_contra h
      rcases eq_or_ne (p 0) (p 1) with e | e
      · exact hL (IGBlueprint.Lib.N5_2.clock_pos_of_ne p (a := u) (b := 0) h)
      · exact hL (IGBlueprint.Lib.N15_1.clock_pos_of e)
    set q : Sph := p 0 with hq
    set k : Curve := Curve.ofFun fun _ => q with hk
    have hkr : k = Curve.ofRaw (ContinuousMap.const unitInterval q) :=
      IGBlueprint.Lib.N17_2Chart.ofFun_eq fun _ => rfl
    have h1 : Curve.ofRaw p = k := by
      rw [hkr]
      congr 1
      exact ContinuousMap.ext hc
    have h2 : (Curve.ofFun fun s => p (projIcc 0 1 zero_le_one (α + (β - α) * s))) = k :=
      (IGBlueprint.Lib.N17_2Chart.ofFun_eq (p := ContinuousMap.const unitInterval q)
        (F := fun s => p (projIcc 0 1 zero_le_one (α + (β - α) * s)))
        fun u => (hc _).symm).trans hkr.symm
    rw [h1, h2]
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    unfold Curve.part
    rw [hk]
    congr 1
    funext s
    exact IGBlueprint.Lib.N5_2Fin.run_const (F := fun _ => q) (fun _ => rfl) _ (by simp)

/-- A subarc of a window of a continuous path is a subarc of the path. -/
theorem subarc_of_subarc_window {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) {α β : ℝ} (hα : 0 ≤ α)
    (hab : α ≤ β) (hβ : β ≤ 1) {X : Curve} (h : X.subarc (Curve.ofFun fun u => F (α + (β - α) * u))) :
    X.subarc (Curve.ofFun F) := by
  set G : ℝ → Sph := fun u => F (α + (β - α) * u) with hG
  have hmem : ∀ u ∈ unitInterval, α + (β - α) * u ∈ unitInterval := fun u hu =>
    ⟨add_nonneg hα (mul_nonneg (sub_nonneg.2 hab) hu.1), by
      nlinarith [mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.2 hab)]⟩
  have hGc : ContinuousOn G unitInterval :=
    hF.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn hmem
  set p : RawCurve := ⟨fun u => G u, hGc.domRestrict⟩ with hp
  have hpG : ∀ u : unitInterval, p u = G u := fun _ => rfl
  have e1 : Curve.ofFun G = Curve.ofRaw p := IGBlueprint.Lib.N17_2Chart.ofFun_eq hpG
  obtain ⟨x, hx, y, hy, rfl⟩ := h
  rw [e1]
  by_cases hL : 0 < Curve.clock p 1
  · have h0 := IGBlueprint.Lib.StrongMarkov.phr_zero hL
    have h1 := IGBlueprint.Lib.StrongMarkov.phr_one hL
    have hc := IGBlueprint.Lib.StrongMarkov.continuous_phr p
    obtain ⟨a, ha, rfl⟩ : x ∈ IGBlueprint.Lib.StrongMarkov.phr p '' Icc 0 1 := by
      refine intermediate_value_Icc zero_le_one hc.continuousOn ?_
      rwa [h0, h1]
    obtain ⟨b, hb, rfl⟩ : y ∈ IGBlueprint.Lib.StrongMarkov.phr p '' Icc a 1 := by
      refine intermediate_value_Icc ha.2 hc.continuousOn ?_
      rw [h1]
      exact ⟨hy.1, hy.2⟩
    have hbI : b ∈ unitInterval := ⟨ha.1.trans hb.1, hb.2⟩
    rw [IGBlueprint.Lib.StrongMarkov.part_ofRaw hL ha hbI hb.1]
    have e : (Curve.ofFun fun s => p (projIcc 0 1 zero_le_one (a + (b - a) * s))) =
        Curve.ofFun fun s => F ((α + (β - α) * a) + ((α + (β - α) * b) - (α + (β - α) * a)) * s) := by
      apply IGBlueprint.Lib.N34_3.ofFun_congr
      intro s
      have hs : a + (b - a) * s ∈ unitInterval :=
        ⟨add_nonneg ha.1 (mul_nonneg (sub_nonneg.2 hb.1) s.2.1), by
          nlinarith [mul_le_mul_of_nonneg_left s.2.2 (sub_nonneg.2 hb.1), hbI.2]⟩
      rw [projIcc_of_mem zero_le_one hs, hpG]
      exact congrArg F (by ring)
    rw [e]
    refine ofFun_window_subarc hF ?_ ?_ ?_
    · exact (hmem a ha).1
    · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hb.1 (sub_nonneg.2 hab))
    · exact (hmem b hbI).2
  · have hc : ∀ u : unitInterval, p u = p 0 := fun u => by
      by_contra h
      rcases eq_or_ne (p 0) (p 1) with e | e
      · exact hL (IGBlueprint.Lib.N5_2.clock_pos_of_ne p (a := u) (b := 0) h)
      · exact hL (IGBlueprint.Lib.N15_1.clock_pos_of e)
    set q : Sph := p 0 with hq
    have hkr : Curve.ofRaw p = Curve.ofFun fun _ => q :=
      (show Curve.ofRaw p = Curve.ofRaw (ContinuousMap.const unitInterval q) from
        congrArg _ (ContinuousMap.ext hc)).trans (IGBlueprint.Lib.N17_2Chart.ofFun_eq fun _ => rfl).symm
    have h2 : (Curve.ofRaw p).part x y = Curve.ofFun fun _ => F (α + (α - α) * 0) := by
      rw [hkr]
      unfold Curve.part
      refine IGBlueprint.Lib.N34_3.ofFun_congr fun s => ?_
      have hF0 : q = F (α + (α - α) * 0) := by
        rw [hq, hpG]
        exact congrArg F (by simp)
      rw [← hF0]
      exact IGBlueprint.Lib.N5_2Fin.run_const (F := fun _ => q) (fun _ => rfl) _
        ⟨add_nonneg hx.1 (mul_nonneg (sub_nonneg.2 hy.1) s.2.1), by
          nlinarith [mul_le_mul_of_nonneg_left s.2.2 (sub_nonneg.2 hy.1), hy.2]⟩
    rw [h2]
    have h3 := ofFun_window_subarc hF (α := α) (β := α) hα le_rfl (hab.trans hβ)
    have e : (Curve.ofFun fun _ : ℝ => F (α + (α - α) * 0)) = Curve.ofFun fun u => F (α + (α - α) * u) := by
      congr 1
      funext u
      simp
    rwa [e]

/-- the pairs of raw curves of which the first is a part of the second -/
private theorem isClosed_rawSubarc :
    IsClosed {x : RawCurve × RawCurve | ∃ q : ℝ × ℝ, (0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ 1) ∧
      Curve.ofRaw (partOf x.2 q.1 q.2) = Curve.ofRaw x.1} := by
  set K : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ 1} with hK
  have hKc : IsCompact K := by
    refine (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).of_isClosed_subset ?_
      fun q hq => ⟨⟨hq.1, hq.2.1.trans hq.2.2⟩, hq.1.trans hq.2.1, hq.2.2⟩
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_snd).inter (isClosed_le continuous_snd continuous_const))
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have hc : IsClosed {y : (RawCurve × RawCurve) × K |
      Curve.ofRaw (partOf y.1.2 (y.2 : ℝ × ℝ).1 (y.2 : ℝ × ℝ).2) = Curve.ofRaw y.1.1} := by
    refine isClosed_eq (continuous_ofRaw.comp (continuous_partOf.comp
      ((continuous_snd.comp continuous_fst).prodMk
        ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))))
      (continuous_ofRaw.comp (continuous_fst.comp continuous_fst))
  have h := isClosedMap_fst_of_compactSpace _ hc
  convert h using 1
  ext x
  constructor
  · rintro ⟨q, hq, h⟩
    exact ⟨(x, ⟨q, hq⟩), h, rfl⟩
  · rintro ⟨⟨x', q⟩, h, rfl⟩
    exact ⟨q, q.2, h⟩

/-- **`subarc` is a Borel relation.** -/
theorem measurableSet_subarc : MeasurableSet {z : Curve × Curve | z.1.subarc z.2} := by
  have hR : Measurable fun z : Curve × Curve => (z.1.rep, z.2.rep) :=
    (IGBlueprint.Lib.CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk
      (IGBlueprint.Lib.CurveRepMeasurable.measurable_rep.comp measurable_snd)
  have e : {z : Curve × Curve | z.1.subarc z.2} = (fun z : Curve × Curve => (z.1.rep, z.2.rep)) ⁻¹'
      {x : RawCurve × RawCurve | ∃ q : ℝ × ℝ, (0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ 1) ∧
        Curve.ofRaw (partOf x.2 q.1 q.2) = Curve.ofRaw x.1} := by
    ext ⟨A, B⟩
    have hA : Curve.ofRaw A.rep = A := ofRaw_rep A
    simp only [mem_ofPred_eq, mem_preimage]
    constructor
    · rintro ⟨a, ha, b, hb, h⟩
      refine ⟨(a, b), ⟨ha.1, hb.1, hb.2⟩, ?_⟩
      rw [hA, ← part_eq_partOf]; exact h
    · rintro ⟨q, ⟨h1, h2, h3⟩, h⟩
      refine ⟨q.1, ⟨h1, h2.trans h3⟩, q.2, ⟨h2, h3⟩, ?_⟩
      rw [part_eq_partOf, h, hA]
  rw [e]
  exact hR isClosed_rawSubarc.measurableSet

end IGBlueprint.Lib.N79_1SubarcKit
