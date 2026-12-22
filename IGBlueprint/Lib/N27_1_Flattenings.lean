import IGBlueprint.Lib.N27_1Pieces

/-! Node 27.1, piece 13b: all flattenings with their pair lifts form one jointly measurable family
indexed by Baire space. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6

namespace Items
namespace Versions

/-- Ordered pairs of distinct points. -/
abbrev Distinct := {p : ℂ × ℂ // p.1 ≠ p.2}

instance : LocallyCompactSpace Distinct :=
  (isOpen_ne_fun continuous_fst continuous_snd :
    IsOpen {p : ℂ × ℂ | p.1 ≠ p.2}).locallyCompactSpace

/-- The closed set of triples consisting of a homeomorphism, its inverse and a symmetric lift of
its divided difference. -/
def flatData : Set (C(ℂ, ℂ) × C(ℂ, ℂ) × C(Distinct, ℝ)) :=
  {t | (∀ z, t.2.1 (t.1 z) = z) ∧ (∀ z, t.1 (t.2.1 z) = z) ∧
    (∀ p : Distinct, (t.1 p.1.2 - t.1 p.1.1) / (p.1.2 - p.1.1) =
      (‖(t.1 p.1.2 - t.1 p.1.1) / (p.1.2 - p.1.1)‖ : ℂ) * cis (t.2.2 p)) ∧
    ∀ p : Distinct, t.2.2 p = t.2.2 ⟨(p.1.2, p.1.1), p.2.symm⟩}

theorem isClosed_flatData : IsClosed flatData := by
  have h1 : ∀ z : ℂ, Continuous fun t : C(ℂ, ℂ) × C(ℂ, ℂ) × C(Distinct, ℝ) => t.1 z :=
    fun z => (continuous_eval_const z).comp continuous_fst
  have h2 : ∀ p : Distinct, Continuous fun t : C(ℂ, ℂ) × C(ℂ, ℂ) × C(Distinct, ℝ) => t.2.2 p :=
    fun p => (continuous_eval_const p).comp (continuous_snd.comp continuous_snd)
  have hf : Continuous fun t : C(ℂ, ℂ) × C(ℂ, ℂ) × C(Distinct, ℝ) => t.1 := continuous_fst
  have hg : Continuous fun t : C(ℂ, ℂ) × C(ℂ, ℂ) × C(Distinct, ℝ) => t.2.1 :=
    continuous_fst.comp continuous_snd
  have e : flatData = (⋂ z : ℂ, {t | t.2.1 (t.1 z) = z}) ∩ (⋂ z : ℂ, {t | t.1 (t.2.1 z) = z}) ∩
      (⋂ p : Distinct, {t | (t.1 p.1.2 - t.1 p.1.1) / (p.1.2 - p.1.1) =
        (‖(t.1 p.1.2 - t.1 p.1.1) / (p.1.2 - p.1.1)‖ : ℂ) * cis (t.2.2 p)}) ∩
      ⋂ p : Distinct, {t | t.2.2 p = t.2.2 ⟨(p.1.2, p.1.1), p.2.symm⟩} := by
    ext t
    simp only [flatData, mem_setOf_eq, mem_inter_iff, mem_iInter, and_assoc]
  rw [e]
  refine ((IsClosed.inter (isClosed_iInter fun z => ?_) (isClosed_iInter fun z => ?_)).inter
    (isClosed_iInter fun p => ?_)).inter (isClosed_iInter fun p => ?_)
  · exact isClosed_eq (continuous_eval.comp (hg.prodMk (h1 z))) continuous_const
  · have hz : Continuous fun t : C(ℂ, ℂ) × C(ℂ, ℂ) × C(Distinct, ℝ) => t.2.1 z :=
      (continuous_eval_const z).comp hg
    exact isClosed_eq (continuous_eval.comp (hf.prodMk hz)) continuous_const
  · have hq : Continuous fun t : C(ℂ, ℂ) × C(ℂ, ℂ) × C(Distinct, ℝ) =>
        (t.1 p.1.2 - t.1 p.1.1) / (p.1.2 - p.1.1) :=
      ((h1 _).sub (h1 _)).div_const _
    refine isClosed_eq hq ((Complex.continuous_ofReal.comp hq.norm).mul ?_)
    have hc : Continuous cis := by unfold cis; fun_prop
    exact hc.comp (h2 p)
  · exact isClosed_eq (h2 _) (h2 _)

-- 13b
theorem flattenings : ∃ F, flatFamily F := by
  have : PolishSpace flatData := isClosed_flatData.polishSpace
  have : Nonempty flatData := by
    refine ⟨⟨(ContinuousMap.id ℂ, ContinuousMap.id ℂ, ContinuousMap.const Distinct 0),
      fun z => rfl, fun z => rfl, fun p => ?_, fun p => rfl⟩⟩
    have h : (p.1.2 - p.1.1) / (p.1.2 - p.1.1) = 1 := div_self (sub_ne_zero.2 p.2.symm)
    simp [h, cis]
  obtain ⟨φ, hφ, hsur⟩ := PolishSpace.exists_nat_nat_continuous_surjective flatData
  let H : Noise → ℂ ≃ₜ ℂ := fun u =>
    { toFun := (φ u).1.1
      invFun := (φ u).1.2.1
      left_inv := (φ u).2.1
      right_inv := (φ u).2.2.1
      continuous_toFun := (φ u).1.1.continuous
      continuous_invFun := (φ u).1.2.1.continuous }
  let L : Noise → ℂ → ℂ → ℝ := fun u z w =>
    if h : z ≠ w then (φ u).1.2.2 ⟨(z, w), h⟩ else 0
  have hL : ∀ u (p : Distinct), L u p.1.1 p.1.2 = (φ u).1.2.2 p := fun u p => dif_pos p.2
  have hφ1 : Continuous fun u => (φ u).1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp hφ)
  have hφ2 : Continuous fun u => (φ u).1.2.2 :=
    continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp hφ))
  refine ⟨fun u => ⟨H u, L u⟩, ?_, ?_, ?_, ?_⟩
  · have h : Continuous fun x : Noise × ℂ => (φ x.1).1.1 x.2 :=
      continuous_eval.comp ((hφ1.comp continuous_fst).prodMk continuous_snd)
    exact h.measurable
  · set D : Set (Noise × ℂ × ℂ) := {x | x.2.1 ≠ x.2.2} with hD
    have hDo : IsOpen D := isOpen_ne_fun (continuous_fst.comp continuous_snd)
      (continuous_snd.comp continuous_snd)
    have hDm : MeasurableSet D := hDo.measurableSet
    have h1 : Measurable fun x : D => (φ x.1.1).1.2.2 ⟨(x.1.2.1, x.1.2.2), x.2⟩ := by
      have h : Continuous fun x : D => (φ x.1.1).1.2.2 ⟨(x.1.2.1, x.1.2.2), x.2⟩ :=
        continuous_eval.comp ((hφ2.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _))
      exact h.measurable
    exact Measurable.dite (s := D) h1 (measurable_const (a := (0 : ℝ))) hDm
  · intro u
    refine ⟨?_, fun z _ w _ hzw => ?_⟩
    · have e : {z : ℂ × ℂ | z.1 ∈ (univ : Set ℂ) ∧ z.2 ∈ (univ : Set ℂ) ∧ z.1 ≠ z.2} =
          {p : ℂ × ℂ | p.1 ≠ p.2} := by
        ext p; simp
      rw [e, continuousOn_iff_continuous_restrict]
      refine (φ u).1.2.2.continuous.congr fun p => ?_
      exact (hL u p).symm
    · have hq : ((H u) w - (H u) z) / (w - z) ≠ 0 := by
        refine div_ne_zero (sub_ne_zero.2 fun h => hzw ((H u).injective h).symm)
          (sub_ne_zero.2 hzw.symm)
      refine ⟨⟨hq, ?_⟩, ?_⟩
      · show _ = _ * cis (L u z w)
        rw [hL u ⟨(z, w), hzw⟩]
        exact (φ u).2.2.2.1 ⟨(z, w), hzw⟩
      · show L u z w = L u w z
        rw [hL u ⟨(z, w), hzw⟩, hL u ⟨(w, z), hzw.symm⟩]
        exact (φ u).2.2.2.2 ⟨(z, w), hzw⟩
  · intro f hf
    have hc : Continuous fun p : Distinct => f.L p.1.1 p.1.2 := by
      have h := hf.1
      have e : {z : ℂ × ℂ | z.1 ∈ (univ : Set ℂ) ∧ z.2 ∈ (univ : Set ℂ) ∧ z.1 ≠ z.2} =
          {p : ℂ × ℂ | p.1 ≠ p.2} := by
        ext p; simp
      rw [e, continuousOn_iff_continuous_restrict] at h
      exact h
    have hmem : ((⟨f.F, f.F.continuous⟩ : C(ℂ, ℂ)), (⟨f.F.symm, f.F.symm.continuous⟩ : C(ℂ, ℂ)),
        (⟨fun p : Distinct => f.L p.1.1 p.1.2, hc⟩ : C(Distinct, ℝ))) ∈ flatData :=
      ⟨fun z => f.F.symm_apply_apply z, fun z => f.F.apply_symm_apply z,
        fun p => (hf.2 p.1.1 (mem_univ _) p.1.2 (mem_univ _) p.2).1.2,
        fun p => (hf.2 p.1.1 (mem_univ _) p.1.2 (mem_univ _) p.2).2⟩
    obtain ⟨u, hu⟩ := hsur ⟨_, hmem⟩
    refine ⟨u, ?_, fun v w hvw => ?_⟩
    · apply Homeomorph.ext
      intro z
      show (φ u).1.1 z = f.F z
      rw [hu]
      rfl
    · show L u v w = f.L v w
      rw [hL u ⟨(v, w), hvw⟩, hu]
      rfl

end Versions
end Items
end IGBlueprint.Lib.N27_1.Q025
