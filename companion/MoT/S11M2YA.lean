import IGBlueprint.Lib.N76_1FinRefl
import IGBlueprint.Lib.N76_1FinTransport
import LQGMetric.Papers.CONF.S3D112M2
import LQGMetric.Papers.CONF.S3D127A1
import MoT.S11M2C

/-!
# 11.Y, part A: the access as a Borel function of the field

`acc ν`: the first `u ≥ 0` at which `ν [0,u]` reaches `ν [-1,0]`; `0` if there is none. For a measure without atoms, finite on bounded
intervals: `ν [0, acc ν] = ν [-1,0]` if `acc ν > 0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S11M2

/-- The points at which the length from `0` has reached the length of `[-1,0]`. -/
def accSet (ν : Measure ℝ) : Set ℝ := {u | 0 < u ∧ ν (Icc (-1) 0) ≤ ν (Icc 0 u)}

def acc (ν : Measure ℝ) : ℝ := sInf (accSet ν)

theorem acc_bdd (ν : Measure ℝ) : BddBelow (accSet ν) := ⟨0, fun _ h => h.1.le⟩

theorem acc_nonneg (ν : Measure ℝ) : 0 ≤ acc ν := Real.sInf_nonneg fun _ h => h.1.le

theorem accSet_up {ν : Measure ℝ} {u v : ℝ} (hu : u ∈ accSet ν) (h : u ≤ v) : v ∈ accSet ν :=
  ⟨hu.1.trans_le h, hu.2.trans (measure_mono (Icc_subset_Icc_right h))⟩

theorem meas_acc : Measurable acc := by
  have hI : ∀ a b : ℝ, Measurable fun ν : Measure ℝ => ν (Icc a b) := fun a b => Measure.measurable_coe measurableSet_Icc
  have hq : ∀ q : ℚ, MeasurableSet {ν : Measure ℝ | (q : ℝ) ∈ accSet ν} := fun q => by
    by_cases h : (0 : ℝ) < q
    · have e : {ν : Measure ℝ | (q : ℝ) ∈ accSet ν} = {ν | ν (Icc (-1) 0) ≤ ν (Icc 0 (q : ℝ))} := by
        ext ν; exact ⟨fun k => k.2, fun k => ⟨h, k⟩⟩
      rw [e]; exact measurableSet_le (hI _ _) (hI _ _)
    · have e : {ν : Measure ℝ | (q : ℝ) ∈ accSet ν} = ∅ := by
        ext ν; exact ⟨fun k => h k.1, fun k => k.elim⟩
      rw [e]; exact MeasurableSet.empty
  refine measurable_of_Iio fun c => ?_
  have e : acc ⁻¹' Iio c = (⋃ q : ℚ, ⋃ (_ : (q : ℝ) < c), {ν | (q : ℝ) ∈ accSet ν}) ∪
      ((⋂ q : ℚ, {ν | (q : ℝ) ∈ accSet ν}ᶜ) ∩ {_ν | 0 < c}) := by
    ext ν
    simp only [mem_preimage, mem_Iio, mem_union, mem_iUnion, mem_inter_iff, mem_iInter, mem_compl_iff, mem_ofPred_eq, exists_prop]
    by_cases hne : (accSet ν).Nonempty
    · constructor
      · intro h
        obtain ⟨u, hu, huc⟩ := (csInf_lt_iff (acc_bdd ν) hne).1 h
        obtain ⟨q, h1, h2⟩ := exists_rat_btwn huc
        exact Or.inl ⟨q, h2, accSet_up hu h1.le⟩
      · rintro (⟨q, h1, h2⟩ | ⟨h, -⟩)
        · exact (csInf_le (acc_bdd ν) h2).trans_lt h1
        · obtain ⟨u, hu⟩ := hne
          obtain ⟨q, h1, -⟩ := exists_rat_btwn (lt_add_one u)
          exact (h q (accSet_up hu h1.le)).elim
    · have h0 : accSet ν = ∅ := not_nonempty_iff_eq_empty.1 hne
      have h1 : acc ν = 0 := by rw [acc, h0, Real.sInf_empty]
      rw [h1, h0]
      simp
  rw [e]
  exact (MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ => hq q).union
    ((MeasurableSet.iInter fun q => (hq q).compl).inter (MeasurableSet.const _))

/-- The equation of the access. -/
theorem acc_eq {ν : Measure ℝ} (hc : Continuous fun u => ν (Icc 0 u)) (h : 0 < acc ν) : ν (Icc 0 (acc ν)) = ν (Icc (-1) 0) := by
  have hne : (accSet ν).Nonempty := by
    by_contra hn
    rw [acc, not_nonempty_iff_eq_empty.1 hn, Real.sInf_empty] at h; exact lt_irrefl _ h
  refine le_antisymm (not_lt.1 fun hlt => ?_) ?_
  · have h1 : ∀ᶠ u in 𝓝[<] (acc ν), ν (Icc (-1) 0) < ν (Icc 0 u) :=
      ((hc.tendsto (acc ν)).mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hlt)
    obtain ⟨u, h2, h3⟩ := (h1.and (Ioo_mem_nhdsLT h)).exists
    exact absurd (csInf_le (acc_bdd ν) (show u ∈ accSet ν from ⟨h3.1, h2.le⟩)) (not_le.2 h3.2)
  · have h1 : ∀ᶠ u in 𝓝[>] (acc ν), ν (Icc (-1) 0) ≤ ν (Icc 0 u) := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      obtain ⟨v, hv, hvu⟩ := (csInf_lt_iff (acc_bdd ν) hne).1 (show sInf (accSet ν) < u from hu)
      exact (accSet_up hv hvu.le).2
    exact ge_of_tendsto ((hc.tendsto (acc ν)).mono_left nhdsWithin_le_nhds) h1

/-- The access is found: a point `y > 0` with equal lengths, when the length has full support on `(0,∞)`. -/
theorem acc_unique {ν : Measure ℝ} {y : ℝ} (hy : 0 < y) (he : ν (Icc (-1) 0) = ν (Icc 0 y)) (hf : ν (Icc 0 y) < ⊤)
    (hs : ∀ a b : ℝ, 0 < a → a < b → 0 < ν (Ioo a b)) : acc ν = y := by
  refine le_antisymm (csInf_le (acc_bdd ν) ⟨hy, he.le⟩) (le_csInf ⟨y, hy, he.le⟩ fun u hu => not_lt.1 fun hlt => ?_)
  have h1 : ν (Icc 0 u) + ν (Ioo u y) ≤ ν (Icc 0 y) := by
    rw [← measure_union (disjoint_left.2 fun x h h' => absurd h.2 (not_le.2 h'.1)) measurableSet_Ioo]
    exact measure_mono (union_subset (Icc_subset_Icc_right hlt.le) fun x hx => ⟨hu.1.le.trans hx.1.le, hx.2.le⟩)
  have h2 : ν (Icc 0 y) + ν (Ioo u y) ≤ ν (Icc 0 y) := (add_le_add_left (he ▸ hu.2) _).trans h1
  exact absurd h2 (not_le.2 (ENNReal.lt_add_right hf.ne (hs u y hu.1 hlt).ne'))

/-- **Null sets go to null sets**: `N` a null set of `ν` in `(0,∞)`; then the values `ν [0,u]`, `u ∈ N`, form a Lebesgue null set.
(`ν` on `(0,∞)` is the Stieltjes measure of `u ↦ ν [0,u]`.) -/
theorem null_image {ν : Measure ℝ} (h0 : ∀ x, ν {x} = 0) (hf : ∀ a b, ν (Icc a b) < ⊤) {N : Set ℝ} (hν : ν N = 0) :
    volume ((fun u => (ν (Icc 0 u)).toReal) '' N) = 0 := by
  have : NullSingletonClass ν := ⟨h0⟩
  set F : ℝ → ℝ := fun u => (ν (Icc 0 u)).toReal with hF
  have hm : Monotone F := fun a b h => ENNReal.toReal_mono (hf _ _).ne (measure_mono (Icc_subset_Icc_right h))
  have hc : Continuous F := continuous_iff_continuousAt.2 fun x =>
    (ENNReal.tendsto_toReal (hf 0 x).ne).comp ((cont_len h0 hf).2.tendsto x)
  let g : StieltjesFunction ℝ := ⟨F, hm, fun x => hc.continuousAt.continuousWithinAt⟩
  have hg : g.measure = ν.restrict (Ioi 0) := by
    refine Measure.ext_of_Ioc' _ _ (fun a b _ => by rw [g.measure_Ioc]; exact ENNReal.ofReal_ne_top) fun a b hab => ?_
    rw [g.measure_Ioc, Measure.restrict_apply measurableSet_Ioc]
    have e : ∀ x, ν (Icc 0 x) = ν (Ioc 0 x) := fun x => (measure_congr Ioc_ae_eq_Icc).symm
    have h1 : Ioc 0 b = Ioc 0 a ∪ (Ioc a b ∩ Ioi 0) := by
      ext x
      simp only [mem_Ioc, mem_union, mem_inter_iff, mem_Ioi]
      constructor
      · rintro ⟨h1, h2⟩
        rcases le_or_gt x a with h | h
        exacts [Or.inl ⟨h1, h⟩, Or.inr ⟨⟨h, h2⟩, h1⟩]
      · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩)
        exacts [⟨h1, h2.trans hab.le⟩, ⟨h3, h2⟩]
    have h2 : ν (Icc 0 b) = ν (Icc 0 a) + ν (Ioc a b ∩ Ioi 0) := by
      rw [e, e, h1, measure_union (disjoint_left.2 fun x h h' => absurd h.2 (not_le.2 h'.1.1)) (measurableSet_Ioc.inter measurableSet_Ioi)]
    have h3 : ν (Ioc a b ∩ Ioi 0) ≠ ⊤ := ((measure_mono (inter_subset_left.trans Ioc_subset_Icc_self)).trans_lt (hf a b)).ne
    have h4 : F b - F a = (ν (Ioc a b ∩ Ioi 0)).toReal := by
      simp only [hF]; rw [h2, ENNReal.toReal_add (hf _ _).ne h3]; ring
    show ENNReal.ofReal (F b - F a) = _
    rw [h4, ENNReal.ofReal_toReal h3]
  have h1 : OuterMeasure.comap F (volume : Measure ℝ).toOuterMeasure ≤ g.outer := by
    refine OuterMeasure.le_ofFunction.2 fun s => ?_
    rw [StieltjesFunction.length_eq]
    refine le_iInf fun a => le_iInf fun b => le_iInf fun hs => ?_
    have hs' : s ⊆ Ioc a b := fun x hx => hs ⟨hx, notMem_botSet_of_lt (sub_one_lt x)⟩
    have h2 : F '' s ⊆ Icc (F a) (F b) := by
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨hm (hs' hu).1.le, hm (hs' hu).2⟩
    refine (measure_mono (μ := volume) h2).trans ?_
    rw [Real.volume_Icc]
  have h2 : g.measure N = g.outer N := by rw [StieltjesFunction.measure]; rfl
  refine le_antisymm ((h1 N).trans ?_) zero_le
  rw [← h2, hg]
  exact (Measure.restrict_apply_le _ _).trans hν.le

end MoT.S11M2
