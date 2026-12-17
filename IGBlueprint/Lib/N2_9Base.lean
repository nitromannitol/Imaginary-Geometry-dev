import IGBlueprint.Lib.N61_1K
import IGBlueprint.Lib.N1_2Mark
import IGBlueprint.Lib.N1_2Axis
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.PathMeasurable

/-!
# Node 2.9, the parts of step (M) that do not use node 6.1

Moved here from `Lib/N2_9M.lean`, with the same names, so that files which do not need node 6.1
can use them without importing `IGBlueprint.S06`:

* closed events of raw curves (`continuous_eval'`, `isClosed_proj`);
* the first time in a closed set (`firstTime_nonneg`, `firstTime_le_one`, `exists_first`,
  `measurable_firstTime`, ...);
* the stopped curve (`tmul`, `cut`, `part_eq`, `tau`, `through_eq`, `measurable_through`);
* `raw_lt`.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N2_9

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N61_1 IGBlueprint.Lib.PathMeasurable

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local notation "I" => unitInterval

/-! ### Closed events of raw curves -/

theorem continuous_eval' : Continuous fun x : RawCurve × I => x.1 x.2 :=
  continuous_eval

theorem isClosed_proj {F : Set (RawCurve × I)} (hF : IsClosed F) :
    IsClosed {p : RawCurve | ∃ u, (p, u) ∈ F} := by
  have e : {p : RawCurve | ∃ u, (p, u) ∈ F} = Prod.fst '' F := by
    ext p
    simp
  rw [e]
  exact isClosedMap_fst_of_compactSpace F hF

/-! ### The first time in a closed set -/

theorem bdd_first (c : Curve) (U : Set Sph) :
    BddBelow (insert 1 {t ∈ I | c.run t ∈ U}) :=
  ⟨0, fun t ht => by
    rcases ht with rfl | ⟨ht, -⟩
    · exact zero_le_one
    · exact ht.1⟩

theorem firstTime_nonneg (c : Curve) (U : Set Sph) : 0 ≤ c.firstTime U :=
  le_csInf ⟨1, mem_insert _ _⟩ fun t ht => by
    rcases ht with rfl | ⟨ht, -⟩
    · exact zero_le_one
    · exact ht.1

theorem firstTime_le_one (c : Curve) (U : Set Sph) : c.firstTime U ≤ 1 :=
  csInf_le (bdd_first c U) (mem_insert _ _)

theorem rep_not_mem_of_lt (c : Curve) (U : Set Sph) {u : I} (hu : (u : ℝ) < c.firstTime U) :
    c.rep u ∉ U := fun h =>
  not_le.2 hu (csInf_le (bdd_first c U) (mem_insert_of_mem _ ⟨u.2, by
    rw [run_of_mem u.2]; exact h⟩))

theorem firstTime_eq_one {c : Curve} {U : Set Sph} (h : ∀ u : I, c.rep u ∉ U) :
    c.firstTime U = 1 :=
  le_antisymm (firstTime_le_one c U) (le_csInf ⟨1, mem_insert _ _⟩ fun t ht => by
    rcases ht with rfl | ⟨htI, hrun⟩
    · exact le_rfl
    · rw [run_of_mem htI] at hrun
      exact absurd hrun (h _))

theorem exists_first {U : Set Sph} (hU : IsClosed U) (c : Curve) (h : ∃ u : I, c.rep u ∈ U) :
    ∃ u : I, (u : ℝ) = c.firstTime U ∧ c.rep u ∈ U := by
  have hK : IsCompact {u : I | c.rep u ∈ U} := (hU.preimage c.rep.continuous).isCompact
  obtain ⟨u0, hu0, hmin⟩ := hK.exists_isMinOn h continuous_subtype_val.continuousOn
  refine ⟨u0, le_antisymm ?_ (csInf_le (bdd_first c U) (mem_insert_of_mem _ ⟨u0.2, by
    rw [run_of_mem u0.2]; exact hu0⟩)), hu0⟩
  refine le_csInf ⟨1, mem_insert _ _⟩ fun t ht => ?_
  rcases ht with rfl | ⟨htI, hrun⟩
  · exact u0.2.2
  · rw [run_of_mem htI] at hrun
    exact isMinOn_iff.1 hmin ⟨t, htI⟩ hrun

theorem measurable_firstTime {U : Set Sph} (hU : IsClosed U) :
    Measurable fun c : Curve => c.firstTime U := by
  refine measurable_of_Iic fun s => ?_
  rcases lt_or_ge s 0 with hs | hs
  · convert MeasurableSet.empty
    ext c
    simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
    exact hs.trans_le (firstTime_nonneg c U)
  rcases le_or_gt 1 s with hs1 | hs1
  · convert MeasurableSet.univ
    ext c
    simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
    exact (firstTime_le_one c U).trans hs1
  have e : (fun c : Curve => c.firstTime U) ⁻¹' Iic s = Curve.rep ⁻¹'
      {p | ∃ u, (p, u) ∈ {x : RawCurve × I | (x.2 : ℝ) ≤ s ∧ x.1 x.2 ∈ U}} := by
    ext c
    simp only [mem_preimage, mem_Iic, mem_setOf_eq]
    constructor
    · intro h
      by_cases hex : ∃ u : I, c.rep u ∈ U
      · obtain ⟨u, hu, hmem⟩ := exists_first hU c hex
        exact ⟨u, by rw [hu]; exact h, hmem⟩
      · push_neg at hex
        rw [firstTime_eq_one hex] at h
        linarith
    · rintro ⟨u, hu, hmem⟩
      by_contra hlt
      push_neg at hlt
      exact rep_not_mem_of_lt c U (hu.trans_lt hlt) hmem
  rw [e]
  refine CurveRepMeasurable.measurable_rep (isClosed_proj ?_).measurableSet
  exact (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const).inter
    (hU.preimage continuous_eval')

/-! ### The stopped curve -/

def tmul (τ s : I) : I := ⟨(τ : ℝ) * s, unitInterval.mul_mem τ.2 s.2⟩

/-- Running a raw curve up to time `τ`. -/
def cut : C((RawCurve × I) × I, Sph) :=
  ⟨fun x => x.1.1 (tmul x.1.2 x.2), continuous_eval'.comp (continuous_fst.fst.prodMk
    (((continuous_subtype_val.comp continuous_fst.snd).mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _))⟩

theorem part_eq (c : Curve) (τ : I) : c.part 0 τ = Curve.ofRaw (cut.curry (c.rep, τ)) := by
  have hcont : ContinuousOn (fun s : ℝ => c.run (0 + ((τ : ℝ) - 0) * s)) I := by
    refine (N1_2.continuousOn_run c).comp
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn fun s hs => ?_
    show 0 + ((τ : ℝ) - 0) * s ∈ I
    rw [zero_add, sub_zero]
    exact unitInterval.mul_mem τ.2 hs
  show Curve.ofRaw _ = _
  congr 1
  ext u
  rw [N1_2.ofFun_spec hcont u]
  show c.run (0 + ((τ : ℝ) - 0) * u) = c.rep (tmul τ u)
  rw [zero_add, sub_zero, run_of_mem (unitInterval.mul_mem τ.2 u.2)]
  rfl

def tau (c : Curve) (U : Set Sph) : I := ⟨c.firstTime U, firstTime_nonneg c U, firstTime_le_one c U⟩

theorem through_eq (c : Curve) (U : Set Sph) :
    c.through U = Curve.ofRaw (cut.curry (c.rep, tau c U)) :=
  part_eq c (tau c U)

theorem measurable_through {U : Set Sph} (hU : IsClosed U) :
    Measurable fun c : Curve => c.through U := by
  rw [show (fun c : Curve => c.through U) = fun c => Curve.ofRaw (cut.curry (c.rep, tau c U)) from
    funext fun c => through_eq c U]
  exact continuous_ofRaw.measurable.comp (cut.curry.continuous.measurable.comp
    (CurveRepMeasurable.measurable_rep.prodMk (measurable_firstTime hU).subtype_mk))

/-! ### The raw path before the end -/

theorem raw_lt {a : Stage} (hg : a.generated) {u : I} (hu : (u : ℝ) < 1) :
    raw a u = pt (a.η ((u : ℝ) / (1 - u)).toNNReal) := by
  rw [raw_apply, if_pos (good_of_generated hg), Stage.fromTime, if_pos hu]

end IGBlueprint.Lib.N2_9
