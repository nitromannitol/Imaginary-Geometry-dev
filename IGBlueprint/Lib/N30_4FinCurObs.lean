import IGBlueprint.Lib.N30_4FinCurStp
import IGBlueprint.Lib.N30_4FinCurChr
import IGBlueprint.Lib.N30_4FinFld
import IGBlueprint.Lib.N2_3KK

/-!
# Node 30.4: the record of a run as an observation of the field

`std_rec`: the law of the record lives on an almost standard space. `obs`: the mean and the open set of a run with a positive
request are functions of its record, with the characters of the field in the fibres.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_4FinCur
open IGBlueprint N22_1Fin N25_1Fin N30_2Rec N30_2Meas N30_3Fin N30_3FinAdv N30_3FinTd N30_4Fin N30_4FinJoi N30_2FinA1

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω}

theorem measurable_ofFn {A : Type} [MeasurableSpace A] : ∀ m : ℕ, Measurable (List.ofFn : (Fin m → A) → List A)
  | 0 => by
    have : (List.ofFn : (Fin 0 → A) → List A) = fun _ => [] := funext fun f => List.ofFn_zero
    rw [this]; exact measurable_const
  | m + 1 => by
    have : (List.ofFn : (Fin (m + 1) → A) → List A) =
        fun f => List.ofFn (fun j : Fin m => f j.castSucc) ++ [f (Fin.last m)] := funext fun f => by
      rw [List.ofFn_succ', List.concat_eq_append]
    rw [this]
    exact N25_1Fin.measurable_append ((measurable_ofFn m).comp (measurable_pi_iff.2 fun j => measurable_pi_apply _)) (measurable_pi_apply _)

theorem measurableSet_length [NeZero n] (m : ℕ) : MeasurableSet {L : Reports n | L.length = m} := by
  have h1 : ∀ i : ℕ, MeasurableSet {L : Reports n | L[i]? = none} := fun i => (measurable_getElem?' i) N2_3.measurableSet_none_opt
  cases m with
  | zero => convert h1 0 using 1; ext L; simp
  | succ m =>
    convert (h1 (m + 1)).inter (h1 m).compl using 1
    ext L
    simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, List.getElem?_eq_none_iff]
    omega

/-- The entries which show regular rays. -/
def GoodE (n : ℕ) : Set (Entry n) := {e | ∀ j, e.2.2.2 j ∈ Good}

theorem std_entry : StdOn (GoodE n) := by
  have h := (StdOn.univ (A := Fin n)).prod (std_cut.prod ((StdOn.univ (A := Bool)).prod (std_ray.pi (ι := ℕ))))
  obtain ⟨S, i, j, c, e, hc, he, hh⟩ := h
  exact ⟨S, i, j, c, e, hc, he, fun x hx => hh x ⟨trivial, trivial, trivial, hx⟩⟩

theorem std_list [NeZero n] (m : ℕ) : StdOn {L : Reports n | L.length = m ∧ ∀ j : Fin m, entry L j ∈ GoodE n} := by
  refine StdOn.of_code (B := Fin m → Entry n) (E := {f | ∀ j, f j ∈ GoodE n}) (std_entry.pi) (f := fun L j => entry L j)
    (g := List.ofFn) (measurable_pi_iff.2 fun j => measurable_entry _) (measurable_ofFn m) (fun L hL => hL.2) fun L hL => ?_
  refine List.ext_getElem (by simp [hL.1]) fun j h1 h2 => ?_
  simp [entry, List.getElem?_eq_getElem h2]

theorem measurableSet_goodE : MeasurableSet (GoodE n) := by
  have : GoodE n = ⋂ j, (fun e : Entry n => e.2.2.2 j) ⁻¹' Good := by ext e; simp [GoodE]
  rw [this]
  exact MeasurableSet.iInter fun j =>
    ((measurable_pi_apply j).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))) measurableSet_good

/-- **The record with all integers lives on an almost standard space.** -/
theorem std_rec [NeZero n] {r : SurveyRun d m Ω} (hF : Fit P r) (hns : ∀ᵐ x ∂P, ∀ j, (r.s x j).atCut ≠ .seed) :
    StdAe (P.map r.R) := by
  have hR : AEMeasurable r.R P := N25_1Fin.aemeasurable_record_all hF.2.1
  refine (std_list (n := n) m).stdAe ?_
  have hm : MeasurableSet {L : Reports n | L.length = m ∧ ∀ j : Fin m, entry L j ∈ GoodE n} := by
    refine (measurableSet_length m).inter ?_
    have : {L : Reports n | ∀ j : Fin m, entry L j ∈ GoodE n} = ⋂ j : Fin m, (fun L => entry L j) ⁻¹' GoodE n := by ext; simp
    show MeasurableSet {L : Reports n | ∀ j : Fin m, entry L j ∈ GoodE n}
    rw [this]
    exact MeasurableSet.iInter fun j => (measurable_entry _) measurableSet_goodE
  refine (ae_map_iff hR hm).2 ?_
  filter_upwards [ae_rays' hF.1, hns, hF.2.2] with x h1 h2 h3
  refine ⟨by simp [SurveyRun.R, SurveyRun.record, Schedule.record, Request.report], fun j k => ?_⟩
  have h4 : entry (r.R x) j = rep1 d.b.U d.z (r.γ x) .all (r.origin x) (r.s x j) := entry_record _ _ _ _ _ _
  rw [h4]
  unfold rep1
  rw [ite_eq_right (h2 j)]
  refine good_addIndex ?_ _
  match hc : (r.s x j).atCut with
  | .seed => exact absurd hc (h2 j)
  | .full => exact absurd hc (h3 j)
  | .cut t => exact good_absolute ((h1 _).adm k).good t

/-- **The record of a run as an observation of the field.** -/
theorem obs [NeZero n] {r : SurveyRun d m Ω} (hG : Geo P r) (hpos : ∀ᵐ x ∂P, x ∈ r.positive) :
    ∃ (M : Reports n → Fld d.b.U) (W : Reports n → Window), Chr P r.R r.field M W ∧ (∀ᵐ x ∂P, W (r.R x) = r.complement x) ∧
      ∀ᵐ x ∂P, r.complement x ≤ d.b.U ∧ LQGMetric.ZBAdmissible (r.complement x) ∧
        HarmonicDist (M (r.R x)) (points (r.complement x)) := by
  have hF := hG.fit
  have hP : IsProbabilityMeasure P := hF.1.2.2.2.2.1
  obtain ⟨M, hM⟩ := N30_4FinFld.marked_all hF
  obtain ⟨-, -, -, -, ⟨-, f, hf, hfe⟩, h1, h2, -⟩ := hM
  have e : P.restrict r.positive = P := Measure.restrict_eq_self_of_ae_mem hpos
  rw [e] at hfe h1 h2
  have hreg := reg_outside N30_2FinG.h21 N30_2FinG.h22 hF.1.1 hF.1.2.2.2 (s := r.s) hpos
  have hA : ∀ᵐ x ∂P, r.complement x ≤ d.b.U ∧ LQGMetric.ZBAdmissible (r.complement x) := by
    filter_upwards [hreg.adm] with x hx using ⟨outside_le _ _ _ _, hx⟩
  have hW : ∀ᵐ x ∂P, N30_2Cpl.readWin d.b.U d.z (r.R x) = r.complement x := by
    filter_upwards [ae_rays' hF.1, ae_valid hF.2.1] with x h3 h4
    exact (outside_eq_readWin' .all h4 h3).symm
  refine ⟨f, N30_2Cpl.readWin d.b.U d.z, ?_, hW, ?_⟩
  · refine chr_of ?_ h2 hA (fun hU => ?_) hfe hW
    · rcases bg_cases hF.1.2.2.2.1 with ⟨hU, U, m, h3, h4, -⟩ | ⟨hU, -⟩
      · right; rw [h3]; exact h4.2
      · left; exact hU
    · filter_upwards [ae_reg hF] with x hx
      rw [hx.points_complement]
      have hc : IsCompact (⋃ j, (r.s x j).seen d.b.U d.z (r.γ x)) :=
        isCompact_iUnion fun j => N30_2FinE.seen_compact (hx.rg _) (hx.fits j) (hx.full j)
      by_contra hne
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hne
      refine (NormedSpace.unbounded_univ ℝ ℂ) (hc.isBounded.subset fun z _ => hne ?_)
      rw [hU]; trivial
  · filter_upwards [hA, h1, hfe] with x h3 h4 h5
    exact ⟨h3.1, h3.2, by rw [h5]; exact h4⟩

end IGBlueprint.Lib.N30_4FinCur
