import IGBlueprint.S37TwoData
import IGBlueprint.Lib.N37_1Fin
import IGBlueprint.Lib.N30_4FinCurStp
import IGBlueprint.Lib.N30_4FinOwPa
import IGBlueprint.Lib.N25_6FinLate
import IGBlueprint.Lib.N30_4FinCur
import IGBlueprint.Lib.N30_4FinRel
import IGBlueprint.Lib.N42_1FinRead

/-!
# Node 37.2: the two rays as a survey

`sv`: the survey of the two conical rays. `report_all`: in a proper window the reports with integers show the stopped rays
themselves. `known_live`: whether a ray has ended before a time is read from the ray up to this time. `idx_cut`, `idx_full`: the
integer of a request is read from the observed ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_2Fin
open IGBlueprint IGBlueprint.Lib N22_1Fin N25_1Fin N30_2Rec N30_2Meas N30_3Fin N30_3FinAdv N30_3FinTd N30_4Fin N30_4FinJoi
  N30_4FinCur

variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω} {h : Ω → Fld d.b.U} {γ : Ω → Fin n → Ray}

theorem ray_zero (g : Ray) : Ray.addIndex g 0 = g := funext fun k => addIndex_zero' (g k)

theorem origin_zero {U : Window} (hU : U ≠ ⊤) (z : Fin n → ℂ) (g : Fin n → Ray) (l : RequestList n) :
    Request.origin U z g l = 0 := ite_eq_right hU

/-- The observed ray, nothing at the seed. -/
def shown (g : Ray) (c : RayCut) : Ray := if c = .seed then default else c.sample g

/-- The reports with integers show the observed rays. -/
theorem report_all {U : Window} (hU : U ≠ ⊤) (z : Fin n → ℂ) (g : Fin n → Ray) (l : RequestList n) :
    Request.report U z g l .all = l.map fun r => (r.label, r.atCut, true, shown (g r.label) r.atCut) := by
  unfold Request.report
  refine List.map_congr_left fun r _ => ?_
  simp only [origin_zero hU, Request.shows, ite_true, neg_zero, ray_zero, shown]

/-- The geometric reports show the observed rays after a turn by the integer. -/
theorem report_geo {U : Window} (z : Fin n → ℂ) (g : Fin n → Ray) (l : RequestList n) :
    Request.report U z g l .geometric = l.map fun r => (r.label, r.atCut, false,
      if r.atCut = .seed then default else (r.atCut.sample (g r.label)).addIndex (-r.index U z g)) := by
  unfold Request.report
  exact List.map_congr_left fun r _ => by simp [Request.shows]

theorem ae_regular (hs : d.samples P h γ) : ∀ᵐ x ∂P, ∀ l, Reg (around d.b.U (d.z l)) (γ x l) := by
  filter_upwards [ae_rays' hs] with x hx l
  have hG := ((hx l).adm 0).good
  exact ⟨⟨hG.1, hG.2.1⟩, N30_4FinOwP.stage_self (hx l) 0⟩

/-- The integer at a cut. -/
theorem idx_cut {U : Window} {g : Ray} (hr : Reg U g) (t : ℝ) : (RayCut.cut t).index U g = idxv ((g 0).U t) := by
  show (g 0).index (min t ((g 0).exitTime (exhauster U 0))) = _
  rw [index_baseTime hr.2, index_eq_idxv]

/-- The integer of a complete ray. -/
theorem idx_full {U : Window} {g : Ray} (hr : Reg U g) {t : ℝ} (ht : Ray.endTime U g 0 ≤ t) :
    RayCut.full.index U g = idxv ((g 0).U t) := by
  show (g 0).index ((g 0).exitTime (exhauster U 0)) = _
  rw [index_eq_idxv]
  conv_rhs => rw [← hr.2]
  show _ = idxv ((g 0).U (min ((g 0).exitTime (exhauster U 0)) t))
  rw [min_eq_left (show (g 0).exitTime (exhauster U 0) ≤ t from ht)]

/-- **The end of a ray before a time is read from the ray up to this time.** -/
theorem known_live [NeZero n] (hs : d.samples P h γ) (i : Fin n) (t : ℝ) :
    Known P (observed fun x => (RayCut.cut t).sample (γ x i)) {x | ¬ Ray.live (around d.b.U (d.z i)) (γ x i) t} := by
  have h1 : ∀ k, Known P (observed fun x => (RayCut.cut t).sample (γ x i)) {x | En d γ i k x ≤ t} := fun k => by
    obtain ⟨C, hC, hCe⟩ := rd_en (i := i) (k := k) (r := run0 h γ) hs t
    let F : Ray → Reports n := fun g => [(i, .cut t, false, g.addIndex (-idxv (evalU (g 0, t))))]
    have hF : Measurable F := by
      have h2 : Measurable fun g : Ray => idxv (evalU (g 0, t)) :=
        measurable_idxv.comp (measurable_evalU.comp ((measurable_pi_apply 0).prodMk measurable_const))
      have h3 : Measurable fun g : Ray => g.addIndex (-idxv (evalU (g 0, t))) :=
        Measurable.of_eval fun k => measurable_addIndexP.comp (h2.neg.prodMk (measurable_pi_apply k))
      exact measurable_single (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk h3)))
    refine N22_1Fin.known_iff.2 ⟨F ⁻¹' C, hF hC, ?_⟩
    filter_upwards [hCe, ae_regular hs] with x hx hr
    refine (show En d γ i k x ≤ t ↔ _ from hx).trans ?_
    rw [mem_preimage]
    have h4 : (snocRun (run0 h γ) (fun _ => i) fun _ => .cut t).Z x = F ((RayCut.cut t).sample (γ x i)) := by
      show Request.report d.b.U d.z (γ x) (List.ofFn (Fin.snoc ((run0 h γ).s x) ⟨i, .cut t, false⟩)) .geometric = _
      rw [report_geo]
      have h5 : evalU ((RayCut.cut t).sample (γ x i) 0, t) = (γ x i 0).U t := by
        have hc : Cont ((RayCut.cut t).sample (γ x i) 0) := cont_absolute (hr i).1 t
        unfold evalU
        rw [ite_eq_left hc]
        show (γ x i 0).U (min t t) = _
        rw [min_self]
      have h6 : (⟨i, .cut t, false⟩ : Request n).index d.b.U d.z (γ x) = idxv ((γ x i 0).U t) := idx_cut (hr i) t
      simp only [F, h5]
      simp [Fin.snoc, h6]
    rw [h4]
  have h2 : Known P (observed fun x => (RayCut.cut t).sample (γ x i)) (⋂ k, {x | En d γ i k x ≤ t}) :=
    N21_2Fin.known_iInter h1
  obtain ⟨C, hC, hCe⟩ := N22_1Fin.known_iff.1 h2
  refine N22_1Fin.known_iff.2 ⟨C, hC, ?_⟩
  filter_upwards [hCe, ae_rays' hs] with x hx hg
  rw [← hx]
  simp only [mem_ofPred_eq, mem_iInter, Ray.live, not_exists, not_le]
  exact ⟨fun h k => (h k).le, fun h k => (N30_4FinCut.endTime_lt (hg i) k).trans_le (h (k + 1))⟩

end IGBlueprint.Lib.N37_2Fin
