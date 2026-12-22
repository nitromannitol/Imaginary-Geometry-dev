import IGBlueprint.Lib.N30_4FinFldC
import IGBlueprint.Lib.N30_4FinAsm
import IGBlueprint.Lib.N30_3FinLapR
import IGBlueprint.Lib.N25_1FinZero

/-!
# Node 30.4: the field is read from the record and the field off the observed set (`FieldRead`)

`marked_all`: the marked mean of node 30.2 for every schedule which is adapted to the full records. `field_read`: if a request is
positive, the mean is read from the record and `pos_read` gives the field. If all requests have time zero, the observed set is
finite and the field is read by `far_read`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_4FinFld
open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Fin IGBlueprint.Lib.N30_4Fin
  IGBlueprint.Lib.N2_3 LQGMetric LQGMetric.MarkovExt LQGMetric.MarkovGerm LQGMetric.MarkovAsm

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω}

/-- **The marked mean** for a schedule adapted to the full records. -/
theorem marked_all {r : SurveyRun d m Ω} (h : Fit P r) : ∃ M, r.marked P M := by
  obtain ⟨hs, hall, hc⟩ := h
  have hR : ReadOff d m := readOff_of (one_request d) (N30_2FinE.observed_thin d) N30_2FinD.seeds_removable
    (N30_1Proof.n30_1_of_n28_2 IGBlueprint.n28_2) N30_2FinC1.plane_mean N30_2FinC2.plane_unique
  obtain ⟨Ω', _, P', r', Ψ, hstd, hΨ, hP', hs', ha', hc', he⟩ := N30_2FinA1.canonical d m P r hs hall hc
  exact (N30_2FinA2.pull_back hs.1 hs.2.2.2.1 P P' r r' Ψ hΨ hP' he
    ⟨N30_2FinJ.marked_of d m P' r' hs' ha' hc' (hR P' r' hstd hs' ha' hc'),
      N30_2FinF.common_seed_of d m (one_request d) P' r' hs' ha' hc'⟩).1

/-- **The field is read from the record and the field off the observed set.** -/
theorem field_read (d : Survey n) (m : ℕ) : N30_4Fin.FieldRead d m := by
  intro _ Ω _ P r h
  obtain ⟨hs, hall, hc⟩ := h
  have hP : IsProbabilityMeasure P := hs.2.2.2.2.1
  have hR : AEMeasurable r.R P := N25_1Fin.aemeasurable_record_all hall
  have hT : AEMeasurable r.field P := N30_3Fin.aemeasurable_field r hs hall.1 hc
  have ha := N30_2Cpl.measurable_readWin d.b.U d.z
  have hA : ∀ᵐ x ∂P, r.complement x = N30_2Cpl.readWin d.b.U d.z (r.R x) := by
    filter_upwards [(N30_2FinG.ae_rays hs).2, ae_valid hall] with x h1 h2
    exact outside_eq_readWin' .all h2 h1
  have hle : ∀ x, r.complement x ≤ d.b.U := fun x => outside_le _ _ _ _
  show Recovers P (Off r.R r.complement r.field) r.field
  rcases seeds_or_positive hall with ⟨s₀, h1, h2⟩ | hpos
  · -- only seeds are observed
    refine rec_fld fun φ => ?_
    obtain ⟨c, g, hg, hgl⟩ := far_read hs.1 hs.2.2.2.1 hs.2.2.2.2.2.1 (finite_range d.z) φ
    refine rec_lim (aem_off hR ha hA (ae_of_all _ hle) hT) (fun k q => c + q.2.read (extC d.b.U (g k))) (fun k =>
      measurable_const.add ((measurable_patch_read _).comp measurable_snd)) ?_
    filter_upwards [hgl, h2] with x hx hsx
    have hseed : ∀ i, (r.s x i).atCut = .seed := fun i => by rw [hsx]; exact h1 i
    have h0 : r.origin x = 0 := by
      show Request.origin _ _ _ _ = 0
      unfold Request.origin
      split_ifs with hU
      · have h3 : (List.ofFn (r.s x)).find? (fun r => r.atCut != .seed) = none := by
          refine List.find?_eq_none.2 fun q hq => ?_
          obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hq
          simp [hseed i]
        rw [h3]
      · rfl
    have hf : r.field x = r.h x := by
      refine ContinuousLinearMap.ext fun ψ => ?_
      show shift (r.h x) (-(r.origin x : ℝ) * d.p.r) ψ = _
      rw [N25_2Pin.shift_apply, h0, Int.cast_zero, neg_zero, zero_mul, zero_mul, add_zero]
      rfl
    have hsub : points d.b.U \ range d.z ⊆ points (r.complement x) := by
      show _ ⊆ points (Schedule.outside d.b.U d.z (r.γ x) (r.s x))
      rw [points_outside]
      have h3 : (⋃ i, (r.s x i).seen d.b.U d.z (r.γ x)) ⊆ range d.z := iUnion_subset fun i => by
        unfold Request.seen
        rw [hseed i]
        exact singleton_subset_iff.2 ⟨_, rfl⟩
      exact fun z hz => ⟨hz.1, fun h4 => hz.2 ((finite_range d.z).isClosed.closure_subset_iff.2 h3 h4)⟩
    rw [hf]
    refine hx.congr fun k => ?_
    show _ = c + (⟨r.complement x, restrictField (r.complement x) (r.field x)⟩ : Patch).read (extC d.b.U (g k))
    have h4 : ((extC d.b.U (g k) : TestC) : ℂ → ℝ) = g k := coe_extC _
    rw [read_cut (hle x) _ _ (by rw [h4]; exact (hg k).trans hsub), h4, asTest_self, hf]
  · -- a request is positive
    have hreg := reg_outside N30_2FinG.h21 N30_2FinG.h22 hs.1 hs.2.2.2 (s := r.s) hpos
    obtain ⟨M, hM⟩ := marked_all ⟨hs, hall, hc⟩
    obtain ⟨-, -, -, -, h1, -, h2, -⟩ := hM
    have e : P.restrict r.positive = P := Measure.restrict_eq_self_of_ae_mem hpos
    rw [e] at h1 h2
    exact pos_read hR ha hA (hreg.adm.mono fun x hx => ⟨hle x, hx⟩) hT h2 h1

end IGBlueprint.Lib.N30_4FinFld
