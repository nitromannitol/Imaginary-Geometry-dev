import IGBlueprint.Lib.N30_2FinDefs
import IGBlueprint.Lib.N30_2FinG
import IGBlueprint.Lib.N30_2Ker
import IGBlueprint.Lib.N25_1FinZero
import IGBlueprint.Lib.N25_1FinAsm

/-!
# Node 30.2, step J: the clauses of `marked` from the read-off of the mean

`marked_of`. The recovery clauses hold for every adapted run (`recovers_marks`). A schedule is almost surely one fixed
schedule of seeds or almost surely positive. In the first case the record is constant and the field is independent of it
(`marked_seeds`); in the second the Gaussian clauses come from the split mean (`marked_positive`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_2FinJ

open IGBlueprint IGBlueprint.Lib.N30_2Fin IGBlueprint.Lib.N25_1Fin

variable {n m : ℕ} {d : Survey n} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {r : SurveyRun d m Ω}

omit [MeasurableSpace Ω] in
theorem J_eq (r : SurveyRun d m Ω) (x : Ω) : r.J x = N30_2Rec.Jv d.b.U d.z (r.γ x) (r.s x) := by
  funext i
  unfold SurveyRun.J N30_2Rec.Jv
  by_cases h : (r.s x i).atCut ≠ .seed
  · rw [ite_eq_left h, ite_eq_left (show r.active x i from h)]; rfl
  · rw [ite_eq_right h, ite_eq_right (show ¬ r.active x i from h)]

/-- **The recovery clauses** of an adapted run. -/
theorem recovers_marks (hs : d.samples P r.h r.γ) (ha : Schedule.adapted d.b.U d.z P r.γ r.s .all) :
    AEMeasurable r.Z P ∧ Recovers P r.Z r.complement ∧ Recovers P r.R (fun x => (r.Z x, r.J x)) ∧
      Recovers P (fun x => (r.Z x, r.J x)) r.R := by
  have hrg := (N30_2FinG.ae_rays hs).2
  have hR : AEMeasurable r.R P := N30_2Rec.aemeasurable_record_all ha
  obtain ⟨Ψ, hΨ, hx⟩ := record_disc hrg ha .geometric
  have hZ : AEMeasurable r.Z P := (hΨ.comp_aemeasurable hR).congr (hx.mono fun x h => h.symm)
  refine ⟨hZ, recovers_record hrg ha .geometric, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ x, r.R x = [] ∧ (r.Z x, r.J x) = (([] : Reports 0), fun _ => (0 : ℤ)) := fun x => by
      have h1 : ∀ e, Schedule.record d.b.U d.z (r.γ x) (r.s x) e = [] := fun e => by
        unfold Schedule.record Request.report
        rcases List.ofFn (r.s x) with _ | ⟨a, L⟩
        · rfl
        · exact a.label.elim0
      exact ⟨h1 _, Prod.ext (h1 _) (funext fun i => (r.s x i).label.elim0)⟩
    have h2 : (fun x => (r.Z x, r.J x)) = fun _ => (([] : Reports 0), fun _ => (0 : ℤ)) := funext fun x => (h0 x).2
    have h3 : r.R = fun _ => [] := funext fun x => (h0 x).1
    exact ⟨⟨hR, fun _ => ([], fun _ => 0), measurable_const, ae_of_all _ fun x => (h0 x).2.symm⟩,
      ⟨by rw [h2]; exact aemeasurable_const, fun _ => [], measurable_const, ae_of_all _ fun x => (h0 x).1.symm⟩⟩
  have : NeZero n := ⟨hn.ne'⟩
  have hf : Measurable fun l : Reports n => (Ψ l, N30_2Rec.toJ (m := m) (l, Ψ l)) :=
    hΨ.prodMk (N30_2Rec.measurable_toJ.comp (measurable_id.prodMk hΨ))
  have he : ∀ᵐ x ∂P, (Ψ (r.R x), N30_2Rec.toJ (m := m) (r.R x, Ψ (r.R x))) = (r.Z x, r.J x) := by
    filter_upwards [hx] with x h1
    have h2 : Ψ (r.R x) = r.Z x := h1.symm
    rw [h2, J_eq]
    exact Prod.ext rfl (N30_2Rec.toJ_eq d.b.U d.z (r.γ x) (r.s x))
  exact ⟨⟨hR, _, hf, he⟩, ⟨(hf.comp_aemeasurable hR).congr he, N30_2Rec.toR, N30_2Rec.measurable_toR,
    ae_of_all _ fun x => by
      beta_reduce
      rw [J_eq]
      exact N30_2Rec.toR_eq d.b.U d.z (r.γ x) (r.s x)⟩⟩

/-- **Schedules of seeds.** The record is constant. -/
theorem marked_seeds (hs : d.samples P r.h r.γ) (ha : Schedule.adapted d.b.U d.z P r.γ r.s .all) {s₀ : Schedule n m}
    (h0 : ∀ i, (s₀ i).atCut = .seed) (hx : ∀ᵐ x ∂P, r.s x = s₀) : r.marked P fun _ => 0 := by
  have hP : IsProbabilityMeasure P := hs.2.2.2.2.1
  have hh : HasLawOn P r.h d.b.law := hs.2.2.2.2.2.1
  have hl : IsProbabilityMeasure d.b.law := by
    rw [← hh.2]; exact (Measure.isProbabilityMeasure_map_iff hh.1).2 hP
  obtain ⟨c1, c2, c3, c4⟩ := recovers_marks hs ha
  have hn : ∀ᵐ x ∂P, x ∈ r.positiveᶜ := hx.mono fun x h => by
    rintro ⟨i, hi⟩
    rw [h] at hi; exact hi (h0 i)
  have e0 : P.restrict r.positiveᶜ = P := Measure.restrict_eq_self_of_ae_mem hn
  have e1 : P.restrict r.positive = 0 := Measure.restrict_eq_zero.2 (by
    have := ae_iff.1 hn
    simpa using this)
  have hR : r.R =ᵐ[P] fun _ => seedRep .all (List.ofFn s₀) := hx.mono fun x h => by
    show Schedule.record _ _ _ _ _ = _
    rw [h, record_seeds h0]
  refine ⟨c1, c2, c3, c4, ?_, ?_, ?_, ?_⟩
  · rw [e1]; exact ⟨aemeasurable_zero_measure, fun _ => 0, measurable_const, by simp⟩
  · rw [e1]; simp
  · rw [e1]
    exact ⟨aemeasurable_zero_measure, fun B _ => ⟨∅, @MeasurableSet.empty _ (readSigma 0 r.R), by simp⟩, fun φ => by
      simp [Filter.EventuallyEq]⟩
  · rw [e0, Measure.map_congr hR, Measure.map_const, measure_univ, one_smul, Measure.dirac_prod, ← hh.2,
      AEMeasurable.map_map_of_aemeasurable measurable_prodMk_left.aemeasurable hh.1]
    exact Measure.map_congr (hR.mono fun x h => Prod.ext h rfl)

/-- The pinned mean is read from the mean moved by the integer of the origin. -/
theorem recovers_pin (hs : d.samples P r.h r.γ) {M : Ω → Fld d.b.U}
    (h : Recovers P r.R fun x => shift (M x) (-(r.origin x : ℝ) * d.p.r)) :
    Recovers P r.R fun x => d.b.gauge.pin (M x) := by
  obtain ⟨h1, f, hf, h2⟩ := h
  have hr : 0 < d.p.r := N21_3Fin.r_pos hs.1
  rcases bg_cases hs.2.2.2.1 with ⟨hU, U, m', hb, -⟩ | ⟨hU, hb⟩
  · have hg : d.b.gauge = .absolute := by rw [hb]; rfl
    refine ⟨h1, f, hf, h2.mono fun x hx => ?_⟩
    have ho : r.origin x = 0 := ite_eq_right hU
    beta_reduce at hx ⊢
    rw [hx, ho, hg, Int.cast_zero, neg_zero, zero_mul, N30_2Ker.shift_zero]; rfl
  · have hg : d.b.gauge = .turns d.p.r := by rw [hb]; rfl
    have hne : (points d.b.U).Nonempty := by rw [hU]; exact ⟨0, trivial⟩
    refine ⟨h1, fun l => (Gauge.turns d.p.r).pin (f l), (N25_2Pin.measurable_pin_turns hne hr).comp hf,
      h2.mono fun x hx => ?_⟩
    have h3 := N25_2Pin.pin_turns_shift hne hr (M x) (-r.origin x)
    rw [Int.cast_neg] at h3
    beta_reduce
    rw [hx, hg, h3]

/-- **Positive schedules.** -/
theorem marked_positive (hs : d.samples P r.h r.γ) (ha : Schedule.adapted d.b.U d.z P r.γ r.s .all)
    (hx : ∀ᵐ x ∂P, x ∈ r.positive) {M : Ω → Fld d.b.U}
    (hM : SplitMean d.b P (readSigma P fun x => (r.R x, d.b.gauge.pin (M x))) r.h r.complement M)
    (hm : Recovers P r.R fun x => shift (M x) (-(r.origin x : ℝ) * d.p.r)) :
    r.marked P fun x => shift (M x) (-(r.origin x : ℝ) * d.p.r) := by
  have hP : IsProbabilityMeasure P := hs.2.2.2.2.1
  obtain ⟨c1, c2, c3, c4⟩ := recovers_marks hs ha
  have e1 : P.restrict r.positive = P := Measure.restrict_eq_self_of_ae_mem hx
  have e0 : P.restrict r.positiveᶜ = 0 := Measure.restrict_eq_zero.2 (ae_iff.1 hx)
  obtain ⟨g1, g2, g3⟩ := N30_2Ker.clauses_of_split d.b hM (recovers_pin hs hm) hm hs.2.2.2.2.2.1.1
  refine ⟨c1, c2, c3, c4, ?_, ?_, ?_, ?_⟩
  · rw [e1]; exact g1
  · rw [e1]; exact g2
  · rw [e1]; exact g3
  · rw [e0]; simp

/-- **Step J of node 30.2.** The clauses of `marked` from the read-off of the mean. -/
theorem marked_of {n : ℕ} (d : Survey n) (m : ℕ) : MarkedOf d m := by
  intro Ω _ P r hs ha _ hread
  have hP : IsProbabilityMeasure P := hs.2.2.2.2.1
  rcases seeds_or_positive ha with ⟨s₀, h0, hx⟩ | hx
  · exact ⟨_, marked_seeds hs ha h0 hx⟩
  · obtain ⟨M, hM, hm⟩ := hread hx
    exact ⟨_, marked_positive hs ha hx hM hm⟩

end IGBlueprint.Lib.N30_2FinJ
