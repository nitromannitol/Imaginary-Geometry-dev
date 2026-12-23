import IGBlueprint.Lib.N72_2FinLegFol
import IGBlueprint.Lib.N47_2FinSli
import IGBlueprint.Lib.N47_3FinTrf
import IGBlueprint.Lib.N47_2FinPasClk
import IGBlueprint.Lib.N60_4FinSuf

/-!
# Node 72.2, the input 42.2: the transfer to a longer curve and along a map of the fields

`strip_target`: the chart composed with the target map. `first_longer`: the first arrival at the tip on an initial part of a curve is the first
arrival on the curve. `restrict_back`: restriction along a map, for a null measurable set. `null_result`: the event that the outward program stops
at an inside tip is null measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N72_2Fin.Leg

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin

variable {K e : ℝ} {w : Word}

theorem strip_target (he : e ≠ 0) {f : SphereMap} {U : Region} {a y : Sph} (hf : StripChart f U a y) :
    StripChart (f ∘ targetMap e) U a (f (realPt e)) := by
  obtain ⟨⟨h1, h2, -⟩, h3⟩ := hf
  have hM := N33_1FinBd.mob_target he
  refine ⟨⟨hM.pre h1, ?_, rfl⟩, h3.comp hM.bij.1.injOn hM.closed⟩
  show f (targetMap e (pt 0)) = a
  rw [N44_2Fin.target_pt (by intro h; apply he; have := congrArg Complex.re h; simp at this; exact this), mul_zero, zero_div, h2]

/-! ### Initial parts -/

theorem run_scale (q : Curve) {σ v : ℝ} (hσ : σ ∈ unitInterval) (hv : v ∈ unitInterval) : (q.part 0 σ).run v = q.run (σ * v) := by
  rw [← N60_4Fin.part_finish (q.part 0 σ) 0 v, N1_1.part_part q hσ hv, N60_4Fin.part_finish]

/-- **The first arrival on an initial part.** -/
theorem first_longer {c : Outward} {F : SphereMap} {q' q : Curve} (hq : q'.Prefix q) (h : N47_2Fin.firstAt c K F q') :
    N47_2Fin.firstAt c K F q := by
  obtain ⟨σ, hσ, rfl⟩ := hq
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  set z := (c.state.past.map F).finish with hz
  set t' := (q.part 0 σ).firstTime {z} with ht'
  have m1 : t' ∈ unitInterval := N15_3G1Cut.firstTime_mem _ _
  have r1 : q.run (σ * t') = z := by rw [← run_scale q hσ m1]; exact N47_2Fin.first_run h3
  have hz' : z ∈ q.trace := ⟨_, unitInterval.mul_mem hσ m1, r1⟩
  have m2 : q.firstTime {z} ∈ unitInterval := N15_3G1Cut.firstTime_mem _ _
  have hle : q.firstTime {z} ≤ σ * t' := N15_3G1Cut.firstTime_le (unitInterval.mul_mem hσ m1) r1
  have scale : ∀ s, 0 ≤ s → s < σ * t' → ∃ v ∈ Ico 0 t', s = σ * v := fun s h0 hs => by
    have hσ0 : 0 < σ := lt_of_le_of_ne hσ.1 fun h => by rw [← h, zero_mul] at hs; linarith
    exact ⟨s / σ, ⟨div_nonneg h0 hσ0.le, by rw [div_lt_iff₀ hσ0]; linarith⟩, by field_simp⟩
  have heq : q.firstTime {z} = σ * t' := by
    refine le_antisymm hle (not_lt.1 fun hlt => ?_)
    obtain ⟨v, hv, hs⟩ := scale _ m2.1 hlt
    have hvI : v ∈ unitInterval := ⟨hv.1, hv.2.le.trans m1.2⟩
    have h6 : (q.part 0 σ).run v = z := by rw [run_scale q hσ hvI, ← hs]; exact N47_2Fin.first_run hz'
    exact absurd (N15_3G1Cut.firstTime_le (A := {z}) hvI h6) (not_le.2 hv.2)
  refine ⟨h1, h2, hz', ?_, ?_⟩
  · show q.part 0 (q.firstTime {z}) = _
    rw [heq, ← N1_1.part_part q hσ m1]
    exact h4
  · show ∀ s ∈ Ico 0 (q.firstTime {z}), _
    rw [heq]
    intro s hs
    obtain ⟨v, hv, rfl⟩ := scale s hs.1 hs.2
    rw [← N1_1.part_part q hσ ⟨hv.1, hv.2.le.trans m1.2⟩]
    exact h5 v hv

/-! ### Measures -/

theorem restrict_back {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {P : Measure A} {Q : Measure B} {φ : A → B}
    (hφ : Measurable φ) (hQ : P.map φ = Q) {S : Set B} (hS : NullMeasurableSet S Q) :
    (P.restrict (φ ⁻¹' S)).map φ = Q.restrict S := by
  subst hQ
  obtain ⟨T, -, hT, hTS⟩ := hS.exists_measurable_superset_ae_eq
  have h1 : φ ⁻¹' T =ᵐ[P] φ ⁻¹' S := hφ.quasiMeasurePreserving P |>.preimage_ae_eq hTS
  rw [← Measure.restrict_congr_set hTS, Measure.restrict_map hφ hT, Measure.restrict_congr_set h1]

/-- **The event of an inside tip is null measurable**, for the field of a legal word and permitted turns. -/
theorem null_result (hK : 4 < K) (hw : w.ordered) {x : ℝ} {u : BoundaryPlan} (hu : u.valid)
    (ha : ((w.outerSteps K).moved x).permits (dual K) u) :
    NullMeasurableSet {h | (Outward.result (dual K) ((w.outerSteps K).moved x) u
      (moveField hWin x 0 (centeredOut (dual K) h))).insideTip} (w.field K) := by
  have hk := N47_2Fin.dual_flowing hK
  obtain ⟨h1, h2⟩ := N47_2Fin.slit_law (K := K) (by linarith) hw ⟨pole, x, u⟩ N17_2Far.pole_mem_frontier
    (OnePoint.infty_ne_coe _)
  have e1 : N47_2Fin.slitField ⟨pole, x, u⟩ K = fun h => moveField hWin x 0 (centeredOut (dual K) h) := by
    funext h
    unfold N47_2Fin.slitField
    simp only [ite_true]
  have e2 : (⟨pole, x, u⟩ : Candidate).profile K w = w.outerSteps K := by
    unfold Candidate.profile
    simp only [ite_true]
  rw [e1] at h1 h2
  rw [e2] at h2
  change (w.field K).map _ = ((w.outerSteps K).moved x).law at h2
  have hb : ((w.outerSteps K).moved x).valid := by
    have h3 := N47_2Fin.moved_valid (N47_2Fin.profile_valid ⟨pole, x, u⟩ K w) x
    rwa [e2] at h3
  have := prob_law hk hb
  obtain ⟨C, m1, m2, d, Φ, γ, h⟩ := inv_all hk hb hu ha (bound ((w.outerSteps K).moved x) u)
  have h3 := h.congr ((ae_path hk hb hu ha).mono fun h e => (result_eq hk hu.2.2 e).symm)
  have h4 := N47_3Fin.null_tip h3.mo
  rw [← h2] at h4
  exact h4.preimage (h1.quasiMeasurePreserving _)

end IGBlueprint.Lib.N72_2Fin.Leg
