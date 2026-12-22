import IGBlueprint.Lib.N26_1FinBank

/-!
# Node 26.1: the labels of a geometric exit and of the exits from smaller windows

* `label_geometric`: a stop which only reads the unmarked past does not feel a turn, so the index at
  the stop is a label.
* `label_exit`: for the exit time of `V`, the index at the exit from a smaller window is a label.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N26_1Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin LQGMetric LQGMetric.MarkovHarm LQGMetric.MarkovZB

variable {U V W : Window} {p : Seed} {m : ℂ → ℝ} {J : Measure (ExitPair U)}

/-- the unmarked past read from the absolute past -/
def unmark (e : PlaneRay) : ℝ → ℂ × ℂ := fun s => (cis (e.U s), e.η s)

theorem measurable_unmark : Measurable unmark :=
  measurable_pi_iff.2 fun s => (continuous_cis.measurable.comp (measurable_rayU s)).prodMk
    (measurable_rayη s)

theorem unmarked_eq (e : PlaneRay) (t : ℝ) : e.unmarked t = unmark (e.absolute t) := by
  funext s
  show (cis (e.U (min s t)), e.η (min s t)) = (cis (e.U (min t s)), e.η (min t s))
  rw [min_comm]

theorem ae_ray (hJ : ExitPrescription p m V J) : ∀ᵐ e ∂J.map Prod.fst, e ∈ Good :=
  (ae_map_iff measurable_fst.aemeasurable measurableSet_good).2 (ae_good hJ)

theorem aemeasurable_index (hJ : ExitPrescription p m V J) {σ : PlaneRay → ℝ}
    (hσ : AEMeasurable σ (J.map Prod.fst)) :
    AEMeasurable (fun e : PlaneRay => e.index (σ e)) (J.map Prod.fst) :=
  measurable_turn.comp_aemeasurable (aemeasurable_U_at (ae_ray hJ) hσ)

/-- A stop reading the unmarked past is a stop. -/
theorem exitStop_of_geometric {τ : PlaneRay → ℝ} (h : GeometricExit V J τ) : exitStop V J τ := by
  refine ⟨⟨h.1.1, fun t => ?_⟩, h.2⟩
  obtain ⟨C, hC, h1⟩ := known_iff.1 (h.1.2 t)
  refine known_iff.2 ⟨unmark ⁻¹' C, measurable_unmark hC, ?_⟩
  filter_upwards [h1] with e he
  rw [he, unmarked_eq]; rfl

/-- **The index at a geometric exit is a label.** -/
theorem label_geometric (hU : properData U m) (hV : exitWindow V U) (hq : 0 < p.q)
    (hJ : ExitPrescription p m V J) (hQ : UniqueExit p U m V) {g : ℂ → ℝ}
    (hg : plateau (closure (points V)) U g 1) {τ : PlaneRay → ℝ} (h : GeometricExit V J τ) :
    Label V J τ fun e => e.index (τ e) := by
  have hturn : ∀ n : ℤ, ∀ᵐ x ∂J, τ (x.1.addIndex n) = τ x.1 := by
    intro n
    choose C _ hC using fun q : ℚ => known_iff.1 (h.1.2 q)
    have h1 : ∀ᵐ x ∂J, ∀ q : ℚ, (τ x.1 ≤ q ↔ x.1.unmarked q ∈ C q) :=
      ae_all_iff.2 fun q => ae_of_ae_map measurable_fst.aemeasurable (hC q)
    have hT := turn_identity hU hV hq hJ hQ hg n
    have h2 := h1
    rw [← hT] at h2
    have h3 := (ac_tilted _ n).ae_le (ae_of_ae_map (measurable_turnPair _ _).aemeasurable h2)
    filter_upwards [h1, h3] with x a1 a2
    have key : ∀ q : ℚ, τ (x.1.addIndex n) ≤ q ↔ τ x.1 ≤ q := fun q => by
      have b1 : τ (x.1.addIndex n) ≤ q ↔
        (x.1.addIndex n).unmarked q ∈ C q := a2 q
      rw [b1, a1 q, unmarked_addIndex]
    refine le_antisymm ?_ ?_
    · refine le_of_forall_lt_rat_imp_le fun q hq => (key q).2 hq.le
    · refine le_of_forall_lt_rat_imp_le fun q hq => (key q).1 hq.le
  refine ⟨exitStop_of_geometric h, hturn, aemeasurable_index hJ h.1.1, fun n => ?_, univ,
    ae_of_all _ fun _ => mem_univ _, fun e _ e' _ n hT hp => ?_⟩
  · filter_upwards [hturn n] with x hx
    rw [hx, index_addIndex]
  · rw [← hT, ← index_addIndex]
    exact (index_congr (hp.U (mem_Iic.2 le_rfl))).symm

/-- The exit time is a stop. -/
theorem exitStop_exit (hV : exitWindow V U) (hJ : ExitPrescription p m V J) :
    exitStop V J fun e => e.exitTime V := by
  refine ⟨⟨aemeasurable_exitTime (ae_ray hJ) V, fun t => ?_⟩, ae_of_all _ fun _ => le_rfl⟩
  have hprob := hJ.1.1
  set C : Set PlaneRay := {e | e ∈ Good ∧ e.exitTime V ≤ t ∧ e.η (e.exitTime V) ∉ points V}
  have hC : MeasurableSet C := by
    have h1 : MeasurableSet {e : Good | e.1.exitTime V ≤ t ∧ e.1.η (e.1.exitTime V) ∉ points V} :=
      ((measurable_exitTime V) measurableSet_Iic).inter
        ((measurable_at_time (u := fun e => e.η) (fun e => e.2.2.1) measurable_rayη
          (measurable_exitTime V)) V.isOpen.measurableSet.compl)
    have h2 := measurableSet_good.subtype_image h1
    convert h2 using 1
    ext e
    constructor
    · rintro ⟨a, b⟩; exact ⟨⟨e, a⟩, b, rfl⟩
    · rintro ⟨e, b, rfl⟩; exact ⟨e.2, b⟩
  refine known_iff.2 ⟨C, hC, ae_map_fst (ae_good hJ) ?_⟩
  filter_upwards [ae_adm hJ] with x hx
  have hsp := SamePast.absolute x.1 t
  constructor
  · intro (h : x.1.exitTime V ≤ t)
    have h1 := exitTime_congr hsp hx.leaves h
    refine ⟨good_absolute hx.good t, by rw [h1]; exact h, ?_⟩
    rw [h1, ← hsp.η (mem_Iic.2 h)]
    exact hx.leaves.1
  · rintro ⟨-, h1, h2⟩
    exact (exitTime_le hV.1 hx.tendsto h2).trans (min_le_left _ _)

/-- **The index at the exit from a smaller window is a label.** -/
theorem label_exit (hV : exitWindow V U) (hJ : ExitPrescription p m V J)
    (hW : (0 : ℂ) ∈ points W) (hWV : points W ⊆ points V) :
    Label V J (fun e => e.exitTime V) fun e => e.index (e.exitTime W) := by
  refine ⟨exitStop_exit hV hJ, fun n => ae_of_all _ fun _ => rfl,
    aemeasurable_index hJ (aemeasurable_exitTime (ae_ray hJ) W),
    fun n => ae_of_all _ fun x => index_addIndex x.1 n _, {e | Adm p V e}, ae_adm hJ,
    fun e he e' he' n hT hp => ?_⟩
  have hle : e.exitTime W ≤ e.exitTime V :=
    exitTime_le hW he.tendsto fun h => he.leaves.1 (hWV h)
  have h1 : e'.exitTime W = e.exitTime W :=
    exitTime_congr (a := e.addIndex n) hp (he.leaves_sub hW hWV) hle
  show e'.index (e'.exitTime W) = e.index (e.exitTime W) + n
  rw [h1, ← index_addIndex]
  exact (index_congr (hp.U (mem_Iic.2 hle))).symm

end IGBlueprint.Lib.N26_1Fin
