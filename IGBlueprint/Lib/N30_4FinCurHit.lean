import IGBlueprint.Lib.N30_4FinJoiG
import IGBlueprint.Lib.N30_4FinCurDefs

/-!
# Node 30.4: the first exit of one ray from a ball after a time

`tx e a E ρ w`: the first time `v ≥ a` at which `‖e.η v + w‖ ≥ ρ`, or `E`. `measurableSet_hits`: whether the ray has left the
ball between two times is a measurable event.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_4FinCur
open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin

/-- The ray leaves the ball between two times. -/
def Hits (ρ : ℝ) (w : ℂ) : Set (ℝ × ℝ × PlaneRay) :=
  {q | q.2.2 ∈ Good ∧ q.1 ≤ q.2.1 ∧ ∃ v ∈ Icc q.1 q.2.1, ρ ≤ ‖q.2.2.η v + w‖}

theorem hit_iff {f : ℝ → ℝ} (hf : Continuous f) (ρ : ℝ) : (∃ v ∈ Icc (0 : ℝ) 1, ρ ≤ f v) ↔
    ∀ N : ℕ, ∃ q : ℚ, (q : ℝ) ∈ Icc (0 : ℝ) 1 ∧ ρ - 1 / ((N : ℝ) + 1) < f q := by
  constructor
  · rintro ⟨v, hv, h⟩ N
    have h1 : ρ - 1 / ((N : ℝ) + 1) < f v := by
      have : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
      linarith
    have ho : IsOpen {u | ρ - 1 / ((N : ℝ) + 1) < f u} := isOpen_lt continuous_const hf
    have hcl : v ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact hv
    obtain ⟨u, hu1, hu2⟩ := mem_closure_iff.1 hcl _ ho h1
    obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.1 ((ho.inter isOpen_Ioo).mem_nhds ⟨hu1, hu2⟩)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn ha
    have h2 := hab ⟨hq1, hq2.trans hb⟩
    exact ⟨q, ⟨h2.2.1.le, h2.2.2.le⟩, h2.1⟩
  · intro h
    obtain ⟨v, hv, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le_one' ℝ)) hf.continuousOn
    refine ⟨v, hv, ?_⟩
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    obtain ⟨q, hq, h1⟩ := h N
    have h2 : f q ≤ f v := hm hq
    linarith

theorem measurableSet_hits (ρ : ℝ) (w : ℂ) : MeasurableSet (Hits ρ w) := by
  have hG : MeasurableSet Good := measurableSet_good
  have he : Measurable fun q : ℝ × Good => (q.2.1.η q.1 : ℂ) :=
    measurable_eval (u := fun e t => e.η t) (fun e he => he.2.1) measurable_rayη
  let S : Set (ℝ × ℝ × Good) := {q | q.1 ≤ q.2.1} ∩ ⋂ N : ℕ, ⋃ r : ℚ, {q | (r : ℝ) ∈ Icc (0 : ℝ) 1 ∧
    ρ - 1 / ((N : ℝ) + 1) < ‖q.2.2.1.η (q.1 + r * (q.2.1 - q.1)) + w‖}
  have hS : MeasurableSet S := by
    refine (measurableSet_le measurable_fst measurable_snd.fst).inter (MeasurableSet.iInter fun N =>
      MeasurableSet.iUnion fun r => ?_)
    have h1 : Measurable fun q : ℝ × ℝ × Good => (q.1 + (r : ℝ) * (q.2.1 - q.1), q.2.2) := by fun_prop
    have h2 : Measurable fun q : ℝ × ℝ × Good => ‖q.2.2.1.η (q.1 + r * (q.2.1 - q.1)) + w‖ :=
      ((he.comp h1).add_const w).norm
    exact (MeasurableSet.const ((r : ℝ) ∈ Icc (0 : ℝ) 1)).inter (measurableSet_lt measurable_const h2)
  have hι : MeasurableEmbedding fun q : ℝ × ℝ × Good => (q.1, q.2.1, (q.2.2 : PlaneRay)) :=
    MeasurableEmbedding.id.prodMap (MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtype_coe hG))
  convert hι.measurableSet_image' hS using 1
  ext ⟨a, b, e⟩
  constructor
  · rintro ⟨h1, h2, v, hv, h3⟩
    refine ⟨(a, b, ⟨e, h1⟩), ⟨h2, ?_⟩, rfl⟩
    have hc : Continuous fun u : ℝ => ‖e.η (a + u * (b - a)) + w‖ :=
      ((h1.2.1.comp (by fun_prop)).add continuous_const).norm
    have h4 : ∃ u ∈ Icc (0 : ℝ) 1, ρ ≤ ‖e.η (a + u * (b - a)) + w‖ := by
      rcases h2.eq_or_lt with h2 | h2
      · have h2 : a = b := h2
        subst h2
        have : v = a := le_antisymm hv.2 hv.1
        subst this
        exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa using h3⟩
      · have h2 : a < b := h2
        have hv : v ∈ Icc a b := hv
        refine ⟨(v - a) / (b - a), ⟨div_nonneg (by linarith [hv.1]) (by linarith), (div_le_one (by linarith)).2 (by linarith [hv.2])⟩, ?_⟩
        rw [div_mul_cancel₀ _ (by linarith), add_sub_cancel]
        exact h3
    exact mem_iInter.2 fun N => mem_iUnion.2 ((hit_iff hc ρ).1 h4 N)
  · rintro ⟨⟨a', b', e'⟩, ⟨h2, h3⟩, h⟩
    obtain ⟨rfl, h⟩ := Prod.ext_iff.1 h
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    have h2 : a' ≤ b' := h2
    have hc : Continuous fun u : ℝ => ‖e'.1.η (a' + u * (b' - a')) + w‖ :=
      ((e'.2.2.1.comp (by fun_prop)).add continuous_const).norm
    obtain ⟨u, hu, h4⟩ := (hit_iff hc ρ).2 fun N => mem_iUnion.1 (mem_iInter.1 h3 N)
    exact ⟨e'.2, h2, _, ⟨by nlinarith [mul_nonneg hu.1 (sub_nonneg.2 h2)], by nlinarith [mul_le_mul_of_nonneg_right hu.2 (sub_nonneg.2 h2)]⟩, h4⟩

/-- The first exit from the ball after the time `a`, or the time `E`. -/
def tx (e : PlaneRay) (a E ρ : ℝ) (w : ℂ) : ℝ := sInf {v | a ≤ v ∧ (ρ ≤ ‖e.η v + w‖ ∨ E ≤ v)}

variable {e : PlaneRay} {a E ρ : ℝ} {w : ℂ}

theorem tx_mem (he : Continuous e.η) (h : a ≤ E) :
    a ≤ tx e a E ρ w ∧ (ρ ≤ ‖e.η (tx e a E ρ w) + w‖ ∨ E ≤ tx e a E ρ w) := by
  have hc : IsClosed {v | a ≤ v ∧ (ρ ≤ ‖e.η v + w‖ ∨ E ≤ v)} :=
    (isClosed_le continuous_const continuous_id).inter ((isClosed_le continuous_const (he.add continuous_const).norm).union
      (isClosed_le continuous_const continuous_id))
  exact hc.csInf_mem ⟨E, h, Or.inr le_rfl⟩ ⟨a, fun v hv => hv.1⟩

theorem tx_le (h : a ≤ E) : tx e a E ρ w ≤ E := csInf_le ⟨a, fun _ hv => hv.1⟩ ⟨h, Or.inr le_rfl⟩

theorem tx_before {v : ℝ} (h1 : a ≤ v) (h2 : v < tx e a E ρ w) : ‖e.η v + w‖ < ρ ∧ v < E := by
  have h3 : ¬ (a ≤ v ∧ (ρ ≤ ‖e.η v + w‖ ∨ E ≤ v)) := fun h => not_lt.2 (csInf_le ⟨a, fun _ hv => hv.1⟩ h) h2
  constructor
  · by_contra h; exact h3 ⟨h1, Or.inl (not_lt.1 h)⟩
  · by_contra h; exact h3 ⟨h1, Or.inr (not_lt.1 h)⟩

theorem tx_le_iff (he : Continuous e.η) (h : a ≤ E) (t : ℝ) :
    tx e a E ρ w ≤ t ↔ a ≤ t ∧ (E ≤ t ∨ ∃ v ∈ Icc a t, ρ ≤ ‖e.η v + w‖) := by
  obtain ⟨h1, h2⟩ := tx_mem (ρ := ρ) (w := w) he h
  constructor
  · intro ht
    refine ⟨h1.trans ht, ?_⟩
    rcases h2 with h2 | h2
    · exact Or.inr ⟨_, ⟨h1, ht⟩, h2⟩
    · exact Or.inl (h2.trans ht)
  · rintro ⟨h3, h4 | ⟨v, hv, h4⟩⟩
    · exact (tx_le h).trans h4
    · have h5 : v ∈ {v | a ≤ v ∧ (ρ ≤ ‖e.η v + w‖ ∨ E ≤ v)} := ⟨hv.1, Or.inl h4⟩
      exact (csInf_le ⟨a, fun _ hv => hv.1⟩ h5).trans hv.2

/-- Up to the exit the ray stays in the closed ball. -/
theorem tx_ball (he : Continuous e.η) {v : ℝ} (h1 : a < v) (h2 : v ≤ tx e a E ρ w) : ‖e.η v + w‖ ≤ ρ := by
  have hcl : v ∈ closure (Ioo a v) := by rw [closure_Ioo h1.ne]; exact ⟨h1.le, le_rfl⟩
  have hc : IsClosed {u | ‖e.η u + w‖ ≤ ρ} := isClosed_le (he.add continuous_const).norm continuous_const
  exact closure_minimal (fun u hu => (tx_before hu.1.le (hu.2.trans_le h2)).1.le) hc hcl

/-- A ray inside the open ball leaves it later. -/
theorem lt_tx (he : Continuous e.η) (h : a ≤ E) {v : ℝ} (hv : v < E) (h1 : ∀ u ∈ Icc a v, ‖e.η u + w‖ < ρ) :
    v < tx e a E ρ w := by
  by_contra h2
  obtain ⟨-, h3 | ⟨u, hu, h3⟩⟩ := (tx_le_iff he h v).1 (not_lt.1 h2)
  · exact absurd hv (not_lt.2 h3)
  · exact absurd (h1 u hu) (not_lt.2 h3)

end IGBlueprint.Lib.N30_4FinCur
