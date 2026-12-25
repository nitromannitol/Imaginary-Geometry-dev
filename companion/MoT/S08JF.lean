import MoT.S08JE

/-!
# Piece 8j, part F: the geometry of the radial exploration

`gap_of_together`: two times "in one gap" are in one gap of the collisions, before the last collision `-S₀`.
`cut_at`: the chart, the cut and the reading of 8f at one time of a gap. `free_at`, `cut_at_gap`, `apart_at`: three clauses of `Run.Geom`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal Real Classical

namespace MoT.S08J
open Anc6 Anc7 Anc8 Sk08 S08C S08D S08E S07I

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {a : Ω → PlaneRay} {Γ : Set Ω} (hG : ∀ ω ∈ Γ, Ray (a ω))

omit mΩ in
theorem pathO_eq (hG : ∀ ω ∈ Γ, Ray (a ω)) {t : ℝ≥0} {ω : Ω} (h : ω ∈ Γ) (s : ℝ≥0) : pathO a Γ t ω s = aheadD (a ω) (-(t : ℝ)) s := by
  simp only [pathO, h, ite_true]; exact pathR_eq (hG ω h).contM _ s

include hG

/-- Two times with positive separation in between are in one gap. -/
theorem gap_of_together {ω : Ω} {s t : ℝ≥0} (hst : s ≤ t) (h0 : stopO a Γ 0 ω ≤ s) (h : ∀ r ∈ Icc s t, 0 < sepO a Γ r ω) :
    ω ∈ Γ ∧ ∃ v₀ v₁, TimeGap (collisions (a ω)) v₀ v₁ ∧ -(s : ℝ) ∈ Ioo v₀ v₁ ∧ -(t : ℝ) ∈ Ioo v₀ v₁ ∧ v₁ ≤ -(stopO a Γ 0 ω : ℝ) := by
  have hω := mem_of_sep (h s ⟨le_rfl, hst⟩)
  have hn : ∀ r ∈ Icc s t, -(r : ℝ) ∉ collisions (a ω) := fun r hr hc => (h r hr).ne' ((sepO_zero_iff hG hω).2 hc)
  have hst' : (s : ℝ) ≤ t := NNReal.coe_le_coe.2 hst
  obtain ⟨v₀, v₁, g, hv, hle⟩ := (hG ω hω).exists_gap (hn s ⟨le_rfl, hst⟩) ((sepO_zero_iff hG hω).1 (stopO_sep hG 0 ω))
    (neg_le_neg (NNReal.coe_le_coe.2 h0))
  refine ⟨hω, v₀, v₁, g, hv, ⟨?_, by linarith [hv.2]⟩, hle⟩
  by_contra hlt
  have h1 : 0 ≤ -v₀ := by linarith [hv.1, s.coe_nonneg]
  refine hn ⟨-v₀, h1⟩ ⟨NNReal.coe_le_coe.1 (show (s : ℝ) ≤ -v₀ by linarith [hv.1]), NNReal.coe_le_coe.1 (show -v₀ ≤ (t : ℝ) by linarith)⟩ ?_
  show -(-v₀) ∈ _
  rw [neg_neg]; exact g.left

omit hG mΩ in
theorem pos_in {ω : Ω} {t : ℝ≥0} {v₀ v₁ : ℝ} (g : TimeGap (collisions (a ω)) v₀ v₁) (ht : -(t : ℝ) ∈ Ioo v₀ v₁) :
    posO a t ω = cutOf (a ω) v₀ v₁ (-(t : ℝ)) := by
  rw [posO, prev_eq g ht, next_eq g ht]

omit hG mΩ in
/-- The chart in the current disk at one time of a gap, with the reading of 8f. -/
theorem cut_at (hG : ∀ ω ∈ Γ, Ray (a ω)) {ω : Ω} (hω : ω ∈ Γ) {l : ℝ → ℂ} {s₀ u₀ s₁ u₁ : ℝ} {Ψ : ℂ → ℂ} {x₁ x₂ : ℝ → ℝ} {t : ℝ≥0}
    (C : Cut (a ω) l s₀ u₀ s₁ u₁ Ψ x₁ x₂ (-(t : ℝ))) : ∃ F, Chart (a ω) Ψ (-(t : ℝ)) F ∧
      ∀ z ∈ S, gD (pathO a Γ t ω, z) = F (z + cutCoord x₁ x₂ s₁ u₁ (-(t : ℝ))) := by
  obtain ⟨F, h1, h2, h3, h4⟩ := C.exists_F
  have B : Chart (a ω) Ψ (-(t : ℝ)) F := ⟨h1, h2, h3, h4⟩
  exact ⟨F, B, fun z hz => ((read_disk C (pathO_eq hG hω)).1 F (fun z hz => ⟨h3 hz, B.rayChart_val hz⟩) z hz).symm⟩

/-- **The displacement** is read from the driver after the later time. -/
theorem displacement {ω : Ω} {s t : ℝ≥0} (hst : s ≤ t) (h0 : stopO a Γ 0 ω ≤ s) (h : ∀ r ∈ Icc s t, 0 < sepO a Γ r ω) :
    posO a t ω - posO a s ω = jD (pathO a Γ t ω, t - s) := by
  obtain ⟨hω, v₀, v₁, g, hs, ht, -⟩ := gap_of_together hG hst h0 h
  obtain ⟨s₀, u₀, s₁, u₁, Ψ, x₁, x₂, e0, e1, e, C⟩ := (hG ω hω).exists_chart g
  rw [pos_in g ht, pos_in g hs, e]
  have h1 : -(t : ℝ) + ((t - s : ℝ≥0) : ℝ) = -(s : ℝ) := by rw [NNReal.coe_sub hst]; ring
  have h2 := (read_disk (C _ ht) (pathO_eq hG hω)).2 (t - s) (by rw [h1, e1]; exact hs.2)
  rwa [h1] at h2

/-- **The charts of one gap**: the chart at the later time is the earlier one, moved. -/
theorem move_chart {ω : Ω} {s t : ℝ≥0} (hst : s ≤ t) (h0 : stopO a Γ 0 ω ≤ s) (h : ∀ r ∈ Icc s t, 0 < sepO a Γ r ω) {z : ℂ} (hz : z ∈ S) :
    gD (pathO a Γ t ω, z) = mapO a Γ s t ω (gD (pathO a Γ s ω, z + ((posO a t ω - posO a s ω : ℝ) : ℂ))) := by
  obtain ⟨hω, v₀, v₁, g, hs, ht, -⟩ := gap_of_together hG hst h0 h
  obtain ⟨s₀, u₀, s₁, u₁, Ψ, x₁, x₂, e0, e1, e, C⟩ := (hG ω hω).exists_chart g
  have hst' : (s : ℝ) ≤ t := NNReal.coe_le_coe.2 hst
  have hg := (hG ω hω).gen
  obtain ⟨F, B, hF⟩ := cut_at hG hω (C _ hs)
  rw [pos_in g ht, pos_in g hs, e, hF _ (add_mem_S _ hz)]
  have h1 := (read_disk (C _ ht) (pathO_eq hG hω)).1 (fun z => S07H.revFlow (a ω) s t (F z)) (fun z hz => ⟨flow_mem hg hst' (B.maps hz), ?_⟩) z hz
  · rw [← h1]
    simp only [mapO, hω, ite_true]
    congr 2; push_cast; ring
  · have h2 := chart_flow hg hst' (B.maps hz)
    have h3 := B.rayChart_val hz
    rw [neg_neg] at h3 ⊢
    exact h2.trans h3

/-- The current component has the geometry of Lemma 6.2. -/
theorem free_at {ω : Ω} {t : ℝ≥0} (h : stopO a Γ 0 ω ≤ t ∧ 0 < sepO a Γ t ω) :
    FreeEnd .disk (fun z => gD (pathO a Γ t ω, z)) (if ω ∈ Γ then rayTip (a ω) t else 0) (if ω ∈ Γ then rayForce (a ω) t else 0) := by
  obtain ⟨hω, v₀, v₁, g, ht, -⟩ := gap_of_together hG le_rfl h.1 (t := t) (fun r hr => by rw [le_antisymm hr.2 hr.1]; exact h.2)
  obtain ⟨s₀, u₀, s₁, u₁, Ψ, x₁, x₂, e0, e1, e, C⟩ := (hG ω hω).exists_chart g
  obtain ⟨F, B, hF⟩ := cut_at hG hω (C _ ht)
  have h1 := freeEnd_congr (F' := fun z => gD (pathO a Γ t ω, z)) hF (B.freeEnd (C _ ht))
  rw [neg_neg] at h1
  simp only [hω, ite_true]; exact h1

/-- The cut runs through the whole strip. -/
theorem cut_at_gap {ω : Ω} (g : Gap (sepO a Γ) (stopO a Γ) ω) : ContinuousOn (fun t => posO a t ω) (Ioo g.1.1 g.1.2) ∧
    StrictMonoOn (fun t => posO a t ω) (Ioo g.1.1 g.1.2) ∧ (fun t => posO a t ω) '' Ioo g.1.1 g.1.2 = univ := by
  obtain ⟨⟨r₀, r₁⟩, g, hS⟩ := g
  dsimp only at g hS ⊢
  have hm : ∀ r ∈ Ioo r₀ r₁, 0 < sepO a Γ r ω := fun r hr => (sepO_nonneg r ω).lt_of_ne' (g.empty r hr)
  obtain ⟨r, hr⟩ := exists_between g.lt
  have hω := mem_of_sep (hm r hr)
  have g' : TimeGap (collisions (a ω)) (-(r₁ : ℝ)) (-(r₀ : ℝ)) := by
    refine ⟨neg_lt_neg (NNReal.coe_lt_coe.2 g.lt), (sepO_zero_iff hG hω).1 g.right, (sepO_zero_iff hG hω).1 g.left, fun v hv hc => ?_⟩
    have h0 : 0 ≤ -v := by linarith [hv.2, r₀.coe_nonneg]
    refine (hm ⟨-v, h0⟩ ⟨NNReal.coe_lt_coe.1 (show (r₀ : ℝ) < -v by linarith [hv.2]), NNReal.coe_lt_coe.1 (show -v < (r₁ : ℝ) by linarith [hv.1])⟩).ne' ?_
    refine (sepO_zero_iff hG hω).2 ?_
    show -(-v) ∈ _
    rwa [neg_neg]
  have hin : ∀ r ∈ Ioo r₀ r₁, -(r : ℝ) ∈ Ioo (-(r₁ : ℝ)) (-(r₀ : ℝ)) := fun r hr =>
    ⟨neg_lt_neg (NNReal.coe_lt_coe.2 hr.2), neg_lt_neg (NNReal.coe_lt_coe.2 hr.1)⟩
  obtain ⟨s₀, u₀, s₁, u₁, Ψ, x₁, x₂, e0, e1, e, C⟩ := (hG ω hω).exists_chart g'
  have R := runs_cut (C _ (hin r hr)).ch.run₁ (C _ (hin r hr)).ch.run₂
  rw [e0, e1, ← e] at R
  have hp : EqOn (fun t => posO a t ω) (fun t => cutOf (a ω) (-(r₁ : ℝ)) (-(r₀ : ℝ)) (-(t : ℝ))) (Ioo r₀ r₁) := fun t ht => pos_in g' (hin t ht)
  refine ⟨(R.cont.comp (NNReal.continuous_coe.neg.continuousOn) hin).congr hp, fun x hx y hy hxy => ?_, eq_univ_of_forall fun X => ?_⟩
  · show (fun t => posO a t ω) x < (fun t => posO a t ω) y
    rw [hp hx, hp hy]
    exact R.anti (hin y hy) (hin x hx) (neg_lt_neg (NNReal.coe_lt_coe.2 hxy))
  · obtain ⟨v, hv, hX⟩ := Runs.exists_eq R X
    have h0 : 0 ≤ -v := by linarith [hv.2, r₀.coe_nonneg]
    have hr' : (⟨-v, h0⟩ : ℝ≥0) ∈ Ioo r₀ r₁ :=
      ⟨NNReal.coe_lt_coe.1 (show (r₀ : ℝ) < -v by linarith [hv.2]), NNReal.coe_lt_coe.1 (show -v < (r₁ : ℝ) by linarith [hv.1])⟩
    refine ⟨_, hr', (hp hr').trans ?_⟩
    show cutOf _ _ _ (-(-v)) = X
    rw [neg_neg]; exact hX

/-- An earlier domain misses the present component, if there is a zero in between. -/
theorem apart_at {ω : Ω} {s r t : ℝ≥0} (hsr : s ≤ r) (hrt : r ≤ t) (h0 : sepO a Γ r ω = 0) (h : stopO a Γ 0 ω ≤ t ∧ 0 < sepO a Γ t ω) :
    Disjoint (mapO a Γ s t ω '' D) ((fun z => gD (pathO a Γ t ω, z)) '' S) := by
  obtain ⟨hω, v₀, v₁, g, ht, -⟩ := gap_of_together hG le_rfl h.1 (t := t) (fun r hr => by rw [le_antisymm hr.2 hr.1]; exact h.2)
  obtain ⟨s₀, u₀, s₁, u₁, Ψ, x₁, x₂, e0, e1, e, C⟩ := (hG ω hω).exists_chart g
  obtain ⟨F, B, hF⟩ := cut_at hG hω (C _ ht)
  have hc : -(r : ℝ) ∈ collisions (a ω) := (sepO_zero_iff hG hω).1 h0
  have h1 : v₁ ≤ -(r : ℝ) := not_lt.1 fun h2 => g.free _ ⟨ht.1.trans_le (neg_le_neg (NNReal.coe_le_coe.2 hrt)), h2⟩ hc
  have h2 := flow_apart (C _ ht) B (NNReal.coe_le_coe.2 (hsr.trans hrt)) (by rw [e1]; exact h1.trans (neg_le_neg (NNReal.coe_le_coe.2 hsr)))
  refine h2.mono ?_ ?_
  · simp only [mapO, hω, ite_true]; exact le_rfl
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, add_mem_S _ hz, (hF z hz).symm⟩

end MoT.S08J
