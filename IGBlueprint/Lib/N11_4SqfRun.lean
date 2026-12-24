import IGBlueprint.Lib.N11_4SqcRun
import IGBlueprint.Lib.N11_4SqfCrv

/-! # Node 11.4, the middle of a walk, `RecStep`: the runs of the chord and of the last chord

`runBackStep`: the other direction of `N11_4Sqc.runStep`. `row_run`: a path off the gates runs in the domain of the state if and only if it runs in the last domain. -/

set_option autoImplicit false
open Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqf
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Sde
open IGBlueprint.Lib.N11_4Sda
open IGBlueprint.Lib.N11_4Sqc (nice_of_fine simple_of_map trace_shut trace_pic excl_one)

/-- The other direction of `N11_4Scw.RunStep`. -/
def RunBackStep : Prop := ∀ (k : ℝ) (N : ℕ) (B δ : ℝ) (far : Bool) (g : ℂ → Sph) (E : Comparison 1), ordinary k → 0 < δ → Comparison.validW E N B δ → Shut far δ g E →
  ∀ σ, Run E.alt.d σ → Disjoint σ.trace (g '' long) → Run E.before.d σ

theorem runBackStep : RunBackStep := by
  intro k N B δ far g E _ hδ hv hS σ hσ hd
  rcases hσ with rfl | ⟨s1, s2, a, t, ha, h0, ht, rfl⟩
  · exact Or.inl (by rw [hS.launch])
  · have hg := (hv.2.2.2.1 true).1.2.1
    have n := nice_of_fine ha h0 ht (simple_of_map ha h0 ht hg.2 hg.1.2.2.1.injOn s1)
    have d : Disjoint (a.segment t).trace E.alt.excluded := by
      rw [disjoint_left, excl_one]
      rintro p hp ⟨z, hz, rfl⟩
      refine disjoint_left.1 hd ?_ ⟨z, ⟨hz.1.le, hz.2⟩, rfl⟩
      show _ ∈ ((a.segment t).map (E.A true).d.f).trace
      rw [trace_pic hg.2 (trace_shut n)]
      exact ⟨_, hp, hS.place true hz⟩
    have h2 := (N11_4Sqc.two_of hδ hv).symm
    obtain ⟨b, T, b1, b2, b3, b4⟩ := h2.stage ha h0 ht n.simple d
    exact Or.inr ⟨s1, s2.trans hS.launch, b, T, b1, b2, b3.ge, by rw [b4]; exact h2.map_eq n d⟩

variable {A : Scheme} {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {z : Pt}

theorem row_run {k : ℝ} (hk : ordinary k) {N : ℕ} {B δ : ℝ} (hδ : 0 < δ) {γ : Fin 3 → ℂ → Sph} {F : Fin 3 → Comparison 1} (r : Row3 N B δ z γ F) {σ : Curve}
    (hd : ∀ j, Act j z → Disjoint σ.trace (γ j '' long)) : Run z.d σ ↔ Run (F 2).alt.d σ := by
  have st : ∀ j, Act j z → (Run (F j).before.d σ ↔ Run (F j).alt.d σ) := fun j hj =>
    ⟨fun h => N11_4Sqc.runStep k N B δ _ _ _ hk hδ (r.valid j hj) (r.shut j hj) σ h (hd j hj),
      fun h => runBackStep k N B δ _ _ _ hk hδ (r.valid j hj) (r.shut j hj) σ h (hd j hj)⟩
  rw [← st 2 (act_two z), ← r.next₁, ← st 1 (act_one z)]
  by_cases hf : z.μ = .fresh
  · rw [← r.next₀ hf, ← st 0 (fun _ => hf), r.dom_fresh hf]
  · rw [r.dom_else hf]

/-- A run stays in the closed domain. -/
theorem run_cl {d : ChordData} (hd : d.good) {σ : Curve} (h : Run d σ) : σ.trace ⊆ closure d.region := by
  have hc := hd.2.1.2
  have im : ∀ p ∈ closure half, d.f p ∈ closure d.region := fun p hp => ((hc p hp).mono subset_closure).mem_closure_image hp
  rcases h with rfl | ⟨s1, -, a, t, ha, h0, ht, rfl⟩
  · rw [DefectA06.trace_const]
    exact singleton_subset_iff.2 (im _ (N7_3Fin.realPt_zero ▸ Stp.real_cl 0))
  · have n := nice_of_fine ha h0 ht (simple_of_map ha h0 ht hc hd.2.1.1.2.2.1.injOn s1)
    rw [trace_pic hc (trace_shut n)]
    rintro _ ⟨p, hp, rfl⟩
    exact im p (trace_shut n hp)

/-- Chords with one word and one chart have the same runs. -/
theorem run_same {d d' : ChordData} (hd : d.good) (hw : d.w = d'.w) (hf : EqOn d.f d'.f (closure half)) {σ : Curve} (h : Run d σ) : Run d' σ := by
  have hl : d.launch = d'.launch := hf (N7_3Fin.realPt_zero ▸ Stp.real_cl 0)
  rcases h with rfl | ⟨s1, s2, a, t, ha, h0, ht, rfl⟩
  · exact .inl (by rw [hl])
  · have n := nice_of_fine ha h0 ht (simple_of_map ha h0 ht hd.2.1.2 hd.2.1.1.2.2.1.injOn s1)
    exact .inr ⟨s1, s2.trans hl, a, t, hw ▸ ha, h0, ht, (N7_3Base.curve_map_congr_trace fun p hp => hf (trace_shut n hp)).symm⟩

theorem stroke_run {σ : Curve} (h : Stroke Φ z σ) : Run z.d σ := .inr ⟨h.simple, h.start, h.stage⟩

theorem run_stage {d : ChordData} {σ : Curve} (hs : σ.Simple) (h : Run d σ) :
    ∃ (a : Stage) (t : ℝ≥0), N11_1FinDefs.Fine d.w a ∧ 0 < t ∧ (t : ℝ≥0∞) ≤ a.life ∧ (a.segment t).map d.f = σ := by
  rcases h with rfl | ⟨-, -, h⟩
  · have := simple_nt hs
    rw [DefectA06.trace_const] at this
    exact absurd this not_nontrivial_singleton
  · exact h

end IGBlueprint.Lib.N11_4Sqf
