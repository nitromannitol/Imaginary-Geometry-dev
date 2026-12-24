import IGBlueprint.Lib.P6bPoint

/-!
# Theorem 1.10 for finitely many isolated punctures

The one-point statements `puncture_back` and `p6b_point`, repeated over a finite set.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace InnerProductSpace
open scoped Real ENNReal NNReal

namespace IGBlueprint.Lib.P6b
open IGBlueprint IGBlueprint.Lib LQGMetric QuantumZipper

/-- **Finitely many punctures are put back**, one after the other. -/
theorem punctures_back {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (U U' : Window) (F : Finset ℂ) (hF : ∀ a ∈ F, a ∉ points U) (hU' : points U' = points U ∪ ↑F)
    (m : ℂ → ℝ) (θ : ℝ) (h : Ω → Fld U)
    (hbd : ∀ a ∈ F, ∃ r C : ℝ, 0 < r ∧ ∀ v ∈ points U, ‖v - a‖ < r → |m v| ≤ C)
    (hK' : ∃ K : Set ℂ, K ⊆ (points U')ᶜ ∧ IsConnected K ∧ K.Nontrivial)
    (z : ℕ → ℂ) (γ : Ω → ℕ → Ray) (hd : denseRays P m 2 θ z h γ) :
    ∃ (m' : ℂ → ℝ) (h' : Ω → Fld U') (γ' : Ω → ℕ → Ray),
      (∀ v ∈ points U, m' v = m v) ∧ denseRays P m' 2 θ z h' γ' ∧
      Recovers P (fun x => geometries U z (γ x)) (fun x => geometries U' z (γ' x)) ∧
      Recovers P h' h := by
  induction F using Finset.induction_on generalizing U m h γ with
  | empty =>
    obtain rfl : U' = U := TopologicalSpace.Opens.ext (show points U' = points U by
      rw [hU', Finset.coe_empty, union_empty])
    have haem := N31_3Fin.aem_geometries hd.2.2
    obtain ⟨_, _, _, hl, _⟩ := hd.2.2
    exact ⟨m, h, γ, fun v _ => rfl, hd, ⟨haem, id, measurable_id, Eventually.of_forall fun _ => rfl⟩,
      hl.1, id, measurable_id, Eventually.of_forall fun _ => rfl⟩
  | insert a F haF ih =>
    have ha : a ∉ points U := hF a (Finset.mem_insert_self _ _)
    have hsub : points U ∪ {a} ⊆ points U' := by
      rw [hU', Finset.coe_insert]
      exact union_subset_union_right _ (singleton_subset_iff.2 (mem_insert _ _))
    have heq : points U ∪ {a} = points U' \ ↑F := by
      ext v
      refine ⟨fun hv => ⟨hsub hv, fun hvF => ?_⟩, fun hv => ?_⟩
      · rcases hv with hv | hv
        · exact hF v (Finset.mem_insert_of_mem hvF) hv
        · exact haF (mem_singleton_iff.1 hv ▸ hvF)
      · have h1 := hv.1
        rw [hU', Finset.coe_insert] at h1
        rcases h1 with h1 | h1
        · exact Or.inl h1
        · rcases h1 with h1 | h1
          · exact Or.inr h1
          · exact absurd h1 hv.2
    let U₁ : Window := ⟨points U ∪ {a}, heq ▸ U'.isOpen.sdiff F.finite_toSet.isClosed⟩
    have hU₁ : points U₁ = points U ∪ {a} := rfl
    obtain ⟨K, hK, hKc, hKn⟩ := hK'
    obtain ⟨m₁, h₁, γ₁, he₁, hd₁, hg₁, hh₁⟩ := puncture_back P U U₁ a ha hU₁ m θ h
      (hbd a (Finset.mem_insert_self _ _)) ⟨K, hK.trans (compl_subset_compl.2 hsub), hKc, hKn⟩ z γ hd
    have hF₁ : ∀ b ∈ F, b ∉ points U₁ := fun b hb hbU => by
      rcases hbU with h1 | h1
      · exact hF b (Finset.mem_insert_of_mem hb) h1
      · exact haF (mem_singleton_iff.1 h1 ▸ hb)
    have hU'₁ : points U' = points U₁ ∪ ↑F := by
      rw [hU', hU₁, Finset.coe_insert, insert_eq, union_assoc]
    have hbd₁ : ∀ b ∈ F, ∃ r C : ℝ, 0 < r ∧ ∀ v ∈ points U₁, ‖v - b‖ < r → |m₁ v| ≤ C := by
      intro b hb
      obtain ⟨r, C, hr, h1⟩ := hbd b (Finset.mem_insert_of_mem hb)
      have hab : a ≠ b := fun e => haF (e ▸ hb)
      refine ⟨min r ‖a - b‖, C, lt_min hr (norm_pos_iff.2 (sub_ne_zero.2 hab)), fun v hv hvb => ?_⟩
      have hvU : v ∈ points U := by
        rcases hv with hv | hv
        · exact hv
        · rw [mem_singleton_iff] at hv
          subst hv
          exact absurd (hvb.trans_le (min_le_right _ _)) (lt_irrefl _)
      rw [he₁ v hvU]
      exact h1 v hvU (hvb.trans_le (min_le_left _ _))
    obtain ⟨m₂, h₂, γ₂, he₂, hd₂, hg₂, hh₂⟩ := ih U₁ hF₁ hU'₁ m₁ h₁ hbd₁ γ₁ hd₁
    obtain ⟨hgm, f, hf, hfe⟩ := hg₁
    obtain ⟨_, g, hgg, hge⟩ := hg₂
    obtain ⟨_, q, hq, hqe⟩ := hh₁
    obtain ⟨hhm, r, hr, hre⟩ := hh₂
    refine ⟨m₂, h₂, γ₂, fun v hv => (he₂ v (Or.inl hv)).trans (he₁ v hv), hd₂,
      ⟨hgm, g ∘ f, hgg.comp hf, ?_⟩, hhm, q ∘ r, hq.comp hr, ?_⟩
    · filter_upwards [hfe, hge] with x h1 h2
      simp only [Function.comp_apply, h1, h2]
    · filter_upwards [hre, hqe] with x h1 h2
      simp only [Function.comp_apply, h1, h2]

/-- **Theorem 1.10 for finitely many isolated punctures**: the lines determine the field on a domain
with bounded complement from which finitely many points have been taken out, when the mean is
bounded near each of them. -/
theorem p6b_points {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (U U' : Window) (F : Finset ℂ) (hF : ∀ a ∈ F, a ∉ points U) (hU' : points U' = points U ∪ ↑F)
    (m : ℂ → ℝ) (θ : ℝ) (h : Ω → Fld U)
    (hbd : ∀ a ∈ F, ∃ r C : ℝ, 0 < r ∧ ∀ v ∈ points U, ‖v - a‖ < r → |m v| ≤ C)
    (hK : ∃ R : ℝ, ∀ v : ℂ, R < ‖v‖ → v ∈ points U)
    (hc : ∀ A, IsComp (onSphere U')ᶜ A → pole ∉ A → A.Nontrivial)
    (hm : ∃ R C : ℝ, ∀ v : ℂ, R < ‖v‖ → v ∈ points U → |m v| ≤ C) :
    ∀ z γ, denseRays P m 2 θ z h γ →
      Recovers P (fun x => geometries U z (γ x)) h := by
  intro z γ hd
  have hsub : points U ⊆ points U' := by rw [hU']; exact subset_union_left
  have hx : ∃ x, x ∉ points U' := by
    by_contra hx
    push Not at hx
    refine Point.not_adm_compl U F ?_ hd.1.1.2
    ext v
    refine ⟨fun hv => ⟨mem_univ _, fun hvF => hF v hvF hv⟩, fun hv => ?_⟩
    have h1 := hx v
    rw [hU'] at h1
    exact h1.resolve_right hv.2
  obtain ⟨m', h', γ', he, hd', hg, hh⟩ := punctures_back P U U' F hF hU' m θ h hbd
    (Point.continuum_of_sub hsub hx hK hc) z γ hd
  have hK' : ∃ R : ℝ, ∀ v : ℂ, R < ‖v‖ → v ∈ points U' := by
    obtain ⟨R, hR⟩ := hK
    exact ⟨R, fun v hv => hsub (hR v hv)⟩
  have hm' : ∃ R C : ℝ, ∀ v : ℂ, R < ‖v‖ → v ∈ points U' → |m' v| ≤ C := by
    obtain ⟨R, C, hR⟩ := hm
    obtain ⟨S, hS⟩ := F.finite_toSet.isBounded.subset_closedBall (0:ℂ)
    refine ⟨max R S, C, fun v hv hvU => ?_⟩
    have hvU' : v ∈ points U := by
      rw [hU'] at hvU
      refine hvU.resolve_right fun hvF => ?_
      have := mem_closedBall_zero_iff.1 (hS hvF)
      exact absurd hv (not_lt.mpr (this.trans (le_max_right _ _)))
    rw [he v hvU']
    exact hR v (lt_of_le_of_lt (le_max_left _ _) hv) hvU'
  have hrec := p6b P U' m' θ h' hd'.1 hK' hc hm' z γ' hd'
  obtain ⟨hgm, f, hf, hfe⟩ := hg
  obtain ⟨_, g, hgg, hge⟩ := hrec
  obtain ⟨_, q, hq, hqe⟩ := hh
  refine ⟨hgm, q ∘ g ∘ f, hq.comp (hgg.comp hf), ?_⟩
  filter_upwards [hfe, hge, hqe] with x h1 h2 h3
  simp only [Function.comp_apply, h1, h2, h3]

end IGBlueprint.Lib.P6b
