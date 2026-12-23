import IGBlueprint.Lib.N79_1RulWalCel
import IGBlueprint.Lib.N30_1Disk
import IGBlueprint.Lib.N4_5

/-!
# `NullStep` (step 1b of 79.1): Jordan domains

`cut`: a crosscut of a Jordan domain; the part of the domain which contains a given connected set is again a Jordan domain.
`eq_inside`: an open connected set whose boundary is a Jordan curve. `jordan_pull`: from the diamond coordinates back to the plane.
`exists_chart`: the Riemann chart of a Jordan domain, with its boundary values.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open InteractingSLE.WangWu (jordanIn jordanOut)
open InteractingSLE.Foundations.ThetaCurve
open LQGMetric.JordanMap (IsJordanCurve)

namespace IGBlueprint.Lib.N79_1RulNul

open IGBlueprint N29_1 N29_5Fin

/-- Two points cut a Jordan curve into two arcs. -/
theorem exists_two_arcs {Γ : Set ℂ} (hΓ : IsJordanCurve Γ) {a b : ℂ} (ha : a ∈ Γ) (hb : b ∈ Γ) (hab : a ≠ b) :
    ∃ u v : ℝ → ℂ, IsArcFrom u a b ∧ IsArcFrom v a b ∧ arc u ∩ arc v ⊆ {a, b} ∧ arc u ∪ arc v = Γ := by
  obtain ⟨φ, hc, hi, rfl⟩ := hΓ
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  obtain ⟨u, v, hu, hv, huv, hcov, -⟩ := N30_1Disk.disk_crosscut hx hy fun h => hab (by rw [h])
  have su : arc u ⊆ sphere 0 1 := hcov ▸ subset_union_left
  have sv : arc v ⊆ sphere 0 1 := hcov ▸ subset_union_right
  have key : ∀ w : ℝ → ℂ, IsArcFrom w x y → arc w ⊆ sphere 0 1 → IsArcFrom (φ ∘ w) (φ x) (φ y) := fun w hw sw =>
    ⟨hc.comp hw.1 fun t ht => sw ⟨t, ht, rfl⟩, hi.comp hw.2.1 fun t ht => sw ⟨t, ht, rfl⟩, congrArg φ hw.2.2.1, congrArg φ hw.2.2.2⟩
  refine ⟨φ ∘ u, φ ∘ v, key u hu su, key v hv sv, ?_, ?_⟩
  · rintro _ ⟨⟨s, hs, rfl⟩, ⟨t, ht, he⟩⟩
    have h1 : v t = u s := hi (sv ⟨t, ht, rfl⟩) (su ⟨s, hs, rfl⟩) he
    rcases huv ⟨⟨s, hs, rfl⟩, ⟨t, ht, h1⟩⟩ with h | h
    · exact Or.inl (congrArg φ h)
    · exact Or.inr (congrArg φ h)
  · rw [← hcov, image_union, arc, arc, image_comp, image_comp]

/-- **A crosscut.** The part which contains `S` is a Jordan domain. -/
theorem cut {Γ : Set ℂ} (hΓ : IsJordanCurve Γ) {a b : ℂ} (ha : a ∈ Γ) (hb : b ∈ Γ) {w : ℝ → ℂ} (hw : IsArcFrom w a b)
    (hin : arcInt w ⊆ jordanIn Γ) {S : Set ℂ} (hS : IsPreconnected S) (hne : S.Nonempty) (hSΓ : S ⊆ jordanIn Γ) (hSw : ∀ z ∈ S, z ∉ arc w) :
    ∃ Γ', IsJordanCurve Γ' ∧ S ⊆ jordanIn Γ' ∧ jordanIn Γ' ⊆ jordanIn Γ ∧ (∀ z ∈ jordanIn Γ', z ∉ arc w) ∧ Γ' ⊆ Γ ∪ arc w := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := exists_two_arcs hΓ ha hb hw.ne
  obtain ⟨h1, -, h2, h3, -⟩ := N30_1Disk.crosscut_faces hu hv hw huv hin
  have hS' : S ⊆ jordanIn (arc u ∪ arc v) \ arc w := fun z hz => ⟨hSΓ hz, hSw z hz⟩
  obtain ⟨z, hz⟩ := hne
  have key : ∀ x : ℝ → ℂ, IsArcFrom x a b → arc x ⊆ arc u ∪ arc v →
      jordanIn (arc x ∪ arc w) ⊆ jordanIn (arc u ∪ arc v) \ arc w →
      connectedComponentIn (jordanIn (arc u ∪ arc v) \ arc w) z = jordanIn (arc x ∪ arc w) →
      ∃ Γ', IsJordanCurve Γ' ∧ S ⊆ jordanIn Γ' ∧ jordanIn Γ' ⊆ jordanIn (arc u ∪ arc v) ∧ (∀ z ∈ jordanIn Γ', z ∉ arc w) ∧
        Γ' ⊆ arc u ∪ arc v ∪ arc w := fun x hx hxs hsub he =>
    ⟨arc x ∪ arc w, isJordanCurve_arc_union hx hw (N30_1Disk.crosscut_inter hw hxs hin), he ▸ hS.subset_connectedComponentIn hz hS',
      fun y hy => (hsub hy).1, fun y hy => (hsub hy).2, union_subset_union_left _ hxs⟩
  have hz' := hS' hz
  rw [h1] at hz'
  rcases hz' with h | h
  · exact key u hu subset_union_left (h1 ▸ subset_union_left) (h2 z h)
  · exact key v hv subset_union_right (h1 ▸ subset_union_right) (h3 z h)

/-- An open connected set whose boundary is a Jordan curve is its inside. -/
theorem eq_inside {Γ U : Set ℂ} (hΓ : IsJordanCurve Γ) (hUo : IsOpen U) (hU : IsPreconnected U) (hne : U.Nonempty) (hb : IsBounded U)
    (hcl : closure U = U ∪ Γ) (hd : ∀ z ∈ U, z ∉ Γ) : U = jordanIn Γ := by
  obtain ⟨z, hz⟩ := hne
  have h : connectedComponentIn Γᶜ z = U := by
    refine Subset.antisymm ?_ (hU.subset_connectedComponentIn hz hd)
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hUo ⟨z, mem_connectedComponentIn (hd z hz), hz⟩ ?_
    rintro w ⟨hw, hw'⟩
    rw [hcl] at hw
    exact hw.resolve_right (connectedComponentIn_subset _ _ hw')
  rw [← h]
  exact connectedComponentIn_eq_jordanIn hΓ ⟨hd z hz, h ▸ hb⟩

/-- **Back to the plane.** -/
theorem jordan_pull {Γ U : Set ℂ} (hΓ : IsJordanCurve Γ) (hUo : IsOpen U) (hU : IsPreconnected U) (hne : U.Nonempty) (hb : IsBounded U)
    (h : pk '' U = jordanIn Γ) : ∃ Γ₀, IsJordanCurve Γ₀ ∧ U = jordanIn Γ₀ := by
  have hcl : pk '' closure U = jordanIn Γ ∪ Γ := by
    rw [image_closure_of_isCompact hb.isCompact_closure continuous_pk.continuousOn, h, InteractingSLE.WangWu.closure_jordanIn hΓ]
  have hD : Γ ⊆ Diam := fun w hw => by
    obtain ⟨z, -, rfl⟩ : w ∈ pk '' closure U := hcl ▸ Or.inr hw
    exact pk_mem z
  have hJ : IsJordanCurve (unpk '' Γ) := by
    obtain ⟨γ, hc, hi, rfl⟩ := hΓ
    have hm : MapsTo γ (sphere 0 1) Diam := fun z hz => hD ⟨z, hz, rfl⟩
    refine ⟨unpk ∘ γ, continuousOn_unpk.comp hc hm, fun x hx y hy he => hi hx hy ?_, by rw [image_comp]⟩
    have := congrArg pk he
    simpa only [Function.comp_apply, pk_unpk (hm hx), pk_unpk (hm hy)] using this
  have hmem : ∀ z, z ∈ unpk '' Γ ↔ pk z ∈ Γ := fun z =>
    ⟨by rintro ⟨w, hw, rfl⟩; rwa [pk_unpk (hD hw)], fun h => ⟨_, h, unpk_pk z⟩⟩
  refine ⟨_, hJ, eq_inside hJ hUo hU hne hb ?_ fun z hz hz' => ?_⟩
  · ext z
    rw [← pk_injective.mem_set_image (s := closure U), hcl, ← h, mem_union, mem_union, hmem, pk_injective.mem_set_image]
  · have h1 : pk z ∈ jordanIn Γ := h ▸ ⟨z, hz, rfl⟩
    exact h1.1 ((hmem z).1 hz')

open QuantumZipper.CA in
/-- **The Riemann chart of a Jordan domain**, continuous and injective up to the real line. -/
theorem exists_chart {Γ : Set ℂ} (hΓ : IsJordanCurve Γ) : ∃ φ : ℂ → ℂ, ContinuousOn φ (closure H) ∧ InjOn φ (closure H) ∧
    DifferentiableOn ℂ φ H ∧ φ '' H = jordanIn Γ ∧ ∀ x : ℝ, φ x ∈ Γ := by
  obtain ⟨p, hp⟩ := (InteractingSLE.WangWu.JordanSides hΓ).2.2.2.1
  obtain ⟨φ, hc, hi, hd, -, hball, hsph⟩ := InteractingSLE.Foundations.Schoenflies.schoenflies_disc hΓ hp.1 hp.2
  rw [connectedComponentIn_eq_jordanIn hΓ hp] at hball
  have hcl : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
  have hm : MapsTo QuantumZipper.CA.cayley (closure H) (closedBall 0 1) := fun z hz => cayley_mem_closedBall (by rw [hcl] at hz; exact hz)
  have hI : ∀ z ∈ closure H, z + Complex.I ≠ 0 := fun z hz => add_I_ne_zero_of_im_nonneg (by rw [hcl] at hz; exact hz)
  refine ⟨φ ∘ QuantumZipper.CA.cayley, hc.comp (fun z hz => (differentiableAt_cayley (hI z hz)).continuousAt.continuousWithinAt) hm,
    hi.comp (fun z hz w hw he => ?_) hm, hd.comp (fun z hz => (differentiableAt_cayley (hI z (subset_closure hz))).differentiableWithinAt)
      fun z hz => cayley_mem_ball hz, ?_, fun x => ?_⟩
  · rw [← cayleyInv_cayley (hI z hz), he, cayleyInv_cayley (hI w hw)]
  · rw [← hball, image_comp]
    congr 1
    refine Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact cayley_mem_ball hz) fun w hw => ⟨cayleyInv w, cayleyInv_mem_H hw, ?_⟩
    refine cayley_cayleyInv fun h => ?_
    rw [h, mem_ball_zero_iff, norm_one] at hw; exact lt_irrefl _ hw
  · rw [← hsph]
    exact ⟨_, by rw [mem_sphere_zero_iff_norm]; exact N4_5.norm_cayley_ofReal x, rfl⟩

end IGBlueprint.Lib.N79_1RulNul
