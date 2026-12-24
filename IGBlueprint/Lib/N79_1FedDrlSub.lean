import IGBlueprint.Lib.N79_1FedDrlTop

/-!
# `DoorList` of node 79.1: a countable list of doors

`On.sub`: a door may be restricted to a smaller half disc. `dense`: the doors with one half disc have a countable subfamily which is dense for the uniform distance,
since the continuous functions on a compact set are a separable space. `exists_dense_list`: all restrictions to rational half discs of the doors of these
countable families are one sequence.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N79_1FedDrl

open IGBlueprint IGBlueprint.Lib.N79_1FedPsd
open IGBlueprint.AnnularCut (halfDisc)

theorem points_half (c ε : ℝ) : points (halfDisc c ε) = {ζ : ℂ | 0 < ζ.im ∧ ‖ζ + c‖ < ε} :=
  IsOpen.interior_eq ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt (continuous_id.add continuous_const).norm continuous_const))

/-- The restriction of a door to a smaller half disc is a door. -/
theorem On.sub {d : Door} {K : Set ℂ} {o ρ : ℝ} (h : d.On K o ρ) {c' ε' : ℚ} (h0 : 0 < ε') (hs : (⟨c', ε', d.Θ, d.α⟩ : Door).low ⊆ d.low) :
    (⟨c', ε', d.Θ, d.α⟩ : Door).On K o ρ := by
  have hp : points (halfDisc c' (2 * (ε' : ℝ))) ⊆ points (halfDisc d.c (2 * (d.ε : ℝ))) := by
    rw [points_half, points_half]
    exact fun ζ hζ => ⟨hζ.1, (hs ⟨hζ.1.le, hζ.2⟩).2⟩
  refine ⟨h0, h.cont.mono hs, h.inj.mono hs, h.diff.mono hp, ⟨h.lift.1.mono hp, fun z hz => h.lift.2 z (hp hz)⟩, fun x hx => ?_, fun ζ hζ => h.room ζ (hs hζ)⟩
  have e : ∀ a : ℝ, ‖(x : ℂ) + (a : ℂ)‖ = |x + a| := fun a => by rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
  have h1 : (x : ℂ) ∈ (⟨c', ε', d.Θ, d.α⟩ : Door).low := ⟨by simp, by rw [e]; exact hx⟩
  have h2 := (hs h1).2
  rw [e] at h2
  exact h.wall x h2

/-- The compact half disc on which doors are compared. -/
def cmp (c ε : ℝ) : Set ℂ := {ζ | 0 ≤ ζ.im ∧ ‖ζ + (c : ℂ)‖ ≤ 3 / 2 * ε}

theorem cmp_eq (c ε : ℝ) : cmp c ε = hn (-c) (3 / 2 * ε) := by
  ext ζ; simp only [cmp, hn, mem_ofPred_eq, Complex.ofReal_neg, sub_neg_eq_add]

theorem cmp_low {d : Door} (h : 0 < d.ε) {c ε : ℚ} (e1 : d.c = c) (e2 : d.ε = ε) : cmp c ε ⊆ d.low := by
  subst e1 e2
  intro ζ hζ
  have h0 : (0:ℝ) < d.ε := by exact_mod_cast h
  exact ⟨hζ.1, by linarith [hζ.2]⟩

/-- The door `g` on another half disc. -/
def cut (c' ε' : ℚ) (g : Door) : Door := ⟨c', ε', g.Θ, g.α⟩

/-- **A countable dense family of doors with one half disc.** -/
theorem dense (K : Set ℂ) (o ρ : ℝ) (c ε : ℚ) : ∃ S : Set Door, S.Countable ∧ (∀ g ∈ S, g.On K o ρ ∧ g.c = c ∧ g.ε = ε) ∧
    ∀ d : Door, d.On K o ρ → d.c = c → d.ε = ε → ∀ η > 0, ∃ g ∈ S, ∀ ζ ∈ cmp c ε, ‖g.Θ ζ - d.Θ ζ‖ < η := by
  have : CompactSpace (cmp c ε) := isCompact_iff_compactSpace.1 (by rw [cmp_eq]; exact hn_compact)
  let ι := {d : Door // d.On K o ρ ∧ d.c = c ∧ d.ε = ε}
  have hsub : ∀ i : ι, cmp c ε ⊆ i.1.low := fun i => cmp_low i.2.1.pos i.2.2.1 i.2.2.2
  let F : ι → C(cmp c ε, ℂ) := fun i => ⟨(cmp c ε).domRestrict i.1.Θ, (i.2.1.cont.mono (hsub i)).domRestrict⟩
  obtain ⟨t, ht, htc, htd⟩ := (TopologicalSpace.IsSeparable.of_separableSpace (range F)).exists_countable_dense_subset
  choose G hG using fun y : t => ht y.2
  have := htc.to_subtype
  refine ⟨range fun y => (G y).1, countable_range _, ?_, fun d hd e1 e2 η hη => ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact (G y).2
  · obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.1 (htd ⟨⟨d, hd, e1, e2⟩, rfl⟩) η hη
    refine ⟨_, ⟨⟨y, hy⟩, rfl⟩, fun ζ hζ => ?_⟩
    rw [show y = F (G ⟨y, hy⟩) from (hG ⟨y, hy⟩).symm, dist_comm] at hdist
    have := (ContinuousMap.dist_apply_le_dist (f := F (G ⟨y, hy⟩)) (g := F ⟨d, hd, e1, e2⟩) ⟨ζ, hζ⟩).trans_lt hdist
    rwa [dist_eq_norm] at this

/-- **The list.** -/
theorem exists_dense_list (K : Set ℂ) (o ρ : ℝ) : ∃ D : ℕ → Door, ∀ d : Door, d.On K o ρ → ∀ η > 0, ∃ g : Door, g.On K o ρ ∧ g.c = d.c ∧ g.ε = d.ε ∧
    (∀ ζ ∈ cmp d.c d.ε, ‖g.Θ ζ - d.Θ ζ‖ < η) ∧ ∀ c' ε' : ℚ, ∃ n, D n = cut c' ε' g := by
  choose S hSc hSo hSd using dense K o ρ
  obtain ⟨T, hTc, hT⟩ : ∃ T : Set Door, T.Countable ∧ ∀ c ε c' ε' : ℚ, ∀ g ∈ S c ε, cut c' ε' g ∈ T :=
    ⟨⋃ p : ℚ × ℚ, ⋃ q : ℚ × ℚ, cut q.1 q.2 '' S p.1 p.2, countable_iUnion fun p => countable_iUnion fun q => (hSc p.1 p.2).image _,
      fun c ε c' ε' g hg => mem_iUnion.2 ⟨(c, ε), mem_iUnion.2 ⟨(c', ε'), mem_image_of_mem _ hg⟩⟩⟩
  obtain ⟨D, hD⟩ := (hTc.insert (⟨0, 0, id, 0⟩ : Door)).exists_eq_range (insert_nonempty _ _)
  refine ⟨D, fun d hd η hη => ?_⟩
  obtain ⟨g, hg, hc⟩ := hSd d.c d.ε d hd rfl rfl η hη
  obtain ⟨h1, h2, h3⟩ := hSo _ _ g hg
  refine ⟨g, h1, h2, h3, hc, fun c' ε' => ?_⟩
  have h4 : cut c' ε' g ∈ range D := hD ▸ mem_insert_of_mem _ (hT _ _ c' ε' g hg)
  exact h4

end IGBlueprint.Lib.N79_1FedDrl
