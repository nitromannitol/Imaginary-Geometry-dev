import IGBlueprint.Lib.N23_1SphericalFiber
import IGBlueprint.Lib.N23_1RadialPolarity
import IGBlueprint.Lib.N20_1G

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib.SphereTopology

/-- Angular observation in a disk uniformization avoids any countable
set of boundary points. -/
theorem volume_countable_boundary {f : SphereMap} {U : Region} (hf : Extended f disc U)
    {p q : Sph} (hp : p ∉ U) (hq : q ∉ U) (hpq : p ≠ q)
    {A : Set Sph} (hA : A.Countable) (hAU : A ⊆ Uᶜ) :
    volume {θ ∈ Icc (0 : ℝ) fullTurn | f (cpt θ) ∈ A} = 0 := by
  have he : {θ ∈ Icc (0 : ℝ) fullTurn | f (cpt θ) ∈ A} =
      ⋃ y ∈ A, {θ ∈ Icc (0 : ℝ) fullTurn | f (cpt θ) = y} := by
    ext θ
    simp only [mem_setOf_eq,mem_iUnion]
    constructor
    · rintro ⟨hθ,hy⟩
      exact ⟨f (cpt θ),hy,hθ,rfl⟩
    · rintro ⟨y,hy,hθ,he⟩
      exact ⟨hθ,he.symm ▸ hy⟩
  rw [he,measure_biUnion_null_iff hA]
  intro y hy
  by_cases h : y = p
  · subst y
    exact volume_spherical_boundary_fiber hf hp hq hpq
  · exact volume_spherical_boundary_fiber hf (hAU hy) hp h

/-- At almost every observed boundary point, the fiber consists of
finitely many accesses and the point is different from the current
tip. -/
theorem ae_boundary_finite_access {f : SphereMap} {U : Region} (hf : Extended f disc U)
    {p q : Sph} (hp : p ∉ U) (hq : q ∉ U) (hpq : p ≠ q) (w : ℝ) :
    ∀ᵐ θ ∂volume.restrict (Icc (0 : ℝ) fullTurn),
      (accesses f (f (cpt θ))).Finite ∧ f (cpt θ) ≠ f (cpt w) := by
  have hB (t : ℝ) : f (cpt t) ∉ U := SectorSeparation.bdry_notMem hf t
  let A := insert (f (cpt w)) {y | 3 ≤ (accesses f y).encard}
  have hA : A.Countable := (N1_4.countable_three_of_not_interlaced f
    (SectorSeparation.not_interlaced hf)).insert _
  have hAU : A ⊆ Uᶜ := by
    intro y hy
    rcases hy with rfl | hy
    · exact hB w
    · obtain ⟨u,hu⟩ : (accesses f y).Nonempty := by
        rw [← encard_pos]
        exact (by decide : (0 : ℕ∞) < 3).trans_le hy
      obtain ⟨z,hz,hzu⟩ := hu.1
      have he := hu.2
      rw [← he,← hzu]
      rw [← N1_4.cpt_arg (mem_sphere_zero_iff_norm.1 hz)]
      exact hB (Complex.arg z)
  have hnull := volume_countable_boundary hf hp hq hpq hA hAU
  have hae : ∀ᵐ θ ∂volume.restrict (Icc (0 : ℝ) fullTurn), f (cpt θ) ∉ A := by
    apply measure_eq_zero_iff_ae_notMem.1
    change volume.restrict (Icc (0 : ℝ) fullTurn) {θ | f (cpt θ) ∈ A} = 0
    rw [Measure.restrict_apply' measurableSet_Icc]
    refine le_antisymm ?_ bot_le
    rw [← hnull]
    apply measure_mono
    intro θ hθ
    exact ⟨hθ.2,hθ.1⟩
  filter_upwards [hae] with θ hθ
  refine ⟨encard_lt_top_iff.1 ((lt_of_not_ge fun h => hθ (mem_insert_of_mem _ h)).trans
      (by decide : (3 : ℕ∞) < ⊤)),fun he => hθ (he ▸ mem_insert _ _)⟩

/-- For a prescribed non-tip boundary point with a finite fiber,
every possible original-circle access is avoided by the one-mark
radial continuation. The interior of the chart cannot map to this
boundary point. -/
theorem ae_chart_avoids_finite_access {f : SphereMap} {U : Region} (hf : Extended f disc U)
    {p : Sph} (hp : p ∉ U) (hfin : (accesses f p).Finite)
    {q ρ μ w x : ℝ} (hq : flowing q) (hρ : -2 < ρ)
    (hx : x ∈ Icc 0 (2*π)) (hw : f (cpt w) ≠ p) :
    ∀ᵐ r ∂OneRadial q ρ μ w x, ∀ t : ℝ≥0, f (pt (r.tip t)) ≠ p := by
  letI : Finite (accesses f p) := hfin.to_subtype
  have hav : ∀ᵐ r ∂OneRadial q ρ μ w x, ∀ z : accesses f p, value z.1 ∉ range r.tip :=
    ae_all_iff.2 fun z => by
      obtain ⟨v,hv,hvz⟩ := z.2.1
      have hz : value z.1 = v := by rw [← hvz]; rfl
      rw [hz]
      apply ae_radial_circle_polar hq hρ hx hv
      intro he
      have he' := z.2.2
      rw [← hvz,he] at he'
      exact hw he'
  filter_upwards [hav,N20_1G.good hq.1 hρ hx] with r hr hg
  intro t ht
  have hgen := hg.2.1.2 t (by rw [hg.1]; exact ENNReal.coe_lt_top)
  have htip : r.tip t ∈ closure D := RadSew.tip_mem_closure hg.2.2.1 hgen
  have hn : r.tip t ∉ D := fun h => hp (ht ▸ hf.1.2.2.1.mapsTo (mem_image_of_mem pt h))
  have hcircle : r.tip t ∈ circle := by
    rw [D,closure_ball _ one_ne_zero,mem_closedBall_zero_iff] at htip
    have hh : ¬ ‖r.tip t‖ < 1 := fun h => hn (mem_ball_zero_iff.2 h)
    exact mem_sphere_zero_iff_norm.2 (le_antisymm htip (le_of_not_gt hh))
  let z : accesses f p := ⟨pt (r.tip t),⟨mem_image_of_mem pt hcircle,ht⟩⟩
  exact hr z ⟨t,rfl⟩

end IGBlueprint.Lib.N23_1
