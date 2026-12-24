import IGBlueprint.Lib.N11_4RflSet

/-!
# Node 11.4: `FlankStep`

The flanks of every chord with the labels of the junction lie, up to the level `14L`, in one closed set, which misses
the middle box and the middle arcs; a flank with a shield is a simple arc from the end with the return bound.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Rfl

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn
  IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdg IGBlueprint.Lib.N11_4Fre

/-- Clause `inP` of `FlankFacts`. -/
theorem flk_hold {J : Junction} (hJ : J.OK) {x : DepChord} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ}
    (ok : x.OK J .redraw r N₀ B₀) (t : Side) : flk J x t ∩ J.e.near (-(14 * J.L)) ⊆ hold J := by
  have hL := hJ.pos
  obtain ⟨-, l1⟩ := lag_mem hJ
  by_cases h : J.e.wallValue (J.p.wall t) = 0
  · exact fun q hq => Or.inl (physicalRay_compl_half t (wall_flk ok h ⟨hq.1, near_mono (by linarith) hq.2⟩))
  · obtain ⟨-, s, T, P⟩ := shield_path hJ ok h
    rw [flk_eq]
    rintro _ ⟨⟨_, ⟨u, hu, rfl⟩, rfl⟩, hn⟩
    refine Or.inr (mem_biUnion (show t ∈ used J from ⟨h, _, P.arc⟩) (mem_image_of_mem _ ?_))
    exact path_reach (hJ.models.edgeThrough J.h t h) P hu (near_mono (by linarith) ((shift_near J _ _).1 hn))

/-- **R1.** -/
theorem flankStep : FlankStep := by
  intro J hJ hU
  refine ⟨hold J, isClosed_hold hJ, subset_union_left, hold_box hJ hU, hold_mid hJ, fun r N₀ B₀ x ok => ?_⟩
  refine ⟨fun t h => wall_facts hJ ok h, fun t h => ?_, fun t h => ?_, flk_hold hJ ok⟩
  · obtain ⟨hs, s, T, P⟩ := shield_path hJ ok h
    obtain ⟨h1, h2, -⟩ := arc_facts hJ P
    exact ⟨hs, h1, h2⟩
  · obtain ⟨-, s, T, P⟩ := shield_path hJ ok h
    exact ⟨bar_sub J x t, (arc_facts hJ P).2.2⟩

end IGBlueprint.Lib.N11_4Rfl
