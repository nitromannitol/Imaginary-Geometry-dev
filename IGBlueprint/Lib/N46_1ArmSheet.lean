import IGBlueprint.Lib.N46_1ArmsUp
import IGBlueprint.Lib.N46_1RunsOn
import IGBlueprint.Lib.N46_1LastExit
import IGBlueprint.Lib.N46_1WallMiss
import IGBlueprint.Lib.N46_1Walls
import IGBlueprint.Lib.N46_1CarriedArms

/-!
# 46.1, the piece `arm_sheet`: the sector read from the two arms

The point is in the sector exactly when the first arm joins lift `0` of the lower wall and the second arm reaches
infinity above the first. The arms never meet the wall of the other side, so each stays on one side of it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N46_1

open IGBlueprint
open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

/-- **`arm_sheet`**, from the trace of the strip chord. -/
theorem arm_sheet_of (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) (u : ℂ)
    (h19 : type_of% @IGBlueprint.n19_2) (h29 : type_of% @IGBlueprint.n29_12)
    (h27 : type_of% @IGBlueprint.n27_3) (h275 : type_of% @IGBlueprint.n27_5)
    (h432 : type_of% @IGBlueprint.n43_2) (h434 : type_of% @IGBlueprint.n43_4)
    (h44 : type_of% @IGBlueprint.n44_3)
    (h40 : type_of% @IGBlueprint.n40_4)
    (hfar : ∀ᵐ x ∂wpField p.r, (regularArms p x.rep u).2.toInfinity)
    (hc2 : Conditional (wpField p.r) (sectorWalls p ∘ sectorField p) (sectorField p) (highChordKernel K p))
    (htrace : ∀ᵐ x ∂wpField p.r, sectorShape K p (sectorWalls p x.rep) ∧
      (highProjection K p x.rep).trace = expPacked '' packedSector p (sectorWalls p x.rep)) :
    ∀ᵐ x ∂wpField p.r, stripInside p u x.rep ↔
      RunsOn p (sectorWalls p x.rep) (regularArms p x.rep u).1 0 ∧
        ArmsUp (regularArms p x.rep u).1 (regularArms p x.rep u).2 := by
  have hq : p.q < 4 := N40_2Rep.sector_q_lt hp
  have hg : p.good := hp.2.2.1
  have hq0 : 0 < p.q := hg.1
  have hq2 : p.q ≤ 2 := by
    rw [hp.2.1]; unfold dual; rw [div_le_iff₀ (by linarith)]; linarith
  have hsq : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hq0
  have hss : Real.sqrt p.q * Real.sqrt p.q = p.q := Real.mul_self_sqrt hq0.le
  have hχ : chi p.q = (2 - p.q / 2) / Real.sqrt p.q := by
    show 2 / Real.sqrt p.q - Real.sqrt p.q / 2 = _
    field_simp
    nlinarith [hss]
  have hav : avoid p.q ≤ p.ρ := by
    have h1 : π * chi p.q ≤ (p.ρ + 2) * (π / Real.sqrt p.q) := by
      have e : period p.q / 2 = π * chi p.q := by unfold period; ring
      rw [← e]; exact hp.2.2.2
    have h2 : (2 - p.q / 2) * (π / Real.sqrt p.q) ≤ (p.ρ + 2) * (π / Real.sqrt p.q) := by
      refine le_trans (le_of_eq ?_) h1
      rw [hχ]; ring
    have h3 := le_of_mul_le_mul_right h2 (div_pos Real.pi_pos hsq)
    unfold avoid; linarith
  have hσ : (sd p.q).σ = chi p.q := rfl
  have hm1 := ae_off_arm (p := p) hg hq hq2 hav u (π / 2) (3 * π / 2) (period p.q / 4)
    (by rw [hσ]; unfold period; ring) (Or.inl (by ring))
  have hm2 := ae_off_arm (p := p) hg hq hq2 hav u (3 * π / 2) (π / 2) (3 * period p.q / 4)
    (by rw [hσ]; unfold period; ring) (Or.inr (by ring))
  have hshape := htrace.mono fun _ h => h.1
  have hchart := chart_arms_carried K p hK hp u hshape h19 h29 h27 h275 h432 h434 h44 h40 hc2
  have harms := arms_of_chart K p hK hp u h29 htrace hchart
  have hco := ae_arms_continuation p hg hq u h29
  have hmiss := walls_miss K p hK hp (Complex.exp u) (Complex.exp_ne_zero u)
  filter_upwards [hm1, hm2, hshape, hchart, harms, hco, hmiss, hfar] with x m1 m2 hs hch hA hc hms hf
  obtain ⟨-, hval, hdom⟩ := lens_of_shape K p hK _ hs
  obtain ⟨hl1, hl2, hG, -, -, h8, -⟩ := hs
  set l1 := (wallLines p (sectorWalls p x.rep)).1.pos with hl1d
  set l2 := (wallLines p (sectorWalls p x.rep)).2.pos with hl2d
  have hP1 : ProperLine l1 := ⟨hl1.2.1, hl1.2.2.1, hl1.2.2.2.1, hl1.2.2.2.2⟩
  have hP2 : ProperLine l2 := ⟨hl2.2.1, hl2.2.2.1, hl2.2.2.2.1, hl2.2.2.2.2⟩
  have hZ : Disjoint (range l1) (range l2) := disjoint_iff_inter_eq_empty.2 (h8 hK).1
  have hGe : sectorInterior p (sectorWalls p x.rep) = upSet l1 ∩ downSet l2 := rfl
  have hCe : sectorClosed p (sectorWalls p x.rep) = closure (upSet l1) ∩ closure (downSet l2) := rfl
  obtain ⟨hcU, haD⟩ := gap_sides hP1 hP2 hZ (hGe ▸ hG)
  obtain ⟨-, -, hd1, hcov1, -, -, -, -, hfa⟩ := hP1.sides'
  obtain ⟨-, -, hd2, hcov2, -, -, -, -, hfc⟩ := hP2.sides'
  have h1c : Continuous (regularArms p x.rep u).1.u := hc.1.1.1
  have h2c : Continuous (regularArms p x.rep u).2.u := hc.2.1.1
  have h10 : (regularArms p x.rep u).1.u 0 = u := hc.1.1.2.1 0 le_rfl
  have h20 : (regularArms p x.rep u).2.u 0 = u := hc.2.1.2.1 0 le_rfl
  have hu1 : u ∉ range l1 := fun h => by
    have h' : u ∈ sectorClosed p (sectorWalls p x.rep) := hCe ▸ ⟨(hfa h).1, subset_closure (haD h)⟩
    have h'' := hGe ▸ hms u rfl h'
    have : u ∈ (range l1)ᶜ := hcov1 ▸ Or.inl h''.1
    exact this h
  have hu2 : u ∉ range l2 := fun h => by
    have h' : u ∈ sectorClosed p (sectorWalls p x.rep) := hCe ▸ ⟨subset_closure (hcU h), (hfc h).2⟩
    have h'' := hGe ▸ hms u rfl h'
    have : u ∈ (range l2)ᶜ := hcov2 ▸ Or.inr h''.2
    exact this h
  constructor
  · intro hin
    obtain ⟨-, -, hwall⟩ := hA hin
    obtain ⟨-, -, hroom, -⟩ := push_disk (stripLens p x.rep) hval
    have hu : packed u ∈ ((stripLens p x.rep).chart ∘ exchange) '' half := by
      rw [hroom]
      exact ⟨u, by rw [show points (stripLens p x.rep).dom = sectorInterior p (sectorWalls p x.rep) from hdom]
                   exact hin, rfl⟩
    obtain ⟨y, ⟨z, hz, rfl⟩, hyu⟩ := hu
    obtain ⟨-, hdisk⟩ := hch hin
    obtain ⟨L, R, A, T₁, T₂, -, -, -, -, -, -, -, -, -, -, hL, hR⟩ := hdisk z hz hyu
    obtain ⟨hT1, -, -, hb1, hat1⟩ := hL
    obtain ⟨hT2, -, -, hb2, hat2⟩ := hR
    obtain ⟨σ, hmono, hσt, he⟩ := hwall.1 T₁ hT1 hb1 hat1
    obtain ⟨σ', hmono', hσt', he'⟩ := hwall.2 T₂ hT2 hb2 hat2
    refine ⟨⟨T₁, σ, hmono, hσt, he⟩, ?_⟩
    have r1 := last_of_run hP1 h1c.continuousOn hmono hσt fun t ht => (he t ht).2
    have r2 := last_of_run hP2 h2c.continuousOn hmono' hσt' fun t ht => (he' t ht).2
    have r := im_lt_of_up hP1 (c := l2) (t0 := 0) hP2.cont.continuousOn hP2.hi fun t _ => hcU ⟨t, rfl⟩
    filter_upwards [r1, r2, r] with M e1 e2 h
    change ((regularArms p x.rep u).1.u (lastAt (regularArms p x.rep u).1.u 0 M)).im
      < ((regularArms p x.rep u).2.u (lastAt (regularArms p x.rep u).2.u 0 M)).im
    rw [e1, e2]
    exact h
  · rintro ⟨⟨T, σ, hmono, hσt, he⟩, hup⟩
    have r1 := last_of_run hP1 h1c.continuousOn hmono hσt fun t ht => (he t ht).2
    have h1m : ∀ y ∈ (regularArms p x.rep u).1.u '' Ici 0, y ∉ range l2 := by
      rintro _ ⟨t, ht, rfl⟩
      rcases (mem_Ici.1 ht).eq_or_lt with h | h
      · rw [← h, h10]; exact hu2
      · rintro ⟨s, hs⟩; exact m1 t h s hs
    have h2m : ∀ y ∈ (regularArms p x.rep u).2.u '' Ici 0, y ∉ range l1 := by
      rintro _ ⟨t, ht, rfl⟩
      rcases (mem_Ici.1 ht).eq_or_lt with h | h
      · rw [← h, h20]; exact hu1
      · rintro ⟨s, hs⟩; exact m2 t h s hs
    have hs1 : u ∈ (regularArms p x.rep u).1.u '' Ici 0 := ⟨0, self_mem_Ici, h10⟩
    have hs2 : u ∈ (regularArms p x.rep u).2.u '' Ici 0 := ⟨0, self_mem_Ici, h20⟩
    have hudn : u ∈ downSet l2 := by
      have : u ∈ upSet l2 ∪ downSet l2 := hcov2.symm ▸ hu2
      refine this.resolve_left fun h => ?_
      have hsub := sub_upSet hP2 (isPreconnected_Ici.image _ h1c.continuousOn) h1m hs1 h
      have h3 := hsub (mem_image_of_mem _ (show max T 0 ∈ Ici (0 : ℝ) from mem_Ici.2 (le_max_right _ _)))
      rw [(he _ (le_max_left _ _)).2] at h3
      exact disjoint_left.1 hd2 h3 (haD ⟨_, rfl⟩)
    have : u ∈ upSet l1 ∪ downSet l1 := hcov1.symm ▸ hu1
    refine ⟨this.resolve_right fun h => ?_, hudn⟩
    have hsub := sub_downSet hP1 (isPreconnected_Ici.image _ h2c.continuousOn) h2m hs2 h
    have r := im_lt_of_down hP1 (c := (regularArms p x.rep u).2.u) (t0 := 0) h2c.continuousOn hf
      fun t ht => hsub (mem_image_of_mem _ ht)
    obtain ⟨M, e1, h3, h4⟩ := (r1.and (r.and hup)).exists
    change ((regularArms p x.rep u).1.u (lastAt (regularArms p x.rep u).1.u 0 M)).im
      < ((regularArms p x.rep u).2.u (lastAt (regularArms p x.rep u).2.u 0 M)).im at h4
    rw [e1] at h4
    exact lt_asymm h3 h4

end IGBlueprint.Lib.N46_1
