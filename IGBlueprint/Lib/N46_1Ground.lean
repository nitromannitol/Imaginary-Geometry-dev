import IGBlueprint.OccupiedStrip
import IGBlueprint.S40Gaps
import IGBlueprint.Lib.N40_2RepOrg
import IGBlueprint.Lib.N29_1AlignmentOrbit
import IGBlueprint.Lib.N29_2IndexExtension
import IGBlueprint.Lib.N29_5Projection
import IGBlueprint.Lib.N29_7LensData
import IGBlueprint.Lib.N34_3_RoomTools
import IGBlueprint.Lib.N34_3_Center
import IGBlueprint.Lib.N34_3_LensShift
import IGBlueprint.Lib.PlaneIndex

/-! 46.1: the walls of the field in its own real section `x.rep` differ from the walls of the grounded field by a deck
translation, so the shape of the sector given by 40.4 for the grounded field holds for `x.rep`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N46_1

open IGBlueprint IGBlueprint.Lib

private theorem exp_deck_g (n : ℤ) (z : ℂ) : Complex.exp (deck n z) = Complex.exp z := by
  have : deck n z = z + n * (2 * Real.pi * Complex.I) := by
    simp only [deck, fullTurn]; push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]


/-- Adding a whole number of periods to the field adds the same index to the ray from the origin. -/
theorem originRay_shift {p : Seed} (hp : p.good) (hq : p.q < 4) (θ : ℝ) :
    ∀ᵐ x ∂wpField p.r, ∀ m : ℤ,
      originRay p θ (shift x.rep ((m : ℝ) * p.r)) = (originRay p θ x.rep).addIndex m := by
  have hr := N21_2.seed_r_pos hp
  have hgen : ∀ᵐ x ∂wpField p.r,
      (planeVersion p (reduceField p.r (shift x.rep (θ * p.σ)))).generated := by
    have h0 := N40_2Rep.ae_version_aligned hp hq
    rw [← N29_1.wpField_map_raise hp (θ * p.σ)] at h0
    exact (ae_of_ae_map (N29_1.measurable_modField_raise hr (θ * p.σ)).aemeasurable h0).mono
      fun x hx => hx.1
  obtain ⟨I, -, hI⟩ := N29_2.exists_measurable_alignedIndex hp
  filter_upwards [(N40_2Rep.originRay_spec hp hq θ).2, hgen] with x ha hg m
  set g := shift x.rep (θ * p.σ) with hgdef
  set e := planeVersion p (reduceField p.r g) with hedef
  have e1 : shift (shift x.rep ((m : ℝ) * p.r)) (θ * p.σ) = shift g ((m : ℝ) * p.r) := by
    rw [hgdef, N25_2Pin.shift_shift, N25_2Pin.shift_shift, add_comm]
  have e2 : reduceField p.r (shift g ((m : ℝ) * p.r)) = reduceField p.r g :=
    N34_3.reduceField_shift_int p.r g m
  set j₀ : ℤ := Classical.epsilon fun j => (e.addIndex j).aligned p g with hj
  have h0 : originRay p θ x.rep = e.addIndex j₀ := rfl
  have h0' : originRay p θ (shift x.rep ((m : ℝ) * p.r)) =
      e.addIndex (Classical.epsilon fun j => (e.addIndex j).aligned p (shift g ((m : ℝ) * p.r))) := by
    unfold originRay
    simp only [e1, e2]
    rfl
  have hj₀ : (e.addIndex j₀).aligned p g := h0 ▸ ha
  have h1 := N29_1.aligned_add_int (N24_5Ray.atTip_of_generated hg 0).1 hj₀ m
  have h2 := Classical.epsilon_spec
    (p := fun j => (e.addIndex j).aligned p (shift g ((m : ℝ) * p.r))) ⟨_, h1⟩
  have h3 := (hI e _ hg _ h2).symm.trans (hI e _ hg _ h1)
  rw [h0', h3, h0, PlaneTurn.addIndex_addIndex]

theorem sectorWalls_shift {p : Seed} (hp : p.good) (hq : p.q < 4) :
    ∀ᵐ x ∂wpField p.r, ∀ m : ℤ, sectorWalls p (shift x.rep ((m : ℝ) * p.r)) =
      (Ray.addIndex (sectorWalls p x.rep).1 m, Ray.addIndex (sectorWalls p x.rep).2 m) := by
  filter_upwards [originRay_shift hp hq (π/2), originRay_shift hp hq (3*π/2)] with x h1 h2 m
  unfold sectorWalls lowerWall upperWall
  rw [h1 m, h2 m, PlaneTurn.sequence_addIndex, PlaneTurn.sequence_addIndex]

/-- The shape of the sector does not change under a common deck translation of the walls (`8 ≤ K`, where the walls do
not meet). -/
theorem sectorShape_addIndex {K : ℝ} {p : Seed} (hK : 8 ≤ K) {D : Walls} (n : ℤ) (h : sectorShape K p D) :
    sectorShape K p (Ray.addIndex D.1 n, Ray.addIndex D.2 n) := by
  have hb : wallLines p (Ray.addIndex D.1 n, Ray.addIndex D.2 n) =
      (N29_7.deckBy n (wallLines p D).1, N29_7.deckBy n (wallLines p D).2) := by
    unfold wallLines
    rw [N29_7.sheets_addIndex, N29_7.sheets_addIndex]
  unfold sectorShape at h ⊢
  unfold sectorInterior at h ⊢
  unfold Lens.occupied at h ⊢
  rw [hb]
  dsimp only at h ⊢
  set a := (wallLines p D).1
  set c := (wallLines p D).2
  obtain ⟨hla, hlc, hne, hinj, hlens, h8, -⟩ := h
  have ea : ∀ t, (N29_7.deckBy n a).pos t = deck n (a.pos t) := fun _ => rfl
  have ec : ∀ t, (N29_7.deckBy n c).pos t = deck n (c.pos t) := fun _ => rfl
  have Pa : N34_3.ProperLine a := ⟨hla.2.1, hla.2.2.1, hla.2.2.2.1, hla.2.2.2.2⟩
  have Pc : N34_3.ProperLine c := ⟨hlc.2.1, hlc.2.2.1, hlc.2.2.2.1, hlc.2.2.2.2⟩
  have hZ := (h8 hK).1
  have hd : Disjoint (range a.pos) (range c.pos) := disjoint_iff_inter_eq_empty.2 hZ
  have hgap := N34_3.gap_shift ea ec
  have hexp : ∀ z : ℂ, Complex.exp (N34_3.planeAdd n z) = Complex.exp z := fun z => by
    rw [N34_3.planeAdd_apply]
    exact exp_deck_g n z
  rw [hgap]
  refine ⟨N29_7.line_deckBy n hla, N29_7.line_deckBy n hlc, hne.image _, ?_, ?_, fun _ => ⟨?_, ?_⟩,
    fun h => absurd h (not_lt.2 hK)⟩
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ he
    rw [hexp, hexp] at he
    rw [hinj hz hw he]
  · rintro U ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨l, hocc, hsc, hdom⟩ := hlens _ ⟨w, hw, rfl⟩
    have himg := (N34_3.planeAdd n).image_connectedComponentIn hw
    have hphys : (N34_3.shiftLens n l).physical = l.physical := by
      change Complex.exp '' (N34_3.planeAdd n '' points l.dom) = Complex.exp '' points l.dom
      rw [image_image]
      exact image_congr fun z _ => hexp z
    refine ⟨N34_3.shiftLens n l, ⟨N34_3.shiftLens_incident l a c _ _ n Pa Pc hd ea ec hocc.1,
      N34_3.shiftLens_calibrated a c _ _ n Pa Pc hd ea ec rfl rfl rfl rfl l hocc.1 hocc.2⟩, ?_, ?_⟩
    · have hsc' := hsc
      unfold Lens.scaled at hsc' ⊢
      dsimp only at hsc' ⊢
      rw [hphys]
      obtain ⟨z, hz, hz1, hpr⟩ := hsc'
      refine ⟨z, hz, hz1, ?_⟩
      obtain ⟨v, -, hv⟩ := hocc.1.1.2.1 (show pt z ∈ half from ⟨z, hz, rfl⟩)
      have e : (N34_3.shiftLens n l).project z = l.project z := by
        change Complex.exp (unpack (N34_3.turnHomeo n (l.chart (pt z)))) =
          Complex.exp (unpack (l.chart (pt z)))
        rw [← hv, N34_3.turnHomeo_packed, N34_3.unpack_packed, N34_3.unpack_packed]
        exact exp_deck_g n v
      rw [e, hpr]
    · change N34_3.planeAdd n '' points l.dom = _
      rw [hdom, himg]
  · rw [N34_3.range_shift ea, N34_3.range_shift ec, ← image_inter (N34_3.planeAdd n).injective, hZ,
      image_empty]
  · exact (h8 hK).2.image _ (N34_3.planeAdd n).continuous.continuousOn

/-- The shape of the sector of the field in its own real section. -/
theorem ae_sectorShape_rep (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K)
    (h40 : type_of% @IGBlueprint.n40_4) :
    ∀ᵐ x ∂wpField p.r, sectorShape K p (sectorWalls p x.rep) := by
  have hg : p.good := hp.2.2.1
  have hq := N40_2Rep.sector_q_lt hp
  filter_upwards [(h40 K p ∅ hp countable_empty (by simp)).2.1, sectorWalls_shift hg hq] with x hs hw
  set m := (lowerWall p x.rep).sequence.groundIndex with hm
  have e : sectorWalls p (sectorField p x) =
      (Ray.addIndex (sectorWalls p x.rep).1 m, Ray.addIndex (sectorWalls p x.rep).2 m) := hw m
  have h1 : sectorShape K p (Ray.addIndex (sectorWalls p x.rep).1 m, Ray.addIndex (sectorWalls p x.rep).2 m) :=
    e ▸ hs.1
  have h2 := sectorShape_addIndex hK (-m) h1
  have h0 : ∀ γ : Ray, Ray.addIndex (Ray.addIndex γ m) (-m) = γ := fun γ => by
    rw [N34_3.ray_addIndex_addIndex, add_neg_cancel]
    funext k
    simp [Ray.addIndex, PlaneRay.addIndex]
  dsimp only at h2
  rwa [h0, h0] at h2

end IGBlueprint.Lib.N46_1
