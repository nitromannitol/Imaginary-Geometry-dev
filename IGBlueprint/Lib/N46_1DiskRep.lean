import IGBlueprint.Lib.N46_1DiskWire
import IGBlueprint.Lib.N46_1LensSame
import IGBlueprint.Lib.N46_1WallPos
import IGBlueprint.Lib.N46_1Fibre

/-!
# 46.1: the disk picture at the point over `u`, for the field itself

`at_walls` gives the property for the grounded field, whose lens is the lens of the field moved by a random
number of whole turns. There are countably many turns, so the picture is taken at all of them at once.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N46_1

open IGBlueprint

private theorem exp_deck_turn (n : ℤ) (z : ℂ) : Complex.exp (deck n z) = Complex.exp z := by
  rw [← N34_3.planeAdd_apply]
  change Complex.exp (z + (fullTurn : ℂ) * n * Complex.I) = _
  have e : (fullTurn : ℂ) * n * Complex.I = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    unfold fullTurn
    push_cast
    ring
  rw [e]
  exact Complex.exp_periodic.int_mul n z

/-- The lens of the grounded field is the lens of the field moved by whole turns. -/
theorem ae_lift_sectorField (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K)
    (h40 : type_of% @IGBlueprint.n40_4) :
    ∀ᵐ x ∂wpField p.r, ∃ m : ℤ,
      (stripLens p (sectorField p x)).valid ∧ (stripLens p x.rep).valid ∧
      EqOn (stripLens p (sectorField p x)).liftMap (fun z => deck m ((stripLens p x.rep).liftMap z)) H ∧
      sectorShape K p (sectorWalls p (sectorField p x)) := by
  have hg : p.good := hp.2.2.1
  have hq := N40_2Rep.sector_q_lt hp
  filter_upwards [sectorWalls_shift hg hq, ae_sectorShape_rep K p hK hp h40] with x hw hs
  set m : ℤ := (lowerWall p x.rep).sequence.groundIndex with hm
  have hsf : sectorField p x = shift x.rep ((m : ℝ) * p.r) := rfl
  refine ⟨m, ?_⟩
  unfold stripLens
  rw [hsf, hw m]
  set D := sectorWalls p x.rep with hD
  have hs' := sectorShape_addIndex hK m hs
  have hshape := hs'
  unfold sectorShape at hs hs'
  unfold sectorInterior at hs hs'
  dsimp only at hs hs'
  have hb : wallLines p (Ray.addIndex D.1 m, Ray.addIndex D.2 m) =
      (N29_7.deckBy m (wallLines p D).1, N29_7.deckBy m (wallLines p D).2) := by
    unfold wallLines
    rw [N29_7.sheets_addIndex, N29_7.sheets_addIndex]
  set a := (wallLines p D).1 with ha
  set c := (wallLines p D).2 with hc
  obtain ⟨hla, hlc, hne, hinj, hlens, h8, -⟩ := hs
  obtain ⟨hla', hlc', -, hinj', hlens', h8', -⟩ := hs'
  rw [hb] at hla' hlc' hinj' hlens' h8'
  dsimp only at hla' hlc' hinj' hlens' h8'
  set a' := N29_7.deckBy m a
  set c' := N29_7.deckBy m c
  have Pa : N34_3.ProperLine a := ⟨hla.2.1, hla.2.2.1, hla.2.2.2.1, hla.2.2.2.2⟩
  have Pc : N34_3.ProperLine c := ⟨hlc.2.1, hlc.2.2.1, hlc.2.2.2.1, hlc.2.2.2.2⟩
  have Pa' : N34_3.ProperLine a' := ⟨hla'.2.1, hla'.2.2.1, hla'.2.2.2.1, hla'.2.2.2.2⟩
  have Pc' : N34_3.ProperLine c' := ⟨hlc'.2.1, hlc'.2.2.1, hlc'.2.2.2.1, hlc'.2.2.2.2⟩
  have hd : Disjoint (range a.pos) (range c.pos) := disjoint_iff_inter_eq_empty.2 (h8 hK).1
  have hd' : Disjoint (range a'.pos) (range c'.pos) := disjoint_iff_inter_eq_empty.2 (h8' hK).1
  have ea : ∀ t, a'.pos t = deck m (a.pos t) := fun _ => rfl
  have ec : ∀ t, c'.pos t = deck m (c.pos t) := fun _ => rfl
  -- the two chosen lenses
  have hch : ∀ d : Walls, (∃ l : Lens, l.occupied p d ∧ l.scaled) →
      (occupiedStrip p d).occupied p d ∧ (occupiedStrip p d).scaled := fun d h =>
    Classical.epsilon_spec (p := fun l : Lens => l.occupied p d ∧ l.scaled) h
  obtain ⟨w, hwG⟩ := hne
  obtain ⟨l₁, ho₁, hs₁, -⟩ := hlens _ ⟨w, hwG, rfl⟩
  have h0 := hch D ⟨l₁, ho₁, hs₁⟩
  have hw' : deck m w ∈ a'.gapRegion c' := by
    rw [N34_3.gap_shift ea ec]
    exact ⟨w, hwG, N34_3.planeAdd_apply m w⟩
  obtain ⟨l₂, ho₂, hs₂, -⟩ := hlens' _ ⟨deck m w, hw', rfl⟩
  have h1 := hch (Ray.addIndex D.1 m, Ray.addIndex D.2 m) ⟨l₂, ho₂, hs₂⟩
  set l := occupiedStrip p D
  set j := occupiedStrip p (Ray.addIndex D.1 m, Ray.addIndex D.2 m)
  have hoc : l.incident a c ∧ l.calibrated a c := h0.1
  have hjoc : j.incident a' c' ∧ j.calibrated a' c' := by
    have h := h1.1
    unfold Lens.occupied at h
    rw [hb] at h
    exact h
  have hi := N34_3.shiftLens_incident l a c a' c' m Pa Pc hd ea ec hoc.1
  have hcal := N34_3.shiftLens_calibrated a c a' c' m Pa Pc hd ea ec rfl rfl rfl rfl l hoc.1 hoc.2
  have hsc : (N34_3.shiftLens m l).scaled := by
    have hexp : ∀ z : ℂ, Complex.exp (N34_3.planeAdd m z) = Complex.exp z := fun z => by
      rw [N34_3.planeAdd_apply]
      exact exp_deck_turn m z
    have hphys : (N34_3.shiftLens m l).physical = l.physical := by
      change Complex.exp '' (N34_3.planeAdd m '' points l.dom) = Complex.exp '' points l.dom
      rw [image_image]
      exact image_congr fun z _ => hexp z
    have h := h0.2
    unfold Lens.scaled at h ⊢
    dsimp only at h ⊢
    rw [hphys]
    obtain ⟨z, hz, hz1, hpr⟩ := h
    refine ⟨z, hz, hz1, ?_⟩
    obtain ⟨v, -, hv⟩ := hoc.1.1.2.1 (show pt z ∈ half from ⟨z, hz, rfl⟩)
    have e : (N34_3.shiftLens m l).project z = l.project z := by
      change Complex.exp (unpack (N34_3.turnHomeo m (l.chart (pt z)))) =
        Complex.exp (unpack (l.chart (pt z)))
      rw [← hv, N34_3.turnHomeo_packed, N34_3.unpack_packed, N34_3.unpack_packed]
      exact exp_deck_turn m v
    rw [e, hpr]
  have hcon' : IsConnected (a'.gapRegion c') := (h8' hK).2
  obtain ⟨-, hlift, -⟩ := lens_same Pa' Pc' hla' hd' hcon' hinj' hjoc.1 hi hjoc.2.1 hcal.1
    h1.2 hsc
  refine ⟨hjoc.1.1, hoc.1.1, fun z hz => ?_, hshape⟩
  rw [hlift (subset_closure hz)]
  obtain ⟨v, -, hv⟩ := hoc.1.1.2.1 (show pt z ∈ half from ⟨z, hz, rfl⟩)
  change unpack (N34_3.turnHomeo m (l.chart (pt z))) = deck m (unpack (l.chart (pt z)))
  rw [← hv, N34_3.turnHomeo_packed, N34_3.unpack_packed, N34_3.unpack_packed]

theorem chart_pt_packed {l : Lens} (hv : l.valid) {w : ℂ} (hw : w ∈ H) :
    l.chart (pt w) = packed (l.liftMap w) := by
  obtain ⟨m, _, em⟩ := hv.2.1 (show pt w ∈ half from ⟨w, hw, rfl⟩)
  have : l.liftMap w = m := by
    show unpack (l.chart (pt w)) = m
    rw [← em, IGBlueprint.Lib.N29_5.unpack_packed]
  rw [this, em]

/-- A property of the disk field that holds at every independent point holds, for the field itself, at the point
of the chart over `u`. -/
theorem at_rep (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) (u : ℂ)
    (h40 : type_of% @IGBlueprint.n40_4)
    (hc2 : Conditional (wpField p.r) (sectorWalls p ∘ sectorField p) (sectorField p)
      (highChordKernel K p))
    (Φ : ℂ → HField → Prop)
    (hΦ : ∀ (g : WPField p.r → HField) (z : WPField p.r → ℂ), Measurable g → Measurable z →
      (wpField p.r).map g = (criticalPair K).field K → IndepFun z g (wpField p.r) →
      ∀ᵐ x ∂wpField p.r, z x ∈ H → Φ (z x) (g x)) :
    ∀ᵐ x ∂wpField p.r, ∃ z0 ∈ H, Φ z0 (sectorDisk K p (sectorWalls p x.rep) x.rep) ∧
      ∀ z ∈ H, ((stripLens p x.rep).chart ∘ exchange) (pt z) = packed u →
        z = z0 ∧ (stripLens p x.rep).liftMap (-z⁻¹) = u := by
  obtain ⟨G, Λ, hGm, hΛ, hΛG, -, hmemx⟩ := exists_wallReader K p hK hp
  have hm : AEMeasurable (sectorWalls p ∘ sectorField p) (wpField p.r) := by
    obtain ⟨κ, hgiv, -⟩ := id hc2
    exact hgiv.1
  have hmem := ae_walls_mem p G hGm hm (hmemx.mono fun x hx => hx _ (Or.inr rfl))
  have hlift := ae_lift_sectorField K p hK hp h40
  have hshape := shape_walls K p hK hp hm (hlift.mono fun x ⟨_, _, _, _, h⟩ => h)
  have hall : ∀ᵐ x ∂wpField p.r, ∀ m : ℤ, ∃ z0 ∈ H,
      Φ z0 (sectorDisk K p (sectorWalls p (sectorField p x)) (sectorField p x)) ∧
      ∀ z ∈ H, ((stripLens p (sectorField p x)).chart ∘ exchange) (pt z) = packed (deck m u) → z = z0 := by
    rw [ae_all_iff]
    intro m
    exact at_walls K hK p hp.2.2.1 (deck m u) G Λ hΛ (fun a ha => (hΛG a ha).2) hmem hshape hc2 Φ hΦ
  filter_upwards [hlift, hall, ae_field_sectorField K p hK hp h40] with x ⟨m, hv', hv, heq, _⟩ hd hf
  have hfield : sectorDisk K p (sectorWalls p (sectorField p x)) (sectorField p x) =
      sectorDisk K p (sectorWalls p x.rep) x.rep := by
    unfold sectorDisk
    rw [hf]
  obtain ⟨z0, hz0H, hΦ0, huniq⟩ := hd m
  refine ⟨z0, hz0H, hfield ▸ hΦ0, fun z hz he => ?_⟩
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hz
    exact lt_irrefl (0 : ℝ) (by simpa [H, QuantumZipper.H] using hz)
  have hzH' : -z⁻¹ ∈ H := by
    change 0 < (-z⁻¹).im
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hz (Complex.normSq_pos.2 hz0)
  have hlu : (stripLens p x.rep).liftMap (-z⁻¹) = u := by
    change (stripLens p x.rep).chart (exchange (pt z)) = packed u at he
    rw [exchange_pt hz0, chart_pt_packed hv hzH'] at he
    exact N34_3.packed_injective he
  refine ⟨huniq z hz ?_, hlu⟩
  change (stripLens p (sectorField p x)).chart (exchange (pt z)) = packed (deck m u)
  rw [exchange_pt hz0, chart_pt_packed hv' hzH', heq hzH']
  exact congrArg (fun w => packed (deck m w)) hlu

/-- The piece `disk_at`. -/
theorem disk_at_rep (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) (u : ℂ)
    (h40 : type_of% @IGBlueprint.n40_4)
    (h434 : type_of% @IGBlueprint.n43_4)
    (h44 : type_of% @IGBlueprint.n44_3)
    (hc2 : Conditional (wpField p.r) (sectorWalls p ∘ sectorField p) (sectorField p)
      (highChordKernel K p)) :
    ∀ᵐ x ∂wpField p.r, stripInside p u x.rep → DiskAt K p u x.rep := by
  haveI : IsProbabilityMeasure (wpField p.r) := (N21_2.wpField_isWP p hp.2.2.1).1
  have h := at_rep K p hK hp u h40 hc2
    (fun z g => (graphPath K (criticalPair K) g).trace = closure half ∧
      ∃ L R, ChartPicture z (graphPath K (criticalPair K) g) L R)
    (fun g z hg hz hlaw hind => disk_at_law K hK h434 h44 (wpField p.r) g z hg hz hlaw hind)
  filter_upwards [h] with x ⟨z0, _, ⟨htr, hpic⟩, huniq⟩ _
  refine ⟨htr, fun z hz he => ?_⟩
  obtain rfl := (huniq z hz he).1
  exact hpic

end IGBlueprint.Lib.N46_1
