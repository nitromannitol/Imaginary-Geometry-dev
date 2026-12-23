import IGBlueprint.Lib.N46_1Ground
import IGBlueprint.Lib.N46_1SectorChart
import IGBlueprint.Lib.N29_8NameUnique
import IGBlueprint.Lib.N29_8LensTurn
import IGBlueprint.Lib.N21_2FinPull
import IGBlueprint.Lib.N27_1_FromFrame
import IGBlueprint.Lib.N34_3_LensShift
import IGBlueprint.Lib.N34_3_RoomTools
import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N21_2Anchor
import Batteries.Tactic.OpenPrivate

/-! # Node 46.1: the lens field of a sector does not depend on the lens, nor on the grounding

`lens_same`: two calibrated scaled lenses around the same two proper walls have the same chart,
the same turning and the same pulled back field.
`ae_field_sectorField`: the lens field of the grounded sample is that of the raw one. -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N46_1

open IGBlueprint

open private lifts_eq liftMap_diff from IGBlueprint.Lib.N29_8NameUnique
open private exp_deck_g from IGBlueprint.Lib.N46_1Ground

/-- Two incident, calibrated and scaled lenses of one connected gap agree. -/
theorem lens_same {a c : Passage} (ha : N34_3.ProperLine a) (hc : N34_3.ProperLine c)
    (hal : a.line) (hd : Disjoint (range a.pos) (range c.pos))
    (hcon : IsConnected (a.gapRegion c)) (hinj : InjOn Complex.exp (a.gapRegion c))
    {l j : Lens} (hl : l.incident a c) (hj : j.incident a c)
    (hlc : l.agrees a .right) (hjc : j.agrees a .right) (hls : l.scaled) (hjs : j.scaled) :
    EqOn l.chart j.chart (closure half) ∧ EqOn l.liftMap j.liftMap (closure H) ∧
      EqOn l.argument j.argument H := by
  have hdomof : ∀ m : Lens, m.incident a c → points m.dom = a.gapRegion c := by
    intro m hm
    obtain ⟨w, hw, e⟩ := hm.2.1
    rw [e]
    exact (connectedComponentIn_subset _ _).antisymm
      (hcon.isPreconnected.subset_connectedComponentIn hw Subset.rfl)
  have hends : ∀ m : Lens, m.incident a c → m.entry = pt (-1) ∧ m.exit = pt 1 := fun m hm =>
    N34_3.entry_exit ha hc hd hm.1 hm.2.2
  obtain ⟨g, -, hg⟩ := exists_measurable_sectorChart (Ω := Unit) (fun _ => a) (fun _ => c)
    (fun _ => ha) (fun _ => hc) (fun _ => measurable_const) (fun _ => measurable_const)
    (fun _ => hcon) (fun _ => hinj)
    (fun _ => ⟨l, hl.1, hdomof l hl, (hends l hl).1, (hends l hl).2, hls⟩)
  have h1 := hg () l hl.1 (hdomof l hl) (hends l hl).1 (hends l hl).2 hls
  have h2 := hg () j hj.1 (hdomof j hj) (hends j hj).1 (hends j hj).2 hjs
  have hliftH : EqOn l.liftMap j.liftMap H := h1.trans h2.symm
  have hcharts : ∀ m : Lens, m.valid → ∀ z ∈ H, m.chart (pt z) = packed (m.liftMap z) := by
    intro m hm z hz
    obtain ⟨v, -, hv⟩ := hm.2.1 (show pt z ∈ half from ⟨z, hz, rfl⟩)
    have e : m.liftMap z = v := by
      change unpack (m.chart (pt z)) = v
      rw [← hv, N34_3.unpack_packed]
    rw [e, hv]
  have hch : EqOn l.chart j.chart (closure half) := by
    have h0 : EqOn l.chart j.chart half := by
      rintro _ ⟨z, hz, rfl⟩
      change l.chart (pt z) = j.chart (pt z)
      rw [hcharts l hl.1 z hz, hcharts j hj.1 z hz, hliftH hz]
    exact h0.of_subset_closure hl.1.2.2.1 hj.1.2.2.1 subset_closure Subset.rfl
  have hlift : EqOn l.liftMap j.liftMap (closure H) := by
    intro z hz
    have h : pt z ∈ closure half :=
      image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hz)
    change unpack (l.chart (pt z)) = unpack (j.chart (pt z))
    rw [hch h]
  have hM : PairLift (closure H \ {0}) l.liftMap j.turn := by
    refine ⟨hj.1.2.2.2.2.1, fun z hz w hw h => ?_⟩
    rw [hlift hz.1, hlift hw.1]
    exact hj.1.2.2.2.2.2 z hz w hw h
  have hmark : ∀ s : ℝ, ∃ u ∈ Side.ray .right, l.liftMap u = a.pos s := by
    intro s
    have hbank : (a.packedLine.between l.entry l.exit).openTrace = bank l.chart .right :=
      hl.2.2.2.2.1
    rw [(hends l hl).1, (hends l hl).2, ← N34_3.packedLine_start ha, ← N34_3.packedLine_finish ha,
      N34_3.between_ends (N34_3.packedLine_simple ha), N34_3.packedLine_openTrace ha] at hbank
    have hm : packed (a.pos s) ∈ bank l.chart .right := hbank ▸ ⟨_, ⟨s, rfl⟩, rfl⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, e⟩ := hm
    refine ⟨u, hu, ?_⟩
    change unpack (l.chart (realPt u)) = a.pos s
    rw [e, N34_3.unpack_packed]
  obtain ⟨u, hu, eu⟩ := hmark 0
  obtain ⟨v, hv, ev⟩ := hmark 1
  have hreal : ∀ q ∈ Side.ray .right, ((q : ℝ) : ℂ) ∈ closure H \ {0} := by
    intro q hq
    have hq0 : (0 : ℝ) < q := by
      have h : 0 < 1 * q := hq
      simpa using h
    refine ⟨?_, ?_⟩
    · show (q : ℂ) ∈ closure {z : ℂ | 0 < z.im}
      rw [Complex.closure_setOfPred_lt_im]
      simp
    · show (q : ℂ) ≠ 0
      exact_mod_cast hq0.ne'
  have huv : (u : ℂ) ≠ (v : ℂ) := by
    intro h
    rw [h] at eu
    exact zero_ne_one (ha.inj (eu.symm.trans ev))
  have hI : ∀ r, r ∈ a.I := fun r => by
    rw [hal.1]
    exact mem_univ _
  have k1 := hlc 0 (hI 0) 1 (hI 1) zero_lt_one u hu v hv eu ev
  have k2 := hjc 0 (hI 0) 1 (hI 1) zero_lt_one u hu v hv
    (by rw [← hlift (hreal u hu).1]; exact eu) (by rw [← hlift (hreal v hv).1]; exact ev)
  have hturn := lifts_eq hl.1.2.2.2.2 hM (hreal u hu) (hreal v hv) huv (by linarith)
  refine ⟨hch, hlift, fun z hz => ?_⟩
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hHS : H ⊆ closure H \ {0} := by
    intro w hw
    refine ⟨subset_closure hw, fun h => ?_⟩
    have h0 : (0 : ℝ) < w.im := hw
    rw [mem_singleton_iff.1 h] at h0
    simp at h0
  have he : ∀ᶠ w in 𝓝[≠] z, l.turn z w = j.turn z w := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hHo.mem_nhds hz)] with w hw hwH
    exact hturn z (hHS hz) w (hHS hwH) (Ne.symm hw)
  unfold Lens.argument limUnder
  rw [Filter.map_congr he]

/-- The two lenses pull every field back in the same way. -/
theorem field_same {U : Window} {l j : Lens} (h1 : EqOn l.liftMap j.liftMap H)
    (h2 : EqOn l.argument j.argument H) (p : Seed) (θ : ℝ) (h : Fld U) :
    l.field p θ h = j.field p θ h := by
  have hH : points hWin = H := rfl
  unfold Lens.field
  refine N14_1.pullAdd_congrOn (fun z hz => ?_) (fun z hz => ?_) h
  · rw [hH] at hz
    change Complex.exp (l.liftMap z) = Complex.exp (j.liftMap z)
    rw [h1 hz]
  · rw [hH] at hz
    simp only [h1 hz, h2 hz]

/-- Translating the walls by `m` turns and shifting the field by `m` periods leaves the pulled
back field alone. -/
theorem field_shiftLens {p : Seed} (l : Lens) (m : ℤ) (hv : l.valid)
    (hinj : InjOn Complex.exp (points l.dom)) (h : PlaneField) :
    (N34_3.shiftLens m l).field p 0 (shift h ((m : ℝ) * p.r)) = l.field p 0 h := by
  have hH : points hWin = H := rfl
  obtain ⟨hdiff, hlinj, hmaps, -⟩ := liftMap_diff hv
  have hd : DifferentiableOn ℂ l.project (points hWin) := by
    rw [hH]
    exact Complex.differentiable_exp.comp_differentiableOn hdiff
  have hi : InjOn l.project (points hWin) := by
    rw [hH]
    exact hinj.comp hlinj hmaps
  have hU : MapsTo l.project (points hWin) (points (⊤ : Window)) := fun _ _ => mem_univ _
  have hlift : EqOn (N34_3.shiftLens m l).liftMap (fun z => deck m (l.liftMap z)) H := by
    intro z hz
    obtain ⟨v, -, hv'⟩ := hv.2.1 (show pt z ∈ half from ⟨z, hz, rfl⟩)
    change unpack (N34_3.turnHomeo m (l.chart (pt z))) = deck m (unpack (l.chart (pt z)))
    rw [← hv', N34_3.turnHomeo_packed, N34_3.unpack_packed, N34_3.unpack_packed]
  have hproj : EqOn (N34_3.shiftLens m l).project l.project (points hWin) := by
    rw [hH]
    intro z hz
    change Complex.exp ((N34_3.shiftLens m l).liftMap z) = Complex.exp (l.liftMap z)
    rw [hlift hz]
    exact exp_deck_g m _
  have harg : (N34_3.shiftLens m l).argument = l.argument := rfl
  have hg : ContinuousOn (fun z => 0 * p.σ - (p.A + p.σ) * (l.liftMap z).im -
      p.b * (l.liftMap z).re - p.σ * l.argument z) (points hWin) := by
    rw [hH]
    have hl := hdiff.continuousOn
    exact ((continuousOn_const.sub (continuousOn_const.mul
      (Complex.continuous_im.comp_continuousOn hl))).sub
        (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hl))).sub
          (continuousOn_const.mul (N29_8.continuousOn_argument hv))
  have hr : (p.A + p.σ) * fullTurn = p.r := by
    have h2 : fullTurn ≠ 0 := by
      unfold fullTurn
      positivity
    unfold Seed.A
    rw [sub_add_cancel, div_mul_cancel₀ _ h2]
  unfold Lens.field
  rw [N14_1.pullAdd_congrOn (g := l.project) (b := fun z => (0 * p.σ - (p.A + p.σ) *
      (l.liftMap z).im - p.b * (l.liftMap z).re - p.σ * l.argument z) - (m : ℝ) * p.r) hproj
      (fun z hz => ?_),
    N21_2Fin.pullAdd_shift hd hi hU hg ((m : ℝ) * p.r) ((m : ℝ) * p.r) (fun _ _ => rfl) h,
    sub_self]
  · ext φ
    rw [N21_2.shift_apply_window]
    simp
  · rw [hH] at hz
    have e1 : (deck m (l.liftMap z)).im = (l.liftMap z).im + fullTurn * m := by simp [deck]
    have e2 : (deck m (l.liftMap z)).re = (l.liftMap z).re := by simp [deck]
    simp only [hlift hz, harg, e1, e2]
    rw [← hr]
    ring

/-- The lens field of the grounded sample is that of the raw one. -/
theorem ae_field_sectorField (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K)
    (h40 : type_of% @IGBlueprint.n40_4) :
    ∀ᵐ x ∂wpField p.r,
      (occupiedStrip p (sectorWalls p (sectorField p x))).field p 0 (sectorField p x) =
        (occupiedStrip p (sectorWalls p x.rep)).field p 0 x.rep := by
  have hg : p.good := hp.2.2.1
  have hq := N40_2Rep.sector_q_lt hp
  filter_upwards [sectorWalls_shift hg hq, ae_sectorShape_rep K p hK hp h40] with x hw hs
  set m : ℤ := (lowerWall p x.rep).sequence.groundIndex with hm
  have hsf : sectorField p x = shift x.rep ((m : ℝ) * p.r) := rfl
  rw [hsf, hw m]
  set D := sectorWalls p x.rep with hD
  have hs' := sectorShape_addIndex hK m hs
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
      exact exp_deck_g m z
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
      exact exp_deck_g m v
    rw [e, hpr]
  have hcon' : IsConnected (a'.gapRegion c') := (h8' hK).2
  obtain ⟨-, hlift, harg⟩ := lens_same Pa' Pc' hla' hd' hcon' hinj' hjoc.1 hi hjoc.2.1 hcal.1
    h1.2 hsc
  rw [field_same (hlift.mono subset_closure) harg]
  refine field_shiftLens l m hoc.1.1 ?_ x.rep
  obtain ⟨z, hz, e⟩ := hoc.1.2.1
  rw [e]
  exact hinj.mono (connectedComponentIn_subset _ _)

end IGBlueprint.Lib.N46_1
