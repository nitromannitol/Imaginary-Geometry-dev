import IGBlueprint.Lib.N72_0FinWla
import IGBlueprint.Lib.N47_2FinLawGeo

/-!
# Node 72.0: the banks of the rest of a path between two walls: the sides

`walls_side`: near the target the right bank is what the chart `E` takes to the lower wall, the left bank what it takes to the upper wall.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_0Fin.Wls

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N55_1Fin (Bd Wl)
open IGBlueprint.Lib.N57_2Fin (Is rim_of of_rim disk_open)
open IGBlueprint.Lib.N47_2Fin (pre_of_ordered free_dense prec_iff run_mem mem0 mem1 contact_of)
open IGBlueprint.Lib.N72_3Fin.Roo (Hc H_sub closed_Hc)
open IGBlueprint.Lib.N72_3Fin.Lap (cha cha_diff cha_inj cha_mem)
open IGBlueprint.Lib.N29_7Fin (LiftOK)

variable {a c : Passage}

/-- The wall of a side: the right bank is on the lower wall. -/
def wal (s : Side) (a c : Passage) : Passage := match s with
  | .left => c
  | .right => a

theorem line_closed {f : ℝ → ℂ} (hf : ProperLine f) : IsClosed (range f) := by
  rw [← (N48_4Fin.frontier_down hf).1]; exact isClosed_frontier

theorem bd_closed (S : N48_4Fin.Str a c) : IsClosed (Bd a c) :=
  (S.la.sides.2.1.isClosed_compl).inter (S.lc.sides.1.isClosed_compl)

/-- The inner points of the band are in the gap, and the points of the walls are limits of points outside. -/
theorem inner_gap (S : N48_4Fin.Str a c) {O : Set ℂ} (hO : IsOpen O) (h : O ⊆ Bd a c) : O ⊆ a.gapRegion c := by
  intro z hz
  have h1 := h hz
  refine ⟨?_, ?_⟩
  · by_contra h2
    have h3 := N29_5Fin.mem_range_of_notMem S.la h2 h1.1
    rw [← (N48_4Fin.frontier_down S.la).1] at h3
    obtain ⟨w, hw, hw'⟩ := _root_.mem_closure_iff.1 h3.1 O hO hz
    exact (h hw).1 hw'
  · by_contra h2
    have h3 := N29_5Fin.mem_range_of_notMem S.lc h1.2 h2
    rw [← (N48_4Fin.frontier_down S.lc).2] at h3
    obtain ⟨w, hw, hw'⟩ := _root_.mem_closure_iff.1 h3.1 O hO hz
    exact (h hw).2 hw'

/-- A point of one wall in the closure of a lens is a real point of the side of the wall. -/
theorem wall_real (S : N48_4Fin.Str a c) {l : Lens} (hl : l.incident a c) {τ σ : ℝ → ℝ} (hL : LiftOK l) (_ : N29_7Fin.Walls l.liftMap a.pos c.pos τ σ) {p : ℂ}
    (hp : p ∈ closure (points l.dom)) (hwl : p ∈ Wl a c) (hn : p ∉ range a.pos ∩ range c.pos) :
    ∃ x : ℝ, x ≠ 0 ∧ l.liftMap x = p := by
  have h1 : packed p ∈ closure l.room := image_closure_subset_closure_image (OnePoint.continuous_coe.comp N29_5Fin.continuous_pk) ⟨p, hp, rfl⟩
  obtain ⟨h, hh, e⟩ := hl.1.2.2.2.1.surjOn h1
  have hen : ∀ {q : Sph}, q ∈ a.packedLine.trace → q ∈ c.packedLine.trace → packed p ≠ q := by
    rintro _ h2 h3 rfl
    exact hn ⟨N55_1Fin.on_line S.la h2, N55_1Fin.on_line S.lc h3⟩
  have key : ∀ w : ℂ, w ∈ closure H \ {0} → l.chart (pt w) = packed p → l.liftMap w = p := fun w hw e => by
    rw [hL.chart w hw] at e
    exact N55_1Fin.packed_inj e
  have sub : ∀ {b : Passage}, b.packedLine.precedes l.entry l.exit → l.entry ∈ b.packedLine.trace ∧ l.exit ∈ b.packedLine.trace := fun h => ⟨h.1, h.2.1⟩
  have ha := sub hl.2.2.1
  have hc := sub hl.2.2.2.1
  rcases N47_2FinLaw.half_cases hh with rfl | ⟨w, hw, rfl⟩
  · exact absurd e.symm (hen ha.2 hc.2)
  · by_cases h0 : w = 0
    · subst h0
      exact absurd e.symm (hen ha.1 hc.1)
    · have h2 := key w ⟨hw, h0⟩ e
      rcases N29_7Fin.real_cases ⟨hw, h0⟩ with h3 | ⟨x, rfl, hx⟩
      · have h4 : p ∈ a.gapRegion c := by
          rw [← h2]
          obtain ⟨z, -, hz⟩ := hl.2.1
          have := hL.maps h3
          rw [hz] at this
          exact connectedComponentIn_subset _ _ this
        exfalso
        rcases hwl with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact (N29_5Fin.range_notMem_sides S.la t).1 h4.1
        · exact (N29_5Fin.range_notMem_sides S.lc t).2 h4.2
      · exact ⟨x, by rcases hx with h | h; exacts [h.ne', h.ne], h2⟩

/-- **Orientation along the walls of a band.** -/
theorem orient (S : N48_4Fin.Str a c) {Φ : ℂ → ℂ} (hd : DifferentiableOn ℂ Φ H) (hi : InjOn Φ H) (hm : MapsTo Φ H (a.gapRegion c)) {s : Side} {L R : ℝ} {q : ℝ → ℝ}
    (h : ∀ x ∈ Ioo L R, Tendsto Φ (𝓝[H] (x : ℂ)) (𝓝 ((wal s a c).pos (q x))))
    (hn : ∀ x ∈ Ioo L R, (wal s a c).pos (q x) ∉ range a.pos ∩ range c.pos) :
    ∀ x ∈ Ioo L R, ∀ y ∈ Ioo L R, x < y → 0 < s.sign * (q y - q x) := by
  obtain ⟨l, hl, hD⟩ := N40_4Fin.exists_incident S.la S.lc S.h1 S.h2 (hm (show Complex.I ∈ H by show 0 < Complex.I.im; simp))
  obtain ⟨hL, τ, σ, W⟩ := N29_7Fin.exists_walls S.la S.lc hl.1 hl.2.2
  have hmD : MapsTo Φ H (points l.dom) := fun w hw => by
    rw [hD]
    refine (((convex_halfSpace_im_gt 0).isPreconnected.image Φ hd.continuousOn).subset_connectedComponentIn ⟨Complex.I, ?_, rfl⟩ (mapsTo_iff_image_subset.1 hm)) ⟨w, hw, rfl⟩
    show 0 < Complex.I.im; simp
  have hr : ∀ x ∈ Ioo L R, ∃ r : ℝ, r ≠ 0 ∧ l.liftMap r = (wal s a c).pos (q x) := fun x hx => by
    have : (𝓝[H] (x : ℂ)).NeBot := N43_5Fin.Two.neBot x
    refine wall_real S hl hL W (mem_closure_of_tendsto (h x hx) (by filter_upwards [self_mem_nhdsWithin] with w hw using hmD hw)) ?_ (hn x hx)
    cases s; exacts [Or.inr ⟨_, rfl⟩, Or.inl ⟨_, rfl⟩]
  choose! r hr0 hr using hr
  obtain ⟨h1, h2⟩ := N69_1Fin.along_tra (q := r) hl.1 hL hd hi hmD fun x hx => ⟨hr0 x hx, by rw [hr x hx]; exact h x hx⟩
  obtain ⟨P, _, -, -, h3, h4⟩ := N48_2Fin.exists_ivl h1
  have h5 : ∀ x ∈ Ioo L R, P x = r x := fun x hx => by
    have : (𝓝[H] (x : ℂ)).NeBot := N43_5Fin.Two.neBot x
    exact Complex.ofReal_injective (tendsto_nhds_unique ((h4 x hx).1.mono_right nhdsWithin_le_nhds) (h2 x hx))
  intro x hx y hy hxy
  have h6 := h3 hx hy hxy
  rw [h5 x hx, h5 y hy] at h6
  have sg : ∀ x ∈ Ioo L R, 0 < s.sign * r x ∧ (match s with | .left => σ | .right => τ) (r x) = q x := fun x hx => by
    have h7 := hr x hx
    have h8 := hn x hx
    rcases (hr0 x hx).lt_or_gt with g | g
    · rw [W.left _ g] at h7
      cases s
      · exact ⟨by simpa [Side.sign] using g, S.lc.inj h7⟩
      · exact absurd ⟨⟨_, rfl⟩, ⟨_, h7⟩⟩ h8
    · rw [W.right _ g] at h7
      cases s
      · exact absurd ⟨⟨_, h7⟩, ⟨_, rfl⟩⟩ h8
      · exact ⟨by simpa [Side.sign] using g, S.la.inj h7⟩
  obtain ⟨g1, e1⟩ := sg x hx
  obtain ⟨g2, e2⟩ := sg y hy
  rw [← e1, ← e2]
  cases s
  · have := W.la (show r x < 0 by simpa [Side.sign] using g1) (show r y < 0 by simpa [Side.sign] using g2) h6
    simp only [Side.sign]; norm_num; exact this
  · have := W.rm (show 0 < r x by simpa [Side.sign] using g1) (show 0 < r y by simpa [Side.sign] using g2) h6
    simp only [Side.sign]; norm_num; exact this

section
variable {d : InwardLift} {τ : ℝ} {E : ℂ → ℂ} {y : ℝ≥0 → ℂ} {P : Set ℂ} {X : Curve} {κ : ℝ≥0 → ℝ} {Z : BankPair}

/-- **Near the target the rim is what the chart takes to the walls.** -/
theorem rim_iff (hE : Ey d τ E y P) (S : Sl a c d) (h : Crv X y κ) (hlow : ∀ M, ∃ R, ∀ z ∈ Hc, R < z.im → (E z).re < M) (hZ : Is Z X) :
    ∃ B, ∀ z ∈ H, B < z.im → (gp z ∈ Z.rim ↔ E z ∈ Wl a c) := by
  obtain ⟨B, hB⟩ := in_fill hE S h hlow
  refine ⟨B, fun z hz hzB => ?_⟩
  have hc : IsClosed (coverFill X.trace) := hZ.fill ▸ N57_2Fin.band_closed Z
  have hrim : Z.rim = frontier (coverFill X.trace) := by rw [← hZ.fill]; exact (N57_2Fin.rim_eq hZ.ord).symm
  have hcE : ContinuousAt E z := (hE.hol.continuousOn z hz).continuousAt (QuantumZipper.isOpen_H.mem_nhds hz)
  let O₁ : Set ℂ := {w | w ∈ H ∧ B < w.im}
  have hO₁ : IsOpen O₁ := (show IsOpen H from QuantumZipper.isOpen_H).inter (isOpen_lt continuous_const Complex.continuous_im)
  rw [hrim]
  constructor
  · intro hf
    have h1 : E z ∈ Bd a c := by
      by_contra hn
      exact out_fill hE hlow S h hz hn (hc.frontier_subset hf)
    by_contra hn
    have h2 : E z ∈ a.gapRegion c := by
      constructor
      · by_contra h3; exact hn (Or.inl (N29_5Fin.mem_range_of_notMem S.str.la h3 h1.1))
      · by_contra h3; exact hn (Or.inr (N29_5Fin.mem_range_of_notMem S.str.lc h1.2 h3))
    have ho : IsOpen (a.gapRegion c) := S.str.la.sides.1.inter S.str.lc.sides.2.1
    obtain ⟨O, hO, hOo, hzO⟩ := _root_.mem_nhds_iff.1 (hcE.preimage_mem_nhds (ho.mem_nhds h2))
    refine hf.2 (mem_interior.2 ⟨gp '' (O ∩ O₁), ?_, gp_open _ (hOo.inter hO₁), ⟨z, ⟨hzO, hz, hzB⟩, rfl⟩⟩)
    rintro _ ⟨w, ⟨h3, h4⟩, rfl⟩
    have h5 : E w ∈ a.gapRegion c := hO h3
    exact hB w h4.1 h4.2 ⟨fun h6 => Set.disjoint_left.1 S.str.la.sides.2.2.1 h5.1 h6, fun h6 => Set.disjoint_left.1 S.str.lc.sides.2.2.1 h6 h5.2⟩
  · intro hw
    have hb := N55_1Fin.wl_band S.str hw
    refine ⟨subset_closure (hB z hz hzB hb), fun hi => ?_⟩
    have ho : IsOpen (E '' (H ∩ gp ⁻¹' interior (coverFill X.trace))) :=
      ex_open hE ((show IsOpen H from QuantumZipper.isOpen_H).inter (isOpen_interior.preimage gp_cont)) inter_subset_left
    have h1 := inner_gap S.str ho (by
      rintro _ ⟨w, ⟨h2, h3⟩, rfl⟩
      by_contra hn
      exact out_fill hE hlow S h h2 hn (interior_subset h3)) ⟨z, ⟨hz, hi⟩, rfl⟩
    rcases hw with ⟨t, e⟩ | ⟨t, e⟩
    · exact (N29_5Fin.range_notMem_sides S.str.la t).1 (e ▸ h1.1)
    · exact (N29_5Fin.range_notMem_sides S.str.lc t).2 (e ▸ h1.2)

/-- The path visits the points of a wall in the order against the parameter. -/
theorem first_wall (hE : Ey d τ E y P) (S : Sl a c d) (h : Crv X y κ) (s : Side) {z z' : ℂ} (hz : z ∈ H) {q q' : ℝ}
    (e : E z = (wal s a c).pos q) (e' : E z' = (wal s a c).pos q') (hq : q' < q) (hm : gp z' ∈ X.trace) : X.firstTime {gp z} < X.firstTime {gp z'} := by
  have hbk : ∀ x y, x < y → ∀ t, d.L t = (wal s a c).pos x → ∃ s' < t, d.L s' = (wal s a c).pos y := by
    cases s; exacts [S.bkc, S.bka]
  have h1 := N4_1.firstTime_mem X {gp z'}
  have h2 := N47_2Fin.first_run hm
  have h3 : X.firstTime {gp z'} < 1 := h1.2.lt_of_ne fun h3 => by
    rw [h3, h.fin] at h2; exact gp_ne _ h2.symm
  obtain ⟨t', ht'⟩ := h.surj _ ⟨h1.1, h3⟩
  rw [← ht', h.run] at h2
  have h4 := gp_inj h2
  obtain ⟨t, ht, e2⟩ := hbk q' q hq (τ + t') (by rw [← hE.tim, h4, e'])
  have h5 : τ < t := not_le.1 fun h5 => hE.out z hz 0 t h5 (by rw [e, ← e2]; simp [deck])
  have h6 : y (t - τ).toNNReal = z := (hE.inj z hz _ (hE.yH _) (by
    rw [hE.tim, Real.coe_toNNReal _ (by linarith), e, ← e2]; congr 1; ring)).symm
  rw [← ht']
  refine lt_of_le_of_lt ?_ (h.mono (show (t - τ).toNNReal < t' from ?_))
  · refine csInf_le ⟨0, by rintro _ (rfl | h); exacts [zero_le_one, h.1.1]⟩ (Or.inr ⟨⟨(h.mem _).1, (h.mem _).2.le⟩, ?_⟩)
    show X.run _ ∈ ({gp z} : Set Sph)
    rw [h.run, h6]; exact rfl
  · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by linarith)]; linarith

end

end IGBlueprint.Lib.N72_0Fin.Wls
