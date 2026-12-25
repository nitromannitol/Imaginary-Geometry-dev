import MoT.S28C1A
import MoT.ForCut

/-!
# Piece 28.C1, B: the outer boundary of a curve on one side is unique, and the walls of the library are outer boundaries

`outer_iff`: the components outside `A` on the side `s` are those of the points of `onSide s.ray A.trace`. `isWall_unique` holds for
every curve. `isWall_left`, `isWall_right`: the two walls `L`, `R` of the reflected curve `c.map exchange` give the walls of `c`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal

namespace MoT.S28C1

open MoT.For
open IGBlueprint.Lib.N17_3Fin (onSide right_iff left_iff homeo_comp)
open IGBlueprint.Lib.N5_3Fin (Good)
open IGBlueprint.Lib.N17_1Fin (Front)
open IGBlueprint.Lib.N19_4Fin (Side1 Wal wal_of)

/-- The exchange as a homeomorphism. -/
def exH : Sph ≃ₜ Sph := N16_1Fin.mob_exchange.homeo

theorem exH_apply (z : Sph) : exH z = exchange z := rfl
theorem exH_exH (z : Sph) : exH (exH z) = z := N3_2.exchange_exchange z

theorem exH_image_image (A : Set Sph) : exH '' (exH '' A) = A := by
  rw [image_image]; simp only [exH_exH, image_id']

theorem exH_half : exH '' half = half := by
  refine Subset.antisymm ?_ fun z hz => ⟨exH z, N17_2Raw.mapsTo_exchange_half hz, exH_exH z⟩
  rintro _ ⟨z, hz, rfl⟩; exact N17_2Raw.mapsTo_exchange_half hz

theorem exH_diff (A : Set Sph) : exH '' (half \ A) = half \ exH '' A := by
  rw [image_sdiff exH.injective, exH_half]

theorem ray_right : Side.right.ray = Ioi 0 := by ext x; simp [Side.ray, Side.sign]
theorem ray_left : Side.left.ray = Iio 0 := by ext x; simp [Side.ray, Side.sign]

/-! ### The two sides under the exchange -/

theorem side_ex {s : Side} {A : Set Sph} {q : Sph} (h : q ∈ onSide s.ray A) : exH q ∈ onSide s.opp.ray (exH '' A) := by
  obtain ⟨h1, x, h2, h3, h4⟩ := h
  have hx : x ≠ 0 := fun e => by simp [Side.ray, e] at h2
  have e : exH (realPt x) = realPt (-x⁻¹) := N6_5.exchange_realPt hx
  refine ⟨exH_diff A ▸ mem_image_of_mem _ h1, -x⁻¹, ?_, ?_, ?_⟩
  · cases s
    · rw [ray_left] at h2; show _ ∈ Side.right.ray; rw [ray_right]
      have h2' : x < 0 := h2
      exact mem_Ioi.2 (neg_pos.2 (inv_lt_zero.2 h2'))
    · rw [ray_right] at h2; show _ ∈ Side.left.ray; rw [ray_left]
      have h2' : 0 < x := h2
      exact mem_Iio.2 (neg_lt_zero.2 (inv_pos.2 h2'))
  · rw [← e]; exact fun h => h3 (exH.injective.mem_set_image.1 h)
  · rw [← exH_diff, ← homeo_comp exH h1, ← exH.image_closure, ← e]; exact mem_image_of_mem _ h4

theorem opp_opp (s : Side) : s.opp.opp = s := by cases s <;> rfl

theorem side_ex_iff (s : Side) (A : Set Sph) : onSide s.ray (exH '' A) = exH '' onSide s.opp.ray A := by
  refine Subset.antisymm (fun q hq => ?_) ?_
  · have h := side_ex hq
    rw [exH_image_image] at h
    exact ⟨_, h, exH_exH q⟩
  · rintro _ ⟨q, hq, rfl⟩
    have h := side_ex hq
    rwa [opp_opp] at h

/-! ### Outer components -/

theorem side_comp {J : Set ℝ} {A : Set Sph} {q r : Sph} (h : q ∈ onSide J A) (hr : r ∈ connectedComponentIn (half \ A) q) :
    r ∈ onSide J A := by
  obtain ⟨-, x, h2, h3, h4⟩ := h
  exact ⟨connectedComponentIn_subset _ _ hr, x, h2, h3, connectedComponentIn_eq hr ▸ h4⟩

/-- Near a real point off the closed set `A` the half-plane lies in one component. -/
theorem near_real {A : Set Sph} (hA : IsClosed A) {x : ℝ} (hx : realPt x ∉ A) : ∃ δ > 0, ∀ q ∈ half \ A,
    realPt x ∈ closure (connectedComponentIn (half \ A) q) → pt '' (Metric.ball (x : ℂ) δ ∩ QuantumZipper.H) ⊆
      connectedComponentIn (half \ A) q := by
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (hA.isOpen_compl.preimage OnePoint.continuous_coe) (x : ℂ) hx
  refine ⟨δ, hδ, fun q hq hc => ?_⟩
  have h1 : IsPreconnected (pt '' (Metric.ball (x : ℂ) δ ∩ QuantumZipper.H)) :=
    (InteractingSLE.HalfPlaneSep.isPreconnected_ball_inter_H (x : ℂ) δ).image _ OnePoint.continuous_coe.continuousOn
  have h2 : pt '' (Metric.ball (x : ℂ) δ ∩ QuantumZipper.H) ⊆ half \ A := by
    rintro _ ⟨z, hz, rfl⟩; exact ⟨⟨z, hz.2, rfl⟩, hb hz.1⟩
  obtain ⟨r, ⟨z, hz, rfl⟩, hr⟩ := mem_closure_iff.1 hc _ (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball)
    ⟨(x : ℂ), Metric.mem_ball_self hδ, rfl⟩
  obtain ⟨w, hw, e⟩ := (connectedComponentIn_subset _ _ hr).1
  have hzH : z ∈ QuantumZipper.H := OnePoint.coe_injective e ▸ hw
  rw [connectedComponentIn_eq hr]
  exact h1.subset_connectedComponentIn ⟨z, ⟨hz, hzH⟩, rfl⟩ h2

theorem outer_iff {A : Curve} {s : Side} {U : Region} :
    Outer A s U ↔ ∃ q ∈ onSide s.ray A.trace, U = connectedComponentIn (half \ A.trace) q := by
  have hA : IsClosed A.trace := N9_8.isClosed_trace A
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, x, y, hxy, h1, h2⟩
    obtain ⟨z, hz⟩ := nonempty_Ioo.2 hxy
    have h3 := h2 (mem_image_of_mem _ hz)
    exact ⟨q, ⟨hq, z, h1 hz, h3.2, frontier_subset_closure h3.1⟩, rfl⟩
  · rintro ⟨q, ⟨hq, x, hx, hxA, hc⟩, rfl⟩
    refine ⟨⟨q, hq, rfl⟩, ?_⟩
    obtain ⟨δ, hδ, hb⟩ := near_real hA hxA
    obtain ⟨δ', hδ', hb'⟩ := Metric.isOpen_iff.1 (hA.isOpen_compl.preimage OnePoint.continuous_coe) (x : ℂ) hxA
    have ho : IsOpen s.ray := by cases s <;> simp only [ray_left, ray_right, isOpen_Iio, isOpen_Ioi]
    obtain ⟨δ'', hδ'', hb''⟩ := Metric.isOpen_iff.1 ho x hx
    set m := min δ (min δ' δ'')
    have hm : 0 < m := lt_min hδ (lt_min hδ' hδ'')
    have hd : ∀ y ∈ Ioo (x - m) (x + m), dist y x < m := fun y hy => by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
    refine ⟨x - m, x + m, by linarith, fun y hy => hb'' ((hd y hy).trans_le ((min_le_right _ _).trans (min_le_right _ _))), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hdc : (y : ℂ) ∈ Metric.ball (x : ℂ) m := by
      rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real]; exact hd y hy
    refine ⟨⟨?_, fun h => ?_⟩, hb' (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hdc)⟩
    · refine closure_mono (hb q hq hc) ?_
      refine image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ ?_)
      obtain ⟨r, hr, hr'⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball (y : ℂ) hdc
      refine closure_mono (inter_subset_inter_left _ (hr'.trans (Metric.ball_subset_ball (min_le_left _ _)))) ?_
      exact InteractingSLE.Sec5.Prop411Q.ofReal_mem_closure_ball_inter_H y hr
    · obtain ⟨w, hw, e⟩ := (connectedComponentIn_subset _ _ (interior_subset h)).1
      have : w = y := OnePoint.coe_injective e
      rw [this] at hw; exact lt_irrefl (0 : ℝ) (show (0 : ℝ) < ((y : ℂ)).im from hw)

theorem side_of_outer (A : Curve) (s : Side) : onSide s.ray A.trace = {q | ∃ U, Outer A s U ∧ q ∈ U} := by
  ext q
  constructor
  · exact fun h => ⟨_, outer_iff.2 ⟨q, h, rfl⟩, mem_connectedComponentIn h.1⟩
  · rintro ⟨U, hU, hq⟩
    obtain ⟨r, hr, rfl⟩ := outer_iff.1 hU
    exact side_comp hr hq

theorem outer_of_side {A B : Curve} {s : Side} (h : onSide s.ray A.trace = onSide s.ray B.trace) (U : Region) :
    Outer A s U ↔ Outer B s U := by
  have key : ∀ {A B : Curve}, onSide s.ray A.trace = onSide s.ray B.trace → ∀ q ∈ onSide s.ray A.trace,
      connectedComponentIn (half \ A.trace) q ⊆ connectedComponentIn (half \ B.trace) q := fun {A B} h q hq =>
    isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hq.1) fun r hr =>
      (h ▸ side_comp hq hr : r ∈ onSide s.ray B.trace).1
  rw [outer_iff, outer_iff]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, h ▸ hq, (key h q hq).antisymm (key h.symm q (h ▸ hq))⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, h ▸ hq, (key h.symm q hq).antisymm (key h q (h ▸ hq))⟩

/-! ### Uniqueness -/

theorem good_of_side {w W : Curve} (hw : Good w) (hW : Good W) {s : Side} (h : onSide s.ray w.trace = onSide s.ray W.trace) :
    w = W := by
  obtain ⟨γ, hγ, h0, e⟩ := N47_2Fin.Wal.exists_proper hw.1 hw.2
  obtain ⟨Γ, hΓ, h0', e'⟩ := N47_2Fin.Wal.exists_proper hW.1 hW.2
  have f : w.finiteTrace = range γ := by rw [← e]; exact N15_1.chordOf_finiteTrace hγ
  have f' : W.finiteTrace = range Γ := by rw [← e']; exact N15_1.chordOf_finiteTrace hΓ
  refine N17_1Fin.chord_ext hw.1 hW.1 hw.2 hW.2 ?_
  cases s
  · rw [ray_left] at h
    have h1 : InteractingSLE.leftSideOf (range γ) = InteractingSLE.leftSideOf (range Γ) := by
      rw [← f, ← f']; ext z
      exact left_iff.trans ((Set.ext_iff.1 h _).trans left_iff.symm)
    rw [f, f']
    exact (range_sub_left hγ h0 hΓ h0' h1).antisymm (range_sub_left hΓ h0' hγ h0 h1.symm)
  · rw [ray_right] at h
    have h1 : InteractingSLE.rightSideOf (range γ) = InteractingSLE.rightSideOf (range Γ) := by
      rw [← f, ← f']; ext z
      exact right_iff.trans ((Set.ext_iff.1 h _).trans right_iff.symm)
    rw [f, f']
    exact (range_sub_right hγ h0 hΓ h0' h1).antisymm (range_sub_right hΓ h0' hγ h0 h1.symm)

/-- **The outer boundary of a curve on one side is unique.** -/
theorem isWall_unique {c w W : Curve} {s : Side} (h : IsWall c s w) (h' : IsWall c s W) : w = W := by
  refine good_of_side (s := s) ⟨h.2.1, h.1⟩ ⟨h'.2.1, h'.1⟩ ?_
  rw [side_of_outer, side_of_outer]
  simp only [h.2.2.2, h'.2.2.2]

theorem wall_eq {c w : Curve} {s : Side} (h : IsWall c s w) : wall c s = w :=
  isWall_unique (Classical.epsilon_spec (p := IsWall c s) ⟨w, h⟩) h

/-! ### The walls of the library -/

theorem trace_ex (c : Curve) : (c.map exchange).trace = exH '' c.trace :=
  N6_3Fin.map_trace_of N17_2Rev.continuous_exchange c

theorem isWall_of {c W : Curve} {s : Side} (hW : Good W) (hsub : W.trace ⊆ (c.map exchange).trace)
    (h : onSide s.opp.ray (c.map exchange).trace = onSide s.opp.ray W.trace) : IsWall c s (changeEnds W) := by
  have hg := N6_5Fin.good_changeEnds hW
  have e : (changeEnds W).trace = exH '' W.trace := N6_6Pocket.trace_changeEnds W
  refine ⟨hg.2, hg.1, ?_, outer_of_side ?_⟩
  · rw [e]; refine Subset.trans ?_ subset_union_left
    have h1 := image_mono (f := exH) hsub
    rwa [trace_ex, exH_image_image] at h1
  · rw [e, side_ex_iff, ← h, trace_ex, ← opp_opp s, side_ex_iff, opp_opp, exH_image_image]

variable {L R c : Curve}

theorem isWall_left (h : Front L R (c.map exchange)) : IsWall c .left (changeEnds R) := by
  refine isWall_of (wal_of h).right.good (wal_of h).right.sub ?_
  ext q
  show q ∈ onSide Side.right.ray _ ↔ q ∈ onSide Side.right.ray _
  rw [ray_right]
  by_cases hq : q ∈ half
  · obtain ⟨z, -, rfl⟩ := hq
    exact right_iff.symm.trans ((Set.ext_iff.1 h.sideR z).trans right_iff)
  · exact iff_of_false (fun h => hq h.1.1) fun h => hq h.1.1

theorem isWall_right (h : Front L R (c.map exchange)) : IsWall c .right (changeEnds L) := by
  refine isWall_of (wal_of h).left.good (wal_of h).left.sub ?_
  ext q
  show q ∈ onSide Side.left.ray _ ↔ q ∈ onSide Side.left.ray _
  rw [ray_left]
  by_cases hq : q ∈ half
  · obtain ⟨z, -, rfl⟩ := hq
    exact left_iff.symm.trans ((Set.ext_iff.1 h.sideL z).trans left_iff)
  · exact iff_of_false (fun h => hq h.1.1) fun h => hq h.1.1

theorem wall_left (h : Front L R (c.map exchange)) : wall c .left = changeEnds R := wall_eq (isWall_left h)
theorem wall_right (h : Front L R (c.map exchange)) : wall c .right = changeEnds L := wall_eq (isWall_right h)

end MoT.S28C1
