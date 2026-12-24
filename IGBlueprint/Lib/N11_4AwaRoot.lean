import IGBlueprint.Lib.N11_4AwaPth
import IGBlueprint.Lib.N11_4AwaSet
import IGBlueprint.Lib.N11_4RrdTub

/-!
# Node 11.4, the arrival: `SeatStepR` (B1) and `SeatStepW` (B2)

`redraw`: `P` is `hold J` (`N11_4RflSet`), `Z` holds the central arcs of the shields. `walk s`, in the twin: `P` is `wP J`, `Z` holds
`wZ J` (`N11_4WlkFlkSet`), the central arcs of the middle. In both cases the neighbourhood of `touch_set` is added to `Z`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint
namespace Lib.N11_4Awa

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Rdg IGBlueprint.Lib.N11_4Rfl
  IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Arw IGBlueprint.Lib.N11_3Fin
open IGBlueprint.Lib.N11_4Wlk (Fit twin twin_fit fit_of_ok twin_value twin_shift wF wF_shift flk_wF wM wP wZ mcore moved_mem)

local notation "I" => unitInterval

variable {J : Junction} {s : Side} {x : ArrChord} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ}

theorem PathOn.mono {M Z Z' : Set Sph} {t : Side} (h : Z ⊆ Z') (p : PathOn J M Z x t) : PathOn J M Z' x t := by
  obtain ⟨F, σ, τ, B, hr⟩ := p
  exact ⟨F, σ, τ, { B with core := fun u hu hn => h (B.core u hu hn) }, hr⟩

theorem closure_shift {q : Sph} {d : ℝ} (h : shiftH J q ∈ closure (J.e.near d)) : q ∈ closure (J.e.near (d - lag J)) := by
  have h1 : q ∈ shiftH J ⁻¹' closure (J.e.near d) := h
  rw [(shiftH J).preimage_closure] at h1
  exact closure_mono (fun p hp => (shift_near J p d).1 hp) h1

/-! ### The shape `redraw` -/

/-- The central arcs of the shields, in the coordinates of the box. -/
def cores (J : Junction) : Set Sph :=
  ⋃ t ∈ {t | J.e.wallValue (J.p.wall t) ≠ 0}, shiftH J '' {q | ∃ y ∈ J.edgeK J.h t, q ∈ y.trace}

theorem cores_closed (hJ : J.OK) : IsClosed (cores J) := by
  have : Finite Side := Finite.of_injective (fun s : Side => match s with | .left => true | .right => false)
    (by intro a b; cases a <;> cases b <;> simp)
  exact (toFinite {t | J.e.wallValue (J.p.wall t) ≠ 0}).isClosed_biUnion fun t ht =>
    (shiftH J).isClosedMap _ (isClosed_traces (hJ.central.edgeCompact J.h t ht).1)

theorem cores_hull (hJ : J.OK) (hU : ∃ c, Uses (J.box .redraw).X J.e c) : Disjoint (cores J) (hullA J) := by
  have hL := hJ.pos
  obtain ⟨l0, l1⟩ := lag_mem hJ
  obtain ⟨c, hc⟩ := hU
  obtain ⟨u, -, hu, -⟩ := hJ.central.midArc J.i c hc
  refine disjoint_left.2 fun p hp h => ?_
  obtain ⟨t, ht, q, ⟨y, hy, hq⟩, rfl⟩ := mem_iUnion₂.1 hp
  have mx := hJ.central.mixed J.i J.h J.j J.a J.b hJ.fits t ht _ hu y hy
  rcases hull_split (fit_of_ok hJ) h with ⟨k, hk, h⟩ | h | h
  · refine disjoint_left.1 (mx.2.2.1 k (Nat.zero_le _) hk) ?_ hq
    have h2 := image_closure_subset_closure_image (N17_2Rev.continuous_dilation (Real.exp_pos
      (J.e.sign * ((J.a : ℝ) * J.L - ((max J.a J.b : ℕ) : ℝ) * J.L)))) (mem_image_of_mem _ h)
    rwa [back_shift] at h2
  · exact disjoint_left.1 ((hJ.central.edgeCompact J.h t ht).2 y hy).2.2.2.1.1 hq
      (closure_mono (near_mono (by linarith)) (closure_shift h))
  · exact disjoint_left.1 mx.2.2.2.2.2 hq ⟨_, h, back_shift J q⟩

theorem redraw_wall (ok : x.OK J .redraw r N₀ B₀) {t : Side} (h : J.e.wallValue (J.p.wall t) = 0) :
    flk J (dep x) t ∩ J.e.near (-(20 * J.L)) ⊆ closure t.physicalRay := by
  have h0 := ok.flanks t
  rw [show J.flank .redraw t = none by simp [Junction.flank, h]] at h0
  exact N11_4Wlk.wall_flk (x := dep x) h0

/-- The flank in the coordinates of its label; up to the time `σ` it follows the tube backwards. -/
theorem redraw_own (hJ : J.OK) (ok : x.OK J .redraw r N₀ B₀) {t : Side} (h : J.e.wallValue (J.p.wall t) ≠ 0) :
    (x.c t).Simple ∧ ∃ σ T, FlankPath (J.A.edge J.h t) J.e J.L (J.edgeK J.h t) (fp J (dep x) t) σ T ∧ 0 < σ ∧ σ < 1 ∧
      (J.A.edge J.h t).broad.follows (seg (fp J (dep x) t) σ 0) := by
  have h0 := ok.flanks t
  rw [show J.flank .redraw t = some (J.edgePiece t) by simp [Junction.flank, h]] at h0
  obtain ⟨⟨u1, u2, u3⟩, h2⟩ := h0
  have e1 := N11_4ProtectedStroke.zoom_cancel_neg J.e (x.D + (J.edgePiece t).off) (x.c t)
  have u1' : halfChord (x.c t) := e1 ▸ N6_5.halfChord_map_dilation u1 (Real.exp_pos _)
  have u2' : (x.c t).Simple := e1 ▸ N11_4ProtectedStroke.simple_zoom J.e _ u2
  have hB := hJ.models.edgeBox J.h t h
  exact ⟨u2', R11w.Rrd.tube_path hJ.pos (hB.box ▸ hB.valid.1) (hJ.models.edgeThrough J.h t h)
      (fun y hy => ((hJ.central.edgeCompact J.h t h).2 y hy).2.2.2.1) u1' u2' u3 h2⟩

theorem redraw_box (hJ : J.OK) {t : Side} (h : J.e.wallValue (J.p.wall t) ≠ 0) {σ T : ℝ}
    (P : FlankPath (J.A.edge J.h t) J.e J.L (J.edgeK J.h t) (fp J (dep x) t) σ T) :
    BoxPath J (N11_4Rfl.hold J) (cores J) (fun u => shiftH J (fp J (dep x) t u)) σ := by
  have hL := hJ.pos
  obtain ⟨l0, l1⟩ := lag_mem hJ
  have hsI : σ ∈ I := ⟨P.s_mem.1, P.s_mem.2.trans P.t_mem.2⟩
  have near15 : ∀ q, shiftH J q ∈ J.e.near (-(14 * J.L)) → q ∈ J.e.near (-(15 * J.L)) := fun q hq =>
    near_mono (by linarith) ((shift_near J _ _).1 hq)
  refine ⟨(shiftH J).continuous.comp_continuousOn P.cont,
    fun u hu v hv e => P.inj hu hv ((shiftH J).injective e), fun u hu => shift_closure (P.half u hu), ?_, hsI, fun u hu => ?_,
    fun u hu hn => ?_, fun u hu hn => ?_, fun u hu v hv huv k k' => ?_⟩
  · show shiftH J (fp J (dep x) t 0) = _
    rw [P.start, shift_end]
  · exact (shift_near J _ _).2 (near_mono (by linarith) (P.near u hu))
  · exact Or.inr (mem_biUnion (show t ∈ used J from ⟨h, _, P.arc⟩)
      (mem_image_of_mem _ (path_reach (hJ.models.edgeThrough J.h t h) P hu (near15 _ hn))))
  · have huT : u ≤ T := by
      by_contra k
      exact P.far u ⟨(not_le.1 k).le, hu.2⟩ (near15 _ hn)
    exact mem_biUnion (show t ∈ {t | J.e.wallValue (J.p.wall t) ≠ 0} from h) (mem_image_of_mem _
      ⟨_, P.arc, (seg_mem P.cont hsI P.t_mem P.s_mem.2).2 ⟨u, ⟨hu.1, huT⟩, rfl⟩⟩)
  · refine P.late u hu v hv huv (fun h' => k ?_) (near_mono (by linarith) ((shift_near J _ _).1 k'))
    exact (shift_near J _ _).2 (near_mono (by linarith) h')

theorem redraw_path (hJ : J.OK) (ok : x.OK J .redraw r N₀ B₀) {t : Side} (h : J.e.wallValue (J.p.wall t) ≠ 0) :
    (x.c t).Simple ∧ PathOn J (N11_4Rfl.hold J) (cores J) x t := by
  have hL := hJ.pos
  obtain ⟨l0, l1⟩ := lag_mem hJ
  obtain ⟨hs, σ, T, P, -⟩ := redraw_own hJ ok h
  obtain ⟨τ, hτ, hb, hl⟩ := bar_eq J (dep x) t
  have hτn : fp J (dep x) t τ ∉ J.e.near (-(20 * J.L)) := by
    rcases hτ.2.eq_or_lt with k | k
    · rw [k, P.fin]; exact other_not_near _ _
    · exact hl k
  refine ⟨hs, fun u => shiftH J (fp J (dep x) t u), σ, τ, redraw_box hJ h P, ?_, hτ, ?_, ?_⟩
  · rw [flk_eq, image_image]
  · exact hb.trans (image_image _ _ _)
  · exact fun k => hτn (near_mono (by linarith) ((shift_near J _ _).1 k))

/-- B1, with `Z` off a given closed set `V`. -/
theorem seatR (hJ : J.OK) (hU : ∃ c, Uses (J.box .redraw).X J.e c) {V : Set Sph} (hV : IsClosed V) (h1 : Disjoint V (cores J))
    (h2 : Disjoint (contact J) V) : ∃ P Z : Set Sph, cores J ⊆ Z ∧ Disjoint V Z ∧ SeatA J P Z ∧
      ∀ (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) (x : ArrChord), x.OK J .redraw r N₀ B₀ → FlanksA J P Z x := by
  have hF := fit_of_ok hJ
  have hA := arcs_of_ok hJ
  have hbox : Disjoint (N11_4Rfl.hold J) (J.A.mid J.i).B.area := (hJ.models.midBox J.i).box ▸ hold_box hJ hU
  obtain ⟨Z, hZ, S, hVZ⟩ := seat_of hF hA (isClosed_hold hJ) subset_union_left hbox
    (fun c hc p hp => absurd hp.1 (disjoint_left.1 (hold_mid hJ c hc) hp.2)) (cores_closed hJ) (cores_hull hJ hU) hV h1 h2
  refine ⟨N11_4Rfl.hold J, Z, hZ, hVZ, S, fun r N₀ B₀ x ok => ?_⟩
  exact flanksA_of hF hA (chdA_of_ok ok) (hold_mid hJ) subset_union_left Subset.rfl (fun t ht => redraw_wall ok ht)
    (fun t ht => (redraw_path hJ ok ht).1) fun t ht => (redraw_path hJ ok ht).2.mono hZ

/-- **B1.** -/
theorem seatStepR : SeatStepR := by
  intro J hJ hU
  obtain ⟨P, Z, -, -, S, h⟩ := seatR hJ hU isClosed_empty (empty_disjoint _) (disjoint_empty _)
  exact ⟨P, Z, S, h⟩

/-! ### The shape `walk s` -/

/-- What the middle can cover misses the central arcs of the shield (from `N11_4Wlk.walk_way`). -/
theorem wM_edge (hJ : J.OK) (hs : J.allows (.walk s)) : ∀ y ∈ J.edgeK J.h s, Disjoint (wM J) y.trace := by
  intro y hy
  have hL := hJ.pos
  obtain ⟨l0, l1⟩ := lag_mem hJ
  have k5 := ((hJ.central.edgeCompact J.h s hs).2 y hy).2.2.2.1
  rw [disjoint_left]
  rintro q ⟨⟨x, hx⟩, h⟩ hq
  have mx := hJ.central.mixed J.i J.h J.j J.a J.b hJ.fits s hs
  rcases h with (h | h) | ⟨⟨x', hx', h⟩, hn⟩
  · obtain ⟨k, hk, h⟩ := mem_iUnion₂.1 h
    refine disjoint_left.1 ((mx x hx y hy).2.2.1 k (Nat.zero_le _) hk) ?_ hq
    have h2 := image_closure_subset_closure_image (N17_2Rev.continuous_dilation (Real.exp_pos
      (J.e.sign * ((J.a : ℝ) * J.L - ((max J.a J.b : ℕ) : ℝ) * J.L)))) (mem_image_of_mem _ h)
    rwa [back_shift] at h2
  · exact disjoint_left.1 k5.1 hq (closure_mono (near_mono (by linarith)) (closure_shift h))
  · have hh := ((hJ.central.midCompact J.i).2 x' hx').2.1
    obtain ⟨w, w0, w1, rfl⟩ := N14_1FinTrc.half_log.1 ((shift_half J q).1 (hh h))
    have hq1 : logPoint w ∈ J.e.near (-(20 * J.L)) := near_mono
      (show -(20 * J.L) ≤ -(16 * J.L) - lag J by linarith)
      ((shift_near J _ _).1 (closure_near_sub (by linarith) hn))
    have hre : |w.re| ≤ 20 * J.L := re_bound (b := 5 * J.L) (by linarith) hq1
      fun k => disjoint_left.1 k5.1 hq (subset_closure k)
    have := (mx x' hx' y hy).1 w ⟨⟨⟨w0.le, w1.le⟩, moved_mem J x' h⟩, hre⟩ w ⟨⟨⟨w0.le, w1.le⟩, hq⟩, hre⟩
    rw [sub_self, norm_zero] at this
    exact absurd this (not_le.2 hJ.central.pos)

theorem walk_wall (ok : x.OK J (.walk s) r N₀ B₀) :
    flk (twin J s) (dep (twinArr J x)) s ∩ J.e.near (-(20 * J.L)) ⊆ closure s.physicalRay := by
  refine N11_4Wlk.wall_flk (J := twin J s) (x := dep (twinArr J x)) ?_
  have h0 := ok.flanks s
  rw [show J.flank (.walk s) s = none by simp [Junction.flank]] at h0
  have e : (dep (twinArr J x)).height (twin J s) .redraw = x.height J (.walk s) := twin_height J s x
  rw [e]
  exact h0

/-- The flank with the middle label in the coordinates of the middle; up to the time `σ` it follows the tube backwards. -/
theorem walk_own (hJ : J.OK) (ok : x.OK J (.walk s) r N₀ B₀) : (x.c s.opp).Simple ∧ ∃ σ T,
    FlankPath (J.A.mid J.i) J.e J.L (J.midK J.i) (fun u => shiftH J (wF J s (dep x) u)) σ T ∧ 0 < σ ∧ σ < 1 ∧
      (J.A.mid J.i).broad.follows (seg (fun u => shiftH J (wF J s (dep x) u)) σ 0) := by
  have h0 := ok.flanks s.opp
  rw [show J.flank (.walk s) s.opp = some J.midPiece by cases s <;> simp [Junction.flank, Side.opp]] at h0
  obtain ⟨⟨u1, u2, u3⟩, h2⟩ := h0
  have e1 := N11_4ProtectedStroke.zoom_cancel_neg J.e (x.D + J.midPiece.off) (x.c s.opp)
  have u1' : halfChord (x.c s.opp) := e1 ▸ N6_5.halfChord_map_dilation u1 (Real.exp_pos _)
  have u2' : (x.c s.opp).Simple := e1 ▸ N11_4ProtectedStroke.simple_zoom J.e _ u2
  have hB := hJ.models.midBox J.i
  rw [wF_shift]
  exact ⟨u2', R11w.Rrd.tube_path hJ.pos (hB.box ▸ hB.valid.1) (hJ.models.midThrough J.i).1
    (fun y hy => ((hJ.central.midCompact J.i).2 y hy).2.2.2.2.1) u1' u2' u3 h2⟩

theorem walk_box (hJ : J.OK) {σ T : ℝ}
    (P : FlankPath (J.A.mid J.i) J.e J.L (J.midK J.i) (fun u => shiftH J (wF J s (dep x) u)) σ T) :
    BoxPath (twin J s) (wM J) (wZ J) (wF J s (dep x)) σ := by
  have hL := hJ.pos
  obtain ⟨l0, l1⟩ := lag_mem hJ
  set F := wF J s (dep x) with hFd
  have hsI : σ ∈ I := ⟨P.s_mem.1, P.s_mem.2.trans P.t_mem.2⟩
  have hne : (J.midK J.i).Nonempty := ⟨_, P.arc⟩
  have near15 : ∀ q, q ∈ J.e.near (-(14 * J.L)) → shiftH J q ∈ J.e.near (-(15 * J.L)) := fun q hq =>
    (shift_near J _ _).2 (near_mono (by linarith) hq)
  have hcore : ∀ u ∈ Icc σ 1, F u ∈ J.e.near (-(14 * J.L)) → shiftH J (F u) ∈ mcore J := fun u hu hn => by
    have huT : u ≤ T := by
      by_contra k
      exact P.far u ⟨(not_le.1 k).le, hu.2⟩ (near15 _ hn)
    exact ⟨⟨_, P.arc, (seg_mem P.cont hsI P.t_mem P.s_mem.2).2 ⟨u, ⟨hu.1, huT⟩, rfl⟩⟩, subset_closure (near15 _ hn)⟩
  refine ⟨fp_cont _ _ _, fun u hu v hv e => P.inj hu hv (congrArg (shiftH J) e), fun u hu => ?_, ?_, hsI,
    fun u hu => ?_, fun u hu hn => ?_, fun u hu hn => hcore u hu hn, fun u hu v hv huv k k' => ?_⟩
  · have h1 : F u ∈ shiftH J ⁻¹' closure half := P.half u hu
    rw [(shiftH J).preimage_closure] at h1
    exact closure_mono (fun q hq => (shift_half J q).1 hq) h1
  · exact (shiftH J).injective (P.start.trans (shift_end J).symm)
  · exact near_mono (show -(5 * J.L) ≤ -(4 * J.L) - lag J by linarith) ((shift_near J _ _).1 (P.near u hu))
  · rcases le_total u σ with h | h
    · obtain ⟨i, hi, h2⟩ := P.tube u ⟨hu.1, h⟩
      refine ⟨hne, Or.inl ?_⟩
      by_cases h3 : i + 1 < (J.A.mid J.i).broad.n
      · exact Or.inl (mem_biUnion h3 (subset_closure h2))
      · have h4 : i = (J.A.mid J.i).broad.n - 1 := by omega
        have h5 := (hJ.models.midThrough J.i).1.ends.2.2.1 ⟨h4 ▸ h2, P.half u hu⟩
        rw [show ((8 : ℝ) - 1) * J.L = 7 * J.L by ring] at h5
        exact Or.inr (subset_closure h5)
    · exact ⟨hne, Or.inr (hcore u ⟨h, hu.2⟩ hn)⟩
  · have k0 : F u ∉ J.e.near (-(12 * J.L)) := k
    have k1 : F v ∈ J.e.near (-(5 * J.L)) := k'
    refine P.late u hu v hv huv (fun h => k0 ?_) ((shift_near J _ _).2 (near_mono (by linarith) k1))
    exact near_mono (by linarith) ((shift_near J _ _).1 h)

theorem walk_path (hJ : J.OK) (ok : x.OK J (.walk s) r N₀ B₀) :
    (x.c s.opp).Simple ∧ PathOn (twin J s) (wM J) (wZ J) (twinArr J x) s.opp := by
  have hL := hJ.pos
  obtain ⟨l0, l1⟩ := lag_mem hJ
  obtain ⟨hs, σ, T, P, -⟩ := walk_own hJ ok
  set F := wF J s (dep x) with hFd
  obtain ⟨τ, hτ, hb, hl⟩ := bar_eq (twin J s) (dep (twinArr J x)) s.opp
  rw [image_congr fun q _ => twin_shift J s q, image_id'] at hb
  have hfin : F 1 ∉ J.e.near (-(19 * J.L)) := fun k => by
    have h1 : shiftH J (F 1) ∈ J.e.near (-(20 * J.L)) := (shift_near J _ _).2 (near_mono (by linarith) k)
    rw [show shiftH J (F 1) = J.e.turn pole from P.fin] at h1
    exact other_not_near _ _ h1
  refine ⟨hs, F, σ, τ, walk_box hJ P, flk_wF J s (dep x), hτ, hb, ?_⟩
  · show F τ ∉ J.e.near (-(19 * J.L))
    rcases hτ.2.eq_or_lt with h | h
    · rw [h]; exact hfin
    · exact not_near_mono (show -(20 * J.L) ≤ -(19 * J.L) by linarith) (hl h)

/-- The central arcs of the middle are off the hull of a walk. -/
theorem walk_hull (hJ : J.OK) (hs : J.allows (.walk s)) (hy : (J.edgeK J.h s).Nonempty) : Disjoint (wZ J) (hullA (twin J s)) := by
  have S0 := N11_4Wlk.walk_seat hJ hs hy
  have hbe : ((twin J s).box .free).F.box = (J.A.edge J.h s).B := (hJ.models.edgeBox J.h s hs).box
  refine disjoint_left.2 fun p hp h => ?_
  rcases hull_split (twin_fit hJ hs) h with ⟨k, hk, h⟩ | h | h
  · exact disjoint_left.1 (S0.c_tube k hk) hp h
  · exact disjoint_left.1 S0.c_near hp h
  · exact disjoint_left.1 S0.c_area hp (hbe ▸ h)

/-- B2, with `Z` off a given closed set `V`. -/
theorem seatW (hJ : J.OK) (hs : J.allows (.walk s)) (hU : ∃ c, Uses (J.box (.walk s)).X J.e c) {V : Set Sph} (hV : IsClosed V)
    (h1 : Disjoint V (wZ J)) (h2 : Disjoint (contact (twin J s)) V) : ∃ P Z : Set Sph, wZ J ⊆ Z ∧ Disjoint V Z ∧ SeatA (twin J s) P Z ∧
      ∀ (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) (x : ArrChord), x.OK J (.walk s) r N₀ B₀ → FlanksA (twin J s) P Z (twinArr J x) := by
  obtain ⟨c, hc⟩ := hU
  have hF := twin_fit hJ hs
  have hA := twin_arcs hJ hs
  obtain ⟨u, -, hu, -⟩ := hJ.central.edgeArc J.h s hs c hc
  have S0 := N11_4Wlk.walk_seat hJ hs ⟨_, hu⟩
  have hM := wM_edge hJ hs
  have hbe : ((twin J s).box .free).F.box = (J.A.edge J.h s).B := (hJ.models.edgeBox J.h s hs).box
  obtain ⟨Z, hZ, S, hVZ⟩ := seat_of hF hA S0.closed S0.low (show Disjoint (wP J) (J.A.edge J.h s).B.area from hbe ▸ S0.area)
    (fun y hy p hp => hp.2.resolve_right fun h => disjoint_left.1 (hM y hy) h hp.1) S0.central (walk_hull hJ hs ⟨_, hu⟩) hV h1 h2
  refine ⟨wP J, Z, hZ, hVZ, S, fun r N₀ B₀ x ok => ?_⟩
  refine flanksA_of (x := twinArr J x) hF hA (twin_chdA ok) hM S0.low subset_union_right (fun t ht => ?_) (fun t ht => ?_) fun t ht => ?_
  · have hts : t = s := by
      by_contra k
      have h1 : t = s.opp := by cases s <;> cases t <;> simp_all [Side.opp]
      exact N11_4Wlk.twin_shield J s (h1 ▸ ht)
    rw [hts]
    exact walk_wall ok
  · rw [twin_value ht]; exact (walk_path hJ ok).1
  · rw [twin_value ht]; exact (walk_path hJ ok).2.mono hZ

/-- **B2.** -/
theorem seatStepW : SeatStepW := by
  intro J hJ s hs hU
  obtain ⟨P, Z, -, -, S, h⟩ := seatW hJ hs hU isClosed_empty (empty_disjoint _) (disjoint_empty _)
  exact ⟨P, Z, S, h⟩

end Lib.N11_4Awa
end IGBlueprint
