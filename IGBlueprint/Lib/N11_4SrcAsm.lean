import IGBlueprint.Lib.N11_4SrcFre

/-! # Node 11.4, the middle of a walk, `SiteStepA`: the banks off `N` and `C`

`Sit.mid_open`, `Sit.x_off`: the arc of the middle lies on the open middle and off the path. `Sit.cov_y`, `Sit.rail_y`: the second bank. `Sit.marks_off`: no mark on the arcs.
`Sit.strokes`: the strokes lie in `C`. -/

set_option autoImplicit false
open Set Filter Topology
open scoped Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Src
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Rdj
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdj IGBlueprint.Lib.N11_4Sdm
open IGBlueprint.Lib.N11_4Sqg (HullA Sound arcX arcY)
open IGBlueprint.Lib.N12_2Fin (tip)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {z : Pt} {N C : Set Sph}

theorem arcY_box (hb : N11_4Sde.Boxed Φ.i Φ.a Φ.u) : arcY Φ (key Φ z) = zoomEnd Φ.a (Φ.h Φ.a) z.u.1 := by
  unfold arcY; rw [ite_eq_left hb]; rfl

theorem zoom_mem {c : Curve} {p : Sph} : zt Φ p ∈ (zoomEnd Φ.a (Φ.h Φ.a) c).trace ↔ p ∈ c.trace := by
  rw [N11_4Srd.zoom_trace]; exact (zm_inj _ _).mem_set_image

namespace Sit

variable (T : Sit Φ N₀ B₀ z N C)
include T

theorem x_half : (arcX Φ (key Φ z)).trace ⊆ half := by
  obtain ⟨c, ⟨d, hd, rfl⟩, hp⟩ := T.flank_x.2
  refine (N11_4Scw.pre_sub hp).trans ?_
  rw [N11_4Srb.moved_eq, N11_4Srd.zoom_trace]
  rintro _ ⟨q, hq, rfl⟩
  exact PocketExist.mapsTo_dil (Real.exp_pos _) (((T.S.b₀.ok.central.midCompact Φ.J₀.i).2 d hd).2.1 hq)

theorem mid_open {p : Sph} (h : zt Φ p ∈ (arcX Φ (key Φ z)).trace) : p ∈ z.x.openTrace := by
  by_contra hn
  have h1 : ∀ e, p ≠ tip e := fun e k => tip_nhalf e (by
    have := T.x_half h
    rwa [k, zt_tip] at this)
  rcases N11_4Scw.mid_ends T.r.1 (T.flank_x.1.back h) hn with k | k
  exacts [h1 _ (k.trans (turn_zero _)), h1 _ (k.trans (turn_zero _))]

theorem way_sub : z.u.1.trace ⊆ (way z.u z.m).trace := by
  have h := N11_4Ssn.way_links T.r.1
  unfold way
  rw [N7_3Fin.trace_join h.2, N7_3Fin.trace_join h.1]
  exact subset_union_right.trans subset_union_left

/-- A point of the second arc before `C` is on the path so far. -/
theorem y_way {p : Sph} (h : zt Φ p ∈ (arcY Φ (key Φ z)).trace) (hC : zt Φ p ∉ C) : p ∈ (way z.u z.m).trace := by
  by_cases hb : N11_4Sde.Boxed Φ.i Φ.a Φ.u
  · rw [arcY_box hb] at h; exact T.way_sub (zoom_mem.1 h)
  · obtain ⟨Y, B⟩ := T.bed hb
    exact N11_4Scw.P_sub (T.on_path hb B (B.flank.back h) hC)

theorem x_off : (arcX Φ (key Φ z)).trace ∩ (arcY Φ (key Φ z)).trace ⊆ C := by
  rintro q ⟨h1, h2⟩
  obtain ⟨p, -, rfl⟩ := T.flank_x.1.sub h1
  by_contra hC
  exact disjoint_left.1 T.r.1.way.off (T.y_way h2 hC) (T.mid_open h1)

omit T in
theorem box_le (hb : N11_4Sde.Boxed Φ.i Φ.a Φ.u) : Φ.i = false → Φ.a.wallValue Φ.u ≤ 0 := fun hj => by
  unfold N11_4Sde.Boxed at hb; rw [hj, ite_eq_right Bool.false_ne_true] at hb; exact hb.le

theorem box_ray (hb : N11_4Sde.Boxed Φ.i Φ.a Φ.u) {p : Sph} (hw : p ∈ wnd Φ Φ.a) : p ∈ wal Φ z.y ↔ p ∈ closure Φ.s.physicalRay := by
  have e := N11_4Sha.ray_wal (N11_4Ssa.first_of T.r.1) (box_le hb)
  exact ⟨fun k => (e.subset ⟨k, hw⟩).1, fun k => (e.superset ⟨k, hw⟩).1⟩

/-- At a boxed end the wall is met by the path only in `N` and `C`. -/
theorem ray_path (hb : N11_4Sde.Boxed Φ.i Φ.a Φ.u) {p : Sph} (hr : p ∈ closure Φ.s.physicalRay) (hp : p ∈ z.P.trace) : zt Φ p ∈ N ∨ zt Φ p ∈ C := by
  rcases T.path_box hb p hp with k | k | k
  exacts [Or.inl k, absurd ((T.box hb).half p k) (N11_4Rch.ray_off _ hr), Or.inr k]

/-- The second bank is covered. -/
theorem cov_y {p : Sph} (hh : p ∈ half) (hp : p ∈ wal Φ z.y ∨ p ∈ z.P.trace) : zt Φ p ∈ N ∨ zt Φ p ∈ C ∨ zt Φ p ∈ (arcY Φ (key Φ z)).trace := by
  by_cases hC : zt Φ p ∈ C
  · exact Or.inr (Or.inl hC)
  have hw := T.near_wnd (subset_closure hh) hC
  by_cases hb : N11_4Sde.Boxed Φ.i Φ.a Φ.u
  · rcases hp with hp | hp
    · exact absurd hh (N11_4Rch.ray_off _ ((T.box_ray hb hw).1 hp))
    · rcases T.path_box hb p hp with k | k | k
      exacts [Or.inl k, Or.inr (Or.inr (by rw [arcY_box hb]; exact zoom_mem.2 k)), Or.inr (Or.inl k)]
  · obtain ⟨Y, B⟩ := T.bed hb
    exact B.flank.cov p ((B.same p hw).2 (hp.elim id fun k => T.on_wal hb k hw))

/-- The second arc lies on the bank `bk₂`. -/
theorem rail_y {p : Sph} (h : zt Φ p ∈ (arcY Φ (key Φ z)).trace) (hC : zt Φ p ∉ C) :
    p ∈ if N11_4Sde.Boxed Φ.i Φ.a Φ.u then z.u.1.trace else z.P.trace ∩ wal Φ z.y := by
  by_cases hb : N11_4Sde.Boxed Φ.i Φ.a Φ.u
  · rw [ite_eq_left hb]; rw [arcY_box hb] at h; exact zoom_mem.1 h
  · rw [ite_eq_right hb]
    obtain ⟨Y, B⟩ := T.bed hb
    have h1 := B.flank.back h
    exact ⟨T.on_path hb B h1 hC, (B.same p (T.near_wnd (B.chord.2.2 h1) hC)).1 h1⟩

theorem launch : zt Φ z.d.launch ∈ C := by
  by_cases hb : N11_4Sde.Boxed Φ.i Φ.a Φ.u
  · exact T.run_box hb _ (N11_4Ssa.launch_mem T.r.1)
  · exact T.out (T.P_half T.launch_P) (T.sofar hb).2

/-- **No mark off `N` and `C`.** -/
theorem marks_off {v : ℝ} (hv : v ∈ z.d.w.marks) (hh : z.d.f (realPt v) ∈ closure half) (hN : zt Φ (z.d.f (realPt v)) ∉ N) : zt Φ (z.d.f (realPt v)) ∈ C := by
  by_contra hC
  by_cases v0 : v = 0
  · subst v0
    rw [show z.d.f (realPt 0) = z.d.launch by rw [N7_3Fin.realPt_zero]; rfl] at hC
    exact hC T.launch
  have hw := T.near_wnd hh hC
  rcases (T.r.1.clean v hv v0).1 hw with k | ⟨hb, k1, k2⟩
  · refine hN ?_
    rw [k, turn_zero, show zt Φ (tip Φ.a) = tip Φ.a from zt_tip Φ _]; exact T.tipN
  · exact (T.ray_path hb ((T.box_ray hb hw).1 k2) k1).elim hN hC

/-- **The strokes.** -/
theorem strokes (idle : z.μ = .idle → ∀ σ, ¬Stroke Φ z σ) {σ : Curve} (s : StrokeOr Φ z σ) : ∀ p ∈ σ.trace, zt Φ p ∈ C := by
  rcases s with s | rfl
  · by_cases hb : N11_4Sde.Boxed Φ.i Φ.a Φ.u
    · exact T.stroke_box hb s
    · exact T.stroke_free hb (fun k => idle k σ s) s
  · intro p hp
    rw [N7_3Base.curve_trace_const, mem_singleton_iff] at hp
    exact hp ▸ T.launch

end Sit

end IGBlueprint.Lib.N11_4Src
