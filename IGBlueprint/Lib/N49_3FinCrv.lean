import IGBlueprint.Lib.N49_3FinDefs
import IGBlueprint.Lib.N47_2FinRnd
import IGBlueprint.Lib.N17_2Far

/-!
# Node 49.3: the closed half-plane in the coordinates of the closed disc

`toD u` and `toH u` are the round chart with target `u` and its inverse, with complex values. They carry components of the open sets
to components (`comp_image`). `faces_eq`, `faces_mono`: components of the half-plane off a closed set.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N49_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (mem_cdisc continuousOn_roundIn roundIn_dth dth_roundIn dth_mem bijOn_roundIn injOn_dth cdisc_eq
  pole_cdisc mem_chalf)

variable {u : ℂ}

/-! ### Components -/

theorem comp_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {S : Set X} {S' : Set Y} {f : X → Y} {g : Y → X}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S') (hfm : MapsTo f S S') (hgm : MapsTo g S' S)
    (hgf : ∀ x ∈ S, g (f x) = x) (hfg : ∀ y ∈ S', f (g y) = y) {x : X} (hx : x ∈ S) :
    f '' connectedComponentIn S x = connectedComponentIn S' (f x) := by
  have h1 : f '' connectedComponentIn S x ⊆ connectedComponentIn S' (f x) :=
    (isPreconnected_connectedComponentIn.image f (hf.mono (connectedComponentIn_subset _ _))).subset_connectedComponentIn
      ⟨x, mem_connectedComponentIn hx, rfl⟩ (by
        rintro _ ⟨y, hy, rfl⟩; exact hfm (connectedComponentIn_subset _ _ hy))
  have h2 : g '' connectedComponentIn S' (f x) ⊆ connectedComponentIn S x :=
    (isPreconnected_connectedComponentIn.image g (hg.mono (connectedComponentIn_subset _ _))).subset_connectedComponentIn
      ⟨f x, mem_connectedComponentIn (hfm hx), hgf x hx⟩ (by
        rintro _ ⟨y, hy, rfl⟩; exact hgm (connectedComponentIn_subset _ _ hy))
  refine h1.antisymm fun y hy => ⟨g y, h2 ⟨y, hy, rfl⟩, hfg y (connectedComponentIn_subset _ _ hy)⟩

theorem mem_faces {A : Curve} {U : Region} : U ∈ A.faces ↔ ∃ x ∈ half \ A.trace, U = connectedComponentIn (half \ A.trace) x :=
  Iff.rfl

/-- A component is the component of each of its points. -/
theorem face_eq {A : Curve} {U : Region} (hU : U ∈ A.faces) {x : Sph} (hx : x ∈ U) : U = connectedComponentIn (half \ A.trace) x := by
  obtain ⟨y, hy, rfl⟩ := hU
  exact connectedComponentIn_eq hx

theorem face_sub {A : Curve} {U : Region} (hU : U ∈ A.faces) : U ⊆ half \ A.trace := by
  obtain ⟨y, hy, rfl⟩ := hU
  exact connectedComponentIn_subset _ _

theorem face_pre {A : Curve} {U : Region} (hU : U ∈ A.faces) : IsPreconnected U := by
  obtain ⟨y, hy, rfl⟩ := hU
  exact isPreconnected_connectedComponentIn

theorem face_ne {A : Curve} {U : Region} (hU : U ∈ A.faces) : U.Nonempty := by
  obtain ⟨y, hy, rfl⟩ := hU
  exact ⟨y, mem_connectedComponentIn hy⟩

theorem compact_trace (A : Curve) : IsCompact A.trace :=
  isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run A)

theorem isOpen_off (A : Curve) : IsOpen (half \ A.trace) :=
  N17_2Far.isOpen_half.sdiff (compact_trace A).isClosed

theorem face_open {A : Curve} {U : Region} (hU : U ∈ A.faces) : IsOpen U := by
  obtain ⟨y, hy, rfl⟩ := hU
  exact (isOpen_off A).connectedComponentIn

/-- Two components with a common point are equal. -/
theorem face_unique {A : Curve} {U V : Region} (hU : U ∈ A.faces) (hV : V ∈ A.faces) {x : Sph} (h1 : x ∈ U) (h2 : x ∈ V) : U = V :=
  (face_eq hU h1).trans (face_eq hV h2).symm

/-! ### The round chart with complex values -/

/-- The round chart with target `u`. -/
def toD (u : ℂ) (x : Sph) : ℂ := value (roundIn u x)
/-- Its inverse. -/
def toH (u : ℂ) (z : ℂ) : Sph := diskToHalf u (pt z)

theorem pt_toD (hu : u ∈ H) {x : Sph} (hx : x ∈ closure half) : pt (toD u x) = roundIn u x :=
  N17_2Chart.pt_value fun h => pole_cdisc (h ▸ (dth_roundIn hu hx).1)

theorem toH_toD (hu : u ∈ H) {x : Sph} (hx : x ∈ closure half) : toH u (toD u x) = x := by
  unfold toH; rw [pt_toD hu hx]; exact (dth_roundIn hu hx).2

theorem toD_toH (hu : u ∈ H) {z : ℂ} (hz : ‖z‖ ≤ 1) : toD u (toH u z) = z := by
  unfold toD toH; rw [roundIn_dth hu (mem_cdisc.2 hz)]; rfl

theorem norm_toD (hu : u ∈ H) {x : Sph} (hx : x ∈ closure half) : ‖toD u x‖ ≤ 1 := by
  have h := (dth_roundIn hu hx).1
  rw [← pt_toD hu hx] at h; exact mem_cdisc.1 h

theorem toH_mem (hu : u ∈ H) {z : ℂ} (hz : ‖z‖ ≤ 1) : toH u z ∈ closure half := dth_mem hu hz

theorem continuous_toH (hu : u ∈ H) : Continuous (toH u) :=
  (N59_2Fin.continuous_diskToHalf u hu).comp OnePoint.continuous_coe

theorem continuousOn_toD (hu : u ∈ H) : ContinuousOn (toD u) (closure half) := by
  intro x hx
  have h1 : roundIn u x ≠ pole := fun h => pole_cdisc (h ▸ (dth_roundIn hu hx).1)
  have h2 : ContinuousAt value (roundIn u x) := by
    rw [← N17_2Chart.pt_value h1]
    exact (OnePoint.continuousAt_coe (f := value) (x := value (roundIn u x))).2 (by
      show ContinuousAt (fun z : ℂ => z) _; exact continuousAt_id)
  exact h2.comp_continuousWithinAt (continuousOn_roundIn hu x hx)

theorem toD_mem_D (hu : u ∈ H) {x : Sph} (hx : x ∈ half) : toD u x ∈ D := by
  obtain ⟨z, hz, h⟩ := (bijOn_roundIn hu).mapsTo hx
  unfold toD; rw [← h]; exact hz

theorem toH_mem_half (hu : u ∈ H) {z : ℂ} (hz : z ∈ D) : toH u z ∈ half := by
  obtain ⟨x, hx, h⟩ := (bijOn_roundIn hu).surjOn (⟨z, hz, rfl⟩ : pt z ∈ disc)
  have h1 : toD u x = z := by unfold toD; rw [h]; rfl
  rw [← h1, toH_toD hu (subset_closure hx)]; exact hx

theorem norm_toD_frontier (hu : u ∈ H) {x : Sph} (hx : x ∈ frontier half) : ‖toD u x‖ = 1 := by
  refine le_antisymm (norm_toD hu (frontier_subset_closure hx)) (not_lt.1 fun h => ?_)
  have h1 := toH_mem_half hu (mem_ball_zero_iff.2 h)
  rw [toH_toD hu (frontier_subset_closure hx)] at h1
  rw [N17_2Far.isOpen_half.frontier_eq] at hx
  exact hx.2 h1

theorem toH_frontier (hu : u ∈ H) {z : ℂ} (hz : ‖z‖ = 1) : toH u z ∈ frontier half := by
  rw [N17_2Far.isOpen_half.frontier_eq]
  refine ⟨toH_mem hu hz.le, fun h => ?_⟩
  have h1 := mem_ball_zero_iff.1 (toD_mem_D hu h)
  rw [toD_toH hu hz.le, hz] at h1
  exact lt_irrefl _ h1

theorem toD_inj (hu : u ∈ H) {x y : Sph} (hx : x ∈ closure half) (hy : y ∈ closure half) (h : toD u x = toD u y) : x = y := by
  rw [← toH_toD hu hx, h, toH_toD hu hy]

theorem norm_D {z : ℂ} (hz : z ∈ D) : ‖z‖ ≤ 1 := (mem_ball_zero_iff.1 hz).le

/-- **Components off a closed set, from the disc to the half-plane.** -/
theorem comp_toH (hu : u ∈ H) {E : Set ℂ} (hE : ∀ z ∈ E, ‖z‖ ≤ 1) {z : ℂ} (hz : z ∈ D \ E) :
    toH u '' connectedComponentIn (D \ E) z = connectedComponentIn (half \ (toH u '' E)) (toH u z) := by
  refine comp_image (S := D \ E) (S' := half \ (toH u '' E)) (f := toH u) (g := toD u) (continuous_toH hu).continuousOn
    ((continuousOn_toD hu).mono fun x hx => subset_closure hx.1)
    (fun x hx => ⟨toH_mem_half hu hx.1, ?_⟩) (fun x hx => ⟨toD_mem_D hu hx.1, fun h => hx.2 ⟨_, h, toH_toD hu (subset_closure hx.1)⟩⟩)
    (fun x hx => toD_toH hu (norm_D hx.1)) (fun x hx => toH_toD hu (subset_closure hx.1)) hz
  rintro ⟨y, hy, h⟩
  have := congrArg (toD u) h
  rw [toD_toH hu (hE y hy), toD_toH hu (norm_D hx.1)] at this
  exact hx.2 (this ▸ hy)

/-- **The untouched boundary points of a component**, read in the disc. -/
theorem collar_toH (hu : u ∈ H) {E V : Set ℂ} (hE : ∀ z ∈ E, ‖z‖ ≤ 1) (hV : V ⊆ D) :
    ((frontier half \ (toH u '' E)) ∩ closure (toH u '' V)).Nonempty ↔ ∃ z, ‖z‖ = 1 ∧ z ∉ E ∧ z ∈ closure V := by
  have hc : IsCompact (closure V) := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure
    (closure_minimal (fun z hz => mem_closedBall_zero_iff.2 (norm_D (hV hz))) isClosed_closedBall)
  have hcl : closure (toH u '' V) = toH u '' closure V :=
    (image_closure_of_isCompact hc (continuous_toH hu).continuousOn).symm
  have hn : ∀ z ∈ closure V, ‖z‖ ≤ 1 := fun z hz => mem_closedBall_zero_iff.1
    (closure_minimal (fun z hz => mem_closedBall_zero_iff.2 (norm_D (hV hz))) isClosed_closedBall hz)
  rw [hcl]
  constructor
  · rintro ⟨_, ⟨h1, h2⟩, z, hz, rfl⟩
    refine ⟨z, ?_, fun h => h2 ⟨z, h, rfl⟩, hz⟩
    have := norm_toD_frontier hu h1
    rwa [toD_toH hu (hn z hz)] at this
  · rintro ⟨z, h1, h2, h3⟩
    refine ⟨toH u z, ⟨toH_frontier hu h1, ?_⟩, z, h3, rfl⟩
    rintro ⟨y, hy, h⟩
    have := congrArg (toD u) h
    rw [toD_toH hu (hE y hy), toD_toH hu h1.le] at this
    exact h2 (this ▸ hy)

end IGBlueprint.Lib.N49_3Fin
