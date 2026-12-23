import IGBlueprint.Lib.N51_3FinNul
import IGBlueprint.Lib.N47_2FinRnd
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N17_2Far

/-!
# Node 51.3: the cells of the tour are small except for finitely many

`cells_small`: the components of the half-plane off a curve in its closure which contains the boundary have small diameters in the metric of the
sphere, except for finitely many of them. The round chart takes the half-plane to the disc, and `fin_big` applies.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric

namespace IGBlueprint.Lib.N51_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (mem_cdisc cdisc_eq roundIn_dth dth_roundIn continuousOn_roundIn bijOn_roundIn dth_mem)

local notation "I" => unitInterval
local notation "ı" => Complex.I

attribute [local instance] CurveBorel.sphMetric

theorem I_mem : ı ∈ H := by show 0 < Complex.I.im; simp

/-- The round chart in the plane, and its inverse. -/
def rin (y : Sph) : ℂ := value (roundIn ı y)
def rou (a : ℂ) : Sph := diskToHalf ı (pt a)

theorem rin_spec {y : Sph} (hy : y ∈ closure half) : pt (rin y) = roundIn ı y ∧ ‖rin y‖ ≤ 1 ∧ rou (rin y) = y := by
  obtain ⟨h1, h2⟩ := dth_roundIn I_mem hy
  have h3 : pt (rin y) = roundIn ı y := by
    have h4 := h1
    rw [cdisc_eq] at h4
    obtain ⟨a, -, h5⟩ := h4
    unfold rin; rw [← h5]; rfl
  exact ⟨h3, mem_cdisc.1 (h3 ▸ h1), by unfold rou; rw [h3]; exact h2⟩

theorem rin_rou {a : ℂ} (ha : ‖a‖ ≤ 1) : rin (rou a) = a := by
  unfold rin rou; rw [roundIn_dth I_mem (mem_cdisc.2 ha)]; rfl

theorem rou_mem {a : ℂ} (ha : ‖a‖ ≤ 1) : rou a ∈ closure half := dth_mem I_mem ha

theorem rin_lt {y : Sph} (hy : y ∈ closure half) : y ∈ half ↔ ‖rin y‖ < 1 := by
  have h1 := (rin_spec hy).1
  constructor
  · intro h
    obtain ⟨a, ha, h2⟩ := (bijOn_roundIn I_mem).1 h
    rw [← h1] at h2
    exact mem_ball_zero_iff.1 (OnePoint.coe_injective h2 ▸ ha)
  · intro h
    obtain ⟨z, hz, h2⟩ := (bijOn_roundIn I_mem).2.2 (show roundIn ı y ∈ disc from ⟨rin y, mem_ball_zero_iff.2 h, h1⟩)
    have h3 := (dth_roundIn I_mem (subset_closure hz)).2
    rw [h2, (dth_roundIn I_mem hy).2] at h3
    exact h3 ▸ hz

theorem cont_rin : ContinuousOn rin (closure half) := fun y hy => by
  have h1 : ContinuousAt value (roundIn ı y) := by rw [← (rin_spec hy).1]; exact N1_1.continuousAt_value _
  exact h1.comp_continuousWithinAt (continuousOn_roundIn I_mem y hy)

theorem cont_rou : Continuous rou := (N59_2Fin.continuous_diskToHalf ı I_mem).comp OnePoint.continuous_coe

/-- The trace of the curve in the disc. -/
def trd (Z : Curve) : Set ℂ := (fun t => rin (Z.run t)) '' Icc 0 1

section
variable {Z : Curve} (h1 : Z.trace ⊆ closure half)
include h1

theorem trd_cont : ContinuousOn (fun t => rin (Z.run t)) (Icc 0 1) :=
  cont_rin.comp (N17_2Window.continuous_run Z).continuousOn fun t ht => h1 ⟨t, ht, rfl⟩

theorem trd_iff {y : Sph} (hy : y ∈ closure half) : rin y ∈ trd Z ↔ y ∈ Z.trace := by
  constructor
  · rintro ⟨t, ht, e⟩
    refine ⟨t, ht, ?_⟩
    rw [← (rin_spec hy).2.2, ← (rin_spec (h1 ⟨t, ht, rfl⟩ : Z.run t ∈ closure half)).2.2]
    exact congrArg rou e
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩

variable (h2 : frontier half ⊆ Z.trace)
include h2

theorem trd_circ {a : ℂ} (ha : ‖a‖ = 1) : a ∈ trd Z := by
  have h3 := rou_mem ha.le
  have h4 : rou a ∈ frontier half := by
    rw [N17_2Far.isOpen_half.frontier_eq]
    refine ⟨h3, fun h => ?_⟩
    have := (rin_lt h3).1 h
    rw [rin_rou ha.le] at this; linarith
  have := (trd_iff h1 h3).2 (h2 h4)
  rwa [rin_rou ha.le] at this

variable {x : Sph} (hx : x ∈ half \ Z.trace)
include hx

theorem trd_off : rin x ∉ trd Z := fun h => hx.2 ((trd_iff h1 (subset_closure hx.1)).1 h)

theorem trd_lt {a : ℂ} (ha : a ∈ connectedComponentIn (trd Z)ᶜ (rin x)) : ‖a‖ < 1 := by
  by_contra! h3
  have h4 := (isPreconnected_connectedComponentIn (F := (trd Z)ᶜ) (x := rin x)).image _ continuous_norm.continuousOn
  have h5 := h4.ordConnected.out ⟨_, mem_connectedComponentIn (trd_off h1 h2 hx), rfl⟩ ⟨a, ha, rfl⟩
    ⟨((rin_lt (subset_closure hx.1)).1 hx.1).le, h3⟩
  obtain ⟨b, hb, hb'⟩ := h5
  exact connectedComponentIn_subset _ _ hb (trd_circ h1 h2 hb')

theorem cell_image : connectedComponentIn (half \ Z.trace) x = rou '' connectedComponentIn (trd Z)ᶜ (rin x) := by
  have hcl : ∀ y ∈ connectedComponentIn (half \ Z.trace) x, y ∈ half \ Z.trace := fun y hy => connectedComponentIn_subset _ _ hy
  refine Subset.antisymm (fun y hy => ?_) ?_
  · refine ⟨rin y, ?_, (rin_spec (subset_closure (hcl y hy).1)).2.2⟩
    have h3 : IsPreconnected (rin '' connectedComponentIn (half \ Z.trace) x) :=
      isPreconnected_connectedComponentIn.image _ (cont_rin.mono fun y hy => subset_closure (hcl y hy).1)
    refine h3.subset_connectedComponentIn (mem_image_of_mem _ (mem_connectedComponentIn hx)) ?_ (mem_image_of_mem _ hy)
    rintro _ ⟨y', hy', rfl⟩ h
    exact (hcl y' hy').2 ((trd_iff h1 (subset_closure (hcl y' hy').1)).1 h)
  · refine (isPreconnected_connectedComponentIn.image _ cont_rou.continuousOn).subset_connectedComponentIn
      ⟨_, mem_connectedComponentIn (trd_off h1 h2 hx), (rin_spec (subset_closure hx.1)).2.2⟩ ?_
    rintro _ ⟨a, ha, rfl⟩
    have h3 := trd_lt h1 h2 hx ha
    refine ⟨(rin_lt (rou_mem h3.le)).2 (by rw [rin_rou h3.le]; exact h3), fun h => connectedComponentIn_subset _ _ ha ?_⟩
    have := (trd_iff h1 (rou_mem h3.le)).2 h
    rwa [rin_rou h3.le] at this

end

/-- The components in the disc which are not small. -/
def bigs (Z : Curve) (δ : ℝ) : Set (Set ℂ) := {V | ∃ v ∉ trd Z, V = connectedComponentIn (trd Z)ᶜ v ∧ Bornology.IsBounded V ∧
  ∃ x ∈ V, ∃ y ∈ V, δ ≤ ‖x - y‖}

theorem bigs_fin {Z : Curve} (h1 : Z.trace ⊆ closure half) {δ : ℝ} (hδ : 0 < δ) : (bigs Z δ).Finite := fin_big (trd_cont h1) hδ

/-- A component which is not big has a small image. -/
theorem small_image {Z : Curve} (h1 : Z.trace ⊆ closure half) (h2 : frontier half ⊆ Z.trace) {x : Sph} (hx : x ∈ half \ Z.trace) {δ : ℝ}
    (hn : connectedComponentIn (trd Z)ᶜ (rin x) ∉ bigs Z δ) : ∀ a ∈ connectedComponentIn (trd Z)ᶜ (rin x),
      ∀ b ∈ connectedComponentIn (trd Z)ᶜ (rin x), ‖a - b‖ < δ := by
  intro a ha b hb
  by_contra! h3
  refine hn ⟨rin x, trd_off h1 h2 hx, rfl, ?_, a, ha, b, hb, h3⟩
  exact (Metric.isBounded_ball (x := (0:ℂ)) (r := 1)).subset fun c hc => mem_ball_zero_iff.2 (trd_lt h1 h2 hx hc)

theorem dist_closure {C : Set Sph} {ε : ℝ} (h : ∀ y ∈ C, ∀ y' ∈ C, dist y y' ≤ ε) : ∀ y ∈ closure C, ∀ y' ∈ closure C, dist y y' ≤ ε := by
  have h3 : ∀ y ∈ C, ∀ y' ∈ closure C, dist y y' ≤ ε := fun y hy y' hy' => by
    have h4 : IsClosed {p : Sph | dist y p ≤ ε} := isClosed_le (continuous_const.dist continuous_id) continuous_const
    exact closure_minimal (h y hy) h4 hy'
  intro y hy y' hy'
  have h4 : IsClosed {p : Sph | dist p y' ≤ ε} := isClosed_le (continuous_id.dist continuous_const) continuous_const
  exact closure_minimal (fun p hp => h3 p hp y' hy') h4 hy

/-- **The cells are small except for finitely many.** -/
theorem cells_small {Z : Curve} (h1 : Z.trace ⊆ closure half) (h2 : frontier half ⊆ Z.trace) {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ : Set (Set Sph), Φ.Finite ∧ ∀ x ∈ half \ Z.trace, connectedComponentIn (half \ Z.trace) x ∉ Φ →
      ∀ y ∈ closure (connectedComponentIn (half \ Z.trace) x), ∀ y' ∈ closure (connectedComponentIn (half \ Z.trace) x), dist y y' ≤ ε := by
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1 ((isCompact_closedBall (0:ℂ) 1).uniformContinuousOn_of_continuous cont_rou.continuousOn) ε hε
  refine ⟨(fun V => rou '' V) '' bigs Z δ, (bigs_fin h1 hδ).image _, fun x hx hn => dist_closure ?_⟩
  rw [cell_image h1 h2 hx] at hn ⊢
  have hsm := small_image h1 h2 hx (δ := δ) fun h => hn (mem_image_of_mem _ h)
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  exact (hu a (mem_closedBall_zero_iff.2 (trd_lt h1 h2 hx ha).le) b (mem_closedBall_zero_iff.2 (trd_lt h1 h2 hx hb).le)
    (by rw [dist_eq_norm]; exact hsm a ha b hb)).le

end IGBlueprint.Lib.N51_3Fin
