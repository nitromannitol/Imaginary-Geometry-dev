import IGBlueprint.Lib.N28_2P2cLaunch
import IGBlueprint.Lib.N27_3K2Gen
import IGBlueprint.Lib.N4_6LiftCode
import IGBlueprint.Lib.N29_1Secants
import InteractingSLE.Foundations.Topology.PathComplement

/-!
# Node 28.2, piece P2c: a measurable family of inlays

`exists_family`: open subsets `W t` of the half-plane with centres `c t`, such that `t` is measurable for the
inclusions of discs in `W t`. If each `W t` has an inlay at `c t`, then one jointly measurable function of the
parameter and the point agrees with all these inlays, and one with the lifts of their arguments.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P2
open InteractingSLE
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N28_2P2c

section Meas

variable {T : Type*} [MeasurableSpace T] {W : T → Set ℂ} {c : T → ℂ}

theorem comp_symm {O : Set ℂ} {x y : ℂ} (h : y ∈ connectedComponentIn O x) : x ∈ connectedComponentIn O y := by
  have hx : x ∈ O := by
    by_contra hx
    rw [connectedComponentIn_eq_empty hx] at h
    exact h
  rw [← connectedComponentIn_eq h]
  exact mem_connectedComponentIn hx

/-- **Membership in the component of a moving point.** -/
theorem meas_comp (hWo : ∀ t, IsOpen (W t)) (hWm : ∀ p r, MeasurableSet {t | closedBall p r ⊆ W t}) (hc : Measurable c)
    (w : ℂ) : MeasurableSet {t | w ∈ connectedComponentIn (W t) (c t)} := by
  have he : {t | w ∈ connectedComponentIn (W t) (c t)} = ⋃ n : ℕ, ⋃ S ∈ (Finset.range n).powerset,
      ({t | ratDiscIndices (W t) n = S} ∩ c ⁻¹' connectedComponentIn (ratDiscUnion S) w) := by
    ext t
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop, mem_inter_iff, mem_preimage]
    constructor
    · intro hw
      have hct : c t ∈ W t := by
        by_contra hx
        rw [connectedComponentIn_eq_empty hx] at hw
        exact hw
      obtain ⟨n, hn⟩ := exists_mem_connectedComponentIn_ratDiscUnion ((hWo t).connectedComponentIn (x := c t))
        (isConnected_connectedComponentIn_iff.2 hct) (mem_connectedComponentIn hct) hw
      refine ⟨n, _, Finset.mem_powerset.2 fun k hk => Finset.mem_range.2 (mem_ratDiscIndices.1 hk).1, rfl,
        comp_symm (connectedComponentIn_mono _ (ratDiscUnion_mono fun k hk => ?_) hn)⟩
      rw [mem_ratDiscIndices] at hk ⊢
      exact ⟨hk.1, hk.2.trans (connectedComponentIn_subset _ _)⟩
    · rintro ⟨n, S, -, rfl, h⟩
      exact connectedComponentIn_mono _ (ratDiscUnion_ratDiscIndices_subset _ _) (comp_symm h)
  rw [he]
  exact MeasurableSet.iUnion fun n => Finset.measurableSet_biUnion _ fun S _ =>
    (measurableSet_ratDiscIndices_eq hWm n S).inter (hc (isOpen_ratDiscUnion S).connectedComponentIn.measurableSet)

/-- Discs in the component of a moving point. -/
theorem meas_disc_comp (hWo : ∀ t, IsOpen (W t)) (hWm : ∀ p r, MeasurableSet {t | closedBall p r ⊆ W t})
    (hc : Measurable c) (p : ℂ) (r : ℝ) : MeasurableSet {t | closedBall p r ⊆ connectedComponentIn (W t) (c t)} := by
  rcases lt_or_ge r 0 with hr | hr
  · simp [closedBall_eq_empty.2 hr]
  have he : {t | closedBall p r ⊆ connectedComponentIn (W t) (c t)} =
      {t | closedBall p r ⊆ W t} ∩ {t | p ∈ connectedComponentIn (W t) (c t)} := by
    ext t
    refine ⟨fun h => ⟨h.trans (connectedComponentIn_subset _ _), h (mem_closedBall_self hr)⟩, fun h => ?_⟩
    show closedBall p r ⊆ connectedComponentIn (W t) (c t)
    rw [connectedComponentIn_eq h.2]
    exact (convex_closedBall p r).isPreconnected.subset_connectedComponentIn (mem_closedBall_self hr) h.1
  rw [he]
  exact (hWm p r).inter (meas_comp hWo hWm hc p)

/-- The component of `c t`, moved to the origin. -/
def cen (W : T → Set ℂ) (c : T → ℂ) (t : T) : Set ℂ := (fun w => w + c t) ⁻¹' connectedComponentIn (W t) (c t)

omit [MeasurableSpace T] in
theorem isOpen_cen (hWo : ∀ t, IsOpen (W t)) (t : T) : IsOpen (cen W c t) :=
  ((hWo t).connectedComponentIn).preimage (by fun_prop)

/-- **Discs in the moved component.** -/
theorem meas_disc_cen (hWo : ∀ t, IsOpen (W t)) (hWm : ∀ p r, MeasurableSet {t | closedBall p r ⊆ W t})
    (hc : Measurable c) (p : ℂ) (r : ℝ) : MeasurableSet {t | closedBall p r ⊆ cen W c t} := by
  rcases lt_or_ge r 0 with hr | hr
  · simp [closedBall_eq_empty.2 hr]
  have he : {t | closedBall p r ⊆ cen W c t} = ⋃ i : ℕ, ⋃ n : ℕ,
      ({t | dist (TopologicalSpace.denseSeq ℂ i) (p + c t) < 1 / ((n : ℝ) + 1)} ∩
        {t | closedBall (TopologicalSpace.denseSeq ℂ i) (r + 1 / ((n : ℝ) + 1)) ⊆ connectedComponentIn (W t) (c t)}) := by
    ext t
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · intro h
      have h1 : closedBall (p + c t) r ⊆ connectedComponentIn (W t) (c t) := fun w hw => by
        have h2 : w - c t ∈ closedBall p r := by
          rw [mem_closedBall, dist_eq_norm] at hw ⊢
          rwa [show w - c t - p = w - (p + c t) by ring]
        have h3 : w - c t + c t ∈ connectedComponentIn (W t) (c t) := h h2
        rwa [sub_add_cancel] at h3
      obtain ⟨δ, hδ, h2⟩ := (isCompact_closedBall (p + c t) r).exists_cthickening_subset_open
        ((hWo t).connectedComponentIn) h1
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hδ)
      have hn0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt (p + c t) hn0
      rw [dist_comm] at hi
      refine ⟨i, n, hi, Subset.trans (fun w hw => ?_) h2⟩
      rw [cthickening_closedBall hδ.le hr, mem_closedBall]
      have h3 := dist_triangle w (TopologicalSpace.denseSeq ℂ i) (p + c t)
      rw [mem_closedBall] at hw
      linarith
    · rintro ⟨i, n, hi, h⟩ w hw
      refine h ?_
      rw [mem_closedBall] at hw ⊢
      have h3 := dist_triangle (w + c t) (p + c t) (TopologicalSpace.denseSeq ℂ i)
      rw [dist_add_right, dist_comm (p + c t)] at h3
      linarith
  rw [he]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun n => MeasurableSet.inter ?_ (meas_disc_comp hWo hWm hc _ _)
  exact measurableSet_lt (by fun_prop) measurable_const

end Meas

theorem cayley_mem {z : ℂ} (hz : z ∈ H) : QuantumZipper.CA.cayley z ∈ ball (0 : ℂ) 1 := QuantumZipper.CA.cayley_mem_ball hz

/-- **Two disk maps differ by a rotation.** -/
theorem exists_rot {U : Set ℂ} {φ g : ℂ → ℂ} (hφ : IsConformalBijection φ U (ball 0 1)) (hφ0 : φ 0 = 0)
    (hg : IsConformalBijection g H U) (hg0 : g Complex.I = 0) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z ∈ H, φ (g z) = u * QuantumZipper.CA.cayley z := by
  have hne : ∀ z ∈ H, z + Complex.I ≠ 0 := fun z hz =>
    QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (le_of_lt (show 0 < z.im from hz))
  have h1 : ∀ w ∈ ball (0 : ℂ) 1, w ≠ 1 := fun w hw h => by
    rw [h, mem_ball_zero_iff, norm_one] at hw; exact lt_irrefl _ hw
  have hci : BijOn QuantumZipper.CA.cayleyInv (ball (0 : ℂ) 1) H := by
    refine ⟨fun w hw => QuantumZipper.CA.cayleyInv_mem_H hw, fun x hx y hy h => ?_, fun z hz => ?_⟩
    · rw [← QuantumZipper.CA.cayley_cayleyInv (h1 x hx), h, QuantumZipper.CA.cayley_cayleyInv (h1 y hy)]
    · exact ⟨QuantumZipper.CA.cayley z, cayley_mem hz, QuantumZipper.CA.cayleyInv_cayley (hne z hz)⟩
  have hf : DifferentiableOn ℂ (φ ∘ g ∘ QuantumZipper.CA.cayleyInv) (ball 0 1) :=
    hφ.1.comp (hg.1.comp (fun w hw => (QuantumZipper.CA.differentiableAt_cayleyInv (h1 w hw)).differentiableWithinAt)
      hci.mapsTo) (hg.2.mapsTo.comp hci.mapsTo)
  have hf0 : (φ ∘ g ∘ QuantumZipper.CA.cayleyInv) 0 = 0 := by
    have e : QuantumZipper.CA.cayleyInv 0 = Complex.I := by simp [QuantumZipper.CA.cayleyInv]
    show φ (g (QuantumZipper.CA.cayleyInv 0)) = 0
    rw [e, hg0, hφ0]
  obtain ⟨u, hu, h⟩ := QuantumZipper.CA.exists_rotation_of_bijOn_ball hf (hφ.2.comp (hg.2.comp hci)) hf0
  refine ⟨u, hu, fun z hz => ?_⟩
  have h2 := h (cayley_mem hz)
  simp only [Function.comp_apply] at h2
  rwa [QuantumZipper.CA.cayleyInv_cayley (hne z hz)] at h2

theorem measurable_cayley : Measurable QuantumZipper.CA.cayley := by
  unfold QuantumZipper.CA.cayley; fun_prop

variable {N : Nest}

theorem isPreconnected_H : IsPreconnected H := (convex_halfSpace_im_gt 0).isPreconnected

/-- The inlay, moved to the origin, is a conformal bijection. -/
theorem moved {V : Set ℂ} {c : ℂ} {B : ℂ → ℂ} {β : ℂ → ℝ} (h : Inlay N V c B β) :
    IsConformalBijection (fun z => B z - c) H ((fun w => w + c) ⁻¹' connectedComponentIn V c) := by
  refine ⟨h.holo.sub_const _, fun z hz => ?_, fun z hz w hw he => h.bij.injOn hz hw (sub_left_injective he),
    fun w hw => ?_⟩
  · show B z - c + c ∈ connectedComponentIn V c
    rw [sub_add_cancel]; exact h.bij.mapsTo hz
  · obtain ⟨z, hz, hzw⟩ := h.bij.surjOn hw
    exact ⟨z, hz, by show B z - c = w; rw [hzw, add_sub_cancel_right]⟩

end IGBlueprint.Lib.N28_2P2c
