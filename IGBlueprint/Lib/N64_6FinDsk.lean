import IGBlueprint.Lib.N64_6FinCex
import IGBlueprint.Lib.N47_2FinCovMap
import IGBlueprint.Lib.N47_2FinRnd
import IGBlueprint.Lib.N63_7FinPol

/-!
# Node 64.6: the band of a comparison, seen in the outward half-plane

`toOut u` carries the disc into the half-plane. `emb_out`: it is an embedding of a band in the disc. `Out`: what the uniqueness and the existence of
codes use of the band and of a valid cell after this map. `field_act`: the field of a code with the chart of the cell is the field of the cell.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N64_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Emb Pre pre_of_ordered pre_map disks_eq strip_img exists_seen walk_closed disk_closed)
open IGBlueprint.Lib.N47_2FinLaw

variable {K : ℝ} {u : ℂ} {w : Word} {Z : BankPair} {X : Curve} {B D : Chamber} {e : RoundCell}

theorem out_cont (hu : u ∈ H) : Continuous (toOut u) := N17_2Rev.continuous_exchange.comp (N59_2Fin.continuous_diskToHalf u hu)

theorem out_injective (hu : u ∈ H) : Function.Injective (toOut u) := fun a b h => N36_2Fin.inj_toHalf hu (by
  have := congrArg exchange h
  unfold toOut at this
  simp only [Function.comp_apply] at this
  rwa [N3_2.exchange_exchange, N3_2.exchange_exchange] at this)

theorem out_disc_pt (hu : u ∈ H) {z : ℂ} (hz : z ∈ IGBlueprint.D) : toOut u (pt z) = pt (-(value (diskToHalf u (pt z)))⁻¹) ∧
    0 < (value (diskToHalf u (pt z))).im := by
  obtain ⟨h1, h2⟩ := N36_2Fin.toHalf_mem hu hz
  have h3 : value (diskToHalf u (pt z)) = N33_1Fin.dh u z := by rw [h1]; rfl
  rw [h3]
  refine ⟨?_, h2⟩
  show exchange (diskToHalf u (pt z)) = _
  rw [h1]
  refine N59_2Fin.exchange_of_ne fun h => ?_
  have h2' : 0 < (N33_1Fin.dh u z).im := h2
  rw [h] at h2'; exact absurd h2' (lt_irrefl (0 : ℝ))

theorem out_half (hu : u ∈ H) {x : Sph} (hx : x ∈ disc) : toOut u x ∈ half := by
  obtain ⟨z, hz, rfl⟩ := hx
  obtain ⟨h1, h2⟩ := out_disc_pt hu hz
  exact ⟨_, N57_2Fin.neg_inv_mem h2, h1.symm⟩

/-- **The disc goes into the half-plane.** -/
theorem emb_out (hu : u ∈ H) (hd : ∀ C ∈ Z.disks, C.U ⊆ disc) : Emb (toOut u) Z Z.disks := by
  refine ⟨(out_cont hu).continuousOn, (out_injective hu).injOn, fun C hC h => ?_, fun C hC z hz => ?_⟩
  · obtain ⟨z, -, e⟩ := hd C hC h; exact OnePoint.coe_ne_infty _ e
  · have hzD : z ∈ IGBlueprint.D := by
      obtain ⟨z', h1, e⟩ := hd C hC hz; exact OnePoint.coe_injective e ▸ h1
    have hO : IsOpen IGBlueprint.D := isOpen_ball
    refine ⟨fun h => N17_2Comp.pole_not_mem_half (h ▸ out_half hu (hd C hC hz)), ?_⟩
    have p1 : z ∈ points dWin := by rw [N33_1Fin.points_dWin]; exact hzD
    have p2 : points dWin ∈ 𝓝 z := by rw [N33_1Fin.points_dWin]; exact hO.mem_nhds hzD
    have h1 : DifferentiableAt ℂ (localCoord (diskToHalf u)) z :=
      ((N51_1Fin.dh_conf hu).1 z p1).differentiableAt p2
    have h2 : localCoord (diskToHalf u) z ≠ 0 := fun h => by
      have := (out_disc_pt hu hzD).2
      rw [show value (diskToHalf u (pt z)) = localCoord (diskToHalf u) z from rfl, h] at this
      exact absurd this (lt_irrefl (0 : ℝ))
    refine (h1.inv h2).neg.congr_of_eventuallyEq ?_
    filter_upwards [hO.mem_nhds hzD] with y hy
    show value (toOut u (pt y)) = _
    rw [(out_disc_pt hu hy).1]; rfl

/-- The cell in the half-plane. -/
def outC (u : ℂ) (e : RoundCell) : RoundCell := ⟨toOut u ∘ e.f, e.turn, e.b⟩

/-- The band in the half-plane. -/
def outB (u : ℂ) (Z : BankPair) : BankPair := Z.projected (toOut u)

/-- The label of a chamber. -/
def lab (B : Chamber) : ℕ := sInf {i | pt (planeList i) ∈ B.U}

/-- The normalization point in the half-plane. -/
def nrmPt (u : ℂ) (m : ℕ) : ℂ := value (toOut u (pt (planeList m)))

/-- What is used of the band `Z` of the path `X` in the disc. -/
structure Dsc (u : ℂ) (Z : BankPair) (X : Curve) : Prop where
  ord : Z.ordered X
  disk : ∀ C ∈ Z.disks, C.U ⊆ disc
  start : X.start = pt (cis (2 * u.arg))

namespace Dsc
variable (h : Dsc u Z X) (hu : u ∈ H)
include h hu

theorem pre : Pre (outB u Z) ((fun C => C.image (toOut u)) '' Z.disks) (X.map (toOut u)) := pre_map (pre_of_ordered h.ord) (emb_out hu h.disk)

theorem disks : (outB u Z).disks = (fun C => C.image (toOut u)) '' Z.disks := disks_eq (h.pre hu)

theorem simple (s : Side) : (outB u Z s).Simple := ((h.pre hu).walk s).1

theorem run_one (s : Side) : (outB u Z s).run 1 = pole := by
  have h1 := ((h.pre hu).walk s).2.2
  have h2 : (X.map (toOut u)).start = toOut u X.start := (N7_4Fin.map_facts' (out_cont hu).continuousOn).1
  rw [h2, h.start, N63_7Fin.out_base hu] at h1
  exact h1

theorem half {C : Chamber} (hC : C ∈ (outB u Z).disks) : C.U ⊆ IGBlueprint.half := by
  rw [h.disks hu] at hC
  obtain ⟨B, hB, rfl⟩ := hC
  rintro _ ⟨z, hz, rfl⟩
  exact out_half hu (h.disk B hB hz)

theorem off_rim (hB : B ∈ Z.disks) : Disjoint (B.image (toOut u)).U (outB u Z).rim := by
  have h1 := N57_2Fin.disk_rim h.ord hB
  have h2 : (outB u Z).rim = toOut u '' Z.rim := by
    show ((Z .left).map _).trace ∪ ((Z .right).map _).trace = _
    rw [(N7_4Fin.map_facts' (out_cont hu).continuousOn).2.2, (N7_4Fin.map_facts' (out_cont hu).continuousOn).2.2, ← image_union]; rfl
  rw [h2]
  exact (disjoint_image_iff (out_injective hu)).2 h1

/-- Two disks with a common point agree. -/
theorem same {C C' : Chamber} (hC : C ∈ (outB u Z).disks) (hC' : C' ∈ (outB u Z).disks) {x : Sph} (h1 : x ∈ C.U) (h2 : x ∈ C'.U) : C = C' := by
  by_contra hne
  rw [h.disks hu] at hC hC'
  exact disjoint_left.1 ((h.pre hu).apart C hC C' hC' hne) h1 h2

/-- **The cell in the half-plane.** -/
theorem cell (hB : B ∈ Z.disks) (hv : e.valid K w u Z B) :
    (outB u Z).fits (B.image (toOut u)) (outC u e).f ∧ (∃ z ∈ H, ‖z‖ = 1 ∧ (outC u e).f (pt z) = pt (nrmPt u (lab B))) ∧
      PairLift (closure H) (localCoord (outC u e).f) (outC u e).turn := by
  obtain ⟨⟨f1, f2⟩, ⟨z, hz, hz1, ez⟩, ⟨T, -, -⟩, -⟩ := hv
  have hp := pre_of_ordered h.ord
  have hE := emb_out hu h.disk
  refine ⟨⟨strip_img hp hE hB f1, fun s => ?_⟩, ⟨z, hz, hz1, ?_⟩, T⟩
  · obtain ⟨σ, hσ⟩ := exists_seen (c := Z s) (Φ := toOut u) (out_cont hu).continuousOn (out_injective hu).injOn
    have h1 := (hσ.between_trace (hB.2.2.1 s)).2
    show bank (toOut u ∘ e.f) s = (((Z s).map (toOut u)).between (toOut u B.leave) (toOut u B.enter)).openTrace
    rw [h1, show ((Z s).between B.leave B.enter).openTrace = bank e.f s from (f2 s).symm]
    unfold bank
    rw [image_comp]
  · have h1 : e.f (pt z) ∈ B.U := by rw [(N38_1Fin.frontier_strip f1).2.2]; exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have h2 := out_half hu (h.disk B hB h1)
    show toOut u (e.f (pt z)) = pt (value (toOut u (pt (planeList (lab B)))))
    rw [show e.f (pt z) = pt (planeList (lab B)) from ez] at h2 ⊢
    exact (N57_2Fin.pt_value fun h0 => N17_2Comp.pole_not_mem_half (h0 ▸ h2)).symm

end Dsc

/-- **The field of a code with the chart of the cell.** -/
theorem field_act {c : Cod} (h1 : EqOn c.f (localCoord (outC u e).f) H) (h2 : EqOn c.ar (outC u e).arg H) (g : HField) :
    c.act K (centeredOut (dual K) g) = e.field K u g := by
  show signedIn (dual K) (coordField hWin _ _ _ _) = signedIn (dual K) (coordField hWin _ _ _ _)
  congr 1
  exact N14_1.pullAdd_congrOn (U := hWin) (V := hWin) h1 (fun z hz => by show -_ * c.ar z = _; rw [h2 hz]; rfl) _

end IGBlueprint.Lib.N64_6Fin
