import IGBlueprint.Lib.N11_1FinStaWall
import IGBlueprint.Lib.N11_1FinStaLeg
import IGBlueprint.Lib.N16_1FinGeo

/-!
# Node 11.1, the two launches: the pole behind a gate

`cap`: if the pole is in the cap of a gate, the core does not reach the cap. `leg_core`, `leg_cap`: the two ways
to get a `Leg` from a partition and a real Moebius map that fixes `0`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_1FinSta

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N10_8Fin (mem_closed pt_inj)
open IGBlueprint.Lib.N11_1FinGeo (withRails_eq rect_eq gate_pt gp gp_up)
open IGBlueprint.Lib.N16_1Fin (Mob mob mob_mob mob_zero mob_pole)

variable {n : ℕ} {P : Partition n} {N : ℕ} {B δ : ℝ}

/-- The cap of a gate. -/
def capOf (P : Partition n) (i : Fin n) : Set Sph :=
  connectedComponentIn (closure half \ (P.gate i '' transverse)) (P.gate i (1 + rCenter))

/-- The part of the core off one wall. -/
def offWall (P : Partition n) (i : Fin n) : Set Sph :=
  P.core '' {p ∈ closure half | P.core p ∉ P.gate i '' transverse}

theorem near_mem {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : (s : ℂ) ∈ withRails ∧ ((-s : ℝ) : ℂ) ∈ withRails := by
  constructor <;> refine ⟨?_, by simp⟩ <;> rw [Complex.ofReal_re, abs_lt] <;> constructor <;> linarith

theorem right_pre : IsPreconnected {z ∈ withRails | 0 < z.re} := by
  have h1 : {z ∈ withRails | 0 < z.re} = {z : ℂ | -4 < z.re} ∩ {z : ℂ | z.re < 4} ∩ {z : ℂ | 0 ≤ z.im} ∩
      {z : ℂ | z.im ≤ 1} ∩ {z : ℂ | 0 < z.re} := by
    ext z
    simp only [withRails, mem_ofPred_eq, mem_inter_iff, abs_lt, mem_Icc]
    tauto
  rw [h1]
  exact ((((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).inter (convex_halfSpace_im_ge _)).inter
    (convex_halfSpace_im_le _)).inter (convex_halfSpace_re_gt _) |>.isPreconnected

theorem one_mem : (1 + rCenter : ℂ) ∈ rect ∧ 0 < (1 + rCenter : ℂ).re := by
  have e1 : (1 + rCenter : ℂ).re = 1 := by simp [rCenter]
  have e2 : (1 + rCenter : ℂ).im = 1 / 2 := by simp [rCenter]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> simp only [e1, e2] <;> norm_num

theorem right_off (h : P.valid N B δ) (i : Fin n) {z : ℂ} (hz : z ∈ withRails) (h0 : z.re ≠ 0) :
    P.gate i z ∉ P.gate i '' transverse := by
  rintro ⟨w, hw, e⟩
  rw [gate_inj h i hw.1 hz e] at hw
  exact h0 hw.2

theorem right_cap (h : P.valid N B δ) (i : Fin n) {z : ℂ} (hz : z ∈ withRails) (h0 : 0 < z.re) :
    P.gate i z ∈ capOf P i := by
  refine (right_pre.image _ ((gate_cont h i).mono fun w hw => hw.1)).subset_connectedComponentIn
    (mem_image_of_mem _ ⟨rect_sub one_mem.1, one_mem.2⟩) ?_ (mem_image_of_mem _ ⟨hz, h0⟩)
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨(gate_ne h i hw.1).1, right_off h i hw.1 hw.2.ne'⟩

theorem cap_sub (P : Partition n) (i : Fin n) : capOf P i ⊆ closure half \ (P.gate i '' transverse) :=
  connectedComponentIn_subset _ _

theorem offWall_pre (h : P.valid N B δ) (i : Fin n) : IsPreconnected (offWall P i) := by
  refine IsPreconnected.image ?_ _ ((core_cont h).mono fun p hp => hp.1)
  refine half_pre.subset_closure (fun p hp => ⟨subset_closure hp, fun h1 => ?_⟩) fun p hp => hp.1
  exact (core_half h hp).2 (mem_iUnion.2 ⟨i, h1⟩)

theorem offWall_sub (h : P.valid N B δ) (i : Fin n) : offWall P i ⊆ closure half \ (P.gate i '' transverse) := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨core_maps h hp.1, hp.2⟩

theorem left_off (h : P.valid N B δ) (i : Fin n) {z : ℂ} (hz : z ∈ withRails) (h0 : z.re < 0) :
    P.gate i z ∈ offWall P i := by
  obtain ⟨p, hp, e⟩ := left_mem h i hz h0.le
  exact ⟨p, ⟨hp, e ▸ right_off h i hz h0.ne⟩, e⟩

/-! ### The change of the half-plane -/

theorem mob_id : Mob id where
  cont := continuous_id
  bij := Function.bijective_id
  half := bijOn_id _
  hol := fun _ _ => differentiableAt_id

/-- A real Moebius map that fixes `0` and sends the pole to a given boundary point. -/
theorem exists_move {ζ : Sph} (h : ζ ∈ closure half) (h1 : ζ ∉ half) (h0 : ζ ≠ pt 0) :
    ∃ m, Mob m ∧ m (pt 0) = pt 0 ∧ m pole = ζ := by
  rcases closed_cases h with h2 | rfl | ⟨c, rfl⟩
  · exact absurd h2 h1
  · exact ⟨id, mob_id, rfl, rfl⟩
  · have hc : c ≠ 0 := by
      rintro rfl; exact h0 N7_3Fin.realPt_zero
    exact ⟨mob c⁻¹, mob_mob _, mob_zero _, by rw [mob_pole (inv_ne_zero hc), inv_inv]⟩

theorem mob_closed {m : SphereMap} (hm : Mob m) : BijOn m (closure half) (closure half) := by
  refine ⟨hm.closed, hm.bij.1.injOn, ?_⟩
  have h1 := hm.homeo.image_closure half
  have h2 : hm.homeo '' half = half := hm.half.image_eq
  rw [h2] at h1
  exact h1.ge

/-- A partition after a change of the half-plane. -/
theorem leg_of (h : P.valid N B δ) {m : SphereMap} (hm : Mob m) {E : Set Sph} (hE : IsPreconnected E)
    (hE1 : E ⊆ closure half) (hE2 : pole ∈ E) (hE3 : P.core (m pole) ∈ E)
    (hE4 : ∀ p ∈ closure half, p ≠ m pole → P.core p ∉ P.wall → P.core p ∉ E) :
    Leg (P.core ∘ m) P.wall E where
  cont := (core_cont h).comp hm.cont.continuousOn hm.closed
  inj := (core_inj h).comp hm.bij.1.injOn hm.closed
  maps := (core_maps h).comp hm.closed
  up := fun p hp => (core_half h (hm.half.mapsTo hp)).1
  holo := by
    have h1 := (N17_2Chart.conformal (fun hp => pole_not (common_sub h hp).1) h.2.2.2.2.1).1
    intro z hz
    have h2 := hm.at hz
    have h3 := (h1 _ h2.2).differentiableAt (QuantumZipper.isOpen_H.mem_nhds h2.2)
    refine ((h3.comp z (hm.hol z hz)).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [QuantumZipper.isOpen_H.mem_nhds hz] with w hw
    show value (P.core (m (pt w))) = value (P.core (pt (localCoord m w)))
    rw [← (hm.at hw).1]
  closedW := wall_closed h
  upW := fun p hp => (core_half h (hm.half.mapsTo hp)).2
  bd := fun x hx => core_bd h (hm.closed (real_mem x)) (fun h1 => by
    obtain ⟨p, hp, e⟩ := hm.half.surjOn h1
    exact real_not x (hm.bij.1 e ▸ hp)) hx
  conn := hE
  sub := hE1
  pE := hE2
  qE := hE3
  dis := fun z hz hW => hE4 _ (hm.closed (mem_closed.2 hz))
    (fun e => OnePoint.coe_ne_infty _ (hm.bij.1 e)) hW

/-- The pole is a point of the core. -/
theorem leg_core (h : P.valid N B δ) {m : SphereMap} (hm : Mob m) (hp : P.core (m pole) = pole) :
    Leg (P.core ∘ m) P.wall {pole} :=
  leg_of h hm isPreconnected_singleton (singleton_subset_iff.2 pole_mem) rfl hp fun _ hp' hne _ e =>
    hne (core_inj h hp' (hm.closed pole_mem) ((mem_singleton_iff.1 e).trans hp.symm))

end IGBlueprint.Lib.N11_1FinSta
