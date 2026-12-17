import IGBlueprint.Lib.N30_1Disk

/-! A disk slit with just one boundary attachment leaves a single face. -/

set_option autoImplicit false

open Set Topology Metric
open InteractingSLE.Foundations.ThetaCurve

namespace IGBlueprint.Lib.N30_1OneEndedSlit

open N30_1Disk (e norm_e continuous_e exists_angles eq_of_e_eq)

private theorem isPreconnected_punctured_circle {a : ℂ} (ha : a ∈ sphere (0 : ℂ) 1) :
    IsPreconnected (sphere (0 : ℂ) 1 \ {a}) := by
  let α := Complex.arg a
  have ha' : e α = a := by
    have h := Complex.norm_mul_exp_arg_mul_I a
    rwa [mem_sphere_zero_iff_norm.mp ha, Complex.ofReal_one, one_mul] at h
  have hEq : e '' Ioo α (α + 2 * Real.pi) = sphere (0 : ℂ) 1 \ {a} := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨mem_sphere_zero_iff_norm.mpr (norm_e t), ?_⟩
      intro h
      obtain ⟨k, hk⟩ := eq_of_e_eq ((mem_singleton_iff.mp h).trans ha'.symm)
      have hp := Real.two_pi_pos
      have hlt : (0 : ℝ) < k := by nlinarith [ht.1]
      have hgt : (k : ℝ) < 1 := by nlinarith [ht.2]
      have h1 : (0 : ℤ) < k := by exact_mod_cast hlt
      have h2 : k < (1 : ℤ) := by exact_mod_cast hgt
      omega
    · rintro ⟨hz, hne⟩
      obtain ⟨β, L, hL, hL2, hβ, hz'⟩ := exists_angles ha hz
        (fun h => hne (mem_singleton_iff.mpr h.symm))
      obtain ⟨k, hk⟩ := eq_of_e_eq (hβ.symm.trans ha'.symm)
      refine ⟨α + L, ⟨by linarith, by linarith⟩, ?_⟩
      rw [hz', hk, add_right_comm, N30_1Disk.e_add_int]
  rw [← hEq]
  exact isPreconnected_Ioo.image e continuous_e.continuousOn

/-- A component occupies a relatively open set of the circle away from the slit. -/
private theorem isOpen_boundary_piece {w : ℝ → ℂ} (hwc : ContinuousOn w (Icc 0 1))
    {z : ℂ} {B : Set ℂ} (hB : B ⊆ sphere (0 : ℂ) 1 \ arc w) :
    IsOpen {p : B | (p : ℂ) ∈ closure (connectedComponentIn (ball (0 : ℂ) 1 \ arc w) z)} := by
  let E := ball (0 : ℂ) 1 \ arc w
  let C := connectedComponentIn E z
  rw [Metric.isOpen_iff]
  intro p hp
  change (p : ℂ) ∈ closure C at hp
  have hclosed := (isCompact_Icc.image_of_continuousOn hwc).isClosed
  obtain ⟨r, hr, havoid⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl (p : ℂ) (hB p.2).2
  let N := ball (p : ℂ) r ∩ ball (0 : ℂ) 1
  have hNE : N ⊆ E := fun _ hy => ⟨hy.2, havoid hy.1⟩
  obtain ⟨y, hyB, hyC⟩ := mem_closure_iff.mp hp _ isOpen_ball (mem_ball_self hr)
  have hyN : y ∈ N := ⟨hyB, (connectedComponentIn_subset _ _ hyC).1⟩
  have hNC : N ⊆ C := by
    rw [show C = connectedComponentIn E y from connectedComponentIn_eq hyC]
    exact ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected.subset_connectedComponentIn
      hyN hNE
  refine ⟨r, hr, fun q hqp => closure_mono hNC ?_⟩
  have hqD : (q : ℂ) ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero]
    exact sphere_subset_closedBall (hB q.2).1
  refine mem_closure_iff.mpr fun U hU hq => ?_
  have hqb : (q : ℂ) ∈ ball (p : ℂ) r := hqp
  obtain ⟨x, hx, hxD⟩ := mem_closure_iff.mp hqD (U ∩ ball (p : ℂ) r)
    (hU.inter isOpen_ball) ⟨hq, hqb⟩
  exact ⟨x, hx.1, hx.2, hxD⟩

/-- The disk minus an injective arc in its closure is connected if its free circle is
preconnected. Every component reaches the free circle. At any such point a small convex
neighborhood inside the disk can belong to only one component. -/
theorem isConnected_disk_diff_of_free_circle {w : ℝ → ℂ}
    (hwc : ContinuousOn w (Icc 0 1)) (hwi : InjOn w (Icc 0 1))
    (hwD : arc w ⊆ closedBall (0 : ℂ) 1)
    (hB : IsPreconnected (sphere (0 : ℂ) 1 \ arc w))
    (hn : (ball (0 : ℂ) 1 \ arc w).Nonempty) : IsConnected (ball (0 : ℂ) 1 \ arc w) := by
  let E := ball (0 : ℂ) 1 \ arc w
  let B := sphere (0 : ℂ) 1 \ arc w
  let : PreconnectedSpace B := isPreconnected_iff_preconnectedSpace.mp hB
  obtain ⟨z, hz⟩ := hn
  let C := connectedComponentIn E z
  let T : Set B := {p | (p : ℂ) ∈ closure C}
  have hC : IsComp E C := ⟨z, hz, rfl⟩
  have hT : IsClopen T := ⟨isClosed_closure.preimage continuous_subtype_val,
    isOpen_boundary_piece hwc subset_rfl⟩
  obtain ⟨p, hp, hpa, hpC⟩ := N30_1Disk.exists_free_boundary_point hwc hwi hwD hC
  have hnT : T.Nonempty := ⟨⟨p, hp, hpa⟩, hpC⟩
  have hfull : T = univ := (isClopen_iff.mp hT).resolve_left hnT.ne_empty
  have hEq : C = E := by
    refine (connectedComponentIn_subset _ _).antisymm fun y hy => ?_
    have hCy : IsComp E (connectedComponentIn E y) := ⟨y, hy, rfl⟩
    obtain ⟨q, hq, hqa, hqCy⟩ := N30_1Disk.exists_free_boundary_point hwc hwi hwD hCy
    have hqC : q ∈ closure C := show (⟨q, hq, hqa⟩ : B) ∈ T from hfull.symm ▸ mem_univ _
    change y ∈ C
    rw [N30_1Disk.comp_eq_of_closure hwc hC hCy hqa hqC hqCy]
    exact mem_connectedComponentIn hy
  change IsConnected E
  rw [← hEq]
  exact isConnected_connectedComponentIn_iff.mpr hz

/-- A simple arc meeting the unit circle in exactly one point does not split the disk. -/
theorem isConnected_disk_diff_one_boundary_point {w : ℝ → ℂ} {a : ℂ}
    (hwc : ContinuousOn w (Icc 0 1)) (hwi : InjOn w (Icc 0 1))
    (hwD : arc w ⊆ closedBall (0 : ℂ) 1)
    (ha : sphere (0 : ℂ) 1 ∩ arc w = {a}) : IsConnected (ball (0 : ℂ) 1 \ arc w) := by
  have haS : a ∈ sphere (0 : ℂ) 1 := (show a ∈ sphere (0 : ℂ) 1 ∩ arc w from
    ha.symm ▸ mem_singleton a).1
  have hB : sphere (0 : ℂ) 1 \ arc w = sphere (0 : ℂ) 1 \ {a} := by
    rw [← ha]
    ext z
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  have hpre : IsPreconnected (sphere (0 : ℂ) 1 \ arc w) := hB.symm ▸
    isPreconnected_punctured_circle haS
  have hminus : -a ∈ sphere (0 : ℂ) 1 \ arc w := by
    rw [hB]
    have ha1 := mem_sphere_zero_iff_norm.mp haS
    refine ⟨mem_sphere_zero_iff_norm.mpr (by simpa using ha1), ?_⟩
    intro he
    have haz : a = 0 := by linear_combination (mem_singleton_iff.mp he) / (-2 : ℂ)
    simp [haz] at ha1
  have hclosed := (isCompact_Icc.image_of_continuousOn hwc).isClosed
  have hcl : -a ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero]
    exact sphere_subset_closedBall hminus.1
  obtain ⟨z, hzC, hzD⟩ := mem_closure_iff.mp hcl _ hclosed.isOpen_compl hminus.2
  exact isConnected_disk_diff_of_free_circle hwc hwi hwD hpre ⟨z, hzD, hzC⟩

end IGBlueprint.Lib.N30_1OneEndedSlit
