import IGBlueprint.Lib.N68_1FinErl
import IGBlueprint.Lib.N68_1FinBas
import IGBlueprint.Lib.N60_4FinCvr

/-!
# Node 68.1: the early band of the frame in the cover

`disc_holes`: a homeomorphism of the closed disc keeps the complement of a closed set connected. `begin_of`: the banks from a cut on.
`exists_early`: the band of the frame before the entrance of the cell, seen in the disc with `u` at the centre, and its lift.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N68_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N57_1Fin (Cut)
open IGBlueprint.Lib.N57_2Fin (Rest fmem cutI cut_first exists_rest simple_move band_closed bank_through ends_of cut_move Is comp_adh)
open IGBlueprint.Lib.N60_4Fin (Up exists_up)

local notation "I" => unitInterval

variable {Z T : BankPair} {X : Curve} {a : ℝ}

theorem disc_holes {Φ : SphereMap} {E : Set Sph} (hc : ContinuousOn Φ (closure disc)) (hi : InjOn Φ (closure disc)) (hm : MapsTo Φ (closure disc) (closure disc))
    (hs : disc ⊆ Φ '' disc) (hEc : IsClosed E) (hE : E ⊆ closure disc) (hn : IsPreconnected Eᶜ) : IsConnected (Φ '' E)ᶜ := by
  have hFc : IsClosed (Φ '' E) := (hEc.isCompact.image_of_continuousOn (hc.mono hE)).isClosed
  have hFs : Φ '' E ⊆ closure disc := by rintro _ ⟨x, hx, rfl⟩; exact hm (hE hx)
  have hFp : pole ∉ Φ '' E := fun h => pole_cdisc (hFs h)
  have hdo : IsOpen disc := isRegion_disc.1
  suffices key : ∀ p ∉ Φ '' E, p ∈ connectedComponentIn (Φ '' E)ᶜ pole by
    rw [show (Φ '' E)ᶜ = connectedComponentIn (Φ '' E)ᶜ pole from Subset.antisymm key (connectedComponentIn_subset _ _)]
    exact isConnected_connectedComponentIn_iff.2 hFp
  intro p hp
  by_contra hno
  set V := connectedComponentIn (Φ '' E)ᶜ p with hV
  have hpV : p ∈ V := mem_connectedComponentIn hp
  have hVo : IsOpen V := hFc.isOpen_compl.connectedComponentIn
  have hVs : V ⊆ (Φ '' E)ᶜ := connectedComponentIn_subset _ _
  have hVd : V ⊆ closure disc := fun x hx => by
    by_contra h1
    have h2 := connectedComponentIn_mono pole (compl_subset_compl.2 hFs) (outside_conn h1)
    rw [connectedComponentIn_eq h2, ← connectedComponentIn_eq hx] at hno
    exact hno hpV
  have hVd' : V ⊆ disc := fun x hx => by
    obtain ⟨z, hz⟩ : ∃ z, pt z = x := ⟨_, pt_value fun e => pole_cdisc (e ▸ hVd hx)⟩
    subst hz
    have h1 : pt ⁻¹' V ⊆ closedBall 0 1 := fun w hw => mem_closedBall_zero_iff.2 (mem_cdisc.1 (hVd hw))
    have h2 := interior_maximal h1 (hVo.preimage OnePoint.continuous_coe) hx
    rw [interior_closedBall _ one_ne_zero] at h2
    exact ⟨z, h2, rfl⟩
  have hfrV : ∀ x ∈ closure V, x ∉ V → x ∈ Φ '' E := fun x hx hx' => by
    by_contra h1; exact hx' (comp_adh hx h1 hp)
  have hWo : IsOpen (disc ∩ Φ ⁻¹' V) := (hc.mono subset_closure).isOpen_inter_preimage hdo hVo
  have hfr : frontier (disc ∩ Φ ⁻¹' V) ⊆ E := fun x hx => by
    rw [hWo.frontier_eq] at hx
    have hxc : x ∈ closure disc := closure_mono inter_subset_left hx.1
    have h1 : Φ x ∈ closure V := closure_mono (by rintro _ ⟨w, hw, rfl⟩; exact hw.2)
      (((hc x hxc).mono (inter_subset_left.trans subset_closure)).mem_closure_image hx.1)
    by_cases h2 : Φ x ∈ V
    · obtain ⟨y, hy, e⟩ := hs (hVd' h2)
      obtain rfl : y = x := hi (subset_closure hy) hxc e
      exact absurd ⟨hy, h2⟩ hx.2
    · obtain ⟨b, hb, e⟩ := hfrV _ h1 h2
      exact hi (hE hb) hxc e ▸ hb
  obtain ⟨x, hx, e⟩ := hs (hVd' hpV)
  have hxV : x ∈ disc ∩ Φ ⁻¹' V := ⟨hx, by show Φ x ∈ V; rw [e]; exact hpV⟩
  have h1 := N14_1.subset_of_frontier hn hWo (fun v hv hv' => hv (hfr hv')) ⟨x, fun h => hVs hpV (e ▸ mem_image_of_mem _ h), hxV⟩
  exact pole_cdisc (subset_closure (h1 (fun h => pole_cdisc (hE h) : pole ∈ Eᶜ)).1)

/-- The banks from the point `X a` on. -/
def Eb (Z : BankPair) (X : Curve) (a : ℝ) : BankPair := fun s => (Z s).part ((Z s).firstTime {X.run a}) 1

theorem begin_of (h : Z.ordered X) (hc : Cut X.run a) : Begin Z (Eb Z X a) X (X.part 0 a) a := by
  have hE := ends_of h
  have hm := bank_through (pre_of_ordered h) hc
  refine ⟨hc, exists_rest (cut_move hc) ⟨le_rfl, zero_le_one⟩ (cutI hc) hc.1.1, fun s => ⟨_, first_run (hm s), ?_⟩⟩
  refine exists_rest (simple_move (h.1 s).1) (fmem _ _) ⟨zero_le_one, le_rfl⟩ ((fmem _ _).2.lt_of_ne fun e => ?_)
  have h1 := first_run (hm s)
  rw [e] at h1
  have h2 : X.run 0 = X.run a := (h.1 s).2.2.symm.trans h1
  exact hc.1.1.ne (hc.2 0 ⟨le_rfl, hc.1.1.le⟩ a ⟨le_rfl, hc.1.2.le⟩ h2).1

theorem early_is (h : Is Z X) (hc : Cut X.run a) : Is (Eb Z X a) (X.part 0 a) := by
  obtain ⟨h1, h2, h3⟩ := early_ordered h.ord (begin_of h.ord hc)
  exact ⟨h1, h3.trans h.sub, fun C hC => h.disk C (h2 ▸ hC : C ∈ early Z.disks X a).1⟩

theorem eb_trace (s : Side) : (Eb Z X a s).trace = (Z s).run '' Icc ((Z s).firstTime {X.run a}) 1 :=
  N15_1.trace_part _ (fmem _ _).1 (fmem _ _).2 le_rfl

/-! ### The frame seen from the target -/

section Frame

variable {d : TargetFrame} {u : ℂ} {C : Chamber} {D₀ : RoundCell}

/-- The map of the half-plane to the disc. -/
def hd' (u y : ℂ) : ℂ := N33_1Fin.hd u y

/-- The frame in the disc with `u` at the centre. -/
def fr (d : TargetFrame) (u : ℂ) : SphereMap := roundIn u ∘ d.toParent

variable (S : Sit d u C D₀)
include S

theorem Sit.fr_cont : ContinuousOn (fr d u) (closure disc) :=
  (continuousOn_roundIn S.hu).comp (N64_2Fin.par_cont S.he S.he0).continuousOn fun _ hx => by
    rw [← N64_2Fin.par_image S.he S.he0]; exact mem_image_of_mem _ hx

theorem Sit.par_mem {x : Sph} (hx : x ∈ closure disc) : d.toParent x ∈ closure half := by
  rw [← N64_2Fin.par_image S.he S.he0]; exact mem_image_of_mem _ hx

/-- Back to the half-plane. -/
theorem Sit.fr_back {x : Sph} (hx : x ∈ closure disc) : diskToHalf u (fr d u x) = d.toParent x := (dth_roundIn S.hu (S.par_mem hx)).2

theorem Sit.fr_inj : InjOn (fr d u) (closure disc) := fun x hx y hy e =>
  N64_2Fin.par_inj S.he S.he0 hx hy (by rw [← S.fr_back hx, e, S.fr_back hy])

theorem Sit.fr_maps : MapsTo (fr d u) (closure disc) (closure disc) := fun x hx => (dth_roundIn S.hu (S.par_mem hx)).1

theorem Sit.fr_onto : disc ⊆ fr d u '' disc := fun x hx => by
  have h1 := bijOn_roundIn S.hu
  obtain ⟨y, hy, rfl⟩ := h1.surjOn hx
  rw [← N64_2Fin.par_open S.he S.he0] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  exact ⟨z, hz, rfl⟩

theorem Sit.fr_conf {z : ℂ} (hz : pt z ∈ disc) : fr d u (pt z) ≠ pole ∧ DifferentiableAt ℂ (localCoord (fr d u)) z := by
  refine ⟨fun e => pole_cdisc (e ▸ S.fr_maps (subset_closure hz)), ?_⟩
  obtain ⟨h1, h2⟩ := N64_2Fin.par_diff S.he S.he0 hz
  have hh : ∀ {y : ℂ}, pt y ∈ disc → pt (localCoord d.toParent y) = d.toParent (pt y) ∧ localCoord d.toParent y ∈ H := fun {y} hy => by
    have h3 := pt_value (N64_2Fin.par_diff S.he S.he0 hy).1
    refine ⟨h3, N57_2Fin.pt_half.1 ?_⟩
    rw [show pt (localCoord d.toParent y) = d.toParent (pt y) from h3, ← N64_2Fin.par_open S.he S.he0]; exact mem_image_of_mem _ hy
  have h3 : (hd' u ∘ localCoord d.toParent) =ᶠ[𝓝 z] localCoord (fr d u) := by
    filter_upwards [(isRegion_disc.1.preimage OnePoint.continuous_coe).mem_nhds hz] with y hy
    obtain ⟨h4, h5⟩ := hh hy
    show hd' u (localCoord d.toParent y) = value (roundIn u (d.toParent (pt y)))
    rw [← h4, roundIn_pt S.hu (le_of_lt h5)]; rfl
  refine DifferentiableAt.congr_of_eventuallyEq ?_ h3.symm
  refine DifferentiableAt.comp (g := hd' u) z ?_ h2
  have h6 : (0:ℝ) < (localCoord d.toParent z).im := (hh hz).2
  have h7 : 0 < u.im := S.hu
  have h8 : localCoord d.toParent z - star u ≠ 0 := fun e => by
    rw [sub_eq_zero.1 e] at h6
    have : (star u).im = -u.im := rfl
    linarith
  unfold hd' N33_1Fin.hd
  fun_prop (disch := assumption)

end Frame

end IGBlueprint.Lib.N68_1Fin
