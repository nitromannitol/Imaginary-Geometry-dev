import IGBlueprint.Lib.N64_8FinDefs
import IGBlueprint.Lib.N51_1FinTreCod
import IGBlueprint.Lib.N51_1FinCel
import IGBlueprint.Lib.N47_2FinOff
import IGBlueprint.Lib.N61_2FinBas

/-!
# Node 64.8: the radial path and its lift

`P_run`: the projection of the lift is the path. `past_eq`, `dom_eq`: the past and the region of the target. `tail`: the later path stays in the
closure of the region. `enters`: the path enters its region at once after every time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N64_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N49_3Fin (toH continuous_toH toH_mem_half comp_toH)
open IGBlueprint.Lib.N51_1Fin (toH_zero)
open IGBlueprint.Lib.N51_1Fin.Tre (toH_inj)
open IGBlueprint.Lib.N57_2Fin (Kap liftC wp lc)

local notation "I" => unitInterval

/-- The region of the target at the time `s`. -/
def Dm (u : ℂ) (r : Radial) (s : ℝ≥0) : Set Sph := toH u '' r.dom s

variable {u : ℂ} {r : Radial} {κ : ℝ≥0 → ℝ}

theorem cover_run (hA : AllGen r.W) (h0 : r.W 0 = 2 * u.arg) (k : Kap r κ) (s : ℝ≥0) :
    coverDisk u ((liftC r).run (κ s)) = pt (r.tip s) := by
  rw [k.run, N57_2Fin.cover_wp, N57_2Fin.lc_exp hA u h0]

theorem P_run (hA : AllGen r.W) (h0 : r.W 0 = 2 * u.arg) (k : Kap r κ) (s : ℝ≥0) :
    coverIn u ((liftC r).run (κ s)) = toH u (r.tip s) := congrArg (diskToHalf u) (cover_run hA h0 k s)

theorem P_zero (u : ℂ) : coverIn u (pt 0) = pt u := by
  show diskToHalf u (coverDisk u (pt 0)) = pt u
  rw [show coverDisk u (pt 0) = pt 0 from ite_eq_left rfl]; exact toH_zero u

theorem P_eq_u (hu : u ∈ H) {z : Sph} (h : coverIn u z = pt u) : z = pt 0 := by
  by_contra hz
  have h1 : coverIn u z = toH u (cis (2*u.arg)*Complex.exp (coverTurn (value z))) := by
    show diskToHalf u (coverDisk u z) = _
    rw [show coverDisk u z = _ from ite_eq_right hz]; rfl
  rw [h1, ← toH_zero u] at h
  exact mul_ne_zero (N60_2Fin.cis_ne _) (Complex.exp_ne_zero _) (toH_inj hu h)

theorem kap_nonneg (k : Kap r κ) (s : ℝ≥0) : 0 ≤ κ s := by rw [← k.zero]; exact k.mono.monotone bot_le
theorem kap_I (k : Kap r κ) (s : ℝ≥0) : κ s ∈ I := ⟨kap_nonneg k s, (k.lt s).le⟩

/-- **The past.** -/
theorem past_eq (hA : AllGen r.W) (h0 : r.W 0 = 2 * u.arg) (k : Kap r κ) (s : ℝ≥0) :
    coverIn u '' ((liftC r).run '' Icc 0 (κ s)) = toH u '' r.trace s := by
  ext y; constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    obtain ⟨v, rfl⟩ := k.surj t ⟨ht.1, ht.2.trans_lt (k.lt s)⟩
    exact ⟨_, ⟨v, ⟨bot_le, k.mono.le_iff_le.1 ht.2⟩, rfl⟩, (P_run hA h0 k v).symm⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨_, ⟨κ v, ⟨kap_nonneg k v, k.mono.monotone hv.2⟩, rfl⟩, P_run hA h0 k v⟩

theorem dom_comp (hw : Whole r) (s : ℝ≥0) : r.dom s = connectedComponentIn (D \ r.trace s) 0 := (hw.gen s).2.2.2.2.2

theorem zero_dom (hw : Whole r) (s : ℝ≥0) : (0 : ℂ) ∈ r.dom s := by rw [dom_comp hw]; exact mem_connectedComponentIn (hw.zero_mem s)

theorem dom_eq (hw : Whole r) (hu : u ∈ H) (s : ℝ≥0) : Dm u r s = connectedComponentIn (half \ toH u '' r.trace s) (pt u) := by
  unfold Dm
  rw [dom_comp hw, comp_toH hu (fun z hz => N47_2Fin.trace_norm hw s hz) (hw.zero_mem s), toH_zero]

theorem u_mem (hw : Whole r) (hu : u ∈ H) (s : ℝ≥0) : pt u ∈ Dm u r s := ⟨0, zero_dom hw s, toH_zero u⟩

theorem trace_closed (hw : Whole r) (s : ℝ≥0) : IsCompact (r.trace s) := isCompact_Icc.image hw.tip_cont

theorem past_closed (hw : Whole r) (hu : u ∈ H) (s : ℝ≥0) : IsClosed (toH u '' r.trace s) :=
  ((trace_closed hw s).image (continuous_toH hu)).isClosed

theorem dm_open (hw : Whole r) (hu : u ∈ H) (s : ℝ≥0) : IsOpen (Dm u r s) := by
  rw [dom_eq hw hu]
  exact (N17_2Far.isOpen_half.sdiff (past_closed hw hu s)).connectedComponentIn

theorem dm_sub (hw : Whole r) (hu : u ∈ H) (s : ℝ≥0) : Dm u r s ⊆ half \ toH u '' r.trace s := by
  rw [dom_eq hw hu]; exact connectedComponentIn_subset _ _

theorem dm_conn (hw : Whole r) (hu : u ∈ H) (s : ℝ≥0) : IsPreconnected (Dm u r s) := by
  rw [dom_eq hw hu]; exact isPreconnected_connectedComponentIn

/-- A connected set off the past which meets the region is in it. -/
theorem in_dm (hw : Whole r) (hu : u ∈ H) {s : ℝ≥0} {A : Set Sph} (hA : IsPreconnected A) (hs : A ⊆ half \ toH u '' r.trace s)
    (hm : (A ∩ Dm u r s).Nonempty) : A ⊆ Dm u r s := by
  obtain ⟨y, h1, h2⟩ := hm
  have h3 := h2
  rw [dom_eq hw hu] at h2 ⊢
  rw [connectedComponentIn_eq h2]
  exact hA.subset_connectedComponentIn h1 hs

/-- **The region of the target** is the active region. -/
theorem active_dm (hw : Whole r) (hu : u ∈ H) (s : ℝ≥0) : activeRegion half (pt u) (toH u '' r.trace s) = Dm u r s := by
  have h1 := dm_sub hw hu s (u_mem hw hu s)
  unfold activeRegion
  rw [ite_eq_right h1.2]
  ext y; constructor
  · rintro ⟨hy, hc⟩
    have h2 : IsOpen (Dm u r s) := dm_open hw hu s
    obtain ⟨x, hx, hx'⟩ := mem_closure_iff.1 hc _ h2 (u_mem hw hu s)
    exact in_dm hw hu isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) ⟨x, hx', hx⟩ (mem_connectedComponentIn hy)
  · intro hy
    refine ⟨dm_sub hw hu s hy, subset_closure ?_⟩
    rw [dom_eq hw hu] at hy
    rw [← connectedComponentIn_eq hy]
    exact mem_connectedComponentIn h1

/-- **The later path stays in the closure of the region.** -/
theorem tail (hw : Whole r) (hA : AllGen r.W) (hu : u ∈ H) {s t : ℝ≥0} (hst : s ≤ t) : toH u (r.tip t) ∈ closure (Dm u r s) := by
  have h1 : r.tip t = r.inv s ((r.rest s).tip (t - s)) := by
    have := RadSew.radialTip_add hA.cont (s := s) (r := t - s) (hA.gen0 s).1 (hA.gen s (t - s)).1
    rw [add_tsub_cancel_of_le hst] at this
    exact this
  have h2 : r.tip t ∈ closure (r.dom s) := by
    rw [h1, dom_comp hw]
    refine hw.inv_mem_closure s ?_
    rw [show closure D = Metric.closedBall (0 : ℂ) 1 from closure_ball _ one_ne_zero, mem_closedBall_zero_iff]
    exact (N61_2Fin.whole_rest hw hA s).tip_mem _
  exact image_closure_subset_closure_image (continuous_toH hu) ⟨_, h2, rfl⟩

/-- The regions decrease. -/
theorem dm_anti (hw : Whole r) (hu : u ∈ H) {s t : ℝ≥0} (hst : s ≤ t) : Dm u r t ⊆ Dm u r s :=
  in_dm hw hu (dm_conn hw hu t) ((dm_sub hw hu t).trans (sdiff_subset_sdiff_right (image_mono (image_mono (Icc_subset_Icc_right hst)))))
    ⟨_, u_mem hw hu t, u_mem hw hu s⟩

/-- **The path enters its region at once.** -/
theorem enters (hw : Whole r) (hA : AllGen r.W) (hu : u ∈ H) {s t : ℝ≥0} (hst : s < t) : ∃ v ∈ Ioo s t, toH u (r.tip v) ∈ Dm u r s := by
  by_contra hno
  push Not at hno
  have ho := dm_open hw hu s
  have hc : Continuous fun v => toH u (r.tip v) := (continuous_toH hu).comp hw.tip_cont
  have ht : toH u (r.tip t) ∉ Dm u r s := fun h => by
    have h1 : ∀ᶠ v in 𝓝[<] t, toH u (r.tip v) ∈ Dm u r s := (hc.continuousAt.eventually (ho.mem_nhds h)).filter_mono nhdsWithin_le_nhds
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨s, hst⟩
    obtain ⟨v, h2, h3⟩ := (h1.and (Ioo_mem_nhdsLT hst)).exists
    exact hno v h3 h2
  have h2 : Dm u r s ⊆ half \ toH u '' r.trace t := fun y hy => ⟨(dm_sub hw hu s hy).1, by
    rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    rcases le_or_gt v s with h | h
    · exact (dm_sub hw hu s hy).2 ⟨_, ⟨v, ⟨bot_le, h⟩, rfl⟩, rfl⟩
    · rcases hv.2.lt_or_eq with h' | rfl
      · exact hno v ⟨h, h'⟩ hy
      · exact ht hy⟩
  have h3 : Dm u r s = Dm u r t := (in_dm hw hu (dm_conn hw hu s) h2 ⟨_, u_mem hw hu s, u_mem hw hu t⟩).antisymm (dm_anti hw hu hst.le)
  exact hst.ne (N49_1Fin.dom_maps hA.cont hA.cont ((toH_inj hu).image_injective h3)).1

end IGBlueprint.Lib.N64_8Fin
