import IGBlueprint.Lib.N66_3FinTcd
import IGBlueprint.Lib.N66_3FinMid
import IGBlueprint.Lib.N66_2FinGrw
import IGBlueprint.Lib.N66_2FinMir
import IGBlueprint.Lib.N64_8FinRad

/-!
# Node 66.3: the inclusion of the open side of a traversal in the disk behind the radial past

`Grd`: what is used of a traversal in the clock of its capacity. `Trv.grd`: it holds with the driver of the half path. The first part repeats the
argument of `N66_2Fin.growStep`, since the driver is needed here.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N66_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.RadSew
open IGBlueprint.Lib.N64_8Fin (Tra)
open IGBlueprint.Lib.N66_2Fin
open IGBlueprint.Lib.N29_4Fin (Drv Kf Gf)
open IGBlueprint.Lib.N23_1Fin (AllGen ForceEq traceSet traceSet_disjoint)
open IGBlueprint.Lib.N29_8Fin (Fi Fi_lim Fi_conf)
open IGBlueprint.Lib.N9_4Fin (mem_shut)
open IGBlueprint.Lib.N49_3Fin (toH)
open IGBlueprint.Lib.N51_1Fin.Tre (toH_inj)
open IGBlueprint.Lib.N33_1Fin (dh)

/-- The inclusion in the clock of the capacity. -/
def Gi (j : Tra) (t : ℝ≥0) (z : ℂ) : ℂ := value (opening j t (pt z))

/-- **What is used of a traversal.** -/
structure Grd (r : Radial) (j : Tra) (W : ℝ≥0 → ℝ) : Prop where
  loc : Loc W (edge j .left) (edge j .right) r.W (globalTime j) (Gi j)
  drv : ∀ T, ∃ u, Drv (hatX j) u W T
  edg : ∀ e t, (hatX j).edge e t = edge j e t
  incl : ∀ t, ∀ y ∈ H, j.P (j.F (pt (Fi (hatX j) t y))) = pt (dh j.d.u (radialInv r.W (globalTime j t) (Gi j t y)))
  reg : ∀ t, j.P '' (j.F '' (pt '' (H \ Kf (hatX j) t))) = pt '' Od j.d.u r.W (globalTime j t) ∩ j.P '' j.C.U

variable {r : Radial} {j : Tra}

theorem toH_dh {u v : ℂ} (hu : u ∈ H) (hv : v ∈ D) : toH u v = pt (dh u v) := by
  have := N33_1Fin.localCoord_diskToHalf (u := u) hv
  obtain ⟨z, -, hz⟩ := N49_3Fin.toH_mem_half hu hv
  rw [← this]; show _ = pt (value (toH u v)); rw [← hz]; rfl

/-- **The local form of a traversal with the driver of its half path** (as `N66_2Fin.growStep`). -/
theorem loc_of (hu : j.d.u ∈ H) (hA : AllGen (Fusion.r j.d).W) (hv : j.raw.valid) (hcs : StrictMono j.raw.cap) (hs : Function.Surjective j.raw.cap)
    (hσ : StrictMono j.radialTime) (hσc : Continuous j.radialTime) {W : ℝ≥0 → ℝ} (hW : j.raw.driven W) (hacc : ∀ q, j.accessible q (W q)) :
    Loc (fun t => W (rho j.raw t)) (edge j .left) (edge j .right) (Fusion.r j.d).W (globalTime j) (Gi j) := by
  have hinc : ∀ q, j.inclusion q (j.inc q) := fun q => (hacc q).1
  have hρ := rho_strict hcs hs
  have htip : ∀ q, value (j.inc q (pt (W q))) = cis ((Fusion.r j.d).W (j.radialTime q)) := fun q => by
    rw [show j.inc q (pt (W q)) = cpt _ from (hacc q).2.2.2.2.2.1]; rfl
  have hpath : ∀ q, j.P (j.F (pt (j.raw.η q))) = toH j.d.u ((Fusion.r j.d).tip (j.radialTime q)) := fun q => by
    rw [← tip_eq_of hv hcs hW q, ← inc_eq (hinc q) hv (by simp), htip q]; rfl
  have hcirc : ∀ t, ∀ y ∈ Ioo (edge j .left t) (edge j .right t), value (j.inc (rho j.raw t) (pt y)) ∈ circle := fun t y hy => by
    set q := rho j.raw t with hq
    obtain ⟨h1, h2⟩ := inc_pt (hinc q) (z := (y : ℂ)) (by simp)
    by_contra hn
    have hD : value (j.inc q (pt y)) ∈ D := by
      refine mem_ball_zero_iff.2 (lt_of_le_of_ne ?_ fun e => hn (mem_sphere_zero_iff_norm.2 e))
      rwa [D, closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at h2
    obtain ⟨q', hq', e⟩ := Fi_mid_of hv hcs hW hy
    have h3 := inc_eq (hinc q) hv (z := (y : ℂ)) (by simp)
    rw [show Fi j.raw q y = j.raw.η q' from e.symm, hpath q'] at h3
    have h4 := toH_inj hu h3
    have h5 := (RadGen.bijOn_radialInv (contW hA.cont (j.radialTime q))).mapsTo hD
    rw [h4] at h5
    exact traceSet_disjoint (hA.gen0 (j.radialTime q)) (Or.inr ⟨_, ⟨zero_le, hσ.monotone hq'.2⟩, rfl⟩) h5
  exact
    { driver := loc_cont hv hcs hs hW
      gen := hA
      clock := hσ.comp hρ
      clockC := hσc.comp (rho_cont hcs hs)
      cont := fun t z hz => by
        have h1 := (hinc (rho j.raw t)).1 (pt z) (mem_shut.2 hz)
        have h2 : ContinuousAt value (j.inc (rho j.raw t) (pt z)) := by
          rw [← (inc_pt (hinc (rho j.raw t)) hz).1]; exact N1_1.continuousAt_value _
        have h3 : ContinuousWithinAt (fun v : ℂ => j.inc (rho j.raw t) (pt v)) {z | 0 ≤ z.im} z :=
          h1.comp OnePoint.continuous_coe.continuousWithinAt fun v hv => mem_shut.2 hv
        exact ContinuousAt.comp_continuousWithinAt (f := fun v : ℂ => j.inc (rho j.raw t) (pt v)) (g := value) h2 h3
      diff := fun t => (hinc (rho j.raw t)).2.2.2.1
      inD := fun t z hz => by
        obtain ⟨g, hg, e⟩ := (hinc (rho j.raw t)).2.2.1 (show pt z ∈ half from ⟨z, hz, rfl⟩)
        show value (j.inc (rho j.raw t) (pt z)) ∈ D
        rw [← e]; exact hg
      tip := fun t => htip _
      step := fun s t hst X hX hH => by
        have hst' : (s : ℝ) ≤ t := NNReal.coe_le_coe.2 hst
        have hs1 : X s ∈ H := hH s ⟨le_rfl, hst'⟩
        have ht1 : X t ∈ H := hH t ⟨hst', le_rfl⟩
        have h1 := inner_flow hv hcs hs hW hst hX ht1
        have h2 := inc_eq (hinc (rho j.raw s)) hv (le_of_lt hs1)
        have h3 := inc_eq (hinc (rho j.raw t)) hv (le_of_lt ht1)
        rw [h1, ← h3] at h2
        have h4 := toH_inj hu h2
        have hmem : ∀ q, ∀ z ∈ H, value (j.inc q (pt z)) ∈ D := fun q z hz => by
          obtain ⟨g, hg, e⟩ := (hinc q).2.2.1 (show pt z ∈ half from ⟨z, hz, rfl⟩)
          rw [← e]; exact hg
        have h5 : globalTime j s + (globalTime j t - globalTime j s) = globalTime j t := add_tsub_cancel_of_le (hσ.monotone (hρ.monotone hst))
        have h6 := radialInv_add hA.cont (s := globalTime j s) (r := globalTime j t - globalTime j s) (hmem (rho j.raw t) _ ht1)
        rw [h5] at h6
        exact (RadGen.injOn_radialInv (contW hA.cont (globalTime j s))) (hmem _ _ hs1)
          (radialInv_mem_D (continuous_shiftW hA.cont _) (hmem _ _ ht1)) (h4.trans h6)
      circ := hcirc
      mid := fun t => driven_mem_of hv hcs hW _
      start := by
        have h0 : ∀ d : Side, edge j d 0 = 0 := fun d => by
          show j.raw.edge d (rho j.raw 0) = 0
          rw [rho_zero hcs hv]
          exact ((n29_3 _ hv).2.2.2.2.2.1 d).1
        exact ⟨loc_zero hv hcs hW, h0 _, h0 _⟩
      right := fun s t hst X hX h => by
        have h' : X t < j.raw.edge .right (rho j.raw t) := h
        have := edge_flow hv hcs hs hW .right hst (X := X) (by simpa [Side.sign] using hX) (by simpa [Side.sign] using h')
        simp only [Side.sign, one_mul] at this
        exact this
      left := fun s t hst X hX h => by
        have h' : X t < -j.raw.edge .left (rho j.raw t) := h
        have := edge_flow hv hcs hs hW .left hst (X := X) (by simpa [Side.sign] using hX) (by simpa [Side.sign] using h')
        simp only [Side.sign, neg_one_mul] at this
        exact this }

/-- **The facts on a traversal.** -/
theorem Trv.grd (h : Trv r j) (hu : j.d.u ∈ H) : ∃ W, Grd r j W := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, W, -, hW, hacc⟩ := h.grow
  have hgen := h.gen
  have hr := h.rad
  have hL := loc_of hu (hr ▸ hgen : AllGen (Fusion.r j.d).W) g4 g5 g7 g8 g9 hW fun q => (hacc q).2
  refine ⟨fun t => W (rho j.raw t), hr ▸ hL, fun T => ?_, fun e t => (N44_2Fin.data_congr (h.track t)).2.2.2.2.1 e, fun t y hy => ?_, fun t => ?_⟩
  · -- the driver of the half path
    have hd := driven_drv_of g4 g5 hW (rho j.raw T)
    refine ⟨_, h.hval, hd.c, hd.z, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
    all_goals
      have ht' : rho j.raw t ≤ rho j.raw T := (rho_strict g5 g7).monotone ht
      obtain ⟨a1, a2, -, -, a5, -⟩ := N44_2Fin.data_congr (h.track t)
      have eK : Kf (hatX j) t = Kf j.raw (rho j.raw t) := congrArg InteractingSLE.fillH (h.track t)
    · rw [a2]; exact hd.eq _ ht'
    · rw [eK, a2]; exact hd.hullE _ ht'
    · have eG : Gf (hatX j) t = Gf j.raw (rho j.raw t) := by unfold Gf; rw [eK]
      rw [eK, a2, eG]; exact hd.mapE _ ht'
    · rw [a5, a5]; exact hd.mem _ ht'
  · -- the inclusion
    have h1 := inc_eq (hacc (rho j.raw t)).2.1 g4 (le_of_lt hy)
    have hD : value (j.inc (rho j.raw t) (pt y)) ∈ D := hL.inD t hy
    have hDi : radialInv r.W (globalTime j t) (Gi j t y) ∈ D := by
      exact radialInv_mem_D hgen.cont hD
    have e : Fi (hatX j) t = Fi j.raw (rho j.raw t) := by
      have a1 := (N44_2Fin.data_congr (h.track t)).1
      unfold Fi HalfPath.f HalfPath.data HalfPath.hydro; rw [a1]
    rw [e, ← h1, hr]
    exact toH_dh hu hDi
  · -- the open side
    obtain ⟨κ, k⟩ := N57_2Fin.exists_kap h.whole hgen
    set q := rho j.raw t with hq
    have h0 : 0 ≤ j.a := (N15_4Fin.ft_mem _ _).1
    have hb : j.b ≤ 1 := (N15_4Fin.ft_mem _ _).2
    have htm : j.time q ∈ Ico j.a j.b := N64_8Fin.tm_mem g1 q
    have eK : Kf (hatX j) t = Kf j.raw q := congrArg InteractingSLE.fillH (h.track t)
    have c1 : j.fromH q '' half = j.V (j.time q) := (hacc q).2.2.2.1.1.1.2.2.1.image_eq
    have c2 : j.fromH q '' half = j.F '' (pt '' (H \ Kf j.raw q)) := by
      show (j.F ∘ j.raw.f q) '' (pt '' H) = _
      have e1 : pt '' (H \ Kf j.raw q) = pt '' (Fi j.raw q '' H) := congrArg (pt '' ·) (Fi_conf g4 q).2.image_eq.symm
      have e2 : j.raw.f q '' (pt '' H) = pt '' (Fi j.raw q '' H) := by
        rw [image_image, image_image]
        exact image_congr fun z (hz : z ∈ H) => f_pt g4 q (le_of_lt (show 0 < z.im from hz))
      rw [image_comp, e1, e2]
    have c3 : j.D (j.time q) = pt '' Od j.d.u r.W (globalTime j t) := by
      show activeRegion half (pt j.d.u) (j.P '' (j.X.part 0 (j.time q)).trace) = _
      rw [N15_1.trace_part j.X le_rfl (h0.trans htm.1) (htm.2.le.trans hb), h.lift, ← h.kap k q]
      show activeRegion half (pt j.d.u) (coverIn j.d.u '' _) = _
      rw [N64_8Fin.past_eq hgen h.start k, N64_8Fin.active_dm h.whole hu]
      show toH j.d.u '' r.dom _ = _
      unfold Od
      rw [image_image]
      exact image_congr fun v hv => toH_dh hu (RadSew.radialDomain_subset_D hv)
    rw [eK, ← c2, c1, g3.1 _ htm, c3]; rfl

end IGBlueprint.Lib.N66_3Fin
