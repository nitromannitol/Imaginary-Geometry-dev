import IGBlueprint.Lib.N66_2FinHp
import IGBlueprint.Lib.N51_1FinTreCod
import IGBlueprint.Lib.N9_4FinMob
import IGBlueprint.Lib.N47_2FinRnd

/-!
# Node 66.2: a traversal as in 64.8, read in local capacity

`growStep`: the inclusions of 64.8 at the times of the local capacity satisfy `Loc`. The flow relation holds since the inclusions commute with
the two uniformizations and both follow the points of the disk; between the edges the inclusion has values on the circle, since such a
point goes to the past of the path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N66_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.RadSew
open IGBlueprint.Lib.N23_1Fin (AllGen traceSet traceSet_disjoint)
open IGBlueprint.Lib.N29_8Fin (Fi Fi_lim Fi_conf)
open IGBlueprint.Lib.N9_4Fin (mem_shut)
open IGBlueprint.Lib.N49_3Fin (toH)
open IGBlueprint.Lib.N51_1Fin.Tre (toH_inj)

/-- The map of a half path at a point of the closed half-plane. -/
theorem f_pt {a : HalfPath} (ha : a.valid) (q : ℝ≥0) {z : ℂ} (hz : 0 ≤ z.im) : a.f q (pt z) = pt (Fi a q z) := by
  have hE := ((n29_3 _ ha).1 q).1
  have key : ∀ v ∈ H, a.f q (pt v) = pt (Fi a q v) := fun v hv => by
    obtain ⟨p, -, e⟩ := hE.1.2.2.1.mapsTo (show pt v ∈ half from ⟨v, hv, rfl⟩)
    show _ = pt (value (a.f q (pt v)))
    rw [← e]; rfl
  rcases hz.eq_or_lt with h | h
  · obtain ⟨y, rfl⟩ : ∃ y : ℝ, z = y := ⟨z.re, Complex.ext rfl (by simp [← h])⟩
    have h1 : Tendsto (fun v : ℂ => a.f q (pt v)) (𝓝[H] (y : ℂ)) (𝓝 (a.f q (pt y))) := by
      refine (hE.2 (pt y) (mem_shut.2 hz)).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨(OnePoint.continuous_coe.tendsto (y : ℂ)).mono_left nhdsWithin_le_nhds, ?_⟩)
      filter_upwards [self_mem_nhdsWithin] with v hv using mem_shut.2 (le_of_lt hv)
    have h2 := (OnePoint.continuous_coe.tendsto _).comp (Fi_lim ha q y)
    have := N29_3R.neBot y
    exact tendsto_nhds_unique (h1.congr' (by filter_upwards [self_mem_nhdsWithin] with v hv using key v hv)) h2
  · exact key z h

section
variable {j : Tra} {q : ℝ≥0}

theorem pole_not : pole ∉ closure disc := fun h => by
  rw [N47_2Fin.cdisc_eq] at h
  obtain ⟨z, -, hz⟩ := h
  exact OnePoint.coe_ne_infty z hz

theorem inc_pt (h : j.inclusion q (j.inc q)) {z : ℂ} (hz : 0 ≤ z.im) :
    pt (value (j.inc q (pt z))) = j.inc q (pt z) ∧ value (j.inc q (pt z)) ∈ closure D := by
  have h1 := h.2.1 (mem_shut.2 hz)
  have h2 : pt (value (j.inc q (pt z))) = j.inc q (pt z) := N17_2Chart.pt_value fun e => pole_not (e ▸ h1)
  refine ⟨h2, ?_⟩
  rw [← h2, N47_2Fin.mem_cdisc] at h1
  rwa [D, closure_ball _ one_ne_zero, mem_closedBall_zero_iff]

/-- The two uniformizations. -/
theorem inc_eq (h : j.inclusion q (j.inc q)) (ha : j.raw.valid) {z : ℂ} (hz : 0 ≤ z.im) :
    toH j.d.u (radialInv (Fusion.r j.d).W (j.radialTime q) (value (j.inc q (pt z)))) = j.P (j.F (pt (Fi j.raw q z))) := by
  have h1 := h.2.2.2.2 (mem_shut.2 hz)
  have h2 : j.fromD q (j.inc q (pt z)) = toH j.d.u (radialInv (Fusion.r j.d).W (j.radialTime q) (value (j.inc q (pt z)))) := by
    conv_lhs => rw [← (inc_pt h hz).1]
    rfl
  rw [← h2, ← f_pt ha q hz]
  exact h1

end

/-- **A traversal as in 64.8 read in local capacity.** -/
theorem growStep : GrowStep := by
  intro j hu hA hg
  obtain ⟨-, -, -, hv, hcs, -, hs, hσ, hσc, -, W, -, hW, hacc⟩ := hg
  have hinc : ∀ q, j.inclusion q (j.inc q) := fun q => (hacc q).2.1
  have hρ := rho_strict hcs hs
  -- the inclusion at the driver
  have htip : ∀ q, value (j.inc q (pt (W q))) = cis ((Fusion.r j.d).W (j.radialTime q)) := fun q => by
    rw [show j.inc q (pt (W q)) = cpt _ from (hacc q).2.2.2.2.2.2.1]; rfl
  -- the path of the traversal is the global path
  have hpath : ∀ q, j.P (j.F (pt (j.raw.η q))) = toH j.d.u ((Fusion.r j.d).tip (j.radialTime q)) := fun q => by
    rw [← tip_eq_of hv hcs hW q, ← inc_eq (hinc q) hv (by simp), htip q]; rfl
  have hmid : ∀ t, W (rho j.raw t) ∈ Icc (edge j .left t) (edge j .right t) := fun t => driven_mem_of hv hcs hW _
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
  refine ⟨fun t => W (rho j.raw t), ?_, fun t ht => ⟨?_, fun y hy => ?_⟩⟩
  · exact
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
      mid := hmid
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
  · refine (n29_3 _ hv).2.2.2.2.2.2.1 (rho j.raw t) ?_
    rw [cap_rho hs]; exact ht
  · exact ⟨_, hcirc t y hy, (inc_pt (hinc (rho j.raw t)) (z := (y : ℂ)) (by simp)).1⟩

end IGBlueprint.Lib.N66_2Fin
