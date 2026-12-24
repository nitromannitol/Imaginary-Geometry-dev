import IGBlueprint.Lib.N56_2FinAcc
import IGBlueprint.Lib.N56_2FinDat
import IGBlueprint.Lib.N45_1Fin

/-!
# Node 56.2: step 2: the disk map of the past

`past_eq`: the past of the projected path in the clock of the curve. `zero_eq`: its component of zero. `diskStep`: the chart of node 45.1 at the capacity
time of the cut; the later path in the disk is the tip of the restarted radial chain, and near the end it is the inverse of the chart.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N56_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_5Fin (lt lt_strictMono continuousOn_lt tendsto_lt_one)
open IGBlueprint.Lib.N48_4Fin (sig_mem sig_lt lt_sig)
open IGBlueprint.Lib.N46_3Fin (lin)
open IGBlueprint.Lib.N45_1Fin

variable {X : Curve} {t : ℝ}

theorem yp_lt (h : N46_3Fin.Ends X) (ht : t ∈ Ioo (0:ℝ) 1) : Yp X t = pt ((lin X).X (lt t)) := by
  rw [← yp_sig h, sig_lt ht]

/-- **The past.** -/
theorem past_eq (h : N46_3Fin.Ends X) (ht : t ∈ Ioo (0:ℝ) 1) : Yp X '' Icc 0 t = spast (lin X) (lt t) := by
  ext y
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases hs.1.eq_or_lt with rfl | h0
    · exact .inl (yp_zero h)
    · have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨h0, hs.2.trans_lt ht.2⟩
      exact .inr ⟨_, ⟨lt s, lt_strictMono.monotoneOn hs' ht hs.2, rfl⟩, (yp_lt h hs').symm⟩
  · rintro (rfl | ⟨_, ⟨r, hr, rfl⟩, rfl⟩)
    · exact ⟨0, ⟨le_rfl, ht.1.le⟩, yp_zero h⟩
    · refine ⟨Real.sigmoid r, ⟨(sig_mem r).1.le, ?_⟩, yp_sig h r⟩
      rw [← sig_lt ht]; exact Real.sigmoid_monotone hr

/-- **The component of zero.** -/
theorem zero_eq (h : N46_3Fin.Ends X) (hv : (lin X).valid) (ht : t ∈ Ioo (0:ℝ) 1) :
    zeroComponent (Yp X '' Icc 0 t) = onSphere (win ((lin X).dom (lt t))) := by
  rw [past_eq h ht]
  obtain ⟨z, -, e⟩ := dom_comp hv (lt t)
  have h0 : pt 0 ∈ onSphere (win ((lin X).dom (lt t))) := ⟨0, by
    show (0:ℂ) ∈ points _; rw [points_dom hv]; exact zero_dom hv _, rfl⟩
  rw [e] at h0 ⊢
  exact (connectedComponentIn_eq h0).symm

/-- **Step 2.** -/
theorem diskStep : DiskStep := by
  intro X hE hv t ht
  set d := lin X with hd
  obtain ⟨hc, ⟨w, hw, -⟩, -⟩ := N45_1Fin.n45_1 d hv
  set s := d.time (lt t) with hs
  have hph : d.phys s = lt t := phys_time hc _
  have C := chart hc s
  have hU : zeroComponent (Yp X '' Icc 0 t) = onSphere (win (d.regionAt s)) := by
    rw [zero_eq hE hv ht]; unfold InwardLift.regionAt; rw [hph]
  have hf : Extended (d.f s) disc (zeroComponent (Yp X '' Icc 0 t)) := hU ▸ C.ext
  have hf0 : d.f s (pt 0) = pt 0 := C.norm.2.1
  set W : ℝ≥0 → ℝ := fun r => w (s + r) with hW
  let u : ℝ → Sph := fun r => if r < 1 then pt (radialTip W (d.time (lt r) - s).toNNReal) else pt 0
  have hle : ∀ r ∈ Ico t 1, 0 ≤ d.time (lt r) - s := fun r hr =>
    sub_nonneg.2 (hc.1.monotone (lt_strictMono.monotoneOn ht ⟨ht.1.trans_le hr.1, hr.2⟩ hr.1))
  have hval : ∀ r ∈ Ico t 1, u r ∈ closure disc ∧ d.f s (u r) = Yp X r := fun r hr => by
    have hr' : r ∈ Ioo (0:ℝ) 1 := ⟨ht.1.trans_le hr.1, hr.2⟩
    have hu : u r = pt (radialTip W (d.time (lt r) - s).toNNReal) := ite_eq_left hr.2
    set q := (d.time (lt r) - s).toNNReal with hq
    have hsq : s + (q : ℝ) = d.time (lt r) := by rw [hq, Real.coe_toNNReal _ (hle r hr)]; ring
    obtain ⟨-, -, -, h4⟩ := hw.2.2 s
    obtain ⟨-, h5, -⟩ := h4 q
    have h6 := (hw.2.2 (s + q)).1
    have h7 : radialTip W q ∈ closure D := by
      have hWc : Continuous W := hw.2.1.comp (by fun_prop)
      have h8 : MapsTo (radialInv W q) (closure D) (closure D) :=
        MapsTo.closure_of_continuousOn (fun z hz => RadSew.radialInv_mem_D hWc hz) (h4 q).1.1
      exact h8 (RadSew.mem_closure_D_cis _)
    refine ⟨?_, ?_⟩
    · rw [hu]; exact pt_mem_cl h7
    · rw [hu, radialTip, ← h5 _ (RadSew.mem_closure_D_cis _)]
      show d.f (s + q) (cpt (w (s + q))) = _
      rw [h6, hsq, phys_time hc, yp_lt hE hr']
  have h1 : u 1 = pt 0 := ite_eq_right (lt_irrefl _)
  have hval' : ∀ r ∈ Icc t 1, u r ∈ closure disc ∧ d.f s (u r) = Yp X r := fun r hr => by
    rcases hr.2.lt_or_eq with h | rfl
    · exact hval r ⟨hr.1, h⟩
    · rw [h1, hf0, yp_one hE]; exact ⟨pt_mem_cl (subset_closure zero_D), rfl⟩
  refine ⟨d.f s, u, hf, hf0, fun r hr => ?_, fun r hr => (hval' r hr).1, fun r hr => (hval' r hr).2⟩
  rcases hr.2.lt_or_eq with h | rfl
  · have hT : Continuous (radialTip W) := by
      refine continuous_iff_continuousAt.2 fun q => ?_
      have := (hw.2.2 s).2.2.2 (q + 1)
      exact this.2.2.continuousAt (mem_of_superset (Iic_mem_nhds (lt_add_one q)) fun x hx => ⟨bot_le, hx⟩)
    have hr' : r ∈ Ioo (0:ℝ) 1 := ⟨ht.1.trans_le hr.1, h⟩
    have h2 : ContinuousAt (fun r => pt (radialTip W (d.time (lt r) - s).toNNReal)) r :=
      (OnePoint.continuous_coe.comp (hT.comp continuous_real_toNNReal)).continuousAt.comp
        ((hc.2.1.continuousAt.comp (continuousOn_lt.continuousAt (Ioo_mem_nhds hr'.1 hr'.2))).sub continuousAt_const)
    refine (h2.congr ?_).continuousWithinAt
    filter_upwards [Iio_mem_nhds h] with q hq
    exact (ite_eq_left hq).symm
  · have hYc : Tendsto (Yp X) (𝓝[<] 1) (𝓝 (pt 0)) := by
      have h2 : Tendsto (fun r => pt (d.X (lt r))) (𝓝[<] 1) (𝓝 (pt 0)) :=
        (OnePoint.continuous_coe.tendsto 0).comp (hv.2.2.1.comp tendsto_lt_one)
      refine h2.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with q hq
      exact (yp_lt hE hq).symm
    have h0U : pt 0 ∈ zeroComponent (Yp X '' Icc 0 t) := hf0 ▸ hf.1.2.2.1.mapsTo ⟨0, zero_D, rfl⟩
    have hopen : IsOpen (zeroComponent (Yp X '' Icc 0 t)) := hf.1.2.1.1
    have h3 : Tendsto (InverseOn (d.f s) disc ∘ Yp X) (𝓝[<] 1) (𝓝 (InverseOn (d.f s) disc (pt 0))) :=
      ((inv_cont hf).continuousAt (hopen.mem_nhds h0U)).tendsto.comp hYc
    have h4 : InverseOn (d.f s) disc (pt 0) = pt 0 :=
      hf.1.2.2.1.injOn (inv_mem hf h0U).1 ⟨0, zero_D, rfl⟩ ((inv_mem hf h0U).2.trans hf0.symm)
    rw [h4] at h3
    have h5 : Tendsto u (𝓝[<] 1) (𝓝 (u 1)) := by
      rw [h1]
      refine h3.congr' ?_
      filter_upwards [hYc.eventually_mem (hopen.mem_nhds h0U), Ioo_mem_nhdsLT ht.2] with q hq hq'
      obtain ⟨g1, g2⟩ := hval q ⟨hq'.1.le, hq'.2⟩
      have g3 := disc_of hf g1 (g2 ▸ hq)
      exact hf.1.2.2.1.injOn (inv_mem hf hq).1 g3 ((inv_mem hf hq).2.trans g2.symm)
    have h6 : ContinuousWithinAt u (insert 1 (Iio 1)) 1 := continuousWithinAt_insert_self.2 h5
    exact h6.mono fun x hx => hx.2.lt_or_eq.symm.imp id id

end IGBlueprint.Lib.N56_2Fin
