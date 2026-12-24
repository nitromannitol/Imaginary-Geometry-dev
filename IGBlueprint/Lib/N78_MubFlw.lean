import IGBlueprint.Lib.N78_MubRun

/-!
# Node 78.1, `pair_harmonic`: `flowMean` along a simple curve is harmonic off the curve, second part

`exists_long`: a run of finite life along a simple curve is the part up to its end of a stage of infinite life with a simple trace (a slit is
added). `lims_of_run`, `flow_harmonic`: see `N78_MubRun`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Mub

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Kmv
open InteractingSLE InteractingSLE.MartChar.RealFlow
open InteractingSLE.LoewnerConcat InteractingSLE.Sec7.StripSideHeightProb
open InteractingSLE.Theorem14.GW2TipSystem.Gm
open QuantumZipper (fwdHull fwdMap fwdMapInv)
open IGBlueprint.Lib.N7_3Fin (Facts longer)
open IGBlueprint.Lib.N18_1Fin (toClose)
open IGBlueprint.Lib.N4_5ClosingMean (closing)
open IGBlueprint.Lib.N4_5K (offTr)
open IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N4_6ClockAlive IGBlueprint.Lib.N4_6PrefixGeom

variable {k : ℝ} {w : Word} {a : Stage} {c : Curve} {T : ℝ≥0}

/-- After the time `T` the trace of a stage with a constant driver is the image of a slit. -/
theorem late_slit {η : ℝ≥0 → ℂ} (hW : Continuous a.W) (h0 : a.W 0 = 0) (hg : a.generated) (hl : a.life = T) (hfr : ∀ t, T ≤ t → a.W t = a.W T)
    (hη : IsGeneratingTrace a.W ⊤ η) {s : ℝ≥0} (hs : 0 < s) : η (T + s) = fwdMapInv (drv a) T (slitTrace s) ∧ slitTrace s ∈ QuantumZipper.H := by
  have hη₀ : IsGeneratingTrace a.W T a.η := by
    have := hg.1
    rwa [hl] at this
  have hc : Continuous (Ito.rpath a.W) := hW.comp continuous_real_toNNReal
  have hc0 : Ito.rpath a.W 0 = 0 := by simpa only [Ito.rpath, Real.toNNReal_zero] using h0
  have hcat : catPath a.W T (fun _ => 0) = a.W := by
    funext t
    rcases le_total t T with h | h
    · exact catPath_of_le h
    · unfold catPath
      split_ifs with h1
      · rfl
      · rw [add_zero, hfr t h]
  have hslit0 : ∀ s : ℝ≥0, 0 < s → slitTrace s ∈ QuantumZipper.H := fun s hs => by
    show 0 < (slitTrace s).im
    rw [slitTrace_im]
    have := Real.sqrt_pos.2 (NNReal.coe_pos.2 hs)
    linarith
  have hgen : IsGeneratingTrace a.W ⊤ (joinedTrace a.W a.η T slitTrace) := by
    have := isGeneratingTrace_catPath hW h0 continuous_const rfl hη₀ isGeneratingTrace_zero_slit hslit0
    rwa [hcat] at this
  refine ⟨?_, hslit0 s hs⟩
  rw [hη.eq_of_le hgen hW.continuousOn h0 (t := T + s) le_top, joinedTrace_add hs]
  exact extendFrom_H_eq (continuousOn_fwdMapInv hc hc0 T.coe_nonneg) (hslit0 s hs)

/-- **A run of finite life along a simple curve, continued forever.** -/
theorem exists_long (h : IsRunOf w c a) (hs : c.Simple) (hl : a.life = T) :
    ∃ b : Stage, Facts w b ∧ b.life = ⊤ ∧ b.W = a.W ∧ (∀ u ≤ T, b.η u = a.η u) ∧
      (∀ i (t : ℝ≥0), t < T → b.toDrive.left w i t = a.toDrive.left w i t) ∧
      ∀ i (t : ℝ≥0), t < T → b.toDrive.right w i t = a.toDrive.right w i t := by
  have hF := facts_of_run h hs
  have hp := life_pos h hs
  have hW := h.1.1
  have h0 := h.2.2.1.1
  have hfr : ∀ t, T ≤ t → a.W t = a.W T := fun t ht => by
    have := (h.1.2.2.2 t (by rw [hl]; exact ENNReal.coe_le_coe.2 ht)).1
    rwa [hl, ENNReal.toNNReal_coe] at this
  obtain ⟨η, h1, h2⟩ := N7_3Fin.exists_ext w hW h0 h.2.1 hl hfr
  have hg : (longer w a η).generated := h2.good.1
  have hη : IsGeneratingTrace a.W ⊤ η := hg.1
  have hc : Continuous (drv a) := cont_drv hF
  have hc0 : drv a 0 = 0 := by simp [drv, h0]
  have hL := clock_raw_pos_alive h.2.1 hW h0 hp
  -- up to `T` the trace does not return
  have key1 : ∀ u v : ℝ≥0, v ≤ T → u < v → η u ≠ η v := by
    intro u v hv huv he
    have hcl : cl a u = cl a v := (h.2.2.2 ▸ hs : a.path.Simple) (cl_mem a u) (cl_mem a v) ((run_cl_eq h.2.1 hL u).trans
      ((congrArg pt ((h1 u (huv.le.trans hv)).symm.trans (he.trans (h1 v hv)))).trans (run_cl_eq h.2.1 hL v).symm))
    refine N15_1.eta_grows hη hW h0 huv ENNReal.coe_lt_top ?_
    rintro _ ⟨z, hz, rfl⟩
    have hcl' : cl a z = cl a u := le_antisymm ((cl_mono a hz.2).trans_eq hcl.symm) (cl_mono a hz.1)
    refine Or.inl ⟨u, ⟨bot_le, le_rfl⟩, ?_⟩
    rw [h1 u (huv.le.trans hv), h1 z (hz.2.trans hv)]
    exact OnePoint.coe_injective ((run_cl_eq h.2.1 hL u).symm.trans ((congrArg a.path.run hcl'.symm).trans (run_cl_eq h.2.1 hL z)))
  -- after `T` it is off the hull
  have hull : fwdHull (drv a) T = fillH (η '' Icc 0 T) := Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hη ENNReal.coe_lt_top
  have late : ∀ v, T < v → ∃ s, 0 < s ∧ v = T + s := fun v hv =>
    ⟨v - T, tsub_pos_of_lt hv, (add_tsub_cancel_of_le hv.le).symm⟩
  have key : ∀ u v : ℝ≥0, u < v → η u ≠ η v := by
    intro u v huv he
    rcases le_or_gt v T with hv | hv
    · exact key1 u v hv huv he
    obtain ⟨s, hs0, rfl⟩ := late v hv
    obtain ⟨e1, hsH⟩ := late_slit hW h0 h.2.1 hl hfr hη hs0
    have hoff := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hc hc0 T.coe_nonneg hsH
    rcases le_or_gt u T with hu | hu
    · refine hoff.2 ?_
      rw [← e1, ← he, hull]
      refine ⟨by rw [he, e1]; exact hoff.1, Or.inl (subset_closure ⟨u, ⟨bot_le, hu⟩, rfl⟩)⟩
    · obtain ⟨r, hr0, rfl⟩ := late u hu
      obtain ⟨e2, hrH⟩ := late_slit hW h0 h.2.1 hl hfr hη hr0
      have e3 := congrArg (fwdMap (drv a) T) (e2.symm.trans (he.trans e1))
      rw [QuantumZipper.RS.fwdMap_fwdMapInv hc hc0 T.coe_nonneg hrH, QuantumZipper.RS.fwdMap_fwdMapInv hc hc0 T.coe_nonneg hsH] at e3
      have e4 := congrArg Complex.im e3
      rw [slitTrace_im, slitTrace_im] at e4
      have e5 : (r : ℝ) = s := (Real.sqrt_inj r.coe_nonneg s.coe_nonneg).1 (by linarith)
      exact huv.ne (by rw [NNReal.coe_injective e5])
  have hinj : Function.Injective η := fun u v he => by
    rcases lt_trichotomy u v with h3 | h3 | h3
    · exact absurd he (key u v h3)
    · exact h3
    · exact absurd he.symm (key v u h3)
  have eL : ∀ i (t : ℝ≥0), (longer w a η).toDrive.left w i t = -rightImg (fun s : ℝ => -a.W s.toNNReal) (-w.xL i) t := h2.left
  have eR : ∀ i (t : ℝ≥0), (longer w a η).toDrive.right w i t = rightImg (fun s : ℝ => a.W s.toNNReal) (w.xR i) t := h2.right
  have hfro : (longer w a η).toDrive.frozen w := by
    refine ⟨hW, h2.good.2.2.1.2, fun s i hi => ?_, fun t ht => absurd ht (not_le.2 ENNReal.coe_lt_top)⟩
    funext t
    cases s
    · exact dite_eq_right (not_lt.2 hi)
    · exact dite_eq_right (not_lt.2 hi)
  refine ⟨longer w a η, ⟨hfro, hg, N11_4Sdm.simple_of hg hW h0 hinj.injOn, h0, ?_⟩, rfl, rfl, h1, fun i t ht => ?_, fun i t ht => ?_⟩
  · exact transports_img hW h0 (signs_of h hp).1 (signs_of h hp).2 (fun i t _ => eL i t) fun i t _ => eR i t
  · rw [eL i t]; exact (force_left h (by rw [hl]; exact ENNReal.coe_lt_coe.2 ht) i).symm
  · rw [eR i t]; exact (force_right h (by rw [hl]; exact ENNReal.coe_lt_coe.2 ht) i).symm

/-- The means of two stages with one driver and the same force points at a time. -/
theorem stageMean_eq {a b : Stage} (hW : b.W = a.W) {s : ℝ≥0} (hL : ∀ i, b.toDrive.left w i s = a.toDrive.left w i s)
    (hR : ∀ i, b.toDrive.right w i s = a.toDrive.right w i s) (z : ℂ) : N4_5W.stageMean k w b s z = N4_5W.stageMean k w a s z := by
  have e : N2_2Integrand.uExt k w (fun _ : Unit => b) () s = N2_2Integrand.uExt k w (fun _ : Unit => a) () s := by
    unfold N2_2Integrand.uExt N2_2Integrand.drvL N2_2Integrand.drvR N2_2Integrand.drvW
    simp only [hW, hL, hR]
  unfold N4_5W.stageMean
  rw [e, hW]

/-- **The means of a run along a simple curve have limits.** -/
theorem lims_of_run (h : IsRunOf w c a) (hs : c.Simple) : N78_Mvc.Lims k w a := by
  intro z hz
  have hF := facts_of_run h hs
  by_cases hl : a.life = ⊤
  · exact lim_top hF hl hz
  obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.1 hl
  have hT : a.life = T := hT.symm
  have h0 : 0 < T := by have := life_pos h hs; rw [hT] at this; exact ENNReal.coe_pos.1 this
  have hz1 : z ∈ QuantumZipper.H := hz.1
  by_cases hzK : z ∈ fwdHull (drv a) T
  · obtain ⟨b, hb, hbl, hbW, hbη, hbL, hbR⟩ := exists_long h hs hT
    have hdr : drv b = drv a := by funext r; show b.W _ = a.W _; rw [hbW]
    have hle : QuantumZipper.swallowTime (drv a) z ≤ T := by
      have h1 := hzK.2
      rwa [ENNReal.ofReal_coe_nnreal] at h1
    have hzb : z ∈ offTr b.path := by
      refine off_of_swallowed (T := T) hb hbl ?_ (by rw [hdr]; exact hzK)
      rw [N4_5ZP.offAt_eq, ENNReal.toNNReal_coe]
      refine ⟨hz1, ?_⟩
      rintro ⟨u, hu, rfl⟩
      rw [hbη u hu.2] at hz
      exact hz.2 (N4_5Q.mem_finiteTrace h.2.1 u)
    have hcl : closing b z = closing a z := by
      show min b.life (QuantumZipper.swallowTime (drv b) z) = min a.life (QuantumZipper.swallowTime (drv a) z)
      rw [hbl, hdr, hT, min_eq_right hle, min_eq_right le_top]
    obtain ⟨l, h1⟩ := lim_top (k := k) hb hbl hzb
    refine ⟨l, ?_⟩
    unfold toClose at h1 ⊢
    rw [hcl] at h1
    refine h1.congr' ?_
    filter_upwards [N18_1Fin.eventually_lt_close (a := a) z] with s hs'
    have hsT : s < T := ENNReal.coe_lt_coe.1 (hs'.trans_le ((min_le_left _ _).trans_eq hT))
    exact stageMean_eq hbW (fun i => hbL i s hsT) (fun i => hbR i s hsT) z
  · have hlt : (T : ℝ≥0∞) < QuantumZipper.swallowTime (drv a) z := by
      by_contra h1
      exact hzK ⟨hz1, by rw [ENNReal.ofReal_coe_nnreal]; exact not_lt.1 h1⟩
    have hcl : closing a z = T := by
      show min a.life (QuantumZipper.swallowTime (drv a) z) = T
      rw [hT, min_eq_left hlt.le]
    refine ⟨N4_5W.stageMean k w a T z, ?_⟩
    unfold toClose
    rw [hcl]
    exact end_lim hF hT h0 ⟨hz1, hzK⟩

/-- **`flowMean` along a simple curve is harmonic off the curve**, for every word. -/
theorem flow_harmonic (k : ℝ) (w : Word) {c : Curve} (hs : c.Simple) : Harmonic (H \ c.finiteTrace) (flowMean k w c) := by
  by_cases h : ∃ a, IsRunOf w c a
  · obtain ⟨a, ha⟩ := h
    have hp : a.path = c := ha.2.2.2
    subst hp
    exact N78_Mvc.harm_of (facts_of_run ha hs) ha (life_pos ha hs) (lims_of_run ha hs)
  · intro z hz
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 ((N37_3.mean_spec k w).1 z hz.1)
    filter_upwards [(QuantumZipper.isOpen_H).mem_nhds hz.1] with y hy
    unfold flowMean
    rw [ite_eq_left hy, dite_eq_right h]

end IGBlueprint.Lib.N78_Mub
