import QuantumZipper.Proofs.RS.GenerationBasic
import QuantumZipper.Proofs.RS.TraceRadial
import QuantumZipper.Proofs.RS.TraceShift
import QuantumZipper.Proofs.RS.KoebeLoewnerTime
import InteractingSLE.Spec.Dimension.TraceBridge
import InteractingSLE.Spec.Exist.Determine
import IGBlueprint.Lib.N27_4_CutData
import IGBlueprint.Lib.N27_4_CapBasics
import IGBlueprint.Lib.N27_4_BoundaryValue
import IGBlueprint.Lib.N4_6ForwardMarks
import IGBlueprint.Lib.N4_6Zip
import IGBlueprint.Lib.N9_2Path
import IGBlueprint.Lib.N6_3Arg
import IGBlueprint.Lib.N1_1LiftChart
import IGBlueprint.Lib.N1_1Prefix
import InteractingSLE.Spec.Restart.FCAux79MeanFlow
import InteractingSLE.Spec.Supplement.RLCG8DetRelBoundary
import InteractingSLE.WangWu.SideValues
import InteractingSLE.Spec.Sec7.Lemma76EJunction

/-! The map of the closed half plane onto the closed pocket which remains after the cut
(Node 27.4, H3a). -/

open Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-- A positive solution for the reflected driver gives a forward solution from a real point. -/
theorem sol_of_alive_side {U : ℝ → ℝ} (hU : Continuous U) {σ x t : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (h : MartChar.RealFlow.Alive (fun s => σ * U s) x t) :
    QuantumZipper.IsForwardSol U ((σ * x : ℝ) : ℂ) t
      (fun s => ((σ * MartChar.RealFlow.cflow (fun s => σ * U s) x s : ℝ) : ℂ)) := by
  rcases hσ with rfl | rfl
  · simp only [one_mul] at h ⊢
    exact WangWu.isForwardSol_of_alive hU h
  · have e : (fun s => (-1 : ℝ) * U s) = fun s => -U s := by funext s; ring
    rw [e] at h ⊢
    simpa only [neg_one_mul, Complex.ofReal_neg] using WangWu.isForwardSol_neg_of_alive hU h

/-- A forward solution from a real point on the side `σ` gives a positive solution. -/
theorem alive_of_sol_side {U : ℝ → ℝ} (hU : Continuous U) (h0 : U 0 = 0) {σ y t : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (ht : 0 ≤ t) (hy : 0 < σ * y) {v : ℝ → ℂ}
    (hv : QuantumZipper.IsForwardSol U (y : ℂ) t v) :
    MartChar.RealFlow.Alive (fun s => σ * U s) (σ * y) t := by
  rcases hσ with rfl | rfl
  · simp only [one_mul] at hy ⊢
    exact Sec7.Lemma76E.alive_of_isForwardSol hU ht (by rwa [h0]) hv
  · have e : (fun s => (-1 : ℝ) * U s) = fun s => -U s := by funext s; ring
    rw [e, neg_one_mul]
    have hv' : QuantumZipper.IsForwardSol (fun s => -U s) ((-y : ℝ) : ℂ) t (fun s => -v s) := by
      simpa using QuantumZipper.RS.isForwardSol_neg hv
    exact Sec7.Lemma76E.alive_of_isForwardSol hU.neg ht (by simp [h0]; linarith) hv'

theorem isForwardSol_eqOn {U V : ℝ → ℝ} {z : ℂ} {t : ℝ} {u : ℝ → ℂ} (h : EqOn U V (Icc 0 t))
    (hu : QuantumZipper.IsForwardSol U z t u) : QuantumZipper.IsForwardSol V z t u :=
  ⟨hu.1, fun s hs => ⟨(hu.2 s hs).1, by rw [← h hs]; exact (hu.2 s hs).2⟩⟩

private theorem argOf_cut {a l : ℝ} {v w : ℂ} (h : ArgOf a v) (hl : 0 < l) :
    ArgOf (a - w.im) (v * Complex.exp (-w) * (l : ℂ)) := by
  have hne : v * Complex.exp (-w) * (l : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h.1 (Complex.exp_ne_zero _)) (by exact_mod_cast hl.ne')
  have hn : ‖v * Complex.exp (-w) * (l : ℂ)‖ = ‖v‖ * Real.exp (-w.re) * l := by
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hl.le,
      Complex.neg_re]
  refine ⟨hne, ?_⟩
  have he : Complex.exp (-w) =
      (Real.exp (-w.re) : ℂ) * Complex.exp (((-w.im : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp
  have hcis : cis (a - w.im) = cis a * Complex.exp (((-w.im : ℝ) : ℂ) * Complex.I) := by
    unfold cis
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hn, hcis, he]
  conv_lhs => rw [h.2]
  push_cast
  ring

/-- **H3a.** The cut map is a chart of the pocket which remains after the cut. -/
theorem cutMap_facts {k b : ℝ} {e : Side} {p : Pocket} {A B Q : Stage} {r : ℝ≥0}
    (h : HeldPocket k b e p A B Q) (hr : 0 < r) (hrH : Q.η r ∈ IGBlueprint.H) :
    0 < cutScale e.opp Q b r ∧
    ContinuousOn (cutMap p Q r (cutScale e.opp Q b r)) QuantumZipper.Hbar ∧
    DifferentiableOn ℂ (cutMap p Q r (cutScale e.opp Q b r)) IGBlueprint.H ∧
    Lift IGBlueprint.H (cutMap p Q r (cutScale e.opp Q b r))
      (cutArg p Q r (cutScale e.opp Q b r)) ∧
    MapsTo (cutMap p Q r (cutScale e.opp Q b r)) IGBlueprint.H IGBlueprint.H ∧
    IsOpen (cutMap p Q r (cutScale e.opp Q b r) '' IGBlueprint.H) ∧
    InjOn (cutMap p Q r (cutScale e.opp Q b r))
      (IGBlueprint.H ∪ Complex.ofReal '' {x | 1 < e.opp.sign * x}) ∧
    (∀ x : ℝ, cutMap p Q r (cutScale e.opp Q b r) x ∉
      cutMap p Q r (cutScale e.opp Q b r) '' IGBlueprint.H) ∧
    Tendsto (cutMap p Q r (cutScale e.opp Q b r))
      (cocompact ℂ ⊓ 𝓟 QuantumZipper.Hbar) (cocompact ℂ) ∧
    (∀ x : ℝ, 1 < e.opp.sign * x →
      cutMap p Q r (cutScale e.opp Q b r) x ∈ Set.range A.η) ∧
    (∀ x : ℝ, e.opp.sign * x ≤ 1 →
      (cutMap p Q r (cutScale e.opp Q b r) x).im = 0 ∨
        ∃ t ≤ r, cutMap p Q r (cutScale e.opp Q b r) x = chartRead p.chart Q t) := by
  set σ : ℝ := e.opp.sign with hσdef
  have hσ : σ = 1 ∨ σ = -1 := by rw [hσdef]; cases e <;> simp [Side.opp, Side.sign]
  have hσ2 : σ * σ = 1 := by rcases hσ with h' | h' <;> rw [h'] <;> norm_num
  have hes : e.sign = -σ := by rw [hσdef]; cases e <;> simp [Side.opp, Side.sign]
  set U : ℝ → ℝ := Q.toDrive.realDriver with hUdef
  have hU : Continuous U := h.cont.comp continuous_real_toNNReal
  have hU0 : U 0 = 0 := by
    change Q.W (Real.toNNReal 0) = 0
    rw [Real.toNNReal_zero]
    exact h.zero
  have hσU : Continuous (fun s => σ * U s) := continuous_const.mul hU
  have hr0 : (0 : ℝ) ≤ r := r.coe_nonneg
  have hlife : (r : ℝ≥0∞) < Q.life := by rw [h.life]; exact ENNReal.coe_lt_top
  obtain ⟨R, V, γ, hR, hV, hV0, hγ, hVE, -⟩ :=
    N4_6Zip.exists_global_prefix h.gen h.cont h.zero hlife
  have hVU : EqOn V U (Icc 0 (r : ℝ)) := fun s hs => hVE ⟨hs.1, hs.2.trans hR.le⟩
  have hhull : QuantumZipper.fwdHull V r = fillH (Q.track r) := by
    rw [QuantumZipper.Thm14FromThm13.fwdHull_eq_of_eqOn hV hU hr0 hVU]
    exact InteractingSLE.Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace h.gen.1 hlife
  have hopenV : IsOpen (IGBlueprint.H \ QuantumZipper.fwdHull V r) :=
    QuantumZipper.FwdHolo.isOpen_compl_fwdHull hV hr0
  set G : ℂ → ℂ := extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv V r) with hGdef
  have hZ := N4_6Zip.zipChart_of_global hr hγ hV hV0 hR hVE
  have hzip : ∀ w ∈ QuantumZipper.Hbar, Q.zipChart r (pt w) = pt (G w) := fun w hw => by
    rw [hZ.2 (N1_1.pt_mem_cl hw)]
    exact N4_6Zip.uzChart_coe_of_mem hw
  have hGH : ∀ w ∈ IGBlueprint.H, G w = QuantumZipper.fwdMapInv V r w := fun w hw => by
    have h1 := hzip w (QuantumZipper.H_subset_Hbar hw)
    rw [hZ.2 (N1_1.pt_mem_cl (QuantumZipper.H_subset_Hbar hw)),
      N6_3Inv.uzChart_pt hV hV0 hr0 hw] at h1
    exact (OnePoint.coe_injective h1).symm
  have hGmem : ∀ w ∈ IGBlueprint.H, G w ∈ IGBlueprint.H \ QuantumZipper.fwdHull V r := by
    intro w hw
    rw [hGH w hw]
    exact QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hV hV0 hr0 hw
  have hemb : Topology.IsEmbedding ((↑) : ℂ → OnePoint ℂ) :=
    OnePoint.isOpenEmbedding_coe.isEmbedding
  have hGc : ContinuousOn G QuantumZipper.Hbar := by
    refine hemb.continuousOn_iff.2 ?_
    have h1 : ContinuousOn (fun w : ℂ => Q.zipChart r (pt w)) QuantumZipper.Hbar :=
      hZ.1.comp hemb.continuous.continuousOn fun w hw => N1_1.pt_mem_cl hw
    exact h1.congr fun w hw => (hzip w hw).symm
  have hGHbar : MapsTo G QuantumZipper.Hbar QuantumZipper.Hbar := by
    intro w hw
    have hcl : closure IGBlueprint.H = QuantumZipper.Hbar := Complex.closure_setOf_lt_im 0
    have hm : MapsTo G IGBlueprint.H IGBlueprint.H := fun z hz => (hGmem z hz).1
    have := hm.closure_of_continuousOn (hcl ▸ hGc)
    rw [hcl] at this
    exact this hw
  have hne : ∀ y ∈ QuantumZipper.Hbar, (𝓝[IGBlueprint.H] y).NeBot := fun y hy => by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    have hcl : closure IGBlueprint.H = QuantumZipper.Hbar := Complex.closure_setOf_lt_im 0
    rw [hcl]
    exact hy
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ QuantumZipper.Hbar := fun x => by
    change 0 ≤ (x : ℂ).im
    simp
  -- a limit of the forward map at the image of a real point recovers the point
  have hlim : ∀ (u : ℝ) (y c : ℂ), G u = y →
      Tendsto (QuantumZipper.fwdMap V r) (𝓝[IGBlueprint.H] y) (𝓝 c) → c = u := by
    intro u y c hy hc
    have hm : MapsTo G IGBlueprint.H IGBlueprint.H := fun z hz => (hGmem z hz).1
    have h1 : Tendsto G (𝓝[IGBlueprint.H] (u : ℂ)) (𝓝[IGBlueprint.H] y) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall hm⟩
      rw [← hy]
      exact (hGc u (hreal u)).mono QuantumZipper.H_subset_Hbar
    have h2 : Tendsto (fun z => QuantumZipper.fwdMap V r (G z))
        (𝓝[IGBlueprint.H] (u : ℂ)) (𝓝 c) := hc.comp h1
    have h3 : Tendsto (fun z => QuantumZipper.fwdMap V r (G z))
        (𝓝[IGBlueprint.H] (u : ℂ)) (𝓝 (u : ℂ)) := by
      refine (tendsto_nhdsWithin_of_tendsto_nhds (f := id) tendsto_id).congr' ?_
      refine eventually_nhdsWithin_of_forall fun z hz => ?_
      show z = QuantumZipper.fwdMap V r (G z)
      rw [hGH z hz]
      exact (QuantumZipper.RS.fwdMap_fwdMapInv hV hV0 hr0 hz).symm
    have := hne (u : ℂ) (hreal u)
    exact tendsto_nhds_unique h2 h3
  have hL3 : ∀ u : ℝ, G u ∉ IGBlueprint.H \ QuantumZipper.fwdHull V r := by
    intro u hu
    have hc : Tendsto (QuantumZipper.fwdMap V r) (𝓝[IGBlueprint.H] (G u))
        (𝓝 (QuantumZipper.fwdMap V r (G u))) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        (QuantumZipper.FwdHolo.hasDerivAt_fwdMap hV hr0 hu).continuousAt
    have h1 := hlim u (G u) _ rfl hc
    have h2 : QuantumZipper.fwdMap V r (G u) ∈ QuantumZipper.H :=
      QuantumZipper.FwdHolo.mapsTo_fwdMap hV hr0 hu
    rw [h1] at h2
    change 0 < (u : ℂ).im at h2
    simp at h2
  -- a forward solution at a real point is inverted by `G`
  have hL2 : ∀ (y : ℝ) (v : ℝ → ℂ), QuantumZipper.IsForwardSol V (y : ℂ) r v → G (v r) = y := by
    intro y v hv
    obtain ⟨⟨ρ, hρ, hsub⟩, htend, -⟩ := QuantumZipper.RS.fwdFlow_near_alive_real hV hr0 hv
    have hvr : v r ∈ QuantumZipper.Hbar := by
      change 0 ≤ (v r).im
      rw [QuantumZipper.F1.im_eq_zero_of_isForwardSol_ofReal hv ⟨hr0, le_rfl⟩]
    have hball : ∀ᶠ z in 𝓝[IGBlueprint.H] (y : ℂ),
        z ∈ IGBlueprint.H \ QuantumZipper.fwdHull V r := by
      filter_upwards [inter_mem_nhdsWithin IGBlueprint.H (ball_mem_nhds (y : ℂ) hρ)] with z hz
      exact hsub ⟨hz.2, hz.1⟩
    have h1 : Tendsto (QuantumZipper.fwdMap V r) (𝓝[IGBlueprint.H] (y : ℂ))
        (𝓝[QuantumZipper.Hbar] (v r)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨htend, hball.mono fun z hz => ?_⟩
      exact QuantumZipper.H_subset_Hbar (QuantumZipper.FwdHolo.mapsTo_fwdMap hV hr0 hz)
    have h2 : Tendsto (fun z => G (QuantumZipper.fwdMap V r z)) (𝓝[IGBlueprint.H] (y : ℂ))
        (𝓝 (G (v r))) := (hGc (v r) hvr).tendsto.comp h1
    have h3 : Tendsto (fun z => G (QuantumZipper.fwdMap V r z)) (𝓝[IGBlueprint.H] (y : ℂ))
        (𝓝 (y : ℂ)) := by
      refine (tendsto_nhdsWithin_of_tendsto_nhds (f := id) tendsto_id).congr' ?_
      refine hball.mono fun z hz => ?_
      show z = G (QuantumZipper.fwdMap V r z)
      rw [hGH _ (QuantumZipper.FwdHolo.mapsTo_fwdMap hV hr0 hz),
        QuantumZipper.RS.fwdMapInv_fwdMap hV hV0 hr0 hz]
    have := hne (y : ℂ) (hreal y)
    exact tendsto_nhds_unique h2 h3
  -- the distance from the driver to the force point
  have hℓeq : cutScale e.opp Q b r
      = MartChar.RealFlow.rightImg (fun s => σ * U s) 0 r - σ * U r := by
    have hUr : U r = Q.W r := by
      change Q.W (Real.toNNReal (r : ℝ)) = Q.W r
      rw [Real.toNNReal_coe]
    obtain ⟨β, hp⟩ := h.sle
    have hf := N4_6ForwardMarks.force_images_actual h.cont hp hlife
    rw [hσdef, hUr]
    cases e
    · have h1 := hf.1 ⟨0, by simp [Word.one, Side.opp, Side.select]⟩
      have h2 : (fun s => Side.left.opp.sign * U s) = U := by
        funext s
        simp [Side.opp, Side.sign]
      rw [h2]
      simp [cutScale, Stage.reword, Word.atSide, Word.one, Word.xR, Side.opp, Side.select,
        Side.sign] at h1 ⊢
      rw [h1]
    · have h1 := hf.2 ⟨0, by simp [Word.one, Side.opp, Side.select]⟩
      have h2 : (fun s => Side.right.opp.sign * U s) = -U := by
        funext s
        simp [Side.opp, Side.sign]
      rw [h2]
      simp [cutScale, Stage.reword, Word.atSide, Word.one, Word.xL, Side.opp, Side.select,
        Side.sign] at h1 ⊢
      rw [h1]
      ring
  set ℓ : ℝ := cutScale e.opp Q b r with hℓdef
  have hηr : G 0 = Q.η r := by
    have h1 := hzip 0 (by simpa using hreal 0)
    have h2 := (N4_6PostPhys.zipChart_geom h.gen h.cont h.zero hr hlife).2.2.2
    rw [h2] at h1
    exact (OnePoint.coe_injective h1).symm
  have hℓ : 0 < ℓ := by
    by_contra hcon
    have hM : MartChar.RealFlow.rightImg (fun s => σ * U s) 0 r ≤ σ * U r := by
      rw [hℓeq] at hcon
      linarith [not_lt.1 hcon]
    have hH : 0 < (Q.η r).im := hrH
    have h0 := hGc 0 (by simpa using hreal 0)
    obtain ⟨δ, hδ, hδG⟩ := Metric.continuousWithinAt_iff.1 h0 (Q.η r).im hH
    obtain ⟨y, hy0, hal, h1, h2⟩ :=
      MartChar.RealFlow.exists_alive_gImg_mem hσU hr0 hδ hM
    have hc : 0 < MartChar.RealFlow.cflow (fun s => σ * U s) y r ∧
        MartChar.RealFlow.cflow (fun s => σ * U s) y r < δ := by
      unfold MartChar.RealFlow.gImg at h1 h2
      constructor <;> linarith
    have hsol := isForwardSol_eqOn (V := V) hVU.symm (sol_of_alive_side hU hσ hal)
    have h3 := hL2 (σ * y) _ hsol
    have h4 := hδG (x := ((σ * MartChar.RealFlow.cflow (fun s => σ * U s) y r : ℝ) : ℂ))
      (hreal _) (by
        rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        have : |σ| = 1 := by rcases hσ with h' | h' <;> rw [h'] <;> norm_num
        rw [this, one_mul, abs_of_pos hc.1]
        exact hc.2)
    rw [h3, hηr, dist_eq_norm] at h4
    have h5 := Complex.abs_im_le_norm (((σ * y : ℝ) : ℂ) - Q.η r)
    rw [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg, abs_of_pos hH] at h5
    exact absurd (h5.trans_lt h4) (lt_irrefl _)
  -- past the force point, `G` takes real values on the side of the pocket
  have hL1 : ∀ u : ℝ, ℓ < σ * u → ∃ y : ℝ, 0 < σ * y ∧ G u = y ∧
      ∃ v : ℝ → ℂ, QuantumZipper.IsForwardSol V (y : ℂ) r v ∧ v r = u := by
    intro u hu
    have hM : MartChar.RealFlow.rightImg (fun s => σ * U s) 0 r < σ * U r + σ * u := by
      rw [hℓeq] at hu
      linarith
    obtain ⟨x, hx0, hal, hg⟩ := Restart.FCAux79.exists_alive_gImg_eq hσU hr0 hM
    have hc : MartChar.RealFlow.cflow (fun s => σ * U s) x r = σ * u := by
      unfold MartChar.RealFlow.gImg at hg
      linarith
    have hsol := isForwardSol_eqOn (V := V) hVU.symm (sol_of_alive_side hU hσ hal)
    have hvr : ((σ * MartChar.RealFlow.cflow (fun s => σ * U s) x r : ℝ) : ℂ) = (u : ℂ) := by
      rw [hc, ← mul_assoc, hσ2, one_mul]
    refine ⟨σ * x, by rwa [← mul_assoc, hσ2, one_mul], ?_, _, hsol, hvr⟩
    rw [← hvr]
    exact hL2 _ _ hsol
  -- the chart of the held pocket
  have hg := isReadChart_of_pocket h.chord h.first h.last h.receiver.2.2.2.2.2.1
  have hp := h.chord
  have hstrip := hp.2.2.2.2.1
  set F : ℂ → ℂ := fun w => value (p.chart (pt w)) with hFdef
  have hpole : ∀ w ∈ QuantumZipper.Hbar, p.chart (pt w) ≠ pole := by
    intro w hw hc
    have h1 := hg.inj (N1_1.pt_mem_cl hw) N1_1.pole_mem_closure_half (hc.trans hg.top.symm)
    exact OnePoint.coe_ne_infty w h1
  have hptF : ∀ w ∈ QuantumZipper.Hbar, pt (F w) = p.chart (pt w) := by
    intro w hw
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (hpole w hw)
    change pt (value (p.chart (pt w))) = p.chart (pt w)
    rw [← hz]
    rfl
  have hFc : ContinuousOn F QuantumZipper.Hbar := by
    refine hemb.continuousOn_iff.2 ?_
    have h1 : ContinuousOn (fun w : ℂ => p.chart (pt w)) QuantumZipper.Hbar :=
      hg.cont.comp hemb.continuous.continuousOn fun w hw => N1_1.pt_mem_cl hw
    exact h1.congr fun w hw => hptF w hw
  have hFinj : InjOn F QuantumZipper.Hbar := by
    intro z hz w hw hzw
    have h1 : p.chart (pt z) = p.chart (pt w) := by
      rw [← hptF z hz, ← hptF w hw, hzw]
    exact OnePoint.coe_injective (hg.inj (N1_1.pt_mem_cl hz) (N1_1.pt_mem_cl hw) h1)
  have hFd : ∀ w ∈ IGBlueprint.H, DifferentiableAt ℂ F w := by
    intro w hw
    exact hstrip.1.1.1.2.2.2.2 w ⟨w, hw, rfl⟩ (hpole w (QuantumZipper.H_subset_Hbar hw))
  have hFH : MapsTo F IGBlueprint.H IGBlueprint.H := by
    intro w hw
    have h1 := hstrip.1.1.1.2.2.1.mapsTo (show pt w ∈ half from ⟨w, hw, rfl⟩)
    obtain ⟨z, hz, hzeq⟩ := h1
    have h2 : F w = z := by
      change value (p.chart (pt w)) = z
      rw [← hzeq]
      rfl
    obtain ⟨z₀, -, hcomp⟩ := hp.2.2.2.1
    rw [hcomp] at hz
    rw [h2]
    exact (connectedComponentIn_subset _ _ hz).1
  have hFne : ∀ w ∈ IGBlueprint.H, ArgOf (p.arg w) (deriv F w) := fun w hw =>
    hp.2.2.2.2.2.2.2.2.2.1.2 w hw
  -- the cut map
  have hℓC : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
  have hmulH : ∀ z ∈ IGBlueprint.H, (ℓ : ℂ) * z ∈ IGBlueprint.H := fun z hz => by
    change 0 < ((ℓ : ℂ) * z).im
    rw [Complex.im_ofReal_mul]
    exact mul_pos hℓ hz
  have hmulbar : MapsTo (fun z : ℂ => (ℓ : ℂ) * z) QuantumZipper.Hbar QuantumZipper.Hbar :=
    fun z hz => by
      change 0 ≤ ((ℓ : ℂ) * z).im
      rw [Complex.im_ofReal_mul]
      exact mul_nonneg hℓ.le hz
  set P : ℂ → ℂ := cutMap p Q r ℓ with hPdef
  have hP : ∀ z ∈ QuantumZipper.Hbar, P z = F (G (ℓ * z)) := by
    intro z hz
    change value (p.chart (Q.zipChart r (pt ((ℓ : ℂ) * z)))) = _
    rw [hzip _ (hmulbar hz)]
  have hPc : ContinuousOn P QuantumZipper.Hbar := by
    have h1 : ContinuousOn (fun z : ℂ => G (ℓ * z)) QuantumZipper.Hbar :=
      hGc.comp (continuous_const.mul continuous_id).continuousOn hmulbar
    exact (hFc.comp h1 fun z hz => hGHbar (hmulbar hz)).congr fun z hz => hP z hz
  have hder : ∀ z ∈ IGBlueprint.H, HasDerivAt P
      (deriv F (G (ℓ * z)) * Complex.exp (-QuantumZipper.logDerivFwd V r (G (ℓ * z)))
        * (ℓ : ℂ)) z := by
    intro z hz
    have hℓz := hmulH z hz
    have hw := hGmem _ hℓz
    set w : ℂ := G (ℓ * z) with hwdef
    have hinv : HasDerivAt (QuantumZipper.fwdMapInv V r)
        (Complex.exp (QuantumZipper.logDerivFwd V r w))⁻¹ ((ℓ : ℂ) * z) := by
      have hwe : QuantumZipper.fwdMapInv V r (ℓ * z) = w := (hGH _ hℓz).symm
      refine HasDerivAt.of_local_left_inverse (f := QuantumZipper.fwdMap V r) ?_ ?_
        (Complex.exp_ne_zero _) ?_
      · exact (QuantumZipper.RS.differentiableAt_fwdMapInv hV hV0 hr0 hℓz).continuousAt
      · rw [hwe]
        exact QuantumZipper.FwdHolo.hasDerivAt_fwdMap hV hr0 hw
      · filter_upwards [QuantumZipper.isOpen_H.mem_nhds hℓz] with y hy
        exact QuantumZipper.RS.fwdMap_fwdMapInv hV hV0 hr0 hy
    have hGd : HasDerivAt G (Complex.exp (-QuantumZipper.logDerivFwd V r w)) ((ℓ : ℂ) * z) := by
      rw [Complex.exp_neg]
      refine hinv.congr_of_eventuallyEq ?_
      filter_upwards [QuantumZipper.isOpen_H.mem_nhds hℓz] with y hy
      exact hGH y hy
    have hFd' : HasDerivAt F (deriv F w) w := (hFd w hw.1).hasDerivAt
    have h1 : HasDerivAt (fun y : ℂ => G (ℓ * y))
        (Complex.exp (-QuantumZipper.logDerivFwd V r w) * (ℓ : ℂ)) z := by
      have h2 : HasDerivAt (fun y : ℂ => (ℓ : ℂ) * y) (ℓ : ℂ) z := by
        simpa using (hasDerivAt_id z).const_mul (ℓ : ℂ)
      exact hGd.comp z h2
    have h3 := HasDerivAt.comp (h₂ := F) z hFd' h1
    rw [← mul_assoc] at h3
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [QuantumZipper.isOpen_H.mem_nhds hz] with y hy
    exact hP y (QuantumZipper.H_subset_Hbar hy)
  have hPd : DifferentiableOn ℂ P IGBlueprint.H := fun z hz =>
    (hder z hz).differentiableAt.differentiableWithinAt
  have harg : ∀ z ∈ IGBlueprint.H, ArgOf (cutArg p Q r ℓ z) (deriv P z) := by
    intro z hz
    have hℓz := hmulH z hz
    have hun : Q.unzip r ((ℓ : ℂ) * z) = G (ℓ * z) := by
      rw [hGH _ hℓz]
      change QuantumZipper.fwdMapInv U r _ = _
      rw [InteractingSLE.fwdMapInv_eq_of_eqOn hr0 hR hVE]
    have hL : QuantumZipper.logDerivFwd U r = QuantumZipper.logDerivFwd V r :=
      (QuantumZipper.CharFunRhs.logDerivFwd_eq_of_eqOn hr0 hVU).symm
    have h1 := argOf_cut (w := QuantumZipper.logDerivFwd V r (G (ℓ * z)))
      (hFne _ (hGmem _ hℓz).1) hℓ
    rw [(hder z hz).deriv]
    unfold cutArg
    rw [hun, ← hUdef, hL]
    exact h1
  have hargc : ContinuousOn (cutArg p Q r ℓ) IGBlueprint.H := by
    have hG1 : ContinuousOn (fun z : ℂ => G (ℓ * z)) IGBlueprint.H :=
      hGc.comp (continuous_const.mul continuous_id).continuousOn
        fun z hz => QuantumZipper.H_subset_Hbar (hmulH z hz)
    have h1 : ContinuousOn (fun z => p.arg (G (ℓ * z))) IGBlueprint.H :=
      hp.2.2.2.2.2.2.2.2.2.1.1.comp hG1 fun z hz => (hGmem _ (hmulH z hz)).1
    have h2 : ContinuousOn (fun z => (QuantumZipper.logDerivFwd V r (G (ℓ * z))).im)
        IGBlueprint.H := by
      intro z hz
      have h3 := N6_3Arg.continuousAt_logDerivFwd hV hr0 (hGmem _ (hmulH z hz))
      exact Complex.continuous_im.continuousAt.comp_continuousWithinAt
        (h3.comp_continuousWithinAt (f := fun z : ℂ => G (ℓ * z)) (hG1 z hz))
    refine (h1.sub h2).congr fun z hz => ?_
    have hℓz := hmulH z hz
    have hun : Q.unzip r ((ℓ : ℂ) * z) = G (ℓ * z) := by
      rw [hGH _ hℓz]
      change QuantumZipper.fwdMapInv U r _ = _
      rw [InteractingSLE.fwdMapInv_eq_of_eqOn hr0 hR hVE]
    have hL : QuantumZipper.logDerivFwd U r = QuantumZipper.logDerivFwd V r :=
      (QuantumZipper.CharFunRhs.logDerivFwd_eq_of_eqOn hr0 hVU).symm
    unfold cutArg
    rw [hun, ← hUdef, hL]
    rfl
  have hPH : MapsTo P IGBlueprint.H IGBlueprint.H := by
    intro z hz
    rw [hP z (QuantumZipper.H_subset_Hbar hz)]
    exact hFH (hGmem _ (hmulH z hz)).1
  have hPopen : IsOpen (P '' IGBlueprint.H) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    have han := hPd.analyticAt (QuantumZipper.isOpen_H.mem_nhds hz)
    have hd0 : deriv P z ≠ 0 := (harg z hz).1
    rw [← han.hasStrictDerivAt.map_nhds_eq hd0]
    exact image_mem_map (QuantumZipper.isOpen_H.mem_nhds hz)
  have hinj : InjOn P (IGBlueprint.H ∪ Complex.ofReal '' {x | 1 < σ * x}) := by
    have hbar : ∀ z ∈ IGBlueprint.H ∪ Complex.ofReal '' {x | 1 < σ * x},
        z ∈ QuantumZipper.Hbar := by
      rintro z (hz | ⟨x, -, rfl⟩)
      · exact QuantumZipper.H_subset_Hbar hz
      · exact hreal x
    have hray : ∀ x : ℝ, 1 < σ * x → ∃ y : ℝ, G (ℓ * x) = y ∧
        ∃ v : ℝ → ℂ, QuantumZipper.IsForwardSol V (y : ℂ) r v ∧ v r = (ℓ : ℂ) * x := by
      intro x hx
      have hu : ℓ < σ * (ℓ * x) := by
        have h1 := mul_lt_mul_of_pos_left hx hℓ
        rw [mul_one] at h1
        calc ℓ < ℓ * (σ * x) := h1
          _ = σ * (ℓ * x) := by ring
      obtain ⟨y, -, hGy, v, hv, hvr⟩ := hL1 _ hu
      push_cast at hGy hvr
      exact ⟨y, hGy, v, hv, hvr⟩
    have hcross : ∀ z ∈ IGBlueprint.H, ∀ x : ℝ, 1 < σ * x → G (ℓ * z) ≠ G (ℓ * x) := by
      intro z hz x hx hzx
      obtain ⟨y, hy, -⟩ := hray x hx
      have h1 := (hGmem _ (hmulH z hz)).1
      rw [hzx, hy] at h1
      change 0 < (y : ℂ).im at h1
      simp at h1
    intro z hz w hw hzw
    rw [hP z (hbar z hz), hP w (hbar w hw)] at hzw
    have h1 := hFinj (hGHbar (hmulbar (hbar z hz))) (hGHbar (hmulbar (hbar w hw))) hzw
    rcases hz with hz | ⟨x, hx, rfl⟩ <;> rcases hw with hw | ⟨x', hx', rfl⟩
    · rw [hGH _ (hmulH z hz), hGH _ (hmulH w hw)] at h1
      exact mul_left_cancel₀ hℓC (QuantumZipper.RS.injOn_fwdMapInv hV hV0 hr0
        (hmulH z hz) (hmulH w hw) h1)
    · exact absurd h1 (hcross z hz x' hx')
    · exact absurd h1.symm (hcross w hw x hx)
    · obtain ⟨y, hy, v, hv, hvr⟩ := hray x hx
      obtain ⟨y', hy', v', hv', hvr'⟩ := hray x' hx'
      have hyy : (y : ℂ) = y' := by rw [← hy, ← hy', h1]
      rw [← hyy] at hv'
      have h2 := QuantumZipper.F1.fwdMap_eq_of_isForwardSol hv ⟨hr0, le_rfl⟩
      have h3 := QuantumZipper.F1.fwdMap_eq_of_isForwardSol hv' ⟨hr0, le_rfl⟩
      exact mul_left_cancel₀ hℓC (by rw [← hvr, ← hvr', ← h2, ← h3])
  have hPR : ∀ x : ℝ, P x ∉ P '' IGBlueprint.H := by
    rintro x ⟨z, hz, hzx⟩
    rw [hP z (QuantumZipper.H_subset_Hbar hz), hP x (hreal x)] at hzx
    have h1 := hFinj (hGHbar (hmulbar (QuantumZipper.H_subset_Hbar hz)))
      (hGHbar (hmulbar (hreal x))) hzx
    have h2 := hGmem _ (hmulH z hz)
    rw [h1] at h2
    change G ((ℓ : ℂ) * (x : ℂ)) ∈ _ at h2
    rw [← Complex.ofReal_mul] at h2
    exact hL3 _ h2
  have hproper : Tendsto P (cocompact ℂ ⊓ 𝓟 QuantumZipper.Hbar) (cocompact ℂ) := by
    have hZpole : Q.zipChart r pole = pole := by
      rw [hZ.2 N1_1.pole_mem_closure_half]
      rfl
    have hinfty : Tendsto ((↑) : ℂ → OnePoint ℂ) (cocompact ℂ) (𝓝 pole) := by
      rw [← coclosedCompact_eq_cocompact]
      exact tendsto_iff_comap.2 OnePoint.comap_coe_nhds_infty.ge
    have h1 : Tendsto (fun z : ℂ => pt ((ℓ : ℂ) * z)) (cocompact ℂ ⊓ 𝓟 QuantumZipper.Hbar)
        (𝓝[closure half] pole) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (hinfty.comp (tendsto_cocompact_mul_left₀ hℓC)).mono_left inf_le_left
      · exact eventually_inf_principal.2
          (Eventually.of_forall fun z hz => N1_1.pt_mem_cl (hmulbar hz))
    have h2 : Tendsto (Q.zipChart r) (𝓝[closure half] pole) (𝓝[closure half] pole) := by
      have hmaps := (N4_6PostPhys.zipChart_geom h.gen h.cont h.zero hr hlife).2.1
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall hmaps⟩
      have h3 := (hZ.1 pole N1_1.pole_mem_closure_half).tendsto
      rwa [hZpole] at h3
    have h4 : Tendsto p.chart (𝓝[closure half] pole) (𝓝 pole) := by
      have h3 := (hg.cont pole N1_1.pole_mem_closure_half).tendsto
      rwa [hg.top] at h3
    have h5 := h4.comp (h2.comp h1)
    have h6 : Tendsto (fun z => pt (P z)) (cocompact ℂ ⊓ 𝓟 QuantumZipper.Hbar) (𝓝 pole) := by
      refine h5.congr' (eventually_inf_principal.2 (Eventually.of_forall fun z hz => ?_))
      change p.chart (Q.zipChart r (pt ((ℓ : ℂ) * z))) = pt (P z)
      rw [hP z hz, hzip _ (hmulbar hz), hptF _ (hGHbar (hmulbar hz))]
    rw [← coclosedCompact_eq_cocompact (X := ℂ)]
    conv => arg 3; rw [← OnePoint.comap_coe_nhds_infty]
    rw [coclosedCompact_eq_cocompact]
    exact tendsto_comap_iff.2 h6
  have hrayA : ∀ x : ℝ, 1 < σ * x → P x ∈ Set.range A.η := by
    intro x hx
    have hu : ℓ < σ * (ℓ * x) := by
      have h1 := mul_lt_mul_of_pos_left hx hℓ
      rw [mul_one] at h1
      calc ℓ < ℓ * (σ * x) := h1
        _ = σ * (ℓ * x) := by ring
    obtain ⟨y, hy, hGy, -⟩ := hL1 _ hu
    have hPx : P x = F y := by
      rw [hP x (hreal x), ← Complex.ofReal_mul, hGy]
    have h1 : p.chart (pt y) ∈ bank p.chart p.side.opp := by
      rw [h.side]
      exact ⟨pt y, ⟨y, hy, rfl⟩, rfl⟩
    rw [hp.2.2.2.2.2.2.2.1] at h1
    have h2 : p.chart (pt y) ∈ A.path.trace := by
      have h3 : p.arc A.path = A.path := by
        unfold Pocket.arc
        rw [h.first, h.last]
        exact N1_1.part_zero_one _
      rw [h3] at h1
      obtain ⟨s, hs, hse⟩ := h1
      exact ⟨s, Ioo_subset_Icc_self hs, hse⟩
    rw [N9_2Path.trace_path h.receiver.1] at h2
    obtain ⟨s, -, hse⟩ := h2
    have hAlife : A.life = ⊤ := h.receiver.2.2.2.1
    unfold Stage.fromTime at hse
    split_ifs at hse with hs1
    · refine ⟨(s / (1 - s)).toNNReal, ?_⟩
      rw [hPx]
      change _ = value (p.chart (pt y))
      rw [← hse]
      rfl
    · unfold Stage.endPoint at hse
      rw [if_pos hAlife] at hse
      exact absurd hse.symm (hpole _ (hreal y))
  have hrayQ : ∀ x : ℝ, σ * x ≤ 1 →
      (P x).im = 0 ∨ ∃ t ≤ r, P x = chartRead p.chart Q t := by
    intro x hx
    have hPx : P x = F (G ((ℓ * x : ℝ) : ℂ)) := by
      rw [hP x (hreal x), Complex.ofReal_mul]
    set u : ℝ := ℓ * x with hudef
    have htrack : ∀ z ∈ Q.track r, G u = z → ∃ t ≤ r, P x = chartRead p.chart Q t := by
      rintro z ⟨t, ht, rfl⟩ hz
      refine ⟨t, ht.2, ?_⟩
      rw [hPx, hz]
      rfl
    have hzbar : G u ∈ QuantumZipper.Hbar := hGHbar (hreal u)
    have hzim : 0 ≤ (G u).im := hzbar
    rcases hzim.lt_or_eq with hzH | hz0
    · right
      have hzfill : G u ∈ frontier (IGBlueprint.H \ fillH (Q.track r)) := by
        rw [← hhull, frontier_eq_closure_inter_closure]
        refine ⟨?_, subset_closure (hL3 u)⟩
        have h1 : Tendsto G (𝓝[IGBlueprint.H] (u : ℂ)) (𝓝 (G u)) :=
          (hGc u (hreal u)).mono QuantumZipper.H_subset_Hbar
        have := hne (u : ℂ) (hreal u)
        exact mem_closure_of_tendsto h1 (eventually_nhdsWithin_of_forall fun z hz => hGmem z hz)
      have hK : IsCompact (Q.track r) :=
        isCompact_Icc.image (N2_5.continuous_eta_of_generated h.gen)
      exact htrack _ (frontier_compl_fillH_inter_H_subset_compact hK ⟨hzfill, hzH⟩) rfl
    · set y : ℝ := (G u).re with hydef
      have hy : G u = (y : ℂ) := Complex.ext (by simp [hydef]) (by simpa using hz0.symm)
      rcases lt_trichotomy (σ * y) 0 with hneg | hzero | hpos
      · left
        have h1 : p.chart (pt y) ∈ p.side.physicalRay := by
          refine hp.2.2.2.2.2.1 ?_
          refine ⟨pt y, ?_, rfl⟩
          rw [h.side]
          refine ⟨y, ?_, rfl⟩
          change 0 < e.sign * y
          rw [hes]
          linarith
        obtain ⟨x', -, hx'⟩ := h1
        rw [hPx, hy]
        change (value (p.chart (pt y))).im = 0
        rw [← hx']
        exact Complex.ofReal_im x'
      · left
        have hy0 : y = 0 := by
          rcases mul_eq_zero.1 hzero with h' | h'
          · exact absurd h' (by rcases hσ with h'' | h'' <;> rw [h''] <;> norm_num)
          · exact h'
        rw [hPx, hy, hy0]
        change (value (p.chart (pt ((0 : ℝ) : ℂ)))).im = 0
        rw [Complex.ofReal_zero, hg.zero]
        rfl
      · right
        by_cases htr : (y : ℂ) ∈ Q.track r
        · exact htrack _ htr hy
        exfalso
        have hzx : Q.zipChart r (realPt u) = realPt y := by
          change Q.zipChart r (pt u) = pt y
          rw [hzip _ (hreal u), hy]
        obtain ⟨δ, hδ, hsub⟩ := ball_sub_compl_fill h.gen h.cont h.zero h.life hr htr hzx
        rw [← hhull] at hsub
        set d : ℝ := min (δ / 2) (σ * y / 2) with hddef
        have hd0 : 0 < d := lt_min (by linarith) (by linarith)
        have hdδ : d ≤ δ / 2 := min_le_left _ _
        have hdy : d ≤ σ * y / 2 := min_le_right _ _
        set y' : ℝ := y - σ * d with hy'def
        have hσy' : σ * y' = σ * y - d := by
          rw [hy'def, mul_sub, ← mul_assoc, hσ2, one_mul]
        have hy'0 : 0 < σ * y' := by rw [hσy']; linarith
        have hyy' : dist (y' : ℂ) (y : ℂ) = d := by
          rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hy'def]
          have : |σ| = 1 := by rcases hσ with h' | h' <;> rw [h'] <;> norm_num
          rw [show y - σ * d - y = -(σ * d) by ring, abs_neg, abs_mul, this, one_mul,
            abs_of_pos hd0]
        have hoff : (y' : ℂ) ∉ closure (QuantumZipper.fwdHull V r) := by
          intro hc
          obtain ⟨z, hz, hdz⟩ := Metric.mem_closure_iff.1 hc (δ / 2) (by linarith)
          have hzH : z ∈ IGBlueprint.H := InteractingSLE.Exist.fwdHull_subset_H (W := V) (t := r) r.2 hz
          refine (hsub ⟨?_, hzH⟩).2 hz
          rw [mem_ball]
          have h1 := dist_triangle z (y' : ℂ) (y : ℂ)
          rw [hyy', dist_comm z (y' : ℂ)] at h1
          linarith
        have hy'V : y' ≠ V 0 := by
          rw [hV0]
          intro hc
          rw [hc, mul_zero] at hy'0
          exact lt_irrefl _ hy'0
        obtain ⟨v', hv'⟩ := RLC.G8Det.alive_of_notMem_closure hV hy'V hr0 hoff
        have hal' := alive_of_sol_side hU hU0 hσ hr0 hy'0 (isForwardSol_eqOn hVU hv')
        have hoffy : (y : ℂ) ∉ closure (QuantumZipper.fwdHull V r) := by
          intro hc
          obtain ⟨z, hz, hdz⟩ := Metric.mem_closure_iff.1 hc δ hδ
          have hzH : z ∈ IGBlueprint.H := InteractingSLE.Exist.fwdHull_subset_H (W := V) (t := r) r.2 hz
          exact (hsub ⟨by rwa [mem_ball, dist_comm], hzH⟩).2 hz
        have hyV : y ≠ V 0 := by
          rw [hV0]
          intro hc
          rw [hc, mul_zero] at hpos
          exact lt_irrefl _ hpos
        obtain ⟨v, hv⟩ := RLC.G8Det.alive_of_notMem_closure hV hyV hr0 hoffy
        have hal := alive_of_sol_side hU hU0 hσ hr0 hpos (isForwardSol_eqOn hVU hv)
        have hvr : v r = (u : ℂ) := by
          obtain ⟨-, htend, -⟩ := QuantumZipper.RS.fwdFlow_near_alive_real hV hr0 hv
          exact hlim u (y : ℂ) (v r) hy htend
        have hsol := isForwardSol_eqOn (V := V) hVU.symm (sol_of_alive_side hU hσ hal)
        rw [← mul_assoc, hσ2, one_mul] at hsol
        have hcf : σ * MartChar.RealFlow.cflow (fun s => σ * U s) (σ * y) r = u := by
          have h2 := QuantumZipper.F1.fwdMap_eq_of_isForwardSol hv ⟨hr0, le_rfl⟩
          have h3 := QuantumZipper.F1.fwdMap_eq_of_isForwardSol hsol ⟨hr0, le_rfl⟩
          have h4 := h3.symm.trans (h2.trans hvr)
          exact_mod_cast h4
        have hcf' : MartChar.RealFlow.cflow (fun s => σ * U s) (σ * y) r = σ * u := by
          rw [← hcf, ← mul_assoc, hσ2, one_mul]
        have hlt : σ * y' < σ * y := by rw [hσy']; linarith
        have h5 := (MartChar.RealFlow.cflow_lt_and_sub_le hσU hal' hlt hr0
          (s := (r : ℝ)) ⟨hr0, le_rfl⟩).1
        have h6 := MartChar.RealFlow.rightImg_le_gImg hσU (x := 0) hr0 hy'0 hal'
        unfold MartChar.RealFlow.gImg at h6
        have h7 : σ * u ≤ ℓ := by
          rw [hudef]
          calc σ * (ℓ * x) = ℓ * (σ * x) := by ring
            _ ≤ ℓ * 1 := mul_le_mul_of_nonneg_left hx hℓ.le
            _ = ℓ := mul_one _
        rw [hℓeq] at h7
        linarith
  exact ⟨hℓ, hPc, hPd, ⟨hargc, harg⟩, hPH, hPopen, hinj, hPR, hproper, hrayA, hrayQ⟩

end IGBlueprint.Lib.N27_4
