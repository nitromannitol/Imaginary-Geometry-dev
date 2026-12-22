import IGBlueprint.Lib.N27_4_CutMap
import IGBlueprint.Lib.N15_3Restart
import IGBlueprint.Lib.N61_1C
import IGBlueprint.Lib.N62_4RestartGeometry
import IGBlueprint.Lib.N14_3Recovery
import IGBlueprint.Lib.N4_6Lifted
import IGBlueprint.Lib.N4_6PathTip

/-! The path left after the cut is a simple curve which meets the line past the force point
(Node 27.4, H3b). -/

open Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-- The stage seen after unzipping `Q` up to `r`. -/
noncomputable def restartStage (Q : Stage) (r : ℝ≥0) : Stage :=
  ⟨⟨fun u => Q.W (r + u) - Q.W r, fun _ _ _ => 0, ⊤⟩,
    fun s => InteractingSLE.loewnerTip
      (QuantumZipper.RS.shiftDrive Q.toDrive.realDriver r) s⟩

theorem restartStage_generated {Q : Stage} (hg : Q.generated) (hW : Continuous Q.W)
    (h0 : Q.W 0 = 0) (hl : Q.life = ⊤) (r : ℝ≥0) : (restartStage Q r).generated := by
  obtain ⟨h1, h2⟩ := N15_3.gen_shift hW h0 hg hl r
  have hγ : InteractingSLE.IsGeneratingTrace Q.W ⊤ Q.η := by
    have h := hg.1
    rwa [hl] at h
  have hcW : Continuous Q.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hW0 : Q.toDrive.realDriver 0 = 0 := by
    change Q.W (Real.toNNReal 0) = 0
    rw [Real.toNNReal_zero, h0]
  have hLT : InteractingSLE.IsLoewnerTrace Q.toDrive.realDriver
      (fun s : ℝ => Q.η s.toNNReal) :=
    InteractingSLE.isLoewnerTrace_of_isGeneratingTrace hγ
  refine ⟨h1, fun t _ => ?_, fun t ht => ?_, fun _ => ?_⟩
  · exact (hLT.extendFrom_shift_tip hcW hW0 r.2 t.2).1
  · exact absurd ht (not_le.2 ENNReal.coe_lt_top)
  · have h3 : Tendsto (restartStage Q r).η atTop (cocompact ℂ) := by
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      exact h2
    have h4 : Tendsto ((↑) : ℂ → OnePoint ℂ) (cocompact ℂ) (𝓝 pole) := by
      rw [← coclosedCompact_eq_cocompact]
      exact tendsto_iff_comap.2 OnePoint.comap_coe_nhds_infty.ge
    exact h4.comp h3

/-- The cut stage is simple and follows `Q` from the time of the cut, at a linear clock. -/
theorem cutStage_affine {k b : ℝ} {e : Side} {p : Pocket} {A B Q Qc : Stage} {r : ℝ≥0}
    (h : HeldPocket k b e p A B Q) (hr : 0 < r) (hrH : Q.η r ∈ IGBlueprint.H)
    (hc : CutStage e.opp b Q r Qc) :
    SimpleStage Qc ∧
    (∀ t, 0 < t → (Qc.η t).im = 0 → 1 < e.opp.sign * (Qc.η t).re) ∧
    ∃ c : ℝ≥0, 0 < c ∧
      ∀ t, cutMap p Q r (cutScale e.opp Q b r) (Qc.η t) = chartRead p.chart Q (r + c * t) := by
  obtain ⟨hℓ, -, -, -, -, -, -, -, -, -, hrayQ⟩ := cutMap_facts h hr hrH
  set ℓ : ℝ := cutScale e.opp Q b r with hℓdef
  set σ : ℝ := e.opp.sign with hσdef
  have hQlife : ∀ t : ℝ≥0, (t : ℝ≥0∞) < Q.life := fun t => by
    rw [h.life]
    exact ENNReal.coe_lt_top
  set d : Stage := restartStage Q r with hddef
  have hdg : d.generated := restartStage_generated h.gen h.cont h.zero h.life r
  have hdW : Continuous d.W :=
    (h.cont.comp (continuous_const.add continuous_id)).sub continuous_const
  have hd0 : d.W 0 = 0 := by
    change Q.W (r + 0) - Q.W r = 0
    rw [add_zero, sub_self]
  have hdl : d.life = Q.life - r := by
    change ⊤ = Q.life - (r : ℝ≥0∞)
    rw [h.life, ENNReal.top_sub_coe]
  have hshift : ∀ s : ℝ≥0, (s : ℝ≥0∞) < d.life → d.W s = Q.W (r + s) - Q.W r :=
    fun _ _ => rfl
  have htip : ∀ u : ℝ≥0, Q.zipChart r (pt (d.η u)) = pt (Q.η (r + u)) :=
    N4_6PathTip.tip_eq_all h.gen hdg h.cont hdW h.zero hd0 hr (hQlife r) hdl hshift
  have hlift : Q.liftedFuture r = d.path :=
    N4_6Lifted.liftedFuture_eq h.gen hdg h.cont hdW h.zero hd0 hr (hQlife r) hdl hshift
  have hQinj : Function.Injective Q.η := fun s t hst =>
    h.simple.1 (hQlife s) (hQlife t) hst
  have hdinj : Function.Injective d.η := by
    intro u v huv
    have h1 := (htip u).symm.trans
      ((congrArg (fun z => Q.zipChart r (pt z)) huv).trans (htip v))
    exact add_left_cancel (hQinj (OnePoint.coe_injective h1))
  -- the rescaled restart is the cut stage
  set L : ℝ≥0 := ℓ.toNNReal with hLdef
  have hL : (L : ℝ) = ℓ := Real.coe_toNNReal _ hℓ.le
  have hL0 : 0 < L := by
    rw [hLdef]
    exact Real.toNNReal_pos.2 hℓ
  set c : ℝ≥0 := L ^ 2 with hcdef
  have hc0 : c ≠ 0 := pow_ne_zero 2 hL0.ne'
  have hsqrt : √(c : ℝ) = ℓ := by
    rw [hcdef, NNReal.coe_pow, Real.sqrt_sq (NNReal.coe_nonneg L), hL]
  set d' : Stage := N61_1.sdil c d with hd'def
  have hd'g : d'.generated := N61_1.generated_sdil hc0 hdg
  have hd'W : Continuous d'.W := N61_1.continuous_dil c hdW
  have hd'0 : d'.W 0 = 0 := by
    change (√(c : ℝ))⁻¹ * d.W (c * 0) = 0
    rw [mul_zero, hd0, mul_zero]
  have hd'l : d'.life = ⊤ := by
    change (⊤ : ℝ≥0∞) / (c : ℝ≥0∞) = ⊤
    exact ENNReal.top_div_of_ne_top ENNReal.coe_ne_top
  have hpath : Qc.path = d'.path := by
    rw [hc.path, hlift, hd'def, N61_1.path_sdil hc0 hdg, hsqrt]
  have hηeq : Qc.η = d'.η :=
    N14_3.eta_eq_of_path_eq hc.gen hd'g hc.life hd'l hc.cont hd'W hc.zero hd'0 hpath
  have hη : ∀ t : ℝ≥0, Qc.η t = ((ℓ⁻¹ : ℝ) : ℂ) * d.η (c * t) := by
    intro t
    rw [hηeq]
    change (((√(c : ℝ))⁻¹ : ℝ) : ℂ) * d.η (c * t) = _
    rw [hsqrt]
  have hℓC : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
  have hmul : ∀ t : ℝ≥0, (ℓ : ℂ) * Qc.η t = d.η (c * t) := by
    intro t
    rw [hη t, Complex.ofReal_inv, mul_inv_cancel_left₀ hℓC]
  have hQcinj : Function.Injective Qc.η := by
    intro s t hst
    have h1 : d.η (c * s) = d.η (c * t) := by rw [← hmul s, ← hmul t, hst]
    exact mul_left_cancel₀ hc0 (hdinj h1)
  have hsimple : SimpleStage Qc :=
    N2_8.simpleStage_of hc.gen.1 hc.cont hc.zero hQcinj.injOn
  -- the chart of the held pocket
  have hg := isReadChart_of_pocket h.chord h.first h.last h.receiver.2.2.2.2.2.1
  have hbar : ∀ t : ℝ≥0, Q.η t ∈ QuantumZipper.Hbar := fun t => h.gen.2.1 t (hQlife t).le
  have hread : ∀ s t : ℝ≥0, chartRead p.chart Q s = chartRead p.chart Q t → s = t := by
    intro s t hst
    have hfin : ∀ w ∈ QuantumZipper.Hbar, p.chart (pt w) = pt (value (p.chart (pt w))) := by
      intro w hw
      have hne : p.chart (pt w) ≠ pole := by
        intro hcon
        have h1 := hg.inj (N1_1.pt_mem_cl hw) N1_1.pole_mem_closure_half
          (hcon.trans hg.top.symm)
        exact OnePoint.coe_ne_infty w h1
      obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hne
      rw [← hz]
      rfl
    have h1 : p.chart (pt (Q.η s)) = p.chart (pt (Q.η t)) := by
      rw [hfin _ (hbar s), hfin _ (hbar t)]
      exact congrArg pt hst
    exact hQinj (OnePoint.coe_injective
      (hg.inj (N1_1.pt_mem_cl (hbar s)) (N1_1.pt_mem_cl (hbar t)) h1))
  -- the value of the cut map along the cut stage
  have hP : ∀ t : ℝ≥0, cutMap p Q r ℓ (Qc.η t) = chartRead p.chart Q (r + c * t) := by
    intro t
    change value (p.chart (Q.zipChart r (pt ((ℓ : ℂ) * Qc.η t)))) = _
    rw [hmul t, htip]
    rfl
  -- contacts with the line lie past the force point
  have hhit : ∀ t, 0 < t → (Qc.η t).im = 0 → 1 < σ * (Qc.η t).re := by
    intro t ht him
    set u : ℝ≥0 := c * t with hudef
    have hu : 0 < u := mul_pos (pos_iff_ne_zero.2 hc0) ht
    have hdim : (d.η u).im = 0 := by
      rw [← hmul t, Complex.im_ofReal_mul, him, mul_zero]
    have hQim : (Q.η (r + u)).im = 0 :=
      (N62_4.restart_real_iff h.gen hdg h.cont h.zero h.life h.simple hr htip rfl hu).1 hdim
    have hside : 0 < σ * (Q.η (r + u)).re := h.hits _ (add_pos hr hu) hQim
    set y : ℝ := (d.η u).re with hydef
    have hy : d.η u = (y : ℂ) := Complex.ext (by simp [hydef]) (by simpa using hdim)
    have hz : Q.η (r + u) = (((Q.η (r + u)).re : ℝ) : ℂ) :=
      Complex.ext (by simp) (by simpa using hQim)
    have hlt : 1 < σ * (y / ℓ) := by
      by_contra hcon
      have hval : cutMap p Q r ℓ ((y / ℓ : ℝ) : ℂ) = chartRead p.chart Q (r + u) := by
        change value (p.chart (Q.zipChart r (pt ((ℓ : ℂ) * ((y / ℓ : ℝ) : ℂ))))) = _
        have h1 : (ℓ : ℂ) * ((y / ℓ : ℝ) : ℂ) = d.η u := by
          rw [hy, Complex.ofReal_div, mul_div_cancel₀ _ hℓC]
        rw [h1, htip]
        rfl
      rcases hrayQ (y / ℓ) (not_lt.1 hcon) with him0 | ⟨s, hs, hse⟩
      · have h1 : p.chart (pt (Q.η (r + u))) ∈ bank p.chart p.side.opp := by
          rw [h.side, hz]
          exact ⟨pt ((Q.η (r + u)).re : ℂ), ⟨_, hside, rfl⟩, rfl⟩
        rw [h.chord.2.2.2.2.2.2.2.1] at h1
        have h3 : p.arc A.path = A.path := by
          unfold Pocket.arc
          rw [h.first, h.last]
          exact N1_1.part_zero_one _
        rw [h3] at h1
        obtain ⟨s, hs, hse⟩ := h1
        have h4 := h.receiver.2.2.2.2.2.2 hs
        rw [hse] at h4
        obtain ⟨w, hw, hwe⟩ := h4
        have h5 : chartRead p.chart Q (r + u) = w := by
          change value (p.chart (pt (Q.η (r + u)))) = w
          rw [← hwe]
          rfl
        rw [hval, h5] at him0
        exact absurd him0 (ne_of_gt hw)
      · rw [hval] at hse
        have h1 := hread _ _ hse
        rw [← h1] at hs
        exact absurd hs (not_le.2 (lt_add_of_pos_right r hu))
    have hre : (Qc.η t).re = y / ℓ := by
      rw [hη t, Complex.re_ofReal_mul, ← hudef, ← hydef]
      ring
    rwa [hre]
  exact ⟨hsimple, hhit, c, pos_iff_ne_zero.2 hc0, hP⟩

/-- **H3b.** The cut stage is simple and follows `Q` from the time of the cut. -/
theorem cutStage_facts {k b : ℝ} {e : Side} {p : Pocket} {A B Q Qc : Stage} {r : ℝ≥0}
    (h : HeldPocket k b e p A B Q) (hr : 0 < r) (hrH : Q.η r ∈ IGBlueprint.H)
    (hc : CutStage e.opp b Q r Qc) :
    SimpleStage Qc ∧
    (∀ t, 0 < t → (Qc.η t).im = 0 → 1 < e.opp.sign * (Qc.η t).re) ∧
    ∃ θ : ℝ≥0 → ℝ≥0, StrictMono θ ∧ Continuous θ ∧ θ 0 = r ∧
      (∀ t, cutMap p Q r (cutScale e.opp Q b r) (Qc.η t) = chartRead p.chart Q (θ t)) ∧
      ∀ t ≥ r, ∃ t', θ t' = t := by
  obtain ⟨h1, h2, c, hc0, hP⟩ := cutStage_affine h hr hrH hc
  refine ⟨h1, h2, fun t => r + c * t, ?_, ?_, ?_, hP, fun t ht => ?_⟩
  · intro s t hst
    exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hst hc0)
  · exact continuous_const.add (continuous_const.mul continuous_id)
  · simp
  · refine ⟨(t - r) / c, ?_⟩
    change r + c * ((t - r) / c) = t
    rw [mul_div_cancel₀ _ hc0.ne', add_tsub_cancel_of_le ht]

end IGBlueprint.Lib.N27_4
