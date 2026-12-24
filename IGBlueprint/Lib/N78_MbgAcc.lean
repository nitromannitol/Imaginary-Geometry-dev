import IGBlueprint.Lib.N15_5Accumulate

/-!
# Node 78.1, `CatchLineStep`: after the first contact beyond a point, on the stage

`g > 0` is swallowed at the time `t₀`. `not_before`: the trace is not on `[g,∞)` before `t₀`. `early_real`: when the restarted path visits the right ray at once, the
trace is on the real line at times next to `t₀`, after it (the proof is the one of `N15_5.accum_of_rpath_early`). `first_accum`: the same in the time of the curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mbg

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2 IGBlueprint.Lib.StageMarkov
  IGBlueprint.Lib.N15_3Meet IGBlueprint.Lib.N15_3H IGBlueprint.Lib.N15_3Ret
open QuantumZipper (fwdMap fwdMapInv fwdHull)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

/-- Before `g` is swallowed the trace is not on `[g,∞)`. -/
theorem not_before {a : Stage} (hW : Continuous a.W) (hw0 : a.W 0 = 0) (hg : a.generated) (hl : a.life = ⊤) {g : ℝ} (hg0 : 0 < g) {t0 : ℝ≥0}
    (hsw : a.toDrive.swallows g t0) {v : ℝ≥0} {y : ℝ} (hy : g ≤ y) (he : a.η v = (y : ℂ)) : t0 ≤ v := by
  by_contra hlt
  obtain ⟨s₀, hs₀, -, -, hswy⟩ := N15_3.first_visit_swallows hW hw0 hg hl (hg0.trans_le hy) he
  obtain ⟨u, hu⟩ : a.toDrive.exposed g s₀ := hsw.2.2.2 s₀ (hs₀.trans_lt (not_le.1 hlt))
  have hW0 : a.toDrive.realDriver 0 = 0 := by
    show a.W (0 : ℝ).toNNReal = 0; rw [Real.toNNReal_zero, hw0]
  have hA1 : InteractingSLE.MartChar.RealFlow.Alive a.toDrive.realDriver g s₀ :=
    N2_6.alive_of_isForwardSol s₀.2 (by rw [hW0]; exact hg0) hu
  exact hswy.2.2.1 (N2_6.isForwardSol_of_alive (hA1.of_le (hW.comp continuous_real_toNNReal) hy s₀.2))

/-- At the swallowing time of `g` the trace is on `[g,∞)`. -/
theorem visit_at {a : Stage} (hW : Continuous a.W) (hw0 : a.W 0 = 0) (hg : a.generated) (hl : a.life = ⊤) {g : ℝ} (hg0 : 0 < g) {t0 : ℝ≥0}
    (hsw : a.toDrive.swallows g t0) : ∃ y : ℝ, g ≤ y ∧ a.η t0 = (y : ℂ) := by
  have hγ : InteractingSLE.IsGeneratingTrace a.W ⊤ a.η := by
    have h := hg.1; rwa [hl] at h
  obtain ⟨s, hs, y, hy1, hηs⟩ := InteractingSLE.CfNoReturn.exists_visit_of_isSwallowedBy hγ hW hw0 hg0 hsw.2.2.1
  rw [le_antisymm (not_before hW hw0 hg hl hg0 hsw hy1 hηs) hs]
  exact ⟨y, hy1, hηs⟩

/-- Early visits of the restarted path are real points of the trace next to `t₀`. -/
theorem early_real {w : Word} {a : Stage} (hW : Continuous a.W) (hV : ∀ s i, Continuous (a.V s i)) (hw0 : a.W 0 = 0) (hg : a.generated) (hl : a.life = ⊤)
    (hinj : Function.Injective a.η) {t0 : ℝ≥0} (ht0 : 0 < t0) {y0 : ℝ} (hηt0 : a.η t0 = (y0 : ℂ))
    (hearly : ∀ ε : ℝ, 0 < ε → ∃ u ∈ Ioo (0 : ℝ) (min 1 ε), (rpath w t0 a).run u ∈ Side.right.physicalRay) {δN : ℝ≥0} (hδN : 0 < δN) :
    ∃ s : ℝ≥0, 0 < s ∧ s < δN ∧ (a.η (t0 + s)).im = 0 := by
  set Wr := a.toDrive.realDriver
  have hcW : Continuous Wr := hW.comp continuous_real_toNNReal
  have hW0 : Wr 0 = 0 := by show a.W (0 : ℝ).toNNReal = 0; rw [Real.toNNReal_zero, hw0]
  have hγ : InteractingSLE.IsGeneratingTrace a.W ⊤ a.η := by
    have h := hg.1; rwa [hl] at h
  have hLT : InteractingSLE.IsLoewnerTrace Wr (fun u : ℝ => a.η u.toNNReal) :=
    InteractingSLE.isLoewnerTrace_of_isGeneratingTrace hγ
  have hηc : Continuous a.η := N2_5.continuous_eta_of_generated hg
  set η₀ : ℝ≥0 → ℂ := fun s => InteractingSLE.loewnerTip (QuantumZipper.RS.shiftDrive Wr t0) s
  have hη00 : η₀ 0 = 0 := (N15_3.gen_shift hW hw0 hg hl t0).1.1
  obtain ⟨p, hrp, hp⟩ := rpath_raw (w := w) (t := t0) hW hV hw0 hg hl
  have hpT : ∀ s : ℝ≥0, p (rawT s) = pt (η₀ s) := fun s => hp s _
  have hp0 : p 0 = pt 0 := by rw [← rawT_zero, hpT, hη00]
  -- `p` is nonconstant on `[0, rawT δN]`, so `clock p (rawT δN) > 0`
  have hclock_pos : 0 < Curve.clock p (rawT δN) := by
    obtain ⟨v, hv, hvK⟩ := hLT.exists_mem_diff hcW hW0 t0.2
      (show (t0 : ℝ) < ((t0 + δN : ℝ≥0) : ℝ) by rw [NNReal.coe_add]; linarith [NNReal.coe_pos.2 hδN])
    have hv1 : (t0 : ℝ) < v := hv.1
    set s' : ℝ≥0 := (v - t0).toNNReal
    have hs'_le : s' ≤ δN := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)]
      have hv2 : v ≤ (t0 : ℝ) + δN := by simpa using hv.2
      linarith
    have hs'v : t0 + s' = v.toNNReal := by
      rw [← NNReal.coe_inj, NNReal.coe_add, Real.coe_toNNReal _ (by linarith),
        Real.coe_toNNReal _ (by linarith [t0.2])]
      ring
    have hηs'_ne : η₀ s' ≠ 0 := by
      intro h0
      obtain ⟨-, hsh, -⟩ := hLT.extendFrom_shift_tip hcW hW0 t0.2 s'.2
      have hsh0 : extendFrom QuantumZipper.H (fwdMapInv Wr t0) (η₀ 0) = a.η ((t0 : ℝ) + (0 : ℝ≥0)).toNNReal :=
        (hLT.extendFrom_shift_tip hcW hW0 t0.2 (0 : ℝ≥0).2).2.1
      rw [hη00] at hsh0
      have e1 : a.η (t0 + s') = a.η t0 := by
        have h1 : extendFrom QuantumZipper.H (fwdMapInv Wr t0) (η₀ s') = a.η (t0 + s') := by
          refine hsh.trans ?_
          show a.η ((t0 : ℝ) + s').toNNReal = _
          rw [← NNReal.coe_add, Real.toNNReal_coe]
        have h2 : extendFrom QuantumZipper.H (fwdMapInv Wr t0) 0 = a.η t0 := by
          refine hsh0.trans ?_
          show a.η ((t0 : ℝ) + 0).toNNReal = _
          rw [add_zero, Real.toNNReal_coe]
        rw [h0] at h1
        exact h1.symm.trans h2
      rw [hs'v, hηt0] at e1
      have him : 0 < (a.η v.toNNReal).im := hvK.1.1
      rw [e1] at him
      simp at him
    have hne : p (rawT s') ≠ p 0 := by
      rw [hpT, hp0]
      exact fun h => hηs'_ne (OnePoint.coe_injective h)
    have hc' : 0 < Curve.clock p (rawT s') := by
      rcases (N4_3Rep.clock_nonneg p (rawT s')).lt_or_eq with h | h
      · exact h
      · exact absurd (N4_3Rep.eq_of_clock_eq p unitInterval.nonneg'
          (by rw [N4_3Rep.clock_zero]; exact h)).symm hne
    exact hc'.trans_le (N4_3Rep.clock_mono p (rawT_mono hs'_le))
  have hL : 0 < Curve.clock p 1 := hclock_pos.trans_le (N4_3Rep.clock_mono p unitInterval.le_one')
  set ε₀ : ℝ := (N4_3Rep.Phi p (rawT δN) : ℝ)
  have hε₀ : 0 < ε₀ := by
    rw [show ε₀ = Curve.clock p (rawT δN) / Curve.clock p 1 from N4_3Rep.Phi_coe p hL (rawT δN)]
    exact div_pos hclock_pos hL
  obtain ⟨u, hu, r, hr, hru⟩ := hearly ε₀ hε₀
  have huI : u ∈ unitInterval := ⟨hu.1.le, hu.2.le.trans (min_le_left _ _)⟩
  obtain ⟨w, hw⟩ := N4_3Rep.Phi_surj p hL ⟨u, huI⟩
  have hpw : p w = realPt r := by
    rw [hrp, N15_3P.run_ofRaw_eq hL huI hw] at hru
    exact hru.symm
  have hw_lt : w < rawT δN := by
    by_contra hge
    have hle : N4_3Rep.Phi p (rawT δN) ≤ N4_3Rep.Phi p w := N4_3Rep.Phi_mono p (not_lt.1 hge)
    have hle' : ε₀ ≤ u := by
      have := Subtype.coe_le_coe.2 hle
      rwa [hw] at this
    exact not_le.2 (hu.2.trans_le (min_le_right _ _)) hle'
  have hw1 : (w : ℝ) < 1 := (Subtype.coe_lt_coe.2 hw_lt).trans (by
    show (δN : ℝ) / (1 + δN) < 1
    rw [div_lt_one (by positivity)]; linarith [δN.2])
  set s : ℝ≥0 := ((w : ℝ) / (1 - w)).toNNReal
  have hw_eq : rawT s = w := by
    apply Subtype.ext
    show (s : ℝ) / (1 + s) = w
    have h0 : 0 ≤ (w : ℝ) / (1 - w) := div_nonneg w.2.1 (sub_pos.2 hw1).le
    rw [Real.coe_toNNReal _ h0]
    have hne : (1 : ℝ) - w ≠ 0 := (sub_pos.2 hw1).ne'
    field_simp [hne]; ring
  have hs_lt : s < δN := by
    by_contra hge
    have h1 := rawT_mono (not_lt.1 hge)
    rw [hw_eq] at h1
    exact not_le.2 hw_lt h1
  have hr_pos : 0 < r := by simpa [Side.ray, Side.sign] using hr
  have hη₀s : η₀ s = (r : ℂ) := by
    have h1 : pt (η₀ s) = realPt r := by rw [← hpT, hw_eq, hpw]
    exact OnePoint.coe_injective h1
  have hs_pos : 0 < s := by
    refine lt_of_le_of_ne bot_le fun h => ?_
    rw [← h, hη00] at hη₀s
    exact hr_pos.ne (by exact_mod_cast hη₀s)
  exact ⟨s, hs_pos, hs_lt, N15_5.im_eq_zero_of_shift_real hW hw0 hg hl hinj ht0 hs_pos hη₀s⟩

/-- **After the first contact beyond `g`**, in the time of the curve. -/
theorem first_accum {w : Word} {a : Stage} (hW : Continuous a.W) (hV : ∀ s i, Continuous (a.V s i)) (hw0 : a.W 0 = 0) (hg : a.generated) (hl : a.life = ⊤)
    (hinj : Function.Injective a.η) {g : ℝ} (hg0 : 0 < g) {t0 : ℝ≥0} (ht0 : 0 < t0) (hsw : a.toDrive.swallows g t0)
    (hearly : ∀ ε : ℝ, 0 < ε → ∃ u ∈ Ioo (0 : ℝ) (min 1 ε), (rpath w t0 a).run u ∈ Side.right.physicalRay) :
    ∃ T ∈ Ioo (0:ℝ) 1, ∃ y : ℝ, g ≤ y ∧ (Curve.ofRaw (PathMeasurable.raw a)).run T = realPt y ∧
      (∀ t ∈ Ico 0 T, (Curve.ofRaw (PathMeasurable.raw a)).run t ≠ pole ∧ ∀ y : ℝ, g ≤ y → (Curve.ofRaw (PathMeasurable.raw a)).run t ≠ realPt y) ∧
      ∀ ε > 0, ∃ t ∈ Ioo T (T + ε), t < 1 ∧ ∃ y : ℝ, (Curve.ofRaw (PathMeasurable.raw a)).run t = realPt y := by
  obtain ⟨y0, hy0, hηt0⟩ := visit_at hW hw0 hg hl hg0 hsw
  have hgood := PathMeasurable.good_of_generated hg
  set p := PathMeasurable.raw a with hpd
  have hT1 : ∀ t : ℝ≥0, ((rawT t : unitInterval) : ℝ) < 1 := fun t => by
    show (t : ℝ) / (1 + t) < 1; rw [div_lt_one (by positivity)]; linarith [t.2]
  have hp : ∀ t : ℝ≥0, p (rawT t) = pt (a.η t) := fun t => by
    rw [hpd, PathMeasurable.raw_apply, ite_eq_left hgood]
    have hq : ((rawT t : unitInterval) : ℝ) / (1 - (rawT t : unitInterval)) = t := by
      show ((t : ℝ) / (1 + t)) / (1 - (t : ℝ) / (1 + t)) = t
      have h1 : (1 : ℝ) + t ≠ 0 := by positivity
      field_simp [h1]; ring
    show (if ((rawT t : unitInterval) : ℝ) < 1 then pt (a.η (((rawT t : unitInterval) : ℝ) / (1 - (rawT t : unitInterval))).toNNReal) else _) = _
    rw [ite_eq_left (hT1 t), hq, Real.toNNReal_coe]
  have hrt : ∀ v : unitInterval, (v : ℝ) < 1 → ∃ t : ℝ≥0, rawT t = v := fun v hv => by
    refine ⟨((v : ℝ) / (1 - v)).toNNReal, Subtype.ext ?_⟩
    show ((((v : ℝ) / (1 - v)).toNNReal : ℝ≥0) : ℝ) / (1 + (((v : ℝ) / (1 - v)).toNNReal : ℝ≥0)) = v
    rw [Real.coe_toNNReal _ (div_nonneg v.2.1 (sub_pos.2 hv).le)]
    have hne : (1 : ℝ) - v ≠ 0 := (sub_pos.2 hv).ne'
    field_simp [hne]; ring
  have hη0 : a.η 0 = 0 := by simpa using hg.1.1
  have hL : 0 < Curve.clock p 1 := by
    by_contra hn
    have h1 : Curve.clock p 1 = 0 := le_antisymm (not_lt.1 hn) (N4_3Rep.clock_nonneg p 1)
    have h2 : Curve.clock p (rawT t0) = 0 := le_antisymm ((N4_3Rep.clock_mono p unitInterval.le_one').trans h1.le) (N4_3Rep.clock_nonneg p _)
    have h3 : p (rawT 0) = p (rawT t0) := N4_3Rep.eq_of_clock_eq p (rawT_mono ht0.le) (by rw [h2, rawT_zero, N4_3Rep.clock_zero])
    rw [hp, hp] at h3
    exact ht0.ne (hinj (OnePoint.coe_injective h3))
  set Φ : ℝ≥0 → ℝ := fun t => (N4_3Rep.Phi p (rawT t) : ℝ) with hΦ
  have hrun : ∀ t : ℝ≥0, (Curve.ofRaw p).run (Φ t) = pt (a.η t) := fun t => by
    rw [← hp, hΦ]; exact N15_3P.run_ofRaw_eq hL (N4_3Rep.Phi p (rawT t)).2 rfl
  have hmono : StrictMono Φ := by
    intro s t hst
    refine lt_of_le_of_ne (N4_3Rep.Phi_mono p (rawT_mono hst.le)) fun h => ?_
    have h1 := N4_3Rep.eq_of_Phi_eq p hL (Subtype.ext h)
    rw [hp, hp] at h1
    exact hst.ne (hinj (OnePoint.coe_injective h1))
  have hΦ1 : ∀ t, Φ t < 1 := fun t => (hmono (lt_add_one t)).trans_le (N4_3Rep.Phi p _).2.2
  have hcΦ : Continuous Φ := by
    refine continuous_subtype_val.comp ((N4_3Rep.Phi_continuous p).comp (Continuous.subtype_mk ?_ _))
    exact NNReal.continuous_coe.div (continuous_const.add NNReal.continuous_coe) fun t => by positivity
  refine ⟨Φ t0, ⟨(N4_3Rep.Phi p (rawT 0)).2.1.trans_lt (hmono ht0), hΦ1 t0⟩, y0, hy0, by rw [hrun, hηt0]; rfl, fun t ht => ?_, fun ε hε => ?_⟩
  · obtain ⟨v, hv⟩ := N4_3Rep.Phi_surj p hL ⟨t, ht.1, (ht.2.trans (hΦ1 t0)).le⟩
    have hv0 : v < rawT t0 := by
      by_contra hn
      have h1 := Subtype.coe_le_coe.2 (N4_3Rep.Phi_mono p (not_lt.1 hn))
      rw [hv] at h1
      exact not_le.2 ht.2 h1
    obtain ⟨s, rfl⟩ := hrt v ((Subtype.coe_lt_coe.2 hv0).trans (hT1 t0))
    have hts : t = Φ s := (congrArg Subtype.val hv).symm
    have hst : s < t0 := hmono.lt_iff_lt.1 (hts ▸ ht.2)
    rw [hts, hrun]
    exact ⟨OnePoint.coe_ne_infty _, fun y hy h => not_le.2 hst (not_before hW hw0 hg hl hg0 hsw hy (OnePoint.coe_injective h))⟩
  · obtain ⟨δ, hδ, hc⟩ := Metric.continuousAt_iff.1 (hcΦ.continuousAt (x := t0)) ε hε
    obtain ⟨s, hs, hs1, him⟩ := early_real hW hV hw0 hg hl hinj ht0 hηt0 hearly (δN := δ.toNNReal) (Real.toNNReal_pos.2 hδ)
    have hd : dist (t0 + s) t0 < δ := by
      rw [NNReal.dist_eq, NNReal.coe_add, add_sub_cancel_left, abs_of_pos (NNReal.coe_pos.2 hs)]
      have h1 : (s : ℝ) < δ.toNNReal := hs1
      rwa [Real.coe_toNNReal _ hδ.le] at h1
    have h2 := hc hd
    rw [Real.dist_eq, abs_lt] at h2
    refine ⟨Φ (t0 + s), ⟨hmono (lt_add_of_pos_right t0 hs), by linarith [h2.2]⟩, hΦ1 _, (a.η (t0 + s)).re, ?_⟩
    rw [hrun]
    exact congrArg pt (Complex.ext rfl (by simp [him]))

end IGBlueprint.Lib.N78_Mbg
