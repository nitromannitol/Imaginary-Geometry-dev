import IGBlueprint.Lib.N8_3FinReal
import IGBlueprint.Lib.N8_3FinRet
import IGBlueprint.Lib.N42_1FinFine
import InteractingSLE.Spec.Sec7.FanTipFiber

/-!
# Node 8.3: a return to a ball is an approach of the restarted path to the images of `0`

`no_return`: let `b` agree up to `t` with a stage `a` of infinite lifetime whose trace is outside the
ball of radius `R` after `s ≤ t`. If the path of `b` restarted at `t` does not come close to the
images of `0+` and `0-` at `t`, then the trace of `b` is outside the ball after `t`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_3Fin

open IGBlueprint InteractingSLE QuantumZipper InteractingSLE.MartChar.RealFlow

/-- The points of the trace before the lifetime are on the path of a good stage. -/
theorem mem_path_of_good {c : Stage} (hc : c ∈ PathMeasurable.good) {v : ℝ≥0} :
    pt (c.η v) ∈ c.path.trace := by
  have h1 : c.path = Curve.ofRaw (N1_1.rawOf (PathMeasurable.fromTime_continuousOn_good hc)) :=
    N1_1.ofFun_eq_rawOf _
  rw [h1, N15_3G1Cut.trace_ofRaw]
  have h0 : (0 : ℝ) ≤ (v : ℝ) / (1 + v) := by positivity
  refine ⟨⟨(v : ℝ) / (1 + v), h0, (N15_1.phi_lt_one v.coe_nonneg).le⟩, ?_⟩
  show c.fromTime ((v : ℝ) / (1 + v)) = _
  exact N15_1.fromTime_phi c

theorem no_return {w : Word} {a b : Stage} (hal : a.life = ⊤) (hag : a.generated)
    (haW : Continuous a.W) (ha0 : a.W 0 = 0) (hbg : b.generated) (hbW : Continuous b.W)
    (hb0 : b.W 0 = 0) {s t : ℝ≥0} (hst : s ≤ t) (htl : (t : ℝ≥0∞) < b.life)
    (hre : N15_1.RestartTraceAt w t b) (hab : ∀ u, u ≤ t → a.η u = b.η u ∧ a.W u = b.W u)
    {ε R P Δ : ℝ} (hR0 : 0 < R) (hε : ∀ r : ℝ≥0, r ≤ s → |a.W r| ≤ ε)
    (hR : ∀ r : ℝ≥0, s ≤ r → R ≤ ‖a.η r‖) (hP : gapR a.realDriver s ≤ P)
    (hP' : gapL a.realDriver s ≤ P) (hΔ : 4 * R + (24 * ε + 8 * √s) + P < Δ)
    (hmiss : StageMarkov.rpath w t b ∉ Hit (gapR a.realDriver t) Δ ∪ Hit (-gapL a.realDriver t) Δ) :
    ∀ u : ℝ≥0, t ≤ u → R ≤ ‖b.η u‖ := by
  have hac : Continuous a.realDriver := haW.comp continuous_real_toNNReal
  have hbc : Continuous b.realDriver := hbW.comp continuous_real_toNNReal
  have ha0' : a.realDriver 0 = 0 := by simpa [Drive.realDriver] using ha0
  have hb0' : b.realDriver 0 = 0 := by simpa [Drive.realDriver] using hb0
  have hWW : EqOn b.realDriver a.realDriver (Icc 0 t) := fun r hr =>
    (hab r.toNNReal (Real.toNNReal_le_iff_le_coe.2 hr.2)).2.symm
  have hagen : IsGeneratingTrace a.W ⊤ a.η := hal ▸ hag.1
  have htr : IsLoewnerTrace a.realDriver fun r : ℝ => a.η r.toNNReal :=
    isLoewnerTrace_of_isGeneratingTrace hagen
  have key : ∀ u : ℝ≥0, t ≤ u → (u : ℝ≥0∞) < b.life → R ≤ ‖b.η u‖ := by
    intro u htu hul
    by_contra hlt
    push Not at hlt
    obtain ⟨v, rfl⟩ : ∃ v, u = t + v := ⟨u - t, (add_tsub_cancel_of_le htu).symm⟩
    have hvl : (v : ℝ≥0∞) < b.life - t := by
      rw [lt_tsub_iff_left, ← ENNReal.coe_add]
      exact hul
    set ζ := Zhan.shiftTip b.W t v with hζ
    have hζH : ζ ∈ Hbar := N5_4.shiftTip_mem_Hbar hbg hbW hb0 hvl
    have h1 : extendFrom H (b.unzip t) ζ = b.η (t + v) :=
      StageMarkov.stage_extendFrom_shiftTip hbg hbW hb0 hul
    have h2 : ext a.realDriver t ζ = b.η (t + v) := by
      rw [← h1]
      exact congrFun (Sec7.extendFrom_fwdMapInv_congr hac ha0' hbc hb0' t.coe_nonneg
        fun r hr => (hWW hr).symm) ζ
    have h3 := near_image (t := t) (P := P) (ε := ε) htr hac ha0' s.coe_nonneg
      (NNReal.coe_le_coe.2 hst) (fun r hr => hε _ (Real.toNNReal_le_iff_le_coe.2 hr.2)) hR0
      (fun r hr => hR _ (by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (s.coe_nonneg.trans hr.1)]
        exact hr.1)) hP hP' hζH (by rw [h2]; exact hlt)
    have h4 : pt ζ ∈ (StageMarkov.rpath w t b).trace := by
      rw [N15_1.rpath_eq hre.1, hζ, ← hre.2 v hvl]
      exact mem_path_of_good hre.1
    refine hmiss ?_
    rcases h3 with h3 | h3
    · exact .inl ⟨ζ, h4, hζH, h3.trans_lt hΔ⟩
    · exact .inr ⟨ζ, h4, hζH, h3.trans_lt hΔ⟩
  intro u htu
  rcases lt_or_ge (u : ℝ≥0∞) b.life with h | h
  · exact key u htu h
  · have hfin : b.life ≠ ⊤ := (h.trans_lt ENNReal.coe_lt_top).ne
    rw [hbg.2.2.1 u h]
    set T := b.life.toNNReal with hT
    have hTl : (T : ℝ≥0∞) = b.life := ENNReal.coe_toNNReal hfin
    have htT : t < T := by rwa [← ENNReal.coe_lt_coe, hTl]
    have hne : (𝓝[<] T).NeBot := nhdsLT_neBot_of_exists_lt ⟨t, htT⟩
    refine ge_of_tendsto (((N2_5.continuous_eta_of_generated hbg).norm.tendsto T).mono_left
      (nhdsWithin_le_nhds (s := Iio T))) ?_
    filter_upwards [Ioo_mem_nhdsLT htT] with r hr
    exact key r hr.1.le (by rw [← hTl]; exact ENNReal.coe_lt_coe.2 hr.2)

/-- The relative position of the image of a mark at `0+`. -/
theorem pos_right {w : Word} {b : Stage} (hW : Continuous b.W) (h0 : b.W 0 = 0)
    (htr : b.toDrive.transports w) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < b.life) (j : Fin w.right.length) :
    (StageMarkov.stSt w t b).2 j = rightImg b.realDriver (w.xR j) t - b.W t :=
  congrArg (· - b.W t) (N42_1Fin.right_img hW h0 htr ht j)

theorem pos_left {w : Word} {b : Stage} (hW : Continuous b.W)
    (htr : b.toDrive.transports w) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < b.life) (i : Fin w.left.length) :
    (StageMarkov.stSt w t b).1 i = -rightImg (fun s => -b.realDriver s) (-w.xL i) t - b.W t :=
  congrArg (· - b.W t) (N42_1Fin.left_img hW htr ht i)

end IGBlueprint.Lib.N8_3Fin
