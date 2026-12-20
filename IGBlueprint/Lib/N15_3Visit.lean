import IGBlueprint.Lib.N15_3Restart
import IGBlueprint.Lib.N15_3Chart
import IGBlueprint.Lib.N4_7Dim
import InteractingSLE.Foundations.Loewner.YuanCorollary13
import InteractingSLE.Spec.RealContact.TermEntryChart
import QuantumZipper.Proofs.Thm14.FromThm13
import InteractingSLE.Spec.Supplement.BW1InEndDetBase
import InteractingSLE.Spec.Supplement.LPTrace

/-!
# Node 15.3: the visit statement of the restart chart

`RestartVisit` (N15_3Chart) is proved here. On an infinite lifetime, take a right mark `x`
exposed at `t` and visited at `u ≥ t`.

* The restarted drive `Ψ w (stSh w t a)` has driver `W(t + ·) − W(t)` and lifetime `⊤`
  (`hval_stSh`, `psi_W`, `psi_life`).
* The shifted Loewner tip `loewnerTip (shiftDrive W t)` generates it ([Yua22] Corollary 1.3,
  `IsLoewnerTrace.isLoewnerTrace_shift`), and it tends to infinity, since the chart at `t` is
  bounded on bounded sets (`gen_shift`). So the restarted path runs through the shifted tip
  (`mem_rpath_trace`).
* The chart at `t` carries the shifted tip at `u − t` to `η u = x`
  (`IsLoewnerTrace.extendFrom_shift_tip`). The forward map is continuous at the exposed point
  `x` and inverts the chart on `ℍ`, so the shifted tip is `g_t(x) − W_t = V_t − W_t`
  (`tip_eq_of_hit`).
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N15_3

open IGBlueprint IGBlueprint.Lib.N2_6 IGBlueprint.Lib.N2_7Contact
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv)

local notation "HH" => QuantumZipper.H
open QuantumZipper.RS (shiftDrive)
open InteractingSLE.LawUnique (HistorySpace DrivingValue killedHistory upperDyadic dyadicTime)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

/-- **The restarted path runs through the shifted tip.** -/
theorem mem_rpath_trace {w : Word} {t : ℝ≥0} {a : Stage} (hW : Continuous a.W)
    (hV : ∀ s i, Continuous (a.V s i)) (hw0 : a.W 0 = 0) (hg : a.generated) (hl : a.life = ⊤)
    (s : ℝ≥0) :
    pt (InteractingSLE.loewnerTip (shiftDrive a.toDrive.realDriver t) s) ∈
      (StageMarkov.rpath w t a).trace := by
  obtain ⟨b,hgood,_,_,he,hct⟩ := rpath_stage (w := w) (t := t) hW hV hw0 hg hl
  rw [he,N4_7Dim.trace_ofRaw]
  have hs0 : (0 : ℝ) ≤ s := s.2
  have hu : (s : ℝ) / (1 + s) ∈ unitInterval :=
    ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  refine ⟨⟨_, hu⟩, ?_⟩
  rw [PathMeasurable.raw_apply, if_pos hgood]
  have hu1 : (s : ℝ) / (1 + s) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hq : (s : ℝ) / (1 + s) / (1 - (s : ℝ) / (1 + s)) = s := by
    field_simp
    ring
  show (if (s : ℝ) / (1 + s) < 1 then pt (b.η
      ((s : ℝ) / (1 + s) / (1 - (s : ℝ) / (1 + s))).toNNReal) else _) = _
  rw [if_pos hu1, hq, Real.toNNReal_coe]
  show pt (b.η s) = _
  rw [hct]

/-! ### The visit statement -/

/-- The force point of an exposed mark, minus the driver, solves the centred flow. -/
theorem fsol_of_exposed {q : ℝ} {w : Word} {a : Drive} {b : ℝ≥0 → ℝ}
    (hp : InteractingSLE.IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR (fun t => a.W t)
      (fun i t => a.left w i t) (fun i t => a.right w i t) b a.life)
    (hW : Continuous a.W) (hVc : ∀ j : Fin w.right.length, Continuous fun t => a.V .right j t)
    (hw : w.ordered) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) {j0 : Fin w.right.length}
    (hexp : a.exposed (w.xR j0) t) :
    QuantumZipper.IsForwardSol a.realDriver (w.xR j0 : ℂ) t
      (fun r => ((a.V .right j0 r.toNNReal - a.W r.toNNReal : ℝ) : ℂ)) := by
  have hw0 : a.W 0 = 0 := hp.1
  obtain ⟨-, -, hvR0, -, -, -, -, -, hwle, -, -, hintR, -, -, hvReq, -, -, -, -⟩ := hp
  have hlts : ∀ s : ℝ≥0, s ≤ t → (s : ℝ≥0∞) < a.life := fun s hs =>
    lt_of_le_of_lt (by exact_mod_cast hs) ht
  have hx0 : 0 < w.xR j0 := by
    rcases (hw.2.2.2 j0).lt_or_eq with h | h
    · exact h
    · exfalso
      obtain ⟨u, hu⟩ := hexp
      obtain ⟨hne, heq⟩ := hu.2 0 ⟨le_rfl, t.2⟩
      apply hne
      rw [heq, intervalIntegral.integral_same, add_zero, ← h]
      show ((0 : ℝ) : ℂ) - (a.W (0 : ℝ).toNNReal : ℂ) = 0
      rw [Real.toNNReal_zero, hw0]
      simp
  have hint : ∀ v : ℝ≥0, v ≤ t → IntervalIntegrable
      (fun s => 2 / N2_6.gapF (fun t => a.V .right (j0 : ℕ) t) a.W s) MeasureTheory.volume 0 v := by
    intro v hv
    refine (intervalIntegrable_congr fun s _ => ?_).1 ((hintR v (hlts v hv) j0).const_mul (-2))
    show -2 * (a.W s.toNNReal - a.V .right (j0 : ℕ) s.toNNReal)⁻¹ =
      2 / (a.V .right (j0 : ℕ) s.toNNReal - a.W s.toNNReal)
    rw [show a.V .right (j0 : ℕ) s.toNNReal - a.W s.toNNReal =
      -(a.W s.toNNReal - a.V .right (j0 : ℕ) s.toNNReal) by ring, div_neg, div_eq_mul_inv]
    ring
  have hpos0 : ∀ s : ℝ≥0, s ≤ t → a.W s < a.V .right j0 s := by
    intro s hs
    have hne : a.V .right j0 s ≠ a.W s := fun he =>
      not_exposed_of_contact_local a hW hw0 (hVc j0) hx0 (hvR0 j0)
        (fun v hv => hvReq v (hlts v (hv.trans hs)) j0) (hint s hs) he
        (exposed_mono a hexp hs)
    exact lt_of_le_of_ne (hwle s (hlts s hs) j0) (Ne.symm hne)
  exact fsol_of_V a (hVc j0) hW (fun s hs => hvReq s (hlts s hs) j0) hpos0

/-- **The visit statement of the restart chart.** -/
theorem restartVisit (K : ℝ) : RestartVisit K := by
  intro w hw j0 e X hR
  obtain ⟨-, ⟨F, B, hEv⟩, hae⟩ := hR
  filter_upwards [hEv.2.2.2.2.2, hae] with ω hp hfg hl t ht hexp hvis
  obtain ⟨u, htu, hu⟩ := hvis
  obtain ⟨hfr, hg⟩ := hfg
  have hW : Continuous (X ω).W := hfr.1
  have hV : ∀ s i, Continuous ((X ω).V s i) := hfr.2.1
  have hw0 : (X ω).W 0 = 0 := hp.1
  have htl : (t : ℝ≥0∞) < (X ω).life := by rw [hl]; exact ENNReal.coe_lt_top
  have hv := fsol_of_exposed hp hW (fun j => hV .right j) hw htl hexp
  have hγ : InteractingSLE.IsGeneratingTrace (X ω).W ⊤ (X ω).η := by
    have h := hg.1
    rwa [hl] at h
  have hcW : Continuous (X ω).toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hW0 : (X ω).toDrive.realDriver 0 = 0 := by
    show (X ω).W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero, hw0]
  have hLT : InteractingSLE.IsLoewnerTrace (X ω).toDrive.realDriver
      (fun s : ℝ => (X ω).η s.toNNReal) :=
    InteractingSLE.isLoewnerTrace_of_isGeneratingTrace hγ
  have hut : (0 : ℝ) ≤ (u : ℝ) - t := sub_nonneg.2 (by exact_mod_cast htu)
  have htip := tip_eq_of_hit hLT hcW hW0 t.2 hut hv (by
    show (X ω).η (((t : ℝ) + ((u : ℝ) - t))).toNNReal = _
    rw [add_sub_cancel, Real.toNNReal_coe, hu])
  have hmem := mem_rpath_trace (w := w) (t := t) hW hV hw0 hg hl (u - t)
  rw [NNReal.coe_sub htu] at hmem
  erw [htip] at hmem
  show realPt ((X ω).toDrive.right w j0 t - (X ω).W t) ∈ (StageMarkov.rpath w t (X ω)).trace
  convert hmem using 2
  have e : ((t : ℝ)).toNNReal = t := Real.toNNReal_coe
  show pt (((X ω).V .right j0 t - (X ω).W t : ℝ) : ℂ) =
    pt (((X ω).V .right j0 ((t : ℝ)).toNNReal - (X ω).W ((t : ℝ)).toNNReal : ℝ) : ℂ)
  rw [e]

/-- **The upper bound of node 15.3 on the right**, with no hypothesis on the restart. -/
theorem upper_right_of_pole {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered)
    (hc : ∀ᵐ c ∂chordal K w, c.finish = pole) {I : Set ℝ} (hIo : IsOpen I)
    (hs : I ⊆ Side.right.ray) (hIm : Disjoint I w.marks)
    (hf : ∀ᵐ c ∂chordal K w, I ⊆ c.realTrace) {x : ℝ} (hx : x ∈ I) :
    w.cum .right |x| ≤ crit K :=
  upper_right' hK hw hc hIo hs hIm hf (restartVisit K) hx

end IGBlueprint.Lib.N15_3
