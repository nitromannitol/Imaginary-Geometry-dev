import IGBlueprint.Lib.N72_7FinFmkOne
import IGBlueprint.Lib.N72_7FinFkrDefs

/-!
# Node 72.7, `MarkovP`: one stop after the collision, for the levels on the right

The mirror image of `N72_7FinFmkStp` and `N72_7FinFmkOne`. `gp s`: the distance to the real points from the level `s` on. The landing `LanP r s t` is the first zero of `gp s` on the
lifted tip (`lanP_stop`). `BadP`: the Borel set of the pairs whose rest at this stop is not in `𝒜`, although the mark is AT the driver. `badP_ae`: for each word of total weight `p.c`
with all marks at the driver, the pair of the word is almost surely not in `BadP`. The word of the stop has all marks at the gap `0`, and `At.kernel_mg` holds for the gap `0` too.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Kmk

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N35_2Fin N20_1Z
open _root_.IGBlueprint.Lib.N21_3 (Cset measurableSet_Cset)
open IGBlueprint.Lib.N21_2Fin (radC radC_of_mem measurable_radC_W measurable_radC_V measurable_radC_rest measurable_rechart)
open IGBlueprint.Lib.N23_1Fin (AllGen continuous_coverTip)
open IGBlueprint.Lib.N72_3Fin (Fit hK0)
open IGBlueprint.Lib.N72_3Fin.Roo (cv)
open IGBlueprint.Lib.N72_4Fin (one)
open IGBlueprint.Lib.N72_7Fin.Fkr (LanP)
open IGBlueprint.Lib.N72_7Fin.Fmk (Cm measurable_Cm Cm_eq mg measurable_mg At strength_eq)

variable {r : Radial} {s : ℝ} {t u : ℝ≥0}

/-- The distance to the real points from `s` on. -/
def gp (s : ℝ) (z : ℂ) : ℝ := |z.im| + max (s - z.re) 0

theorem gp_zero {z : ℂ} : gp s z = 0 ↔ z.im = 0 ∧ s ≤ z.re := by
  unfold gp
  rw [add_eq_zero_iff_of_nonneg (abs_nonneg _) (le_max_right _ _), abs_eq_zero, max_eq_right_iff, sub_nonpos]

theorem continuous_gp (s : ℝ) : Continuous (gp s) := by unfold gp; fun_prop

/-- The distance of the lifted tip to the real points from `s` on. -/
def op (s : ℝ) (r : Radial) : Angle := fun u => gp s (Cm u (r.past u).1)

/-- **It is read from the past.** -/
theorem obs_op (s : ℝ) : Obs (op s) := fun u t h => by
  refine ⟨fun H => gp s (Cm u fun v => H.1 (min u v)), ?_, fun r => ?_⟩
  · refine (continuous_gp s).measurable.comp ((measurable_Cm u).comp (Measurable.of_eval fun v => ?_))
    exact (measurable_pi_apply _).comp measurable_fst
  · have e : (r.past u).1 = fun v => (r.past t).1 (min u v) := funext fun v => by
      show r.W (min u v) = r.W (min t (min u v))
      rw [min_eq_right ((min_le_left u v).trans h)]
    unfold op
    rw [e]

theorem op_eq (hA : AllGen r.W) (s : ℝ) : op s r = fun u => gp s (cv r u) := funext fun u => by
  unfold op; rw [Cm_eq hA le_rfl]

theorem op_cont (hA : AllGen r.W) (s : ℝ) : Continuous (op s r) := by
  rw [op_eq hA]
  exact (continuous_gp s).comp (((continuous_coverTip hA).sub continuous_const).div_const _)

theorem op_zero (hA : AllGen r.W) : op s r u = 0 ↔ ∃ y : ℝ, s ≤ y ∧ cv r u = y := by
  rw [op_eq hA]
  refine gp_zero.trans ⟨fun ⟨h1, h2⟩ => ⟨_, h2, Complex.ext (by simp) (by simpa using h1)⟩, ?_⟩
  rintro ⟨y, h1, h2⟩
  rw [h2]; exact ⟨by simp, by simpa using h1⟩

/-- **The landing of the level is the stop.** -/
theorem lanP_stop (hA : AllGen r.W) (h : LanP r s t) {n : ℝ≥0} (hn : t < n) : visitStop (op s) 0 0 n r = t := by
  have hc := op_cont hA s
  refine le_antisymm ((visitStop_le_iff hc hn).2 ⟨t, ⟨bot_le, le_rfl⟩, (op_zero hA).2 h.1⟩) (not_lt.1 fun hlt => ?_)
  obtain ⟨y, h1, h2⟩ := (op_zero hA).1 (visitStop_val hc (hlt.trans hn))
  exact absurd (h.2 _ hlt y h2) (not_lt.2 h1)

/-- The stop, by the rational times: a Borel version. -/
def stp (s : ℝ) (n : ℝ≥0) (r : Radial) : ℝ≥0 := ⨅ q : ℚ, if r ∈ visitEv (op s) 0 0 (q : ℝ).toNNReal then min n (q : ℝ).toNNReal else n

theorem measurable_stp (s : ℝ) (n : ℝ≥0) : Measurable (stp s n) :=
  Measurable.iInf fun _ => Measurable.ite (measurableSet_visitEv (obs_op s) _ _ _) measurable_const measurable_const

theorem stp_eq (hA : AllGen r.W) (s : ℝ) (n : ℝ≥0) : stp s n r = visitStop (op s) 0 0 n r := by
  have hc := op_cont hA s
  set τ := visitStop (op s) 0 0 n r
  have hτ : τ ≤ n := visitStop_le
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun v hv => ?_) (le_ciInf fun q => ?_)
  · rcases hτ.eq_or_lt with h | h
    · refine (ciInf_le (OrderBot.bddBelow _) 0).trans ?_
      rw [h] at hv
      split_ifs
      · exact (min_le_left _ _).trans hv.le
      · exact hv.le
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 hv)
      have hq0 : (0 : ℝ) ≤ q := τ.2.trans hq1.le
      have e : (((q : ℝ).toNNReal : ℝ≥0) : ℝ) = q := Real.coe_toNNReal _ hq0
      have h1 : τ ≤ (q : ℝ).toNNReal := by rw [← NNReal.coe_le_coe, e]; exact hq1.le
      refine (ciInf_le (OrderBot.bddBelow _) q).trans ?_
      rw [ite_eq_left ((mem_visitEv hc (zero_le (a := (q : ℝ).toNNReal))).2 ⟨τ, ⟨bot_le, h1⟩, visitStop_val hc h⟩)]
      refine (min_le_right _ _).trans ?_
      rw [← NNReal.coe_le_coe, e]; exact hq2.le
  · split_ifs with h
    · refine le_min hτ ?_
      rcases lt_or_ge (q : ℝ).toNNReal n with h1 | h1
      · exact (visitStop_le_iff hc h1).2 ((mem_visitEv hc bot_le).1 h)
      · exact hτ.trans h1
    · exact hτ

variable {p : ConeProfile} {ε : ℝ} {𝒜 : Set DiskPair} {d : CircleWord}

/-- The rest at the stop is not in `𝒜`, although the mark is at the driver. -/
def BadP (p : ConeProfile) (𝒜 : Set DiskPair) (s : ℝ) (n : ℝ≥0) : Set DiskPair :=
  {u | (radC u.1).V 0 (stp s n u.1) - (radC u.1).W (stp s n u.1) = 0 ∧
    (mg ((radC u.1).rest (stp s n u.1)), (radC u.1).rechart (p.circular.strength p.K) (chi p.K) (-p.b) (stp s n u.1) u.2) ∉ 𝒜}

theorem meas_badP (hA : MeasurableSet 𝒜) (s : ℝ) (n : ℝ≥0) : MeasurableSet (BadP p 𝒜 s n) := by
  have h0 : Measurable fun u : DiskPair => (stp s n u.1, u.1) := ((measurable_stp s n).comp measurable_fst).prodMk measurable_fst
  have hW : Measurable fun u : DiskPair => (radC u.1).W (stp s n u.1) :=
    measurable_radC_W.comp (g := fun x : ℝ≥0 × Radial => (radC x.2).W x.1) h0
  have hV : Measurable fun u : DiskPair => (radC u.1).V 0 (stp s n u.1) :=
    (measurable_radC_V 0).comp (g := fun x : ℝ≥0 × Radial => (radC x.2).V 0 x.1) h0
  have hr : Measurable fun u : DiskPair => (radC u.1).rest (stp s n u.1) :=
    measurable_radC_rest.comp (g := fun x : ℝ≥0 × Radial => (radC x.2).rest x.1) h0
  have h3 : Measurable fun u : DiskPair => (radC u.1).rechart (p.circular.strength p.K) (chi p.K) (-p.b) (stp s n u.1) u.2 := by
    exact (measurable_rechart (p.circular.strength p.K) (chi p.K) (-p.b)).comp
      (g := fun x : DiskField × (ℝ≥0 × Radial) => (radC x.2.2).rechart (p.circular.strength p.K) (chi p.K) (-p.b) x.2.1 x.1)
      (f := fun u : DiskPair => (u.2, (stp s n u.1, u.1))) (measurable_snd.prodMk h0)
  exact MeasurableSet.inter (measurableSet_preimage (hV.sub hW) (measurableSet_singleton 0)) (measurableSet_preimage ((measurable_mg.comp hr).prodMk h3) hA).compl

/-- **The pair of a word with all marks at the driver.** -/
theorem badP_ae (hp : Fit p) (hA : MeasurableSet 𝒜) (hU : ∀ w, ∀ᵐ u ∂one p w, u ∈ 𝒜) (hd : At d ε 0) (ht : d.total = p.c) (s : ℝ) (n : ℝ≥0) :
    ∀ᵐ u ∂diskK p.K (-p.b) p.C d, u ∉ BadP p 𝒜 s n := by
  have hq := hK0 hp
  have h1 := ae_good (μ := -p.b / Real.sqrt p.K) hq hd.pos hd.cls
  have h2 : ∀ᵐ r ∂radial p.K (-p.b / Real.sqrt p.K) d, AllGen r.W := by
    filter_upwards [h1, N21_1Pair.ae_radialValidityEvent (μ := -p.b / Real.sqrt p.K) hq hd.cls.ord] with r hr hv
    exact N40_2Cor.allGen_of_event hr.1.life ⟨hr.1.contW, hr.1.contV⟩ hv
  obtain ⟨M, hM⟩ := exists_data (diskK_spec p.K (-p.b) p.C hq) hd.cls.ord (h1.mono fun r hr => hr.1.life)
  have hP := hM.prob
  have hτ : RecordStop (radial p.K (-p.b / Real.sqrt p.K) d) Radial.past (visitStop (op s) 0 0 n) :=
    recordStop_visitStop (obs_op s) (h2.mono fun r hr => op_cont hr s) 0 zero_le
  have hG := hM.given _ hτ
  have hm : Measurable fun y : DiskPair => (mg y.1, y.2) := (measurable_mg.comp measurable_fst).prodMk measurable_snd
  have key := N72_3Fin.giv_out hG (N := {z | (mg z.2.1, z.2.2) ∉ 𝒜}) ((hm.comp measurable_snd) hA).compl
    (R := {z | At z.2.2 ε 0 ∧ z.2.2.total = p.c}) (by
      rintro z ⟨hz, hzt⟩
      have h3 := hU z.2.2.w
      have e := hz.kernel_mg hq (-p.b) p.C
      rw [add_zero, hzt] at e
      unfold one at h3
      rw [e] at h3
      exact (ae_of_ae_map hm.aemeasurable h3).mono fun y hy hn => hn hy)
  have h1' : ∀ᵐ u ∂diskK p.K (-p.b) p.C d, (Good d ε p.K (-p.b / Real.sqrt p.K) u.1 ∧ u.1.atCut d 0 = d) ∧ AllGen u.1.W := by
    have h3 := h1.and h2
    rw [← hM.fst] at h3
    exact ae_of_ae_map measurable_fst.aemeasurable h3
  filter_upwards [key, h1'] with u hk ⟨⟨hg, h0⟩, hgen⟩ hbad
  have hC : u.1 ∈ Cset := ⟨hg.contW, hg.contV⟩
  obtain ⟨b1, b2⟩ := hbad
  rw [radC_of_mem hC, stp_eq hgen] at b1 b2
  have hcut := hd.cut hg h0 (visitStop (op s) 0 0 n u.1)
  rw [show u.1.oneGap _ = 0 from b1] at hcut
  refine hk ⟨hcut, (sib_atCut (sib_refl d) _ _).total_eq.trans ht⟩ ?_
  rw [← strength_eq ht] at b2
  exact b2

end IGBlueprint.Lib.N72_7Fin.Kmk
