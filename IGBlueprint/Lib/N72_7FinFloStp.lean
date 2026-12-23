import IGBlueprint.Lib.N72_7FinFloDefs
import IGBlueprint.Lib.N72_7FinFmkStp

/-!
# Node 72.7, `LeftStep`: the stop and the event

`Gd`: the Borel event which on generated paths is `Lft` (`gd_iff`). `lw q r`: the least real value of the lifted path on `[0, q]`, by rational times (`lw_val`).
`mo q`: a continuous observable whose zeros after the time `q` are the times at which the path is at a real value at most `lw q r` (`mo_zero`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Flo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N35_2Fin N20_1Z
open IGBlueprint.Lib.N20_1T (tipM measurable_tipM tipM_eq)
open IGBlueprint.Lib.N23_1Fin (AllGen continuous_coverTip)
open IGBlueprint.Lib.N72_3Fin.Roo (cv gs gs_zero)
open IGBlueprint.Lib.N72_7Fin.Fmk (Cm Cm_eq measurable_Cm tipM_past)

variable {r : Radial}

/-! ### The event -/

/-- A closed arc on the left of the point `1`. -/
def arcS (a b : ℝ) : Set ℂ := cis '' Icc (-b) (-a)

/-- The distance of the tip to the arc on the left of the root. -/
def tb (a b : ℝ) (r : Radial) : Angle := fun u => Metric.infDist (cis (-(r.past u).1 0) * tipM u (r.past u).1) (arcS a b)

theorem cis_cont : Continuous cis := by unfold cis; fun_prop

theorem obs_tb (a b : ℝ) : Obs (tb a b) := fun u t h => by
  refine ⟨fun H => Metric.infDist (cis (-(H.1 (min u 0))) * tipM u fun v => H.1 (min u v)) (arcS a b), ?_, fun r => ?_⟩
  · refine (Metric.continuous_infDist_pt _).measurable.comp (Measurable.mul ?_ ?_)
    · exact cis_cont.measurable.comp ((measurable_pi_apply _).comp measurable_fst).neg
    · exact (measurable_tipM u).comp (Measurable.of_eval fun v => (measurable_pi_apply _).comp measurable_fst)
  · have e : (r.past u).1 = fun v => (r.past t).1 (min u v) := funext fun v => by
      show r.W (min u v) = r.W (min t (min u v))
      rw [min_eq_right ((min_le_left u v).trans h)]
    unfold tb
    rw [e]

theorem tb_eq (hA : AllGen r.W) (a b : ℝ) : tb a b r = fun u => Metric.infDist (cis (-r.W 0) * r.tip u) (arcS a b) := funext fun u => by
  unfold tb
  rw [tipM_past hA le_rfl, show (r.past u).1 0 = r.W 0 from congrArg r.W (min_eq_right (zero_le (a := u)))]

theorem tb_cont (hA : AllGen r.W) (a b : ℝ) : Continuous (tb a b r) := by
  rw [tb_eq hA]
  exact (Metric.continuous_infDist_pt _).comp (continuous_const.mul hA.tip0)

theorem tb_zero (hA : AllGen r.W) {a b : ℝ} (hab : a ≤ b) {u : ℝ≥0} : tb a b r u = 0 ↔ ∃ x ∈ Icc (-b) (-a), radialTip r.W u = cis (r.W 0 + x) := by
  have hc : IsClosed (arcS a b) := (isCompact_Icc.image cis_cont).isClosed
  have hn : (arcS a b).Nonempty := (nonempty_Icc.2 (neg_le_neg hab)).image _
  have h0 : cis (-r.W 0) * cis (r.W 0) = 1 := by rw [← N61_2Fin.cis_add, neg_add_cancel]; simp [cis]
  rw [tb_eq hA]
  show Metric.infDist (cis (-r.W 0) * radialTip r.W u) (arcS a b) = 0 ↔ _
  rw [← hc.mem_iff_infDist_zero hn]
  constructor
  · rintro ⟨x, hx, e⟩
    refine ⟨x, hx, ?_⟩
    rw [N61_2Fin.cis_add, e, ← mul_assoc, mul_comm (cis (r.W 0)), h0, one_mul]
  · rintro ⟨x, hx, e⟩
    refine ⟨x, hx, ?_⟩
    rw [e, N61_2Fin.cis_add, ← mul_assoc, h0, one_mul]

/-- The small times. -/
def sml (n : ℕ) : ℝ≥0 := 1 / (n + 1)

theorem sml_pos (n : ℕ) : 0 < sml n := by unfold sml; positivity

theorem sml_anti {m n : ℕ} (h : m ≤ n) : sml n ≤ sml m := by
  unfold sml
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

theorem sml_lt {δ : ℝ} (h : 0 < δ) : ∃ n, (sml n : ℝ) < δ := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt h
  exact ⟨n, by unfold sml; push_cast; exact hn⟩

/-- **The event of the visits at once to the left.** -/
def Gd : Set Radial := ⋂ k : ℕ, ⋃ i : ℕ, visitEv (tb (sml (k + i)) (sml k)) 0 (sml (k + i)) (sml k)

theorem meas_gd : MeasurableSet Gd :=
  MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun _ => measurableSet_visitEv (obs_tb _ _) _ _ _

theorem gd_iff (hA : AllGen r.W) : r ∈ Gd ↔ Lft r.W := by
  have hv : ∀ k i, r ∈ visitEv (tb (sml (k + i)) (sml k)) 0 (sml (k + i)) (sml k) ↔
      ∃ u ∈ Icc (sml (k + i)) (sml k), ∃ x ∈ Icc (-(sml k : ℝ)) (-(sml (k + i) : ℝ)), radialTip r.W u = cis (r.W 0 + x) := fun k i => by
    have h1 := sml_anti (Nat.le_add_right k i)
    rw [mem_visitEv (tb_cont hA _ _) h1]
    simp only [tb_zero hA (NNReal.coe_le_coe.2 h1)]
  unfold Gd
  simp only [mem_iInter, mem_iUnion, hv]
  constructor
  · intro h δ hδ
    obtain ⟨k, hk⟩ := sml_lt hδ
    obtain ⟨i, u, hu, x, hx, e⟩ := h k
    have h1 : (0 : ℝ) < sml (k + i) := sml_pos _
    exact ⟨u, (sml_pos _).trans_le hu.1, (NNReal.coe_le_coe.2 hu.2).trans_lt hk, x, ⟨by linarith [hx.1], by linarith [hx.2]⟩, e⟩
  · intro h k
    obtain ⟨u, h1, h2, x, hx, e⟩ := h (sml k) (sml_pos k)
    obtain ⟨n, hn⟩ := sml_lt (lt_min (NNReal.coe_pos.2 h1) (neg_pos.2 hx.2))
    have h3 : (sml (k + n) : ℝ) ≤ sml n := NNReal.coe_le_coe.2 (sml_anti (Nat.le_add_left n k))
    refine ⟨n, u, ⟨?_, h2.le⟩, x, ⟨hx.1.le, ?_⟩, e⟩
    · exact NNReal.coe_le_coe.1 (h3.trans (hn.le.trans (min_le_left _ _)))
    · linarith [min_le_right (u : ℝ) (-x)]

/-! ### The least real value -/

/-- The least real value up to the time `q`, read on the driver. -/
def lv (q : ℝ≥0) (g : ℝ≥0 → ℝ) : ℝ := ⨆ n : ℕ, ⨅ p : ℚ, (Cm (min q (p : ℝ).toNNReal) g).re + n * |(Cm (min q (p : ℝ).toNNReal) g).im|

theorem measurable_lv (q : ℝ≥0) : Measurable (lv q) :=
  Measurable.iSup fun _ => Measurable.iInf fun _ =>
    (Complex.measurable_re.comp (measurable_Cm _)).add (((continuous_abs.measurable.comp Complex.measurable_im).comp (measurable_Cm _)).const_mul _)

/-- The least real value up to the time `q`. -/
def lw (q : ℝ≥0) (r : Radial) : ℝ := ⨆ n : ℕ, ⨅ p : ℚ, (cv r (min q (p : ℝ).toNNReal)).re + n * |(cv r (min q (p : ℝ).toNNReal)).im|

theorem lv_eq (hA : AllGen r.W) {q v : ℝ≥0} (h : q ≤ v) : lv q (r.past v).1 = lw q r := by
  unfold lv lw
  simp only [Cm_eq hA ((min_le_left q _).trans h)]

theorem cv_cont (hA : AllGen r.W) : Continuous (cv r) := ((continuous_coverTip hA).sub continuous_const).div_const _

/-- **It is the least real value**, if there is one. -/
theorem lw_val (hA : AllGen r.W) {q t : ℝ≥0} {y : ℝ} (htq : t ≤ q) (ht : cv r t = y) (hm : ∀ s ≤ q, ∀ y' : ℝ, cv r s = y' → y ≤ y') : lw q r = y := by
  have hc := cv_cont hA
  set G : ℕ → ℝ≥0 → ℝ := fun n s => (cv r s).re + n * |(cv r s).im| with hG
  have hGc : ∀ n, Continuous (G n) := fun n => by rw [hG]; fun_prop
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ≥0)) (b := q)).image hc).isBounded.exists_norm_le
  have hre : ∀ s ≤ q, -C ≤ (cv r s).re := fun s hs => (abs_le.1 ((Complex.abs_re_le_norm _).trans (hC _ ⟨s, ⟨bot_le, hs⟩, rfl⟩))).1
  have hGC : ∀ n, ∀ s ≤ q, -C ≤ G n s := fun n s hs => by
    have h1 : 0 ≤ (n : ℝ) * |(cv r s).im| := by positivity
    have := hre s hs
    show -C ≤ (cv r s).re + n * |(cv r s).im|; linarith
  have hbd : ∀ n, BddBelow (range fun p : ℚ => G n (min q (p : ℝ).toNNReal)) := fun n => ⟨-C, by rintro _ ⟨p, rfl⟩; exact hGC n _ (min_le_left _ _)⟩
  have hup : ∀ n, ⨅ p : ℚ, G n (min q (p : ℝ).toNNReal) ≤ y := fun n => by
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have h1 : Continuous fun x : ℝ => G n (min q x.toNNReal) := (hGc n).comp (continuous_const.min continuous_real_toNNReal)
    have h2 : G n (min q (t : ℝ).toNNReal) = y := by
      rw [Real.toNNReal_coe, min_eq_right htq]
      show (cv r t).re + n * |(cv r t).im| = y
      rw [ht]; simp
    have h3 : ∀ᶠ x in 𝓝 (t : ℝ), G n (min q x.toNNReal) < y + ε := h1.continuousAt.eventually (Iio_mem_nhds (by simp only [h2]; linarith))
    obtain ⟨x, ⟨p, rfl⟩, hp⟩ := ((mem_closure_iff_frequently.1 (Rat.denseRange_cast (t : ℝ))).and_eventually h3).exists
    exact (ciInf_le (hbd n) p).trans_lt hp
  have hlow : ∀ ε > 0, ∃ n, y - ε ≤ ⨅ p : ℚ, G n (min q (p : ℝ).toNNReal) := fun ε hε => by
    have hK : IsCompact (Icc 0 q ∩ {s | (cv r s).re ≤ y - ε}) := isCompact_Icc.inter_right (isClosed_le (Complex.continuous_re.comp hc) continuous_const)
    rcases (Icc 0 q ∩ {s | (cv r s).re ≤ y - ε}).eq_empty_or_nonempty with he | hne
    · refine ⟨0, le_ciInf fun p => ?_⟩
      by_contra! h1
      have h2 : (cv r (min q (p : ℝ).toNNReal)).re ≤ y - ε := by
        have : G 0 (min q (p : ℝ).toNNReal) = (cv r (min q (p : ℝ).toNNReal)).re := by rw [hG]; simp
        rw [← this]; exact h1.le
      exact (he ▸ (show min q (p : ℝ).toNNReal ∈ Icc 0 q ∩ {s | (cv r s).re ≤ y - ε} from ⟨⟨bot_le, min_le_left _ _⟩, h2⟩) : _ ∈ (∅ : Set ℝ≥0))
    · obtain ⟨s, hs, hmin⟩ := hK.exists_isMinOn hne (f := fun s => |(cv r s).im|) (by fun_prop)
      have h1 : 0 < |(cv r s).im| := by
        refine abs_pos.2 fun h0 => ?_
        have h2 := hm s hs.1.2 (cv r s).re (Complex.ext rfl (by simpa using h0))
        have h3 : (cv r s).re ≤ y - ε := hs.2
        linarith
      obtain ⟨n, hn⟩ := exists_nat_gt ((y + C) / |(cv r s).im|)
      have hn' := (div_lt_iff₀ h1).1 hn
      refine ⟨n, le_ciInf fun p => ?_⟩
      set v := min q (p : ℝ).toNNReal
      have hv : v ≤ q := min_le_left _ _
      rcases le_or_gt (cv r v).re (y - ε) with h4 | h4
      · have h5 : |(cv r s).im| ≤ |(cv r v).im| := isMinOn_iff.1 hmin v ⟨⟨bot_le, hv⟩, h4⟩
        have h6 : (n : ℝ) * |(cv r s).im| ≤ n * |(cv r v).im| := mul_le_mul_of_nonneg_left h5 n.cast_nonneg
        show y - ε ≤ (cv r v).re + n * |(cv r v).im|
        linarith [hre v hv]
      · have h5 : 0 ≤ (n : ℝ) * |(cv r v).im| := by positivity
        show y - ε ≤ (cv r v).re + n * |(cv r v).im|
        linarith
  refine le_antisymm (ciSup_le hup) (le_of_forall_sub_le fun ε hε => ?_)
  obtain ⟨n, hn⟩ := hlow ε hε
  exact hn.trans (le_ciSup (f := fun n : ℕ => ⨅ p : ℚ, G n (min q (p : ℝ).toNNReal)) ⟨y, by rintro _ ⟨n, rfl⟩; exact hup n⟩ n)

/-! ### The observable -/

/-- After the time `q`: the distance to the real points up to the least real value on `[0, q]`. -/
def mo (q : ℝ≥0) (r : Radial) : Angle := fun v => max ((v : ℝ) - q) 0 * gs (lv q (r.past v).1) (Cm v (r.past v).1)

theorem obs_mo (q : ℝ≥0) : Obs (mo q) := fun u t h => by
  refine ⟨fun H => max ((u : ℝ) - q) 0 * gs (lv q fun v => H.1 (min u v)) (Cm u fun v => H.1 (min u v)), ?_, fun r => ?_⟩
  · have h1 : Measurable fun H : Hist => fun v => H.1 (min u v) := Measurable.of_eval fun v => (measurable_pi_apply _).comp measurable_fst
    have h2 : Continuous fun p : ℝ × ℂ => gs p.1 p.2 := by unfold gs; fun_prop
    exact (h2.measurable.comp (((measurable_lv q).comp h1).prodMk ((measurable_Cm u).comp h1))).const_mul _
  · have e : (r.past u).1 = fun v => (r.past t).1 (min u v) := funext fun v => by
      show r.W (min u v) = r.W (min t (min u v))
      rw [min_eq_right ((min_le_left u v).trans h)]
    unfold mo
    rw [e]

theorem mo_eq (hA : AllGen r.W) (q : ℝ≥0) : mo q r = fun v : ℝ≥0 => max ((v : ℝ) - q) 0 * gs (lw q r) (cv r v) := funext fun v => by
  unfold mo
  rcases le_total v q with h | h
  · have : max ((v : ℝ) - q) 0 = 0 := max_eq_right (sub_nonpos.2 (NNReal.coe_le_coe.2 h))
    rw [this, zero_mul, zero_mul]
  · rw [lv_eq hA h, Cm_eq hA le_rfl]

theorem mo_cont (hA : AllGen r.W) (q : ℝ≥0) : Continuous (mo q r) := by
  rw [mo_eq hA]
  exact ((NNReal.continuous_coe.sub continuous_const).max continuous_const).mul ((Fmk.continuous_gs _).comp (cv_cont hA))

theorem mo_zero (hA : AllGen r.W) {q v : ℝ≥0} (h : q < v) : mo q r v = 0 ↔ ∃ y : ℝ, y ≤ lw q r ∧ cv r v = y := by
  have h1 : max ((v : ℝ) - q) 0 ≠ 0 := by
    have : (0 : ℝ) < v - q := sub_pos.2 (NNReal.coe_lt_coe.2 h)
    rw [max_eq_left this.le]; exact this.ne'
  rw [mo_eq hA]
  show max ((v : ℝ) - q) 0 * gs (lw q r) (cv r v) = 0 ↔ _
  rw [mul_eq_zero, or_iff_right h1, gs_zero]
  constructor
  · rintro ⟨a1, a2⟩
    exact ⟨_, a2, Complex.ext (by simp) (by simpa using a1)⟩
  · rintro ⟨y, a1, a2⟩
    rw [a2]; exact ⟨by simp, by simpa using a1⟩

end IGBlueprint.Lib.N72_7Fin.Flo
