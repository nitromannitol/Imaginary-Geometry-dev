import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.Lib.N2_5Stage
import InteractingSLE.WangWu.SideValues
import InteractingSLE.Spec.Restart.FlowStopIdentLLTerminal
import InteractingSLE.Spec.Supplement.LPProbReflect

/-!
# Node 6.2: a contact of the innermost force point puts the trace on the ray

`N6_2Core.ContactOnRay` holds directly, without the swallowing input `hsw`:

* On a run, at a contact `V^s_0(t) = W(t)` with `0 < t < ζ`, the force coordinate is the geometric
  image `rightImg` of its mark (Leo's `WangWu.vR_eq_rightImg`, `vL_eq_neg_rightImg`). The closed
  inverse Loewner map then shows that the trace `η(t)` is real and on the side of the mark (Leo's
  `FlowStopIdentLL.real_tip_of_rightImg_eq` with `terminal_boundary_data`, reflected for the left
  side). This is `ae_contact_cone`.
* The event "every contact time before the lifetime has `η(t)` in the closed cone of side `s`" is
  measurable on continuous stages: it is equivalent to a condition at rational times
  (`mem_rhs_of`, `cone_of_mem_rhs`, by compactness of `[p, q]`).
* No return to `0` before the lifetime (node 2.8) then makes the real part strictly signed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_2Contact

open IGBlueprint InteractingSLE InteractingSLE.MartChar.RealFlow

/-- The closed real cone of side `s`. -/
def Cone (s : Side) : Set ℂ := {z | z.im = 0 ∧ 0 ≤ s.sign * z.re}

theorem isClosed_cone (s : Side) : IsClosed (Cone s) :=
  (isClosed_eq Complex.continuous_im continuous_const).inter
    (isClosed_le continuous_const (continuous_const.mul Complex.continuous_re))

theorem zero_mem_cone (s : Side) : (0 : ℂ) ∈ Cone s := ⟨by simp, by simp⟩

/-! ### On a run -/

/-- **At a contact the trace is real, on the side of the mark.** -/
theorem ae_contact_cone {k : ℝ} {w : Word} (hw : w.ordered) {s : Side}
    (hlen : 0 < (w.atSide s).length)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Stage} (hR : Runs k w P X) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < (X ω).life → (X ω).V s 0 t = (X ω).W t →
      (X ω).η t ∈ Cone s := by
  obtain ⟨-, ⟨F, B, -, hE⟩, hae⟩ := hR
  filter_upwards [hE.2.2.2.2, hae] with ω hp hfg
  intro t ht htl hc
  have hW : Continuous (X ω).W := hfg.1.1
  have hg : IsGeneratingTrace (X ω).W (X ω).life (X ω).η := hfg.2.1
  have hD : Continuous (Ito.rpath (X ω).W) := hW.comp continuous_real_toNNReal
  have hD0 : Ito.rpath (X ω).W 0 = 0 := by
    show (X ω).W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero]
    exact hp.1
  have hDw : ∀ u : ℝ≥0, u < t → Ito.rpath (X ω).W u = (X ω).W u := fun u _ => Ito.rpath_coe _ u
  cases s with
  | right =>
    have hl : 0 < w.right.length := hlen
    have hv : (X ω).V .right 0 t = rightImg (Ito.rpath (X ω).W) (w.xR ⟨0, hl⟩) t :=
      WangWu.vR_eq_rightImg hp hW htl ⟨0, hl⟩
    have hcoll : rightImg (Ito.rpath (X ω).W) (w.xR ⟨0, hl⟩) t = Ito.rpath (X ω).W t := by
      rw [Ito.rpath_coe, ← hv]
      exact hc
    obtain ⟨hB, htip⟩ := Restart.FlowStopIdentLL.terminal_boundary_data hg ht htl.le hD hD0 hDw
    have hr := Restart.FlowStopIdentLL.real_tip_of_rightImg_eq hD hD0 t.coe_nonneg hB htip hcoll
    have hx0 : 0 ≤ w.xR ⟨0, hl⟩ := hw.2.2.2 ⟨0, hl⟩
    refine ⟨hr.1, ?_⟩
    simp only [Side.sign, one_mul]
    linarith [hr.2]
  | left =>
    have hl : 0 < w.left.length := hlen
    have hv : (X ω).V .left 0 t =
        -rightImg (fun u => -Ito.rpath (X ω).W u) (-w.xL ⟨0, hl⟩) t :=
      WangWu.vL_eq_neg_rightImg hp hW htl ⟨0, hl⟩
    have hDn : Continuous (fun u => -Ito.rpath (X ω).W u) := hD.neg
    have hDn0 : (fun u => -Ito.rpath (X ω).W u) 0 = 0 := by
      show -Ito.rpath (X ω).W 0 = 0
      rw [hD0, neg_zero]
    have hcoll : rightImg (fun u => -Ito.rpath (X ω).W u) (-w.xL ⟨0, hl⟩) t =
        -Ito.rpath (X ω).W t := by
      rw [Ito.rpath_coe]
      linarith
    obtain ⟨hB, htip⟩ := Restart.FlowStopIdentLL.terminal_boundary_data
      (LP.isGeneratingTrace_reflect hg) ht htl.le hDn hDn0
      (fun u hu => congrArg Neg.neg (hDw u hu))
    have hr := Restart.FlowStopIdentLL.real_tip_of_rightImg_eq hDn hDn0 t.coe_nonneg hB htip hcoll
    have hx0 : w.xL ⟨0, hl⟩ ≤ 0 := hw.2.1 ⟨0, hl⟩
    have him : ((X ω).η t).im = 0 := by simpa [LP.reflectC] using hr.1
    have hre : -w.xL ⟨0, hl⟩ ≤ -((X ω).η t).re := by simpa [LP.reflectC] using hr.2
    refine ⟨him, ?_⟩
    simp only [Side.sign]
    linarith

/-! ### A measurable form at rational times -/

/-- Contacts near rational times `r ∈ [p, q]`, `q` before the lifetime, keep the trace near the cone. -/
def Rhs (s : Side) : Set Stage :=
  {a | ∀ (p q : ℚ) (e : ℕ), (0 : ℝ) < p → (p : ℝ) ≤ q →
    (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < a.life →
    ∃ d : ℕ, ∀ r : ℚ, (p : ℝ) ≤ r → (r : ℝ) ≤ q →
      N6_2Assembly.gapZ s a (r : ℝ).toNNReal < 1 / ((d : ℝ) + 1) →
      Metric.infDist (a.η (r : ℝ).toNNReal) (Cone s) < 1 / ((e : ℝ) + 1)}

theorem measurableSet_rhs (s : Side) : MeasurableSet (Rhs s) := by
  refine measurableSet_setOfPred.2 ?_
  refine Measurable.forall fun p => Measurable.forall fun q => Measurable.forall fun e => ?_
  refine Measurable.imp measurable_const (Measurable.imp measurable_const (Measurable.imp ?_ ?_))
  · exact measurableSet_setOfPred.1
      (measurableSet_lt measurable_const PathMeasurable.measurable_life)
  refine Measurable.exists fun d => Measurable.forall fun r => ?_
  refine Measurable.imp measurable_const (Measurable.imp measurable_const (Measurable.imp ?_ ?_))
  · exact measurableSet_setOfPred.1
      (measurableSet_lt (N6_2Assembly.measurable_gapZ s _) measurable_const)
  · exact measurableSet_setOfPred.1 (measurableSet_lt
      ((Metric.continuous_infDist_pt _).measurable.comp (PathMeasurable.measurable_eta_at _))
      measurable_const)

theorem continuous_gap_real {a : Stage} {s : Side} (hW : Continuous a.W)
    (hV : Continuous (a.V s 0)) :
    Continuous fun y : ℝ => N6_2Assembly.gapZ s a y.toNNReal :=
  continuous_abs.comp ((hV.comp continuous_real_toNNReal).sub (hW.comp continuous_real_toNNReal))

theorem continuous_dist_real {a : Stage} {s : Side} (hη : Continuous a.η) :
    Continuous fun y : ℝ => Metric.infDist (a.η y.toNNReal) (Cone s) :=
  (Metric.continuous_infDist_pt _).comp (hη.comp continuous_real_toNNReal)

/-- The contact property implies the rational-time form. -/
theorem mem_rhs_of {a : Stage} {s : Side} (hW : Continuous a.W) (hV : Continuous (a.V s 0))
    (hη : Continuous a.η)
    (hA : ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < a.life → a.V s 0 t = a.W t → a.η t ∈ Cone s) :
    a ∈ Rhs s := by
  intro p q e hp hpq hql
  by_contra hne
  push_neg at hne
  choose r hr using hne
  have hmem : ∀ d, ((r d : ℚ) : ℝ) ∈ Icc (p : ℝ) q := fun d => ⟨(hr d).1, (hr d).2.1⟩
  obtain ⟨x, hx, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
  have hg := continuous_gap_real hW hV
  have hh := continuous_dist_real (s := s) hη
  have hgl : Tendsto (fun n => N6_2Assembly.gapZ s a (((r (φ n) : ℚ) : ℝ)).toNNReal) atTop
      (𝓝 (N6_2Assembly.gapZ s a x.toNNReal)) := (hg.tendsto x).comp hlim
  have hg0 : Tendsto (fun n => N6_2Assembly.gapZ s a (((r (φ n) : ℚ) : ℝ)).toNNReal) atTop
      (𝓝 0) := by
    refine squeeze_zero (fun n => abs_nonneg _) (fun n => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine ((hr (φ n)).2.2.1).le.trans ?_
    have hle : (n : ℝ) ≤ φ n := by exact_mod_cast hφ.id_le n
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hx0 : N6_2Assembly.gapZ s a x.toNNReal = 0 := tendsto_nhds_unique hgl hg0
  have hhl : Tendsto (fun n => Metric.infDist (a.η (((r (φ n) : ℚ) : ℝ)).toNNReal) (Cone s))
      atTop (𝓝 (Metric.infDist (a.η x.toNNReal) (Cone s))) := (hh.tendsto x).comp hlim
  have hhx : 1 / ((e : ℝ) + 1) ≤ Metric.infDist (a.η x.toNNReal) (Cone s) :=
    ge_of_tendsto hhl (Eventually.of_forall fun n => (hr (φ n)).2.2.2)
  have hxp : 0 < x := lt_of_lt_of_le hp hx.1
  have ht0 : 0 < x.toNNReal := Real.toNNReal_pos.2 hxp
  have htl : (x.toNNReal : ℝ≥0∞) < a.life := by
    refine lt_of_le_of_lt (ENNReal.coe_le_coe.2 ?_) hql
    exact Real.toNNReal_le_toNNReal hx.2
  have hc : a.V s 0 x.toNNReal = a.W x.toNNReal := sub_eq_zero.1 (abs_eq_zero.1 hx0)
  have hin := hA _ ht0 htl hc
  rw [Metric.infDist_zero_of_mem hin] at hhx
  have : (0 : ℝ) < 1 / ((e : ℝ) + 1) := by positivity
  linarith

/-- The rational-time form gives the contact property back. -/
theorem cone_of_mem_rhs {a : Stage} {s : Side} (hW : Continuous a.W) (hV : Continuous (a.V s 0))
    (hη : Continuous a.η) (ha : a ∈ Rhs s) :
    ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < a.life → a.V s 0 t = a.W t → a.η t ∈ Cone s := by
  intro t ht htl hc
  rw [(isClosed_cone s).mem_iff_infDist_zero ⟨0, zero_mem_cone s⟩]
  have ht' : (0 : ℝ) < t := NNReal.coe_pos.2 ht
  obtain ⟨p, hp0, hpt⟩ := exists_rat_btwn ht'
  obtain ⟨q, hq0, htq, hql⟩ := ENNReal.lt_iff_exists_rat_btwn.1 htl
  have htq' : (t : ℝ) < q := by
    have := NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 htq)
    rwa [Real.coe_toNNReal _ (by exact_mod_cast hq0)] at this
  have hg := continuous_gap_real hW hV
  have hh := continuous_dist_real (s := s) hη
  -- rationals decreasing to `t` inside `[p, q]`
  have hseq : ∀ n : ℕ, ∃ r : ℚ, (t : ℝ) < r ∧ (r : ℝ) < min (q : ℝ) (t + 1 / ((n : ℝ) + 1)) :=
    fun n => exists_rat_btwn (lt_min htq' (lt_add_of_pos_right _ (by positivity)))
  choose r hr using hseq
  have hrl : Tendsto (fun n => ((r n : ℚ) : ℝ)) atTop (𝓝 (t : ℝ)) := by
    have hup : Tendsto (fun n : ℕ => (t : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (t : ℝ)) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (t : ℝ)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun n => (hr n).1.le) (fun n => (hr n).2.le.trans (min_le_right _ _))
  have hgt : N6_2Assembly.gapZ s a ((t : ℝ)).toNNReal = 0 := by
    rw [Real.toNNReal_coe]
    show |a.V s 0 t - a.W t| = 0
    rw [hc, sub_self, abs_zero]
  have hgl0 : Tendsto (fun n => N6_2Assembly.gapZ s a (((r n : ℚ) : ℝ)).toNNReal) atTop
      (𝓝 (N6_2Assembly.gapZ s a ((t : ℝ)).toNNReal)) := (hg.tendsto (t : ℝ)).comp hrl
  have hgl : Tendsto (fun n => N6_2Assembly.gapZ s a (((r n : ℚ) : ℝ)).toNNReal) atTop (𝓝 0) := by
    rw [← hgt]
    exact hgl0
  have hhl0 : Tendsto (fun n => Metric.infDist (a.η (((r n : ℚ) : ℝ)).toNNReal) (Cone s)) atTop
      (𝓝 (Metric.infDist (a.η ((t : ℝ)).toNNReal) (Cone s))) := (hh.tendsto (t : ℝ)).comp hrl
  have hhl : Tendsto (fun n => Metric.infDist (a.η (((r n : ℚ) : ℝ)).toNNReal) (Cone s)) atTop
      (𝓝 (Metric.infDist (a.η t) (Cone s))) := by
    rw [Real.toNNReal_coe] at hhl0
    exact hhl0
  have hbound : ∀ e : ℕ, Metric.infDist (a.η t) (Cone s) ≤ 1 / ((e : ℝ) + 1) := by
    intro e
    obtain ⟨d, hd⟩ := ha p q e (by exact_mod_cast hp0) (by linarith) hql
    have hev : ∀ᶠ n in atTop, N6_2Assembly.gapZ s a (((r n : ℚ) : ℝ)).toNNReal <
        1 / ((d : ℝ) + 1) := hgl (gt_mem_nhds (by positivity))
    refine le_of_tendsto hhl (hev.mono fun n hn => (hd (r n) ?_ ?_ hn).le)
    · linarith [(hr n).1]
    · exact (hr n).2.le.trans (min_le_left _ _)
  refine le_antisymm ?_ Metric.infDist_nonneg
  by_contra hpos
  push_neg at hpos
  obtain ⟨e, he⟩ := exists_nat_one_div_lt hpos
  linarith [hbound e]

/-! ### Contacts on the ray, almost surely for the stage law -/

theorem length_pos {k : ℝ} {w : Word} {s : Side} (hk : ordinary k) (h : w.cum s 0 < avoid k) :
    0 < (w.atSide s).length := by
  rcases Nat.eq_zero_or_pos (w.atSide s).length with h0 | h0
  · exfalso
    haveI : IsEmpty (Fin (w.atSide s).length) := by rw [h0]; exact Fin.isEmpty'
    have hc : w.cum s 0 = 0 := by
      simp only [Word.cum]
      exact Finset.sum_of_isEmpty _
    rw [hc] at h
    unfold avoid at h
    linarith [hk.2]
  · exact h0

/-- **`ContactOnRay` without the swallowing input.** -/
theorem contactOnRay {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ready) (s : Side)
    (hlen : 0 < (w.atSide s).length) : N6_2Core.ContactOnRay k w s := by
  have hex := N6_2Parts.stageLaw_exists hk hw
  have hS : ∀ᵐ a ∂stageLaw k w, a ∈ Rhs s :=
    N6_2Parts.ae_stageLaw_of hex (measurableSet_rhs s) fun e X hR => by
      filter_upwards [ae_contact_cone hw.1 hlen hR, hR.2.2] with ω hA hfg
      exact mem_rhs_of hfg.1.1 (hfg.1.2.1 s 0) (N2_5.continuous_eta_of_generated hfg.2) hA
  have hC : ∀ᵐ a ∂stageLaw k w, a ∈ {a : Stage | Continuous a.η} :=
    N6_2Parts.ae_stageLaw_of hex PathMeasurable.measurableSet_cont fun e X hR => by
      filter_upwards [hR.2.2] with ω hfg
      exact N2_5.continuous_eta_of_generated hfg.2
  filter_upwards [hS, hC, N2_6.ae_good (N2_6.isStageLaw_stageLaw hk.1 hw.1),
    N6_2Assembly.ae_noReturn_before hk hw] with a ha hη hg hnr
  intro t ht htl hc
  have hcont : Continuous a.W ∧ ∀ s i, Continuous (a.V s i) := by
    classical
    exact of_decide_eq_true hg.1
  have hin := cone_of_mem_rhs hcont.1 (hcont.2 s 0) hη ha t ht htl hc
  refine ⟨hin.1, lt_of_le_of_ne hin.2 fun h0 => hnr t ht htl ?_⟩
  have hre : (a.η t).re = 0 := by
    cases s <;> simp only [Side.sign] at h0 <;> linarith
  exact Complex.ext hre hin.1

/-- **Node 6.2 from two inputs**: no return at or after the lifetime, and contacts at
arbitrarily small times on every run. -/
theorem n6_2_of_two (k : ℝ) (w : Word) (s : Side) (hk : ordinary k) (hw : w.ready)
    (h : w.cum s 0 < avoid k)
    (hafter : ∀ᵐ a ∂stageLaw k w, ∀ v : ℝ≥0, a.life ≤ (v : ℝ≥0∞) → 0 < v → a.η v ≠ 0)
    (hrun : ∀ (e : Experiment) (X : e.space → Stage), Runs k w e.law X →
      ∀ᵐ ω ∂e.law, ∀ δ : ℝ, 0 < δ → ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < δ ∧
        (X ω).V s 0 t = (X ω).W t) :
    ∀ᵐ c ∂chordal k w, ∀ ε : ℝ, 0 < ε →
      ∃ t ∈ Ioo (0 : ℝ) (min 1 ε), c.run t ∈ s.physicalRay :=
  N6_2Core.n6_2_of_contact k w s hk hw (N6_2Assembly.noReturn_of_after hk hw hafter)
    (N6_2Assembly.earlyContact_of_runs hk hw s hrun) (contactOnRay hk hw s (length_pos hk h))

end IGBlueprint.Lib.N6_2Contact
