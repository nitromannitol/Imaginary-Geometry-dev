import IGBlueprint.Lib.N78_KmvWrd
import IGBlueprint.Lib.N4_5CapacityRead
import InteractingSLE.WangWu.ProbabilityForce

/-!
# Node 78.1: the run of a word along a curve is unique

`run_unique`: two runs of `w` which trace the same curve have the same lifetime, and the same trace, driving function and
force points before it. No simplicity of the curve is asked (`N4_5CapacityRead` has the simple case; its private lemmas are repeated
here). Hence `flowMean_eq_runMean`, in the words of `78.1/FlowMean-STATEMENT.lean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical
open IGBlueprint InteractingSLE

namespace IGBlueprint.Lib.N78_KmvU

open IGBlueprint.Lib.N4_5ZF IGBlueprint.Lib.PathMeasurable

theorem par_le_par {s t : ℝ≥0} (h : s ≤ t) : par s ≤ par t := by
  by_contra hn
  have hlt : par t < par s := lt_of_not_ge hn
  have h' := tm_strictMonoOn ⟨(par t).2.1, par_lt t⟩ ⟨(par s).2.1, par_lt s⟩ hlt
  rw [tm_par, tm_par] at h'
  exact h'.not_ge h

theorem raw_prefix {a : Stage} (ha : a.generated) (s : ℝ≥0) :
    raw a '' Iic (par s) = pt '' a.track s := by
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu' := lt_of_le_of_lt hu (par_lt s)
    have hle := tm_strictMonoOn.monotoneOn ⟨u.2.1, hu'⟩ ⟨(par s).2.1, par_lt s⟩ hu
    rw [tm_par] at hle
    exact ⟨a.η (tm u), ⟨tm u, ⟨zero_le, hle⟩, rfl⟩, (raw_lt ha hu').symm⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨par t, par_le_par ht.2, raw_par ha t⟩

theorem par_tm {u : unitInterval} (hu : (u : ℝ) < 1) : par (tm u) = u :=
  Subtype.ext (tm_injOn ⟨(par (tm u)).2.1, par_lt _⟩ ⟨u.2.1, hu⟩ (tm_par _))

theorem capacity_eq_of_track_eq {a b : Stage} (ha : a.generated) (hb : b.generated)
    (hW : Continuous a.W) (hV : Continuous b.W) (hW0 : a.W 0 = 0) (hV0 : b.W 0 = 0)
    {s t : ℝ≥0} (hs : (s : ℝ≥0∞) < a.life) (ht : (t : ℝ≥0∞) < b.life)
    (he : a.track s = b.track t) : s = t := by
  let W := fun u : ℝ => a.W u.toNNReal
  let V := fun u : ℝ => b.W u.toNNReal
  have hWc : Continuous W := hW.comp continuous_real_toNNReal
  have hVc : Continuous V := hV.comp continuous_real_toNNReal
  have hW0' : W 0 = 0 := by simpa only [W, Real.toNNReal_zero] using hW0
  have hV0' : V 0 = 0 := by simpa only [V, Real.toNNReal_zero] using hV0
  have hA := Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace ha.1 hs
  have hB := Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hb.1 ht
  have he' : (⟨QuantumZipper.fwdHull W s, isHPHull_fwdHull hWc s.coe_nonneg⟩ : HPHull) =
      ⟨QuantumZipper.fwdHull V t, isHPHull_fwdHull hVc t.coe_nonneg⟩ := by
    apply Subtype.ext
    change QuantumZipper.fwdHull W s = QuantumZipper.fwdHull V t
    rw [hA, hB]
    exact congrArg fillH he
  have hcap := congrArg HPHull.hcap he'
  rw [hcap_fwdHull hWc hW0' s.coe_nonneg, hcap_fwdHull hVc hV0' t.coe_nonneg] at hcap
  exact Subtype.ext (show (s : ℝ) = t by linarith only [hcap])

theorem trace_subset_prefix_of_not_alive {a : Stage} (ha : a.generated)
    {u : unitInterval} (hu : ¬ Alive a u) : a.path.trace ⊆ raw a '' Iic u := by
  rw [path_eq_raw (good_of_generated ha), N4_7Dim.trace_ofRaw]
  rintro _ ⟨v, rfl⟩
  by_cases hv : v ≤ u
  · exact ⟨v, hv, rfl⟩
  have huv := lt_of_not_ge hv
  have hu1 : (u : ℝ) < 1 := lt_of_lt_of_le huv v.2.2
  have huk : a.life ≤ (tm u : ℝ≥0∞) := le_of_not_gt fun h => hu ⟨hu1, h⟩
  have hfin : a.life ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top huk
  refine ⟨u, mem_Iic.2 le_rfl, ?_⟩
  rw [raw_lt ha hu1, ha.2.2.1 (tm u) huk]
  by_cases hv1 : (v : ℝ) < 1
  · have hle := tm_strictMonoOn.monotoneOn ⟨u.2.1, hu1⟩ ⟨v.2.1, hv1⟩ huv.le
    rw [raw_lt ha hv1, ha.2.2.1 (tm v) (huk.trans (ENNReal.coe_le_coe.2 hle))]
  · rw [raw_apply, ite_eq_left (good_of_generated ha)]
    simp only [Stage.fromTime, hv1, Stage.endPoint, hfin, ite_false]

/-- Before the end the two traces agree in the capacity clock. -/
theorem eta_eq {a b : Stage} (ha : a.generated) (hb : b.generated)
    (hW : Continuous a.W) (hV : Continuous b.W) (hW0 : a.W 0 = 0) (hV0 : b.W 0 = 0)
    (he : a.path = b.path) {s : ℝ≥0} (hs : (s : ℝ≥0∞) < a.life) :
    (s : ℝ≥0∞) < b.life ∧ a.η s = b.η s := by
  have hraw : Curve.ofRaw (raw a) = Curve.ofRaw (raw b) := by
    rw [← path_eq_raw (good_of_generated ha), ← path_eq_raw (good_of_generated hb), he]
  obtain ⟨v, hv, hprefix⟩ := N24_5.exists_match (matchCost_eq_zero_of_ofRaw_eq hraw) (par s)
  have halive : Alive b v := by
    by_contra hdead
    obtain ⟨t, hst, hta⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hs
    have hst' : s < t := ENNReal.coe_lt_coe.1 hst
    have hsub : a.track t ⊆ a.track s := by
      rintro _ ⟨r, -, rfl⟩
      have hT : pt (a.η r) ∈ a.path.trace := by
        rw [path_eq_raw (good_of_generated ha), N4_7Dim.trace_ofRaw]
        exact ⟨par r, raw_par ha r⟩
      rw [he] at hT
      have hmem := trace_subset_prefix_of_not_alive hb hdead hT
      rw [← hprefix, raw_prefix ha s] at hmem
      obtain ⟨y, hy, hyt⟩ := hmem
      rwa [← OnePoint.coe_injective hyt]
    have e : a.track s = a.track t :=
      Subset.antisymm (image_mono (Icc_subset_Icc_right hst'.le)) hsub
    exact hst'.ne (capacity_eq_of_track_eq ha ha hW hW hW0 hW0 hs hta e)
  have hprefix' := hprefix
  rw [← par_tm halive.1, raw_prefix ha s, raw_prefix hb (tm v)] at hprefix'
  have he' := capacity_eq_of_track_eq ha hb hW hV hW0 hV0 hs halive.2
    (OnePoint.coe_injective.image_injective hprefix')
  rw [raw_lt hb halive.1, raw_par ha, ← he'] at hv
  refine ⟨?_, (OnePoint.coe_injective hv).symm⟩
  rw [he']
  exact halive.2

theorem life_le {a b : Stage} (ha : a.generated) (hb : b.generated)
    (hW : Continuous a.W) (hV : Continuous b.W) (hW0 : a.W 0 = 0) (hV0 : b.W 0 = 0)
    (he : a.path = b.path) : a.life ≤ b.life :=
  ENNReal.le_of_forall_nnreal_lt fun _ hs => (eta_eq ha hb hW hV hW0 hV0 he hs).1.le

theorem null_real {L : ℝ≥0∞} {t : ℝ≥0} (ht : (t : ℝ≥0∞) < L) {W V : ℝ≥0 → ℝ}
    (h : volume {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < L ∧ W s.toNNReal = V s.toNNReal} = 0) :
    volume {s : ℝ | s ∈ Icc (0 : ℝ) t ∧ V s.toNNReal = W s.toNNReal} = 0 := by
  refine measure_mono_null ?_ h
  rintro s ⟨hs, h2⟩
  refine ⟨hs.1, ?_, h2.symm⟩
  exact (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs.2)).trans_lt ht

theorem lt_of_mem {L : ℝ≥0∞} {t : ℝ≥0} (ht : (t : ℝ≥0∞) < L) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) :
    (s.toNNReal : ℝ≥0∞) < L :=
  (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs.2)).trans_lt ht

/-- **The run is unique** up to its lifetime. -/
theorem run_unique {w : Word} {c : Curve} {a b : Stage} (ha : E3.IsRunOf w c a) (hb : E3.IsRunOf w c b) :
    a.life = b.life ∧ ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → a.W t = b.W t ∧
      (∀ i, a.toDrive.left w i t = b.toDrive.left w i t) ∧ ∀ i, a.toDrive.right w i t = b.toDrive.right w i t := by
  obtain ⟨hfa, hga, ⟨ha0, haL, haR, -, -, hanL, hanR⟩, hpa⟩ := ha
  obtain ⟨hfb, hgb, ⟨hb0, hbL, hbR, -, -, hbnL, hbnR⟩, hpb⟩ := hb
  have he : a.path = b.path := hpa.trans hpb.symm
  have hl : a.life = b.life := le_antisymm (life_le hga hgb hfa.1 hfb.1 ha0 hb0 he) (life_le hgb hga hfb.1 hfa.1 hb0 ha0 he.symm)
  have hW := N4_5CapacityRead.driver_eq_before_end hga hgb hfa.1 hfb.1 ha0 hb0 hl
    fun s hs => (eta_eq hga hgb hfa.1 hfb.1 ha0 hb0 he hs).2
  refine ⟨hl, fun t ht => ⟨hW ht, fun i => ?_, fun i => ?_⟩⟩
  · have ht' : (t : ℝ≥0∞) < b.life := hl ▸ ht
    have key := WangWu.forceImage_unique (w := fun s : ℝ => a.W s.toNNReal) (v := fun s : ℝ => a.toDrive.left w i s.toNNReal)
      (v' := fun s : ℝ => b.toDrive.left w i s.toNNReal) (x := w.xL i) (T := t) t.coe_nonneg
      (Or.inl fun s hs => ⟨(haL i _ (lt_of_mem ht hs)).1, (hW (lt_of_mem ht hs)).symm ▸ (hbL i _ (lt_of_mem ht' hs)).1⟩) ?_ ?_ ?_ ?_
      (null_real ht (hanL i)) ?_ t ⟨t.coe_nonneg, le_rfl⟩
    · simpa only [Real.toNNReal_coe] using key
    · have h := (haL i t ht).2.1.neg
      refine h.congr (fun s _ => ?_)
      simp only [Pi.neg_apply]
      rw [← inv_neg, neg_sub]
    · have h := (hbL i t ht').2.1.neg
      refine h.congr (fun s hs => ?_)
      rw [uIoc_of_le t.coe_nonneg] at hs
      simp only [Pi.neg_apply]
      rw [← inv_neg, neg_sub, hW (lt_of_mem ht ⟨hs.1.le, hs.2⟩)]
    · intro s hs
      have h := (haL i _ (lt_of_mem ht hs)).2.2
      rwa [Real.coe_toNNReal _ hs.1] at h
    · intro s hs
      have h := (hbL i _ (lt_of_mem ht' hs)).2.2
      rw [Real.coe_toNNReal _ hs.1] at h
      rw [h]
      congr 1
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le hs.1] at hr
      show 2 / (_ - b.W _) = 2 / (_ - a.W _)
      rw [hW (lt_of_mem ht ⟨hr.1, hr.2.trans hs.2⟩)]
    · have h := null_real ht' (hbnL i)
      refine measure_mono_null ?_ h
      rintro s ⟨hs, h2⟩
      exact ⟨hs, h2.trans (hW (lt_of_mem ht hs))⟩
  · have ht' : (t : ℝ≥0∞) < b.life := hl ▸ ht
    have key := WangWu.forceImage_unique (w := fun s : ℝ => a.W s.toNNReal) (v := fun s : ℝ => a.toDrive.right w i s.toNNReal)
      (v' := fun s : ℝ => b.toDrive.right w i s.toNNReal) (x := w.xR i) (T := t) t.coe_nonneg
      (Or.inr fun s hs => ⟨(haR i _ (lt_of_mem ht hs)).1, (hW (lt_of_mem ht hs)).symm ▸ (hbR i _ (lt_of_mem ht' hs)).1⟩) ?_ ?_ ?_ ?_
      (null_real ht (hanR i)) ?_ t ⟨t.coe_nonneg, le_rfl⟩
    · simpa only [Real.toNNReal_coe] using key
    · have h := (haR i t ht).2.1.neg
      refine h.congr (fun s _ => ?_)
      simp only [Pi.neg_apply]
      rw [← inv_neg, neg_sub]
    · have h := (hbR i t ht').2.1.neg
      refine h.congr (fun s hs => ?_)
      rw [uIoc_of_le t.coe_nonneg] at hs
      simp only [Pi.neg_apply]
      rw [← inv_neg, neg_sub, hW (lt_of_mem ht ⟨hs.1.le, hs.2⟩)]
    · intro s hs
      have h := (haR i _ (lt_of_mem ht hs)).2.2
      rwa [Real.coe_toNNReal _ hs.1] at h
    · intro s hs
      have h := (hbR i _ (lt_of_mem ht' hs)).2.2
      rw [Real.coe_toNNReal _ hs.1] at h
      rw [h]
      congr 1
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le hs.1] at hr
      show 2 / (_ - b.W _) = 2 / (_ - a.W _)
      rw [hW (lt_of_mem ht ⟨hr.1, hr.2.trans hs.2⟩)]
    · have h := null_real ht' (hbnR i)
      refine measure_mono_null ?_ h
      rintro s ⟨hs, h2⟩
      exact ⟨hs, h2.trans (hW (lt_of_mem ht hs))⟩

/-- The value at a time does not depend on the run. -/
theorem runMeanAt_eq {w : Word} {c : Curve} {a b : Stage} (ha : E3.IsRunOf w c a) (hb : E3.IsRunOf w c b) (q : ℝ) {t : ℝ≥0}
    (ht : t = 0 ∨ (t : ℝ≥0∞) < a.life) (z : ℂ) : E3.runMeanAt q w a t z = E3.runMeanAt q w b t z := by
  obtain ⟨-, hU⟩ := run_unique ha hb
  have key : ∀ s : ℝ≥0, s ≤ t → a.W s = b.W s ∧ (∀ i, a.toDrive.left w i s = b.toDrive.left w i s) ∧
      ∀ i, a.toDrive.right w i s = b.toDrive.right w i s := by
    intro s hs
    rcases ht with rfl | ht
    · obtain rfl : s = 0 := le_antisymm hs bot_le
      obtain ⟨-, -, ⟨a0, -, -, aL, aR, -⟩, -⟩ := ha
      obtain ⟨-, -, ⟨b0, -, -, bL, bR, -⟩, -⟩ := hb
      exact ⟨a0.trans b0.symm, fun i => (aL i).trans (bL i).symm, fun i => (aR i).trans (bR i).symm⟩
    · exact hU s ((ENNReal.coe_le_coe.2 hs).trans_lt ht)
  obtain ⟨h1, h2, h3⟩ := key t le_rfl
  unfold E3.runMeanAt
  simp only [h1, h2, h3]
  exact Restart.StoppedK2.couplingMean_congr_Icc t.coe_nonneg
    (fun s hs => (key s.toNNReal (Real.toNNReal_le_iff_le_coe.2 hs.2)).1) _ _ _

theorem aliveTimes_eq {w : Word} {c : Curve} {a b : Stage} (ha : E3.IsRunOf w c a) (hb : E3.IsRunOf w c b) (z : ℂ) :
    E3.aliveTimes a z = E3.aliveTimes b z := by
  obtain ⟨hl, hU⟩ := run_unique ha hb
  ext t
  refine or_congr Iff.rfl ?_
  rw [← hl]
  refine and_congr_right fun ht => not_congr ?_
  rw [YuanCorollary13.fwdHull_eq_of_eqOn_Icc (V := fun s : ℝ => a.W s.toNNReal) (V' := fun s : ℝ => b.W s.toNNReal) (ha.1.1.comp continuous_real_toNNReal)
    (hb.1.1.comp continuous_real_toNNReal) t.coe_nonneg fun s hs => (hU _ (lt_of_mem ht hs)).1]

theorem runMean_eq {w : Word} {c : Curve} {a b : Stage} (ha : E3.IsRunOf w c a) (hb : E3.IsRunOf w c b) (q : ℝ) (z : ℂ) :
    E3.runMean q w a z = E3.runMean q w b z := by
  unfold E3.runMean
  rw [← aliveTimes_eq ha hb z]
  congr 1
  funext t
  exact runMeanAt_eq ha hb q (t.2.imp id fun h => h.1) z

end IGBlueprint.Lib.N78_KmvU

namespace IGBlueprint.E3

/-- The value does not depend on the run chosen. -/
theorem flowMean_eq_runMean (q : ℝ) (w : Word) (c : Curve) (a : Stage) (ha : IsRunOf w c a) (z : ℂ)
    (hz : z ∈ QuantumZipper.H) : flowMean q w c z = runMean q w a z := by
  have h : ∃ a, IsRunOf w c a := ⟨a, ha⟩
  unfold flowMean
  rw [ite_eq_left hz, dite_eq_left h]
  exact Lib.N78_KmvU.runMean_eq h.choose_spec ha q z

end IGBlueprint.E3
