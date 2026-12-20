import IGBlueprint.Lib.N21_1PairMarkedDisplacement
import IGBlueprint.Lib.N21_1PairLimitOfTests

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- A common fixed driving path supplies one modulus of continuity for
all marked solutions on a finite horizon, even if their initial widths
approach zero. -/
theorem marked_path_common_modulus {ι : Type*} [Fintype ι] {q μ l r : ℝ}
    (hq : 0 < q) (hl : -2 < l) (hr : -2 < r)
    {R : ℝ → ℝ} (dr : MarkedPairDrifts ι) (hRc : Continuous R) (hRb : ∀ x, |R x| ≤ 5)
    {B : Angle} (hB : Continuous B) (T : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ {V : ℝ≥0 → MarkedPairState ι}
      (hV : Continuous V) (h : MarkedPairPath q μ l r R dr B V T)
      (s t : ℝ≥0), s ≤ T → t ≤ T → dist s t<δ → dist (V s) (V t)<ε := by
  have hc := (continuous_markedDisplacementBound q μ l r dr).continuousAt (x := (0,0))
  obtain ⟨η,hη,hd⟩ := Metric.continuousAt_iff.1 hc ε hε
  obtain ⟨η',hη',huc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0:ℝ≥0) T)
      (((continuous_const (y := Real.sqrt q)).mul hB).continuousOn)) (η/2) (by positivity)
  let δ := min (η/2) η'
  have hδ : 0 < δ := lt_min (by positivity) hη'
  refine ⟨δ,hδ,?_⟩
  intro V hV h s t hs ht hst
  have hforward (a b : ℝ≥0) (ha : a ≤ T) (hb : b ≤ T) (hab : a ≤ b)
      (hclose : dist a b<δ) : dist (V a) (V b)<ε := by
    let t₀ := b-a
    have hsum : a+t₀=b := add_tsub_cancel_of_le hab
    have hsmall : (t₀:ℝ) < δ := by
      rw [NNReal.dist_eq,abs_of_nonpos (sub_nonpos.2 (NNReal.coe_le_coe.2 hab)),neg_sub] at hclose
      simpa only [t₀,NNReal.coe_sub hab] using hclose
    have hShift := h.shift hq (show a+t₀ ≤ T by rw [hsum]; exact hb) hV hRc
    have hnoise (u : ℝ≥0) (hu : u ≤ t₀) : |Real.sqrt q*(B (a+u)-B a)| ≤ η/2 := by
      have hle : a+u ≤ b := (add_le_add_right hu a).trans_eq hsum
      have hd' : dist (a+u) a < η' := by
        rw [NNReal.dist_eq,NNReal.coe_add,add_sub_cancel_left,abs_of_nonneg (show 0 ≤ (u:ℝ) from u.2)]
        exact ((NNReal.coe_le_coe.2 hu).trans_lt hsmall).trans_le (min_le_right _ _)
      have hh := huc (a+u) ⟨zero_le,hle.trans hb⟩ a ⟨zero_le,ha⟩ hd'
      simpa only [Real.dist_eq,Pi.mul_apply,← mul_sub] using hh.le
    have hv := marked_path_displacement hq hl hr (by positivity : 0 ≤ η/2) hShift
      (hV.comp (continuous_const.add continuous_id)) hRc hRb hnoise
    have hpair : dist ((η/2),(t₀:ℝ)) ((0:ℝ),(0:ℝ)) < η := by
      simp only [Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ η/2 by positivity),
        abs_of_nonneg (show 0 ≤ (t₀:ℝ) from t₀.2),max_lt_iff]
      have hδη : δ ≤ η := (min_le_left _ _).trans (by linarith [hη] : η/2 ≤ η)
      exact ⟨by linarith,hsmall.trans_le hδη⟩
    have hh := hd hpair
    rw [markedDisplacementBound_zero,Real.dist_eq,sub_zero] at hh
    rw [hsum,add_zero] at hv
    rw [dist_comm,dist_eq_norm]
    exact hv.trans_lt ((le_abs_self _).trans_lt hh)
  rcases le_total s t with hle | hle
  · exact hforward s t hs ht hle hst
  · rw [dist_comm]
    exact hforward t s ht hs hle (by rwa [dist_comm])

/-- A continuous driving path and bounded initial states give a single
finite bound for the entire family through any fixed finite horizon. -/
theorem marked_path_common_bound {ι : Type*} [Fintype ι] {q μ l r A₀ : ℝ}
    (hq : 0 < q) (hl : -2 < l) (hr : -2 < r) (hA₀ : 0 ≤ A₀)
    {R : ℝ → ℝ} (dr : MarkedPairDrifts ι) (hRc : Continuous R) (hRb : ∀ x, |R x| ≤ 5)
    {B : Angle} (hB : Continuous B) (T : ℝ≥0) :
    ∃ A ≥ (0:ℝ), ∀ {V : ℝ≥0 → MarkedPairState ι}
      (hV : Continuous V) (h : MarkedPairPath q μ l r R dr B V T)
      (h0 : ‖V 0‖ ≤ A₀) (s : ℝ≥0), s ≤ T → ‖V s‖ ≤ A := by
  have hnon : (Icc (0:ℝ≥0) T).Nonempty := ⟨0,zero_le,zero_le⟩
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn hnon ((continuous_const.mul hB).abs.continuousOn :
    ContinuousOn (fun t : ℝ≥0 => |Real.sqrt q*B t|) (Icc 0 T))
  let D := |Real.sqrt q*B t|
  have hD : 0 ≤ D := abs_nonneg _
  have hnoise (s : ℝ≥0) (hs : s ≤ T) : |Real.sqrt q*B s| ≤ D := hmax ⟨zero_le,hs⟩
  have hc : Continuous (fun s : ℝ≥0 => markedDisplacementBound q μ l r dr D s) :=
    (continuous_markedDisplacementBound q μ l r dr).comp (continuous_const.prodMk NNReal.continuous_coe)
  obtain ⟨u,hu,humax⟩ := isCompact_Icc.exists_isMaxOn hnon hc.continuousOn
  let A := A₀+|markedDisplacementBound q μ l r dr D u|
  refine ⟨A,add_nonneg hA₀ (abs_nonneg _),?_⟩
  intro V hV h h0 s hs
  have hv := marked_path_displacement hq hl hr hD (h.restrict hs) hV hRc hRb
    (fun v hv => hnoise v (hv.trans hs))
  have hle : markedDisplacementBound q μ l r dr D s ≤ markedDisplacementBound q μ l r dr D u :=
    humax (show s ∈ Icc 0 T from ⟨zero_le,hs⟩)
  calc
    ‖V s‖ ≤ ‖V s-V 0‖+‖V 0‖ := by simpa only [sub_add_cancel] using norm_add_le (V s-V 0) (V 0)
    _ ≤ markedDisplacementBound q μ l r dr D s+A₀ := add_le_add hv h0
    _ ≤ A := by dsimp [A]; linarith [le_abs_self (markedDisplacementBound q μ l r dr D u)]

end IGBlueprint.Lib.N21_1Pair
