import IGBlueprint.Lib.ExtYuLeft
import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.Lib.N5_2FinD

/-!
# Reading a path from its values at rational times

For a continuous path on `[0, ∞)` the values at rational times determine, measurably, the path (`rd`),
the last time up to `t` at which it still moves (`life`), and, for a path which is injective up to a
lifetime and constant afterwards, its completed trace (`coordCurve`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.PrintedP8a

open InteractingSLE InteractingSLE.Sec6

/-- The values of a continuous path at the rational times. -/
def evalQ (γ : C(ℝ≥0, ℂ)) : ℚ≥0 → ℂ := fun q => γ q

theorem denseRange_nnratCast : DenseRange fun q : ℚ≥0 => (q : ℝ≥0) := by
  refine dense_of_exists_between fun a b hab => ?_
  obtain ⟨q, haq, hqb⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 hab)
  have hq : (0 : ℚ) ≤ q := by exact_mod_cast a.coe_nonneg.trans haq.le
  have e : (((q.toNNRat : ℚ≥0) : ℝ≥0) : ℝ) = (q : ℝ) := by
    have h1 : ((q.toNNRat : ℚ≥0) : ℚ) = q := Rat.coe_toNNRat q hq
    calc (((q.toNNRat : ℚ≥0) : ℝ≥0) : ℝ) = ((q.toNNRat : ℚ≥0) : ℝ) :=
          map_nnratCast NNReal.toRealHom q.toNNRat
      _ = (((q.toNNRat : ℚ≥0) : ℚ) : ℝ) := (Rat.cast_nnratCast _).symm
      _ = (q : ℝ) := by rw [h1]
  refine ⟨_, ⟨q.toNNRat, rfl⟩, ?_, ?_⟩
  · rw [← NNReal.coe_lt_coe, e]; exact haq
  · rw [← NNReal.coe_lt_coe, e]; exact hqb

theorem continuous_evalQ : Continuous evalQ :=
  continuous_pi fun q => ContinuousEvalConst.continuous_eval_const (q : ℝ≥0)

theorem injective_evalQ : Function.Injective evalQ := fun γ γ' h =>
  DFunLike.coe_injective <| denseRange_nnratCast.equalizer γ.continuous γ'.continuous h

/-- The continuous path with the given values at rational times (zero if there is none). -/
def pathInv (c : ℚ≥0 → ℂ) : C(ℝ≥0, ℂ) := Function.extend evalQ id (fun _ => 0) c

/-- The path read from the values at rational times. -/
def rd (c : ℚ≥0 → ℂ) (s : ℝ≥0) : ℂ := pathInv c s

theorem continuous_rd (c : ℚ≥0 → ℂ) : Continuous (rd c) := (pathInv c).continuous

theorem rd_pathCoord {γ : ℝ≥0 → ℂ} (hγ : Continuous γ) : rd (pathCoord γ) = γ := by
  have h : pathInv (evalQ ⟨γ, hγ⟩) = ⟨γ, hγ⟩ := injective_evalQ.extend_apply _ _ _
  exact congrArg DFunLike.coe h

theorem measurable_rd (s : ℝ≥0) : Measurable fun c => rd c s := by
  let _ : MeasurableSpace C(ℝ≥0, ℂ) := borel _
  have _ : BorelSpace C(ℝ≥0, ℂ) := ⟨rfl⟩
  have he : MeasurableEmbedding evalQ := continuous_evalQ.measurableEmbedding injective_evalQ
  have hm : Measurable pathInv := he.measurable_extend measurable_id measurable_const
  exact (ContinuousEvalConst.continuous_eval_const s).measurable.comp hm

/-- The last time up to `t` at which the path with rational values `c` still moves. -/
def life (c : ℚ≥0 → ℂ) (t : ℝ≥0∞) : ℝ≥0∞ :=
  t ⊓ ⨅ (q : ℚ≥0) (_ : ((q : ℝ≥0) : ℝ≥0∞) < t ∧
    ∀ r : ℚ≥0, q ≤ r → ((r : ℝ≥0) : ℝ≥0∞) ≤ t → c r = c q), ((q : ℝ≥0) : ℝ≥0∞)

theorem measurable_life_uncurry : Measurable fun p : (ℚ≥0 → ℂ) × ℝ≥0∞ => life p.1 p.2 := by
  classical
  refine measurable_snd.min (Measurable.iInf fun q => ?_)
  have hS : MeasurableSet {p : (ℚ≥0 → ℂ) × ℝ≥0∞ | ((q : ℝ≥0) : ℝ≥0∞) < p.2 ∧
      ∀ r : ℚ≥0, q ≤ r → ((r : ℝ≥0) : ℝ≥0∞) ≤ p.2 → p.1 r = p.1 q} := by
    refine (measurableSet_lt measurable_const measurable_snd).inter ?_
    have e : {p : (ℚ≥0 → ℂ) × ℝ≥0∞ | ∀ r : ℚ≥0, q ≤ r → ((r : ℝ≥0) : ℝ≥0∞) ≤ p.2 → p.1 r = p.1 q} =
        ⋂ r : ℚ≥0, ⋂ _ : q ≤ r, ({p : (ℚ≥0 → ℂ) × ℝ≥0∞ | ((r : ℝ≥0) : ℝ≥0∞) ≤ p.2}ᶜ ∪
          {p | p.1 r = p.1 q}) := by
      ext p
      simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, imp_iff_not_or]
    show MeasurableSet {p : (ℚ≥0 → ℂ) × ℝ≥0∞ | ∀ r : ℚ≥0, q ≤ r → ((r : ℝ≥0) : ℝ≥0∞) ≤ p.2 → p.1 r = p.1 q}
    rw [e]
    exact MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ =>
      (measurableSet_le measurable_const measurable_snd).compl.union
        (measurableSet_eq_fun ((measurable_pi_apply r).comp measurable_fst)
          ((measurable_pi_apply q).comp measurable_fst))
  have e : (fun p : (ℚ≥0 → ℂ) × ℝ≥0∞ => ⨅ (_ : ((q : ℝ≥0) : ℝ≥0∞) < p.2 ∧
      ∀ r : ℚ≥0, q ≤ r → ((r : ℝ≥0) : ℝ≥0∞) ≤ p.2 → p.1 r = p.1 q), ((q : ℝ≥0) : ℝ≥0∞)) =
      fun p => if (((q : ℝ≥0) : ℝ≥0∞) < p.2 ∧
        ∀ r : ℚ≥0, q ≤ r → ((r : ℝ≥0) : ℝ≥0∞) ≤ p.2 → p.1 r = p.1 q)
        then ((q : ℝ≥0) : ℝ≥0∞) else ⊤ := funext fun p => iInf_eq_if _
  rw [e]
  exact Measurable.ite hS measurable_const measurable_const

/-- `life` up to `t` only sees the values up to `t`. -/
theorem life_congr {c c' : ℚ≥0 → ℂ} {t : ℝ≥0∞}
    (h : ∀ q : ℚ≥0, ((q : ℝ≥0) : ℝ≥0∞) ≤ t → c q = c' q) : life c t = life c' t := by
  unfold life
  congr 1
  refine iInf_congr fun q => iInf_congr_Prop (and_congr_right fun hq => ?_) fun _ => rfl
  refine forall_congr' fun r => forall_congr' fun _ => forall_congr' fun hr => ?_
  rw [h r hr, h q hq.le]

theorem exists_nnrat_between {a b : ℝ≥0∞} (hab : a < b) :
    ∃ q : ℚ≥0, a < ((q : ℝ≥0) : ℝ≥0∞) ∧ ((q : ℝ≥0) : ℝ≥0∞) < b := by
  obtain ⟨x, hax, hxb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hab
  obtain ⟨y, hxy, hyb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hxb
  obtain ⟨_, ⟨q, rfl⟩, h1, h2⟩ := denseRange_nnratCast.exists_between (ENNReal.coe_lt_coe.1 hxy)
  exact ⟨q, hax.trans (ENNReal.coe_lt_coe.2 h1), (ENNReal.coe_lt_coe.2 h2).trans hyb⟩

/-- For a path injective up to `ζ` and constant afterwards, `life` is `min t ζ`. -/
theorem life_eq {γ : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (hinj : InjOn γ {s : ℝ≥0 | (s : ℝ≥0∞) ≤ ζ})
    (hfrz : ∀ s : ℝ≥0, γ s = γ (min (s : ℝ≥0∞) ζ).toNNReal) (t : ℝ≥0∞) :
    life (pathCoord γ) t = min t ζ := by
  refine le_antisymm (le_min inf_le_left ?_) (le_inf (min_le_left _ _) (le_iInf₂ fun q hq => ?_))
  · rcases le_or_gt t ζ with h | h
    · exact inf_le_left.trans h
    refine le_of_forall_gt_imp_ge_of_dense fun s hs => ?_
    obtain ⟨q, h1, h2⟩ := exists_nnrat_between (lt_min hs h)
    refine le_trans (inf_le_right.trans (iInf₂_le q ?_)) (h2.le.trans (min_le_left _ _))
    refine ⟨h2.trans_le (min_le_right _ _), fun r hqr _ => ?_⟩
    have hr : ζ ≤ ((r : ℝ≥0) : ℝ≥0∞) := h1.le.trans (by exact_mod_cast hqr)
    show γ (r : ℝ≥0) = γ (q : ℝ≥0)
    rw [hfrz (r : ℝ≥0), hfrz (q : ℝ≥0), min_eq_right hr, min_eq_right h1.le]
  · by_contra hlt
    rw [not_le] at hlt
    have hqζ : ((q : ℝ≥0) : ℝ≥0∞) < ζ := hlt.trans_le (min_le_right _ _)
    obtain ⟨r, h1, h2⟩ := exists_nnrat_between (lt_min hq.1 hqζ)
    have hqr : q < r := by exact_mod_cast h1
    have hr : γ (r : ℝ≥0) = γ (q : ℝ≥0) := hq.2 r hqr.le (h2.le.trans (min_le_left _ _))
    have := hinj (h2.le.trans (min_le_right _ _)) hqζ.le hr
    exact hqr.ne' (by exact_mod_cast this)

/-- The stage with the path read from the rational values `c`. -/
def coordStage (c : ℚ≥0 → ℂ) : Stage := { W := 0, V := 0, life := life c ⊤, η := rd c }

theorem measurable_coordStage : Measurable coordStage := by
  refine measurable_comap_iff.2 ?_
  have hL : Measurable fun c : ℚ≥0 → ℂ => life c ⊤ :=
    measurable_life_uncurry.comp (measurable_id.prodMk measurable_const)
  have hD : Measurable fun c => (coordStage c).toDrive := by
    refine measurable_comap_iff.2 ?_
    have h0 : Measurable fun c : ℚ≥0 → ℂ => ((coordStage 0).W, (coordStage 0).V, life c ⊤, true) :=
      measurable_const.prodMk (measurable_const.prodMk (hL.prodMk measurable_const))
    convert h0 using 1
    funext c
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    exact decide_eq_true ⟨continuous_zero, fun _ _ => continuous_zero⟩
  have e : (fun c => ((coordStage c).toDrive, (coordStage c).η, decide (Continuous (coordStage c).η))) =
      fun c => ((coordStage c).toDrive, rd c, true) := by
    funext c
    exact Prod.ext rfl (Prod.ext rfl (decide_eq_true (continuous_rd c)))
  show Measurable fun c => ((coordStage c).toDrive, (coordStage c).η, decide (Continuous (coordStage c).η))
  rw [e]
  exact hD.prodMk ((measurable_pi_iff.2 measurable_rd).prodMk measurable_const)

/-- The completed curve of a path with a lifetime, read from its rational values. -/
def coordCurve (c : ℚ≥0 → ℂ) : Curve := Curve.ofRaw (PathMeasurable.raw (coordStage c))

theorem measurable_coordCurve : Measurable coordCurve :=
  PathMeasurable.measurable_path'.comp measurable_coordStage

theorem coordCurve_pathCoord {γ : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (hγ : Continuous γ)
    (hinj : InjOn γ {s : ℝ≥0 | (s : ℝ≥0∞) ≤ ζ})
    (hfrz : ∀ s : ℝ≥0, γ s = γ (min (s : ℝ≥0∞) ζ).toNNReal)
    (htr : ζ = ⊤ → Tendsto (fun t => pt (γ t)) atTop (𝓝 pole)) :
    coordCurve (pathCoord γ) = completedTrace γ ζ := by
  have hst : coordStage (pathCoord γ) = { W := 0, V := 0, life := ζ, η := γ } := by
    unfold coordStage
    rw [rd_pathCoord hγ, life_eq hinj hfrz, min_eq_right le_top]
  set a : Stage := { W := 0, V := 0, life := ζ, η := γ } with ha
  have hηa : Continuous a.η := hγ
  have hgood : a ∈ PathMeasurable.good := by
    refine ⟨hηa, fun m => ?_⟩
    let _ := CurveBorel.sphMetric
    have hend : Tendsto (fun t => pt (a.η t)) atTop (𝓝 a.endPoint) := by
      by_cases hz : ζ = ⊤
      · have e : a.endPoint = pole := by simp [Stage.endPoint, ha, hz]
        rw [e]
        exact htr hz
      have e : a.endPoint = pt (γ ζ.toNNReal) := by simp [Stage.endPoint, ha, hz]
      rw [e]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ζ.toNNReal] with t ht
      have h1 : ζ ≤ (t : ℝ≥0∞) := by
        rw [← ENNReal.coe_toNNReal hz]; exact ENNReal.coe_le_coe.2 ht
      show pt (γ ζ.toNNReal) = pt (γ t)
      rw [hfrz t, min_eq_right h1]
    rw [← PathMeasurable.endPt_eq hηa, Metric.tendsto_atTop] at hend
    obtain ⟨N0, hN0⟩ := hend (1 / ((m : ℝ) + 1)) (by positivity)
    refine ⟨⌈(N0 : ℝ)⌉₊, fun q hq => (hN0 _ ?_).le⟩
    have hq0 : (0 : ℝ) ≤ q := le_trans (Nat.cast_nonneg _) hq
    rw [ge_iff_le, Real.le_toNNReal_iff_coe_le hq0]
    exact (Nat.le_ceil _).trans hq
  rw [coordCurve, hst, ← PathMeasurable.path_eq_raw hgood, N5_2.completedTrace_eq]
  show Curve.ofFun a.fromTime = Curve.ofFun (N5_2.ctFun γ ζ)
  congr 1
  funext u
  by_cases hu : u < 1
  · simp only [Stage.fromTime, N5_2.ctFun, ite_eq_left hu, ha]
    exact congrArg pt ((hfrz _).trans (by rw [min_comm]))
  · simp only [Stage.fromTime, Stage.endPoint, N5_2.ctFun, ite_eq_right hu, ha]

end IGBlueprint.Lib.PrintedP8a
