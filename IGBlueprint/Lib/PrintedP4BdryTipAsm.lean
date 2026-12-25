import IGBlueprint.Lib.PrintedP4BdryTipGerm
import IGBlueprint.Lib.PrintedP4BdryTipExit
import IGBlueprint.Lib.PrintedP4BdryTipObs
import IGBlueprint.Lib.N37_3Resid

/-!
# The germ of a line from the boundary as a set, and the record of two stops

The germ of the future of a stopped line is one measurable set of the past of the line and of the
field near the tip. The record of the two stops is one measurable function of the whole past.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Classical NNReal ENNReal

namespace IGBlueprint.PrintedIV.BdryTip

open InteractingSLE IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.PathMeasurable
open QuantumZipper (H)
open LineLocal (dyad dyad_le tendsto_dyad)

/-- The past of a line: its lifetime if it is over, and its rational samples. -/
abbrev Past := ℝ≥0∞ × (ℚ≥0 → ℂ)

/-! ### The germ -/

/-- The stopped line read from a time and a past. -/
def aFam (x : ℝ) (y : ℝ≥0∞ × Past) : Stage := recStage x y.2 y.1.toNNReal

attribute [local irreducible] recStage in
theorem measurable_aFam (x : ℝ) : Measurable (aFam x) := by
  have h : Measurable fun y : ℝ≥0∞ × Past => (y.2, y.1.toNNReal) :=
    Measurable.prodMk measurable_snd (ENNReal.measurable_toNNReal.comp measurable_fst)
  exact Measurable.comp (g := fun q : (ℝ≥0∞ × (ℚ≥0 → ℂ)) × ℝ≥0 => recStage x q.1 q.2)
    (f := fun y : ℝ≥0∞ × Past => (y.2, y.1.toNNReal)) (measurable_recStage x) h

/-- The germ of the future of a family of lines is a measurable set of the line, the time and the
field near a point, on the event that the chart of the tip maps into a smaller disk. -/
theorem germ_family {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] (k : ℝ) (hk : 0 < k)
    (a : Y → Stage) (ha : Measurable a) (hWc : ∀ y, Continuous (a y).W) (hW0 : ∀ y, (a y).W 0 = 0)
    (x a' : ℝ) (c : ℂ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ G : Set ((Y × ℝ≥0) × Fld (win (H ∩ ball c (δ / 4)))), MeasurableSet G ∧
      ∀ (q : Y × ℝ≥0) (h : HField),
        (∀ᶠ m : ℕ in atTop, ∀ z ∈ halfDisk (2 * (1 / 2 : ℝ) ^ m),
          (a q.1).unzip q.2 z + (x : ℂ) ∈ closedBall c (3 * δ / 16)) →
        ((q, restrictField (win (H ∩ ball c (δ / 4))) h) ∈ G ↔
          ∀ᶠ m : ℕ in atTop,
            (Curve.ofRaw (PathMeasurable.raw (N62_4.futureStage (a q.1) q.2)),
              (a q.1).active k (back (-x) (-a') h) q.2) ∈ capSet k ((1 / 2 : ℝ) ^ m)) := by
  have hm := fun m : ℕ => germ_factor k hk a ha hWc hW0 x a' c (δ / 4) (3 * δ / 16)
    (by linarith) ((1 / 2 : ℝ) ^ m) (by positivity)
  choose D hDm hDmem g hg hgiff using hm
  refine ⟨⋃ n : ℕ, ⋂ m ≥ n, {p | p.1 ∈ D m ∧ g m p = true}, ?_, fun q h hq => ?_⟩
  · exact MeasurableSet.iUnion fun n => MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
      (measurable_fst (hDm m)).inter (hg m (measurableSet_singleton true))
  · simp only [mem_iUnion, mem_iInter, mem_setOf_eq]
    refine eventually_atTop.symm.trans (eventually_congr ?_)
    filter_upwards [hq] with m hm
    have hqD := hDmem m q hm
    rw [hgiff m q hqD h]
    exact and_iff_right hqD

/-- At a time whose tip is near a point, the germ set of the line stopped later says that the germ
of the line holds. -/
theorem germ_iff {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    (hV : a.V = fun _ _ _ => 0) (hi : InjOn a.η {u : ℝ≥0 | (u : ℝ≥0∞) ≤ a.life})
    {k x a' : ℝ} {c : ℂ} {δ : ℝ}
    {G : Set (((ℝ≥0∞ × Past) × ℝ≥0) × Fld (win (H ∩ ball c (δ / 4))))}
    (hG : ∀ (q : (ℝ≥0∞ × Past) × ℝ≥0) (h : HField),
      (∀ᶠ m : ℕ in atTop, ∀ z ∈ halfDisk (2 * (1 / 2 : ℝ) ^ m),
        (aFam x q.1).unzip q.2 z + (x : ℂ) ∈ closedBall c (3 * δ / 16)) →
      ((q, restrictField (win (H ∩ ball c (δ / 4))) h) ∈ G ↔
        ∀ᶠ m : ℕ in atTop,
          (Curve.ofRaw (PathMeasurable.raw (N62_4.futureStage (aFam x q.1) q.2)),
            (aFam x q.1).active k (back (-x) (-a') h) q.2) ∈ capSet k ((1 / 2 : ℝ) ^ m)))
    {s T : ℝ≥0} (hs0 : 0 < s) (hsT : s < T) (hT : (T : ℝ≥0∞) ≤ a.life) {y : Past}
    (hy : ∀ q : ℚ≥0, (q : ℝ≥0) ≤ T → y.2 q - x = a.η q)
    (hd : dist (a.η s + (x : ℂ)) c < 3 * δ / 16) (h : HField) :
    ((((T : ℝ≥0∞), y), s), restrictField (win (H ∩ ball c (δ / 4))) h) ∈ G ↔
      ∀ᶠ m : ℕ in atTop,
        (a.liftedFuture s, a.active k (back (-x) (-a') h) s) ∈ capSet k ((1 / 2 : ℝ) ^ m) := by
  set c' := RootData.stopped a T with hc'
  have hcg : c'.generated := N37_3Kl.generated_stopped hg hW hT
  have hcW : Continuous c'.W := hW.comp (continuous_const.min continuous_id)
  have hc0 : c'.W 0 = 0 := by
    show a.W (min T 0) = 0
    rw [min_eq_right (zero_le : (0 : ℝ≥0) ≤ T), h0]
  have hrec : aFam x ((T : ℝ≥0∞), y) = c' := by
    unfold aFam
    rw [ENNReal.toNNReal_coe]
    exact recStage_eq hg hW h0 hV hi hT hy
  have hsc : (s : ℝ≥0∞) < c'.life := ENNReal.coe_lt_coe.2 hsT
  have hη : c'.η s = a.η s := by
    show a.η (min T s) = a.η s
    rw [min_eq_right hsT.le]
  have htip : Tendsto (c'.unzip s) (𝓝[H] 0) (𝓝 (a.η s)) := by
    rw [← hη]
    exact hcg.1.tendsto_fwdMapInv_tip hcW.continuousOn hc0 hsc
  have hnear := eventually_maps_near (a := c') (x := x) htip hd
  rw [hG (((T : ℝ≥0∞), y), s) h (by
    show ∀ᶠ m : ℕ in atTop, ∀ z ∈ halfDisk (2 * (1 / 2 : ℝ) ^ m),
      (aFam x ((T : ℝ≥0∞), y)).unzip s z + (x : ℂ) ∈ closedBall c (3 * δ / 16)
    rw [hrec]
    exact hnear)]
  show (∀ᶠ m : ℕ in atTop,
    (Curve.ofRaw (PathMeasurable.raw (N62_4.futureStage (aFam x ((T : ℝ≥0∞), y)) s)),
      (aFam x ((T : ℝ≥0∞), y)).active k (back (-x) (-a') h) s) ∈ capSet k ((1 / 2 : ℝ) ^ m)) ↔ _
  rw [hrec]
  have hfg := futureStage_generated hcg hcW hc0 hsc
  have e1 : Curve.ofRaw (PathMeasurable.raw (N62_4.futureStage c' s)) = c'.liftedFuture s := by
    rw [liftedFuture_eq_path hcg hcW hc0 hs0 hsc, ← path_eq_raw (good_of_generated hfg)]
  have e2 : c'.active k (back (-x) (-a') h) s = a.active k (back (-x) (-a') h) s := by
    refine N37_3Rs.active_eq_local (b := a) (hW.comp continuous_real_toNNReal) (c := (T : ℝ))
      (NNReal.coe_lt_coe.2 hsT) (fun r hr => ?_) k _
    show a.W (min T r.toNNReal) = a.W r.toNNReal
    rw [min_eq_right (Real.toNNReal_le_iff_le_coe.2 hr.2)]
  obtain ⟨r, hr, hth⟩ := through_stopped hg hW h0 hs0 hsT hT
  have hsmall : ∀ᶠ m : ℕ in atTop, (1 / 2 : ℝ) ^ m < r :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually (gt_mem_nhds hr)
  refine eventually_congr ?_
  filter_upwards [hsmall] with m hm
  rw [e1, e2]
  simp only [capSet, mem_setOf_eq]
  rw [hth _ hm]

/-! ### The record as a function of the past -/

/-- The path read from the rational samples of a past. -/
def pathZ (Z : Past) (v : ℝ≥0) : ℂ := limUnder atTop (fun n => Z.2 (dyad n v))

theorem measurable_pathZ : Measurable fun p : Past × ℝ≥0 => pathZ p.1 p.2 := by
  refine (StronglyMeasurable.limUnder (l := atTop) fun n =>
    Measurable.stronglyMeasurable ?_).measurable
  have h2 : Measurable fun p : Past × ℕ => p.1.2 ((p.2 : ℚ≥0) / 2 ^ n) :=
    measurable_from_prod_countable_left fun j => by
      show Measurable fun y : Past => y.2 ((j : ℚ≥0) / 2 ^ n)
      exact (measurable_pi_apply _).comp measurable_snd
  have h3 : Measurable fun q : Past × ℝ≥0 => ⌊q.2 * 2 ^ n⌋₊ :=
    Nat.measurable_floor.comp (measurable_snd.mul_const _)
  exact h2.comp (measurable_fst.prodMk h3)

/-- The second stop, read from a past: the first rational time at which the line was far, cut at
the lifetime and at `M`. -/
def tZ (q0 : ℚ≥0) (c : ℂ) (r : ℝ) (M : ℝ≥0) (Z : Past) : ℝ≥0∞ :=
  min (min Z.1 (⨅ u : ℚ≥0,
    if FarRat q0 c r (fun q => pathZ Z (q : ℝ≥0)) ((u : ℝ≥0) : ℝ≥0∞) ∧
        ((u : ℝ≥0) : ℝ≥0∞) < Z.1 then ((u : ℝ≥0) : ℝ≥0∞) else ⊤)) (M : ℝ≥0∞)

/-- The record of the two stops as a function of the past. -/
def lamZ (q0 : ℚ≥0) (c : ℂ) (r : ℝ) (M : ℝ≥0) (Z : Past) : Fin 2 → StopValue :=
  lineRec pathZ Prod.fst ![tipStart q0 Prod.fst, tZ q0 c r M] Z

theorem measurable_tZ (q0 : ℚ≥0) (c : ℂ) (r : ℝ) (M : ℝ≥0) : Measurable (tZ q0 c r M) := by
  refine (measurable_fst.min (Measurable.iInf fun u => ?_)).min measurable_const
  refine Measurable.ite (MeasurableSet.inter ?_ (measurableSet_lt measurable_const measurable_fst))
    measurable_const measurable_const
  exact measurableSet_farRat (fun (Z : Past) (q : ℚ≥0) => pathZ Z (q : ℝ≥0))
    (fun q => measurable_pathZ.comp (measurable_id.prodMk measurable_const)) _

theorem measurable_lamZ (q0 : ℚ≥0) (c : ℂ) (r : ℝ) (M : ℝ≥0) : Measurable (lamZ q0 c r M) := by
  have key : ∀ σ : Past → ℝ≥0∞, Measurable σ →
      Measurable fun Z : Past => (.inl (σ Z, linePast pathZ Prod.fst (σ Z) Z) : StopValue) := by
    intro σ hσ
    refine measurable_inl.comp (hσ.prodMk ?_)
    refine (Measurable.ite (measurableSet_le measurable_fst hσ) measurable_fst
      measurable_const).prodMk (measurable_pi_iff.2 fun q => ?_)
    exact measurable_pathZ.comp (measurable_id.prodMk
      (ENNReal.measurable_toNNReal.comp ((measurable_const.min hσ).min measurable_fst)))
  refine measurable_pi_iff.2 fun j => ?_
  refine key (fun Z => ![tipStart q0 Prod.fst, tZ q0 c r M] j Z) ?_
  fin_cases j
  · exact measurable_const.min measurable_fst
  · exact measurable_tZ q0 c r M

theorem farRat_congr {q0 : ℚ≥0} {c : ℂ} {r : ℝ} {p p' : ℚ≥0 → ℂ} {t : ℝ≥0∞}
    (h : ∀ q : ℚ≥0, ((q : ℝ≥0) : ℝ≥0∞) ≤ t → p q = p' q) :
    FarRat q0 c r p t ↔ FarRat q0 c r p' t :=
  and_congr_right fun _ => forall_congr' fun _ => exists_congr fun q =>
    and_congr_right fun _ => and_congr_right fun hq => by rw [h q hq]

section Sample

variable {Ω : Type} {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞} {ω : Ω}

theorem linePast_top_fst : (linePast η ζ ⊤ ω).1 = ζ ω := by
  show (if ζ ω ≤ ⊤ then ζ ω else ⊤) = ζ ω
  exact if_pos le_top

theorem pathZ_past (hc : ContinuousOn (η ω) {t | (t : ℝ≥0∞) ≤ ζ ω}) {v : ℝ≥0}
    (hv : (v : ℝ≥0∞) ≤ ζ ω) : pathZ (linePast η ζ ⊤ ω) v = η ω v := by
  have ht : Tendsto (fun n => (min ((dyad n v : ℝ≥0) : ℝ≥0∞) (ζ ω)).toNNReal) atTop
      (𝓝[{t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ ω}] v) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n => ?_⟩
    · have h1 : Tendsto (fun n => min ((dyad n v : ℝ≥0) : ℝ≥0∞) (ζ ω)) atTop
          (𝓝 (min (v : ℝ≥0∞) (ζ ω))) :=
        (ENNReal.tendsto_coe.2 (tendsto_dyad v)).min tendsto_const_nhds
      rw [min_eq_left hv] at h1
      exact (ENNReal.tendsto_toNNReal ENNReal.coe_ne_top).comp h1
    · exact ENNReal.coe_toNNReal_le_self.trans (min_le_right _ _)
  have h2 := (hc v hv).tendsto.comp ht
  refine Tendsto.limUnder_eq (h2.congr fun n => ?_)
  show η ω _ = η ω (min (min (((dyad n v : ℝ≥0)) : ℝ≥0∞) ⊤) (ζ ω)).toNNReal
  rw [min_eq_left (le_top : ((dyad n v : ℝ≥0) : ℝ≥0∞) ≤ ⊤)]

theorem linePast_past (hc : ContinuousOn (η ω) {t | (t : ℝ≥0∞) ≤ ζ ω}) (t : ℝ≥0∞) :
    linePast pathZ Prod.fst t (linePast η ζ ⊤ ω) = linePast η ζ t ω := by
  have h1 : (linePast η ζ ⊤ ω).1 = ζ ω := linePast_top_fst
  refine Prod.ext ?_ (funext fun q => ?_)
  · show (if (linePast η ζ ⊤ ω).1 ≤ t then (linePast η ζ ⊤ ω).1 else ⊤) =
      if ζ ω ≤ t then ζ ω else ⊤
    rw [h1]
  · show pathZ (linePast η ζ ⊤ ω)
        (min (min ((q : ℝ≥0) : ℝ≥0∞) t) (linePast η ζ ⊤ ω).1).toNNReal =
      η ω (min (min ((q : ℝ≥0) : ℝ≥0∞) t) (ζ ω)).toNNReal
    rw [h1]
    exact pathZ_past hc (ENNReal.coe_toNNReal_le_self.trans (min_le_right _ _))

variable {q0 : ℚ≥0} {c : ℂ} {r : ℝ} {M : ℝ≥0}

theorem tZ_past (hc : ContinuousOn (η ω) {t | (t : ℝ≥0∞) ≤ ζ ω}) :
    tZ q0 c r M (linePast η ζ ⊤ ω) = min (tipExit q0 c r η ζ ω) (M : ℝ≥0∞) := by
  have h1 : (linePast η ζ ⊤ ω).1 = ζ ω := linePast_top_fst
  unfold tZ
  rw [tipExit_eq_iInf hc, h1]
  congr 2
  refine iInf_congr fun u => if_congr (and_congr_left fun hu => farRat_congr fun q hq => ?_) rfl rfl
  exact pathZ_past hc (hq.trans hu.le)

/-- The record read from the whole past of a continuous line is the record of the two stops. -/
theorem lamZ_past (hc : ContinuousOn (η ω) {t | (t : ℝ≥0∞) ≤ ζ ω}) :
    lamZ q0 c r M (linePast η ζ ⊤ ω) =
      lineRec η ζ ![tipStart q0 ζ, fun ω => min (tipExit q0 c r η ζ ω) (M : ℝ≥0∞)] ω := by
  have hσ : ∀ j : Fin 2, ![tipStart q0 Prod.fst, tZ q0 c r M] j (linePast η ζ ⊤ ω) =
      ![tipStart q0 ζ, fun ω => min (tipExit q0 c r η ζ ω) (M : ℝ≥0∞)] j ω := by
    intro j
    fin_cases j
    · show min ((q0 : ℝ≥0) : ℝ≥0∞) (linePast η ζ ⊤ ω).1 = min ((q0 : ℝ≥0) : ℝ≥0∞) (ζ ω)
      rw [linePast_top_fst]
    · exact tZ_past hc
  funext j
  unfold lamZ lineRec
  rw [hσ j, linePast_past hc]

end Sample

end IGBlueprint.PrintedIV.BdryTip
