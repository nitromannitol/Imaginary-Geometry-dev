import IGBlueprint.Lib.N27_4FinWord
import IGBlueprint.Lib.N5_2FinD
import IGBlueprint.Lib.N7_1Flow
import IGBlueprint.Lib.N5_2FinU
import IGBlueprint.Lib.ExtWangWuLevelTriple
import IGBlueprint.Lib.N42_1FinCore

/-!
# Node 27.4: the law of the pair after the first contact

On the event that the two lines meet with both continuations alive, the field in the first-contact
chart and the two continuations form (each line separately with the field) a path of the word with
the two-sided data: exactly the pair of flow lines from one common root.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N27_4Fin

open InteractingSLE InteractingSLE.Restart LQGMetric IGBlueprint
open IGBlueprint.Lib.PathMeasurable IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N5_2Fin

attribute [local instance] IGBlueprint.Lib.PathMeasurable.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-! ### Curves of coded paths -/

/-- The code of a path with a lifetime. -/
abbrev PathCode := (Sec2.Assembly.PCode × Sec2.Assembly.PCode) × ℝ≥0∞

/-- The stage that carries a coded path (with a trivial driver). -/
def codeStage (p : PathCode) : Stage where
  W := fun _ => 0
  V := fun _ _ _ => 0
  life := p.2
  η := fun t => decPath p (min (t : ℝ≥0∞) p.2).toNNReal

theorem continuous_codeStage (p : PathCode) : Continuous (codeStage p).η := by
  have h := continuousOn_decPath p
  refine h.comp_continuous (f := fun t : ℝ≥0 => (min (t : ℝ≥0∞) p.2).toNNReal) ?_ fun t => ?_
  · refine continuous_iff_continuousAt.2 fun t => ?_
    exact (ENNReal.tendsto_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))).comp
      (ENNReal.continuous_coe.min continuous_const).continuousAt
  · show (((min (t : ℝ≥0∞) p.2).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ p.2
    rw [ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))]
    exact min_le_right _ _

theorem measurable_decPath_prod : Measurable fun q : PathCode × ℝ≥0 => decPath q.1 q.2 := by
  have hG : MeasurableSet {q : PathCode × ℝ≥0 | GoodCode q.1.1.1 q.1.2 ∧ GoodCode q.1.1.2 q.1.2} :=
    ((measurable_fst.fst.fst.prodMk measurable_fst.snd) measurableSet_goodCode).inter
      ((measurable_fst.fst.snd.prodMk measurable_fst.snd) measurableSet_goodCode)
  have hd : ∀ (g : PathCode × ℝ≥0 → Sec2.Assembly.PCode), Measurable g →
      Measurable fun q => Sec2.Assembly.dec (g q) q.2 := fun g hg =>
    Sec2.Assembly.measurable_dec.comp (hg.prodMk measurable_snd)
  unfold decPath
  refine Measurable.ite hG ?_ measurable_const
  exact (Complex.measurable_ofReal.comp (hd _ measurable_fst.fst.fst)).add
    ((Complex.measurable_ofReal.comp (hd _ measurable_fst.fst.snd)).mul_const _)

theorem measurable_codeStage : Measurable codeStage := by
  refine N42_1Fin.measurable_stage (fun p => ⟨⟨continuous_const, fun _ _ => continuous_const⟩,
    continuous_codeStage p⟩) (fun _ => measurable_const) (fun _ _ _ => measurable_const) (fun t => ?_)
    measurable_snd
  exact measurable_decPath_prod.comp (measurable_id.prodMk (ENNReal.measurable_toNNReal.comp
      (measurable_const.min measurable_snd)))

/-- A coded path that is transient when it never stops gives a good stage. -/
theorem codeStage_good {p : PathCode}
    (h : p.2 = ⊤ → Tendsto (pt ∘ decPath p) atTop (𝓝 pole)) : codeStage p ∈ good := by
  have hη := continuous_codeStage p
  have hend : Tendsto (fun t => pt ((codeStage p).η t)) atTop (𝓝 (codeStage p).endPoint) := by
    unfold Stage.endPoint
    split_ifs with hl
    · have hl' : p.2 = ⊤ := hl
      refine (h hl').congr fun t => ?_
      simp [codeStage, hl']
    · have hl' : p.2 ≠ ⊤ := hl
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop p.2.toNNReal] with t ht
      have h1 : p.2 ≤ (t : ℝ≥0∞) := by
        rw [← ENNReal.coe_toNNReal hl']
        exact_mod_cast ht
      show pt (decPath p (min ((p.2.toNNReal : ℝ≥0) : ℝ≥0∞) p.2).toNNReal) =
        pt (decPath p (min (t : ℝ≥0∞) p.2).toNNReal)
      rw [min_eq_right h1, ENNReal.coe_toNNReal hl', min_self]
  refine ⟨hη, fun m => ?_⟩
  rw [← endPt_eq hη, Metric.tendsto_atTop] at hend
  obtain ⟨N0, hN0⟩ := hend (1 / ((m : ℝ) + 1)) (by positivity)
  refine ⟨⌈(N0 : ℝ)⌉₊, fun q hq => (hN0 _ ?_).le⟩
  have hq0 : (0 : ℝ) ≤ q := le_trans (Nat.cast_nonneg _) hq
  rw [ge_iff_le, Real.le_toNNReal_iff_coe_le hq0]
  exact (Nat.le_ceil _).trans hq

/-- Completed traces of coded paths are the paths of their stages. -/
theorem path_codeStage (p : PathCode) : (codeStage p).path = completedTrace (decPath p) p.2 := by
  show Curve.ofFun (codeStage p).fromTime = Curve.ofFun _
  congr 1
  funext u
  by_cases hu : u < 1
  · simp only [Stage.fromTime, ite_eq_left hu, codeStage]
    rw [min_comm]
  · simp only [Stage.fromTime, ite_eq_right hu, Stage.endPoint, codeStage]
    by_cases hζ : p.2 = ⊤
    · simp [hζ]
    · simp only [ite_eq_right hζ, ENNReal.coe_toNNReal hζ, min_self]

/-! ### Mixtures of one law -/

theorem map_of_disintegration {Ω B T Z : Type} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace T] [MeasurableSpace Z] {P : Measure Ω} [IsFiniteMeasure P] {β : Ω → B}
    {X : Ω → T} (hβ : Measurable β) (hX : Measurable X) {K : Kernel B T} [IsMarkovKernel K]
    (hdis : P.map (fun ω => (β ω, X ω)) = P.map β ⊗ₘ K) {F G : T → Z} (hG : Measurable G)
    {D : Set T} (hD : MeasurableSet D) (hFG : ∀ t ∈ D, F t = G t) {lam : Measure Z}
    (h : ∀ᵐ c ∂P.map β, K c Dᶜ = 0 ∧ (K c).map F = lam) :
    AEMeasurable (F ∘ X) P ∧ P.map (F ∘ X) = P univ • lam := by
  have hXlaw : P.map X = (P.map β).bind K := by
    have h1 := congrArg (Measure.map Prod.snd) hdis
    rw [Measure.map_map measurable_snd (hβ.prodMk hX)] at h1
    rw [show Prod.snd ∘ (fun ω => (β ω, X ω)) = X from rfl] at h1
    rw [h1, ← Measure.snd, Measure.snd_compProd]
  have hDX : ∀ᵐ ω ∂P, X ω ∈ D := by
    have h0 : P.map X Dᶜ = 0 := by
      rw [hXlaw, Measure.bind_apply hD.compl K.aemeasurable]
      rw [lintegral_eq_zero_iff (K.measurable_coe hD.compl)]
      filter_upwards [h] with c hc
      exact hc.1
    rw [Measure.map_apply hX hD.compl] at h0
    exact h0
  have he : F ∘ X =ᵐ[P] G ∘ X := by
    filter_upwards [hDX] with ω hω
    exact hFG _ hω
  refine ⟨(hG.comp hX).aemeasurable.congr he.symm, ?_⟩
  rw [Measure.map_congr he, ← Measure.map_map hG hX, hXlaw]
  ext A hA
  rw [Measure.map_apply hG hA, Measure.bind_apply (hG hA) K.aemeasurable, Measure.smul_apply]
  have h2 : ∀ᵐ c ∂P.map β, K c (G ⁻¹' A) = lam A := by
    filter_upwards [h] with c hc
    rw [← hc.2, Measure.map_congr (g := G) ?_, Measure.map_apply hG hA]
    have : ∀ᵐ t ∂K c, t ∈ D := hc.1
    filter_upwards [this] with t ht
    exact hFG t ht
  rw [lintegral_congr_ae h2, lintegral_const, Measure.map_apply hβ MeasurableSet.univ, preimage_univ,
    smul_eq_mul, mul_comm]

/-! ### Words read at rational points -/

theorem measurable_index (y : ℝ) : Measurable fun c : BoundaryWord => c.index y := by
  refine measurable_from_prod_countable_right fun n => ?_
  have e : (fun p : (ℕ → ℝ) × (ℕ → ℝ) => BoundaryWord.index (n, p) y) =
      fun p => ∑ i ∈ Finset.range n, if p.1 i < y then 1 else 0 := by
    funext p
    rw [BoundaryWord.index, Finset.card_filter]
  rw [e]
  refine Finset.measurable_sum _ fun i _ => ?_
  exact Measurable.ite (measurableSet_lt ((measurable_pi_apply i).comp measurable_fst) measurable_const)
    measurable_const measurable_const

theorem measurable_wfn (y : ℝ) : Measurable fun c : BoundaryWord => c.fn y := by
  have h : Measurable fun q : (ℕ → ℝ) × ℕ => q.1 q.2 :=
    measurable_from_prod_countable_left fun k => measurable_pi_apply k
  exact h.comp (measurable_snd.snd.prodMk (measurable_index y))

theorem measurableSet_jump (y : ℝ) : MeasurableSet {c : BoundaryWord | y ∈ c.jumps} := by
  have e : {c : BoundaryWord | y ∈ c.jumps} = ⋃ i : ℕ, {c | i < c.1 ∧ c.2.1 i = y} := by
    ext c; simp [BoundaryWord.mem_jumps]
  rw [e]
  refine MeasurableSet.iUnion fun i => ?_
  exact (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd.fst) measurable_const)

/-- Agreement off a finite set can be read at the rational points. -/
theorem agree_iff {b : ℝ → ℝ} {J : Finset ℝ} (hb : IsPiecewiseConstantBoundaryData b J)
    (c : BoundaryWord) : (∃ E : Finset ℝ, ∀ y ∉ E, c.fn y = b y) ↔
      ∀ q : ℚ, (q : ℝ) ∈ c.jumps ∨ (q : ℝ) ∈ J ∨ c.fn q = b q := by
  constructor
  · rintro ⟨E, hE⟩ q
    by_contra! h
    obtain ⟨h1, h2, h3⟩ := h
    have e1 := c.isPiecewiseConstantBoundaryData _ h1
    have e2 := hb _ h2
    have e3 := eventually_off_finset E (q : ℝ) (Ioi (q : ℝ)) (lt_irrefl (q : ℝ))
    obtain ⟨z, hz1, hz2, hz3⟩ := ((e1.filter_mono (nhdsWithin_le_nhds (s := Ioi (q : ℝ)))).and
      ((e2.filter_mono nhdsWithin_le_nhds).and e3)).exists
    exact h3 (by rw [← hz1, ← hz2, hE z hz3])
  · intro h
    refine ⟨c.jumps ∪ J, fun y hy => ?_⟩
    simp only [Finset.mem_union, not_or] at hy
    have e1 := c.isPiecewiseConstantBoundaryData _ hy.1
    have e2 := hb _ hy.2
    have e3 : ∀ᶠ z in 𝓝 y, z ∉ c.jumps ∪ J :=
      (c.jumps ∪ J).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simpa using hy)
    have e4 : {z | c.fn z = c.fn y ∧ b z = b y ∧ z ∉ c.jumps ∪ J} ∈ 𝓝 y := e1.and (e2.and e3)
    obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open isOpen_interior
      ⟨y, mem_interior_iff_mem_nhds.2 e4⟩
    have hz : (q : ℝ) ∈ {z | c.fn z = c.fn y ∧ b z = b y ∧ z ∉ c.jumps ∪ J} := interior_subset hq
    have hz3 := hz.2.2
    simp only [Finset.mem_union, not_or] at hz3
    rcases h q with hq | hq | hq
    · exact absurd hq hz3.1
    · exact absurd hq hz3.2
    · rw [← hz.1, ← hz.2.1, hq]

theorem measurableSet_agree {b : ℝ → ℝ} {J : Finset ℝ} (hb : IsPiecewiseConstantBoundaryData b J) :
    MeasurableSet {c : BoundaryWord | ∃ E : Finset ℝ, ∀ y ∉ E, c.fn y = b y} := by
  simp only [agree_iff hb]
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun q => ?_
  exact (measurableSet_jump _).union ((MeasurableSet.const _).union
    (measurableSet_eq_fun (measurable_wfn _) measurable_const))

/-! ### The pair at the first contact -/

/-- The boundary data of the pair with a common root. -/
def commonSteps (κ θ₁ θ₂ : ℝ) : Steps :=
  ⟨twoSided (-sleLambda κ - θ₂ * QuantumZipper.chiC κ) (sleLambda κ - θ₁ * QuantumZipper.chiC κ), {0}⟩

theorem translateAddConst_zero {c : ℝ} {h h' : HField} (H : IsTranslateAddConst 0 c h h') :
    h' = shift h c := by
  refine DFunLike.ext _ _ fun φ => ?_
  rw [N25_2Pin.shift_apply h c φ]
  exact H φ φ (fun z => by simp)

section Pair

variable {κ : ℝ} {θ₁ θ₂ : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- One line of the mixture. -/
theorem pathOf_of_kernel (hκ : 0 < κ) {P : Measure Ω} [IsProbabilityMeasure P] {β : Ω → BoundaryWord}
    {T : Type} [MeasurableSpace T] {X : Ω → T} (hβ : Measurable β) (hX : Measurable X)
    {K : Kernel BoundaryWord T} [IsMarkovKernel K]
    (hdis : P.map (fun ω => (β ω, X ω)) = P.map β ⊗ₘ K)
    {F : T → HField} {C : T → PathCode} (hF : Measurable F) (hC : Measurable C) {θ : ℝ} {b : Steps}
    (h : ∀ᵐ c ∂P.map β, IsFlowLine κ b.value b.changes 0 θ (K c) F (fun t => decPath (C t)) (fun t => (C t).2)) :
    PathOf κ (b.word κ 0 θ) P (fun ω => shift (F (X ω)) (θ * chi κ))
      (fun ω => completedTrace (decPath (C (X ω))) (C (X ω)).2) := by
  have hs : Measurable fun g : HField => shift g (θ * chi κ) := by
    have he : (fun g : HField => shift g (θ * chi κ)) = fun g => Exist.flowField 0 (θ * chi κ) g := by
      funext g; exact (ExtWangWuLevel.flowField_eq_shift _ g).symm
    rw [he]
    exact Exist.measurable_flowField 0 _
  obtain ⟨h1, h2⟩ := map_of_disintegration (P := P) hβ hX hdis
    (F := fun t => (completedTrace (decPath (C t)) (C t).2, shift (F t) (θ * chi κ)))
    (G := fun t => (Curve.ofRaw (raw (codeStage (C t))), shift (F t) (θ * chi κ)))
    ((measurable_path'.comp (measurable_codeStage.comp hC)).prodMk (hs.comp hF))
    (D := {t | codeStage (C t) ∈ good}) ((measurable_codeStage.comp hC) measurableSet_good)
    (fun t ht => by rw [← path_codeStage, path_eq_raw ht]) (lam := paired κ (b.word κ 0 θ)) (by
      filter_upwards [h] with c hc
      constructor
      · have htr := ae_transient hκ (word_ordered b κ 0 θ) hc
        show ∀ᵐ t ∂K c, codeStage (C t) ∈ good
        filter_upwards [htr] with t ht
        exact codeStage_good ht
      · obtain ⟨h', hT, -, hP⟩ := flow_path (A := fun t => completedTrace (decPath (C t)) (C t).2) hκ hc
          (ae_of_all _ fun _ => rfl)
        have e : (fun t => (completedTrace (decPath (C t)) (C t).2, shift (F t) (θ * chi κ))) =
            fun t => ((completedTrace (decPath (C t)) (C t).2).map (translate (-((0 : ℝ) : ℂ))), h' t) := by
          funext t
          rw [N7_1L.map_translate_zero, translateAddConst_zero (hT t)]
        rw [e]
        exact hP.2)
  refine ⟨h1, ?_⟩
  rw [measure_univ, one_smul] at h2
  exact h2

/-- **The pair after the first contact is the pair from a common root.** -/
theorem exists_contact_pair (hκ : 0 < κ) (hκ4 : κ < 4) {b : ℝ → ℝ} {jumps : Finset ℝ} {x₁ x₂ : ℝ}
    (hb : IsPiecewiseConstantBoundaryData b jumps) (hx : x₂ < x₁) (hθ : θ₁ < θ₂ + Real.pi)
    (hl : ∀ y < x₂, b y = -sleLambda κ - θ₂ * QuantumZipper.chiC κ)
    (hr : ∀ y > x₁, b y = sleLambda κ - θ₁ * QuantumZipper.chiC κ)
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → HField} (hh : IsGFFWithBoundaryData P h b jumps)
    {η₁ η₂ : Ω → ℝ≥0 → ℂ} {ζ₁ ζ₂ : Ω → ℝ≥0∞}
    (hη₁ : IsFlowLine κ b jumps x₁ θ₁ P h η₁ ζ₁) (hη₂ : IsFlowLine κ b jumps x₂ θ₂ P h η₂ ζ₂) :
    ∃ (d : PairData Ω) (hd : d.IsMeasGood) (γ₁ γ₂ : Ω → ℝ≥0 → ℂ) (U₁ U₂ : Ω → ℝ≥0∞),
      d.ζ₁ = ζ₁ ∧ d.ζ₂ = ζ₂ ∧
      (∀ᵐ ω ∂P, ω ∈ d.G ∧ (∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ ζ₁ ω → d.η₁ ω s = η₁ ω s) ∧
        ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ₂ ω → d.η₂ ω t = η₂ ω t) ∧
      (∀ t, Measurable fun ω => γ₁ ω t) ∧ (∀ t, Measurable fun ω => γ₂ ω t) ∧
      Measurable U₁ ∧ Measurable U₂ ∧
      (∀ ω, ContinuousOn (γ₁ ω) {u | (u : ℝ≥0∞) ≤ U₁ ω}) ∧
      (∀ ω, ContinuousOn (γ₂ ω) {u | (u : ℝ≥0∞) ≤ U₂ ω}) ∧
      MeasurableSet (meetSet d) ∧
      (∀ᵐ ω ∂P, ∀ s₀ t₀ : ℝ≥0, IsFirstContact (η₁ ω) (ζ₁ ω) (η₂ ω) (ζ₂ ω) s₀ t₀ →
        (s₀ : ℝ≥0∞) < ζ₁ ω → (t₀ : ℝ≥0∞) < ζ₂ ω → ω ∈ meetSet d ∧
        IsChartClockData (d.inv ω) (η₁ ω) (ζ₁ ω) s₀ (η₂ ω) (ζ₂ ω) t₀ (γ₁ ω) (γ₂ ω) (U₁ ω) (U₂ ω)) ∧
      (P (meetSet d) ≠ 0 →
        PathOf κ ((commonSteps κ θ₁ θ₂).word κ 0 θ₁) (P[|meetSet d])
          (fun ω => shift (hd.chartField κ h ω) (θ₁ * chi κ)) (fun ω => completedTrace (γ₁ ω) (U₁ ω)) ∧
        PathOf κ ((commonSteps κ θ₁ θ₂).word κ 0 θ₂) (P[|meetSet d])
          (fun ω => shift (hd.chartField κ h ω) (θ₂ * chi κ)) (fun ω => completedTrace (γ₂ ω) (U₂ ω))) := by
  obtain ⟨d, hd, hζ₁, hζ₂, hae⟩ := exists_pairData_of_isFlowLine lemma77 hκ hκ4 hb hx hθ hh hη₁ hη₂
  obtain ⟨γ₁, γ₂, U₁, U₂, m₁, m₂, mU₁, mU₂, c₁, c₂, hcanon, hclock⟩ :=
    exists_canonClock Theorem15.aux25Statement lemma77 hκ hκ4 hb hx hθ hh hη₁ hη₂ hd hζ₁ hζ₂ hae
  have hM : MeasurableSet (meetSet d) := retSigma_le P _ (hd.measurableSet_meetSet P)
  refine ⟨d, hd, γ₁, γ₂, U₁, U₂, hζ₁, hζ₂, hae, m₁, m₂, mU₁, mU₂, c₁, c₂, hM, ?_, fun hne => ?_⟩
  · filter_upwards [ae_mem_meetSet hζ₁ hζ₂ hae, hclock] with ω h1 h2 s₀ t₀ hf hs ht
    exact ⟨h1 s₀ t₀ hf hs ht, h2 s₀ t₀ hf hs ht⟩
  obtain ⟨u₀, hu₀, -⟩ := PiecewiseConstant.existsUnique_isBoundedHarmonicExtension hb
  obtain ⟨β, E, mE, Y, K, hβ, hsort, hmean, hY, hK, hdis, hflow⟩ :=
    wordKernel κ hκ hκ4 b jumps hb x₁ x₂ θ₁ θ₂ hx hθ P h hh η₁ η₂ ζ₁ ζ₂ hη₁ hη₂ d hd hζ₁ hζ₂ hae _ rfl
      γ₁ γ₂ U₁ U₂ m₁ m₂ mU₁ mU₂ hcanon u₀ hu₀
  have hfn := ae_fn_twoSided hκ hκ4 hb hx hθ hh hη₁ hη₂ hl hr hd hζ₁ hζ₂ hae hu₀ hsort hmean
  have hβ' : Measurable β := hβ.mono (retSigma_le P) le_rfl
  have hHc : Measurable (hd.chartField κ h) := hd.measurable_chartField κ hh.1
  have hXm : Measurable fun ω => (RestartSpace.mk' (hd.chartField κ h ω) (γ₁ ω) (U₁ ω) (γ₂ ω) (U₂ ω), Y ω) :=
    (RestartSpace.measurable_mk' hHc m₁ m₂ mU₁ mU₂).prodMk hY
  have hP' : IsProbabilityMeasure (P[|meetSet d]) := ProbabilityTheory.cond_isProbabilityMeasure hne
  have hac : P[|meetSet d] ≪ P := ProbabilityTheory.cond_absolutelyContinuous
  have hdis' : (P[|meetSet d]).map (fun ω => (β ω,
      (RestartSpace.mk' (hd.chartField κ h ω) (γ₁ ω) (U₁ ω) (γ₂ ω) (U₂ ω), Y ω))) =
        (P[|meetSet d]).map β ⊗ₘ K := by
    rw [ProbabilityTheory.cond, Measure.map_smul, Measure.map_smul, hdis, Measure.compProd_smul_left]
    all_goals first | exact hβ'.aemeasurable | exact (hβ'.prodMk hXm).aemeasurable
  have hmapac : (P[|meetSet d]).map β ≪ (P.restrict (meetSet d)).map β := by
    refine Measure.AbsolutelyContinuous.map ?_ hβ'
    exact Measure.smul_absolutelyContinuous
  -- the two lines under the kernel have the two-sided data
  have hfnβ : ∀ᵐ c ∂(P[|meetSet d]).map β, ∃ E : Finset ℝ, ∀ y ∉ E,
      c.fn y = (commonSteps κ θ₁ θ₂).value y := by
    rw [ae_map_iff hβ'.aemeasurable (measurableSet_agree (b := (commonSteps κ θ₁ θ₂).value)
      (J := (commonSteps κ θ₁ θ₂).changes) (twoSided_valid _ _))]
    filter_upwards [hac.ae_le hfn, ProbabilityTheory.ae_cond_mem hM] with ω h1 h2
    exact h1 h2
  have hval : IsPiecewiseConstantBoundaryData (commonSteps κ θ₁ θ₂).value (commonSteps κ θ₁ θ₂).changes :=
    twoSided_valid _ _
  have hflow' : ∀ᵐ c ∂(P[|meetSet d]).map β,
      IsFlowLine κ (commonSteps κ θ₁ θ₂).value (commonSteps κ θ₁ θ₂).changes 0 θ₁ (K c)
        (fun s => s.1.field) (fun s => decPath s.1.2.1) (fun s => s.1.2.1.2) ∧
      IsFlowLine κ (commonSteps κ θ₁ θ₂).value (commonSteps κ θ₁ θ₂).changes 0 θ₂ (K c)
        (fun s => s.1.field) (fun s => decPath s.1.2.2) (fun s => s.1.2.2.2) := by
    filter_upwards [hfnβ, hmapac.ae_le hflow] with c h1 h2
    obtain ⟨E, hE⟩ := h1
    exact ⟨isFlowLine_of_off_finset hval c.isPiecewiseConstantBoundaryData hE h2.1,
      isFlowLine_of_off_finset hval c.isPiecewiseConstantBoundaryData hE h2.2⟩
  have hc₁ : ∀ ω, completedTrace (decPath (encPath (γ₁ ω) (U₁ ω))) (U₁ ω) = completedTrace (γ₁ ω) (U₁ ω) :=
    fun ω => ct_congr fun t ht => decPath_encPath (c₁ ω) ht
  have hc₂ : ∀ ω, completedTrace (decPath (encPath (γ₂ ω) (U₂ ω))) (U₂ ω) = completedTrace (γ₂ ω) (U₂ ω) :=
    fun ω => ct_congr fun t ht => decPath_encPath (c₂ ω) ht
  constructor
  · have := pathOf_of_kernel (θ := θ₁) (b := commonSteps κ θ₁ θ₂) hκ hβ' hXm hdis' (F := fun s => s.1.field) (C := fun s => s.1.2.1)
      measurable_fst.fst measurable_fst.snd.fst (hflow'.mono fun c h => h.1)
    simpa only [RestartSpace.field, RestartSpace.mk', hc₁, show ∀ ω, (encPath (γ₁ ω) (U₁ ω)).2 = U₁ ω from fun _ => rfl] using this
  · have := pathOf_of_kernel (θ := θ₂) (b := commonSteps κ θ₁ θ₂) hκ hβ' hXm hdis' (F := fun s => s.1.field) (C := fun s => s.1.2.2)
      measurable_fst.fst measurable_fst.snd.snd (hflow'.mono fun c h => h.2)
    simpa only [RestartSpace.field, RestartSpace.mk', hc₂, show ∀ ω, (encPath (γ₂ ω) (U₂ ω)).2 = U₂ ω from fun _ => rfl] using this

end Pair

end IGBlueprint.Lib.N27_4Fin
