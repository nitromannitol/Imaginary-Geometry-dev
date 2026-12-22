import IGBlueprint.Lib.N8_2CodeCont
import IGBlueprint.Lib.N8_2FlipRead
import IGBlueprint.Lib.N9_8D

/-! # 8.2: the downward reading through the folded chart code

`N8_2CodeCont.foldChart F = eval F ∘ foldS` is a continuous sphere map for every chart code
`F : C(closure half, Sph)`, and it is `F` on the closed upper half. Reading curves by it instead of
by `mapCurve F` removes every trace hypothesis from the continuity argument:

* `(F, c) ↦ c.map (foldChart F)` is jointly continuous (`continuous_foldRead`);
* the folded kernel `foldKernel L (F, z) = (L z).map (· .map (foldChart F))` is weakly continuous
  at `(F₀, z₀)` as soon as `L` is weakly continuous at `z₀` (`continuousAt_foldKernel`), for any
  laws `L z`;
* the folded reading of the turned pass `foldRead k code (r, y)` is measurable, has the folded
  kernel for every record, and is a.s. the actual downward arc as soon as the code agrees with
  `downChart` on the closed upper half (7.3 puts the turned pass there; no continuity of
  `downChart` is needed). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2FoldRead

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N8_2Prox IGBlueprint.Lib.N8_2Down
  IGBlueprint.Lib.N8_2Split IGBlueprint.Lib.N8_2Factor IGBlueprint.Lib.N8_2CodeCont

/-- Sphere maps that agree on a set containing the trace read the curve alike. -/
theorem map_congr_trace {c : Curve} {f g : SphereMap} {A : Set Sph} (hc : c.trace ⊆ A)
    (h : EqOn f g A) : c.map f = c.map g := by
  show Curve.ofFun (f ∘ c.run) = Curve.ofFun (g ∘ c.run)
  congr 1
  funext t
  exact h (hc (N9_8.run_mem_trace c t))

/-- The folded chart of a code is the code on the closed upper half. -/
theorem eqOn_foldChart {F : C(N42_1ChartRead.K, Sph)} {f : SphereMap}
    (he : ∀ z : N42_1ChartRead.K, F z = f z) : EqOn f (foldChart F) (closure half) := by
  intro z hz
  have h1 : N6_3Inv.foldS z = z := foldS_eqOn hz
  show f z = N42_1ChartRead.eval F (N6_3Inv.foldS z)
  rw [h1]
  have h2 : N42_1ChartRead.eval F z = F ⟨z, hz⟩ := dif_pos hz
  rw [h2]
  exact (he ⟨z, hz⟩).symm

/-- The folded reading of the turned pass. -/
def foldRead (k : ℝ) (code : UpData → C(N42_1ChartRead.K, Sph)) (p : UpData × HField) : Curve :=
  (flipArc k p.1.2.2.1 p.1.2.2.2 p.2).map (foldChart (code p.1))

/-- The folded kernel of a wall-coded law. -/
def foldKernel {Z : Type*} (L : Z → Measure Curve) (p : C(N42_1ChartRead.K, Sph) × Z) :
    Measure Curve :=
  (L p.2).map fun c : Curve => c.map (foldChart p.1)

theorem isProbabilityMeasure_foldKernel {Z : Type*} {L : Z → Measure Curve}
    (hL : ∀ z, IsProbabilityMeasure (L z)) (p : C(N42_1ChartRead.K, Sph) × Z) :
    IsProbabilityMeasure (foldKernel L p) := by
  haveI := hL p.2
  unfold foldKernel
  exact inferInstance

/-- **The folded reading is a.s. the actual downward arc** (7.3: the turned pass is good, hence in
the closed upper half, where the folded code is `downChart`). -/
theorem downArc_eq_foldRead (h73 : N8_2Half.N73) {k : ℝ} (hk : ordinary k) {u : Wall}
    (hu : u.valid) {code : UpData → C(N42_1ChartRead.K, Sph)}
    (hagree : ∀ᵐ h ∂(passWord k .left u).field k,
      ∀ z : N42_1ChartRead.K, code (upData k u h) z = downChart (upData k u h) z) :
    ∀ᵐ h ∂(passWord k .left u).field k,
      (bothPasses k .left u h).2 = foldRead k code (upData k u h, (upPass k .left u h).noise) := by
  have hgood := (h73 k .left u hk hu).2.2.1
  filter_upwards [hgood, hagree] with h hg he
  have htr : (flipArc k (upData k u h).2.2.1 (upData k u h).2.2.2
      (upPass k .left u h).noise).trace ⊆ closure half :=
    N8_2Half.arc_inHalf hg.2.1
  show downRead k (upData k u h) (upPass k .left u h).noise = _
  rw [downRead_eq]
  exact map_congr_trace htr (eqOn_foldChart he)

/-! ### A general measurable code of the turned-pass arc -/

/-- The folded reading through an arc code `Ψ` of the turned pass (in place of `flipArc`). -/
def foldReadOf (Ψ : (Side × Wall) × HField → Curve) (code : UpData → C(N42_1ChartRead.K, Sph))
    (p : UpData × HField) : Curve :=
  (Ψ ((p.1.2.2.1, p.1.2.2.2), p.2)).map (foldChart (code p.1))

/-- **The folded code reading is a.s. the actual downward arc**, when the arc code agrees a.s. with
the turned pass of the actual upward pass. -/
theorem downArc_eq_foldReadOf (h73 : N8_2Half.N73) {k : ℝ} (hk : ordinary k) {u : Wall}
    (hu : u.valid) {Ψ : (Side × Wall) × HField → Curve} {code : UpData → C(N42_1ChartRead.K, Sph)}
    (hΨ : ∀ᵐ h ∂(passWord k .left u).field k,
      Ψ (((upPass k .left u h).side, (upPass k .left u h).remaining), (upPass k .left u h).noise) =
        flipArc k (upPass k .left u h).side (upPass k .left u h).remaining
          (upPass k .left u h).noise)
    (hagree : ∀ᵐ h ∂(passWord k .left u).field k,
      ∀ z : N42_1ChartRead.K, code (upData k u h) z = downChart (upData k u h) z) :
    ∀ᵐ h ∂(passWord k .left u).field k,
      (bothPasses k .left u h).2 =
        foldReadOf Ψ code (upData k u h, (upPass k .left u h).noise) := by
  filter_upwards [downArc_eq_foldRead h73 hk hu hagree, hΨ] with h h1 h2
  exact h1.trans
    (congrArg (fun c : Curve => c.map (foldChart (code (upData k u h)))) h2.symm)

section Code

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local instance : CompactSpace N42_1ChartRead.K :=
  isCompact_iff_compactSpace.1 isClosed_closure.isCompact

theorem sdist_foldChart_le (F G : C(N42_1ChartRead.K, Sph)) (z : Sph) :
    sdist (foldChart F z) (foldChart G z) ≤ Real.pi / 2 * dist F G := by
  have hz := N6_3Inv.foldS_mem z
  have e1 : foldChart F z = F ⟨N6_3Inv.foldS z, hz⟩ := dif_pos hz
  have e2 : foldChart G z = G ⟨N6_3Inv.foldS z, hz⟩ := dif_pos hz
  rw [e1, e2]
  exact (CurveBorel.sdist_le_dist _ _).trans
    (mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist _)
      (by positivity : (0 : ℝ) ≤ Real.pi / 2))

/-- Close codes read every curve closely through their folded charts. -/
theorem dist_map_foldChart_le (c : Curve) (F G : C(N42_1ChartRead.K, Sph)) :
    dist (c.map (foldChart F)) (c.map (foldChart G)) ≤ Real.pi / 2 * dist F G :=
  N8_2DownArc.dist_map_map_le isCompact_univ (subset_univ _)
    (continuous_foldChart F).continuousOn (continuous_foldChart G).continuousOn
    fun z _ => sdist_foldChart_le F G z

/-- **The folded reading is jointly continuous** in the code and the curve. -/
theorem continuous_foldRead :
    Continuous fun p : C(N42_1ChartRead.K, Sph) × Curve => p.2.map (foldChart p.1) := by
  refine Metric.continuous_iff.2 fun b ε hε => ?_
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuous_iff.1
    (N17_2Chart.continuous_mapCurve (continuous_foldChart b.1)) b.2 (ε / 2) (by linarith)
  refine ⟨min δ₁ (ε / 4), lt_min hδ₁ (by linarith), fun a ha => ?_⟩
  have hd1 : dist a.1 b.1 ≤ dist a b := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hd2 : dist a.2 b.2 ≤ dist a b := by rw [Prod.dist_eq]; exact le_max_right _ _
  have ha1 : dist a.1 b.1 < ε / 4 := lt_of_le_of_lt hd1 (lt_of_lt_of_le ha (min_le_right _ _))
  have ha2 : dist a.2 b.2 < δ₁ := lt_of_le_of_lt hd2 (lt_of_lt_of_le ha (min_le_left _ _))
  have hpi : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
  have e1 := dist_map_foldChart_le a.2 a.1 b.1
  have e2 : dist (a.2.map (foldChart b.1)) (b.2.map (foldChart b.1)) < ε / 2 := h₁ a.2 ha2
  have e3 : Real.pi / 2 * dist a.1 b.1 ≤ 2 * dist a.1 b.1 :=
    mul_le_mul_of_nonneg_right hpi dist_nonneg
  calc dist (a.2.map (foldChart a.1)) (b.2.map (foldChart b.1))
      ≤ dist (a.2.map (foldChart a.1)) (a.2.map (foldChart b.1)) +
        dist (a.2.map (foldChart b.1)) (b.2.map (foldChart b.1)) := dist_triangle _ _ _
    _ < ε := by linarith

theorem measurable_map_foldChart (F : C(N42_1ChartRead.K, Sph)) :
    Measurable fun c : Curve => c.map (foldChart F) :=
  (N17_2Chart.continuous_mapCurve (continuous_foldChart F)).measurable

theorem measurable_foldRead {k : ℝ} {code : UpData → C(N42_1ChartRead.K, Sph)}
    (hcode : Measurable code)
    (hF : Measurable fun p : (Side × Wall) × HField => flipArc k p.1.1 p.1.2 p.2) :
    Measurable (foldRead k code) := by
  have hsw : Measurable fun p : UpData × HField => ((p.1.2.2.1, p.1.2.2.2), p.2) :=
    (measurable_fst.snd.snd.fst.prodMk measurable_fst.snd.snd.snd).prodMk measurable_snd
  have h := continuous_foldRead.measurable.comp ((hcode.comp measurable_fst).prodMk (hF.comp hsw))
  exact h

/-- **The kernel of the folded reading is the folded kernel**, for every record. -/
theorem readKernel_foldRead {k : ℝ} {Z : Type*} {code : UpData → C(N42_1ChartRead.K, Sph)}
    {ω : Side × Wall → Z} {L : Z → Measure Curve}
    (hF : Measurable fun p : (Side × Wall) × HField => flipArc k p.1.1 p.1.2 p.2)
    (hL : ∀ s w, flipLaw k s w = L (ω (s, w))) (r : UpData) :
    readKernel k (foldRead k code) r = foldKernel L (codeOf code ω r) := by
  have hFr := N8_2FlipRead.measurable_flipArc_of hF r.2.2.1 r.2.2.2
  show ((passWord k r.2.2.1 r.2.2.2).field k).map
      ((fun c : Curve => c.map (foldChart (code r))) ∘ flipArc k r.2.2.1 r.2.2.2) =
    (L (ω (r.2.2.1, r.2.2.2))).map fun c : Curve => c.map (foldChart (code r))
  rw [← hL]
  exact (Measure.map_map (measurable_map_foldChart (code r)) hFr).symm

theorem measurable_foldReadOf {Ψ : (Side × Wall) × HField → Curve}
    {code : UpData → C(N42_1ChartRead.K, Sph)} (hcode : Measurable code) (hΨ : Measurable Ψ) :
    Measurable (foldReadOf Ψ code) := by
  have hsw : Measurable fun p : UpData × HField => ((p.1.2.2.1, p.1.2.2.2), p.2) :=
    (measurable_fst.snd.snd.fst.prodMk measurable_fst.snd.snd.snd).prodMk measurable_snd
  have h := continuous_foldRead.measurable.comp ((hcode.comp measurable_fst).prodMk (hΨ.comp hsw))
  exact h

/-- **The kernel of the folded code reading is the folded kernel**, for every record, when the
law of the arc code is wall-coded. -/
theorem readKernel_foldReadOf {k : ℝ} {Z : Type*} {Ψ : (Side × Wall) × HField → Curve}
    {code : UpData → C(N42_1ChartRead.K, Sph)} {ω : Side × Wall → Z} {L : Z → Measure Curve}
    (hΨ : Measurable Ψ)
    (hL : ∀ s w, ((passWord k s w).field k).map (fun y => Ψ ((s, w), y)) = L (ω (s, w)))
    (r : UpData) :
    readKernel k (foldReadOf Ψ code) r = foldKernel L (codeOf code ω r) := by
  have hΨr : Measurable fun y : HField => Ψ ((r.2.2.1, r.2.2.2), y) :=
    Measurable.comp (g := Ψ) (f := fun y : HField => ((r.2.2.1, r.2.2.2), y)) hΨ
      (measurable_const.prodMk measurable_id)
  show ((passWord k r.2.2.1 r.2.2.2).field k).map
      ((fun c : Curve => c.map (foldChart (code r))) ∘ fun y => Ψ ((r.2.2.1, r.2.2.2), y)) =
    (L (ω (r.2.2.1, r.2.2.2))).map fun c : Curve => c.map (foldChart (code r))
  rw [← hL]
  exact (Measure.map_map (measurable_map_foldChart (code r)) hΨr).symm

variable {Z : Type} [TopologicalSpace Z] {L : Z → Measure Curve}

/-- **Continuity in the wall code** of the folded kernel: no trace hypothesis. -/
theorem continuousAt_foldKernel_snd (hL : ∀ z, IsProbabilityMeasure (L z))
    (F₀ : C(N42_1ChartRead.K, Sph)) {z₀ : Z} (hz : ContinuousAt (N8_2DownCont.toPM L hL) z₀) :
    ContinuousAt (fun z => N8_2DownCont.toPM (foldKernel L)
      (isProbabilityMeasure_foldKernel hL) (F₀, z)) z₀ := by
  have heq : (fun z => N8_2DownCont.toPM (foldKernel L) (isProbabilityMeasure_foldKernel hL)
      (F₀, z)) =
      (fun ν : ProbabilityMeasure Curve => ν.map fun c : Curve => c.map (foldChart F₀)) ∘
        N8_2DownCont.toPM L hL := rfl
  rw [heq]
  exact (ProbabilityMeasure.continuous_map
    (N17_2Chart.continuous_mapCurve (continuous_foldChart F₀))).continuousAt.comp hz

/-- **Uniform closeness in the chart code** of the folded kernel, for arbitrary laws. -/
theorem dist_foldKernel_fst_le (hL : ∀ z, IsProbabilityMeasure (L z))
    {F G : C(N42_1ChartRead.K, Sph)} {δ : ℝ} (hFG : dist F G < δ) (z : Z) :
    dist (LevyProkhorov.ofMeasure (N8_2DownCont.toPM (foldKernel L)
        (isProbabilityMeasure_foldKernel hL) (F, z)))
      (LevyProkhorov.ofMeasure (N8_2DownCont.toPM (foldKernel L)
        (isProbabilityMeasure_foldKernel hL) (G, z))) ≤ 2 * δ := by
  have hδ : 0 < δ := lt_of_le_of_lt dist_nonneg hFG
  have hpi : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
  have hr : ∀ (c : Curve) (A B : C(N42_1ChartRead.K, Sph)), dist A B < δ →
      dist (c.map (foldChart A)) (c.map (foldChart B)) < 2 * δ := fun c A B hAB =>
    calc dist (c.map (foldChart A)) (c.map (foldChart B)) ≤ Real.pi / 2 * dist A B :=
          dist_map_foldChart_le c A B
      _ ≤ 2 * dist A B := mul_le_mul_of_nonneg_right hpi dist_nonneg
      _ < 2 * δ := by linarith
  have hnear : ∀ A B : C(N42_1ChartRead.K, Sph), dist A B < δ →
      Near (2 * δ) 0 ((L z).map fun c : Curve => c.map (foldChart A))
        ((L z).map fun c : Curve => c.map (foldChart B)) := by
    intro A B hAB
    have h0 : (L z) {c : Curve | 2 * δ ≤ dist (c.map (foldChart A)) (c.map (foldChart B))} = 0 :=
      measure_mono_null (fun c hc => (not_le.2 (hr c A B hAB) hc).elim) measure_empty
    exact near_mono le_rfl (le_of_eq h0)
      (N8_2DownArc.near_map_self (L z) (measurable_map_foldChart A).aemeasurable
        (measurable_map_foldChart B).aemeasurable (2 * δ))
  have hle := levyProkhorovEDist_le_of_near (by linarith) (hnear F G hFG)
    (hnear G F (by rwa [dist_comm]))
  rw [LevyProkhorov.dist_probabilityMeasure_def]
  show (levyProkhorovEDist ((L z).map fun c : Curve => c.map (foldChart F))
    ((L z).map fun c : Curve => c.map (foldChart G))).toReal ≤ 2 * δ
  exact ENNReal.toReal_le_of_le_ofReal (by linarith) hle

/-- **Joint weak continuity of the folded kernel** at `(F₀, z₀)`, from weak continuity of the
wall-coded law at `z₀` alone. -/
theorem continuousAt_foldKernel (hL : ∀ z, IsProbabilityMeasure (L z))
    (F₀ : C(N42_1ChartRead.K, Sph)) {z₀ : Z} (hz : ContinuousAt (N8_2DownCont.toPM L hL) z₀) :
    ContinuousAt (N8_2DownCont.toPM (foldKernel L) (isProbabilityMeasure_foldKernel hL))
      (F₀, z₀) := by
  set P := N8_2DownCont.toPM (foldKernel L) (isProbabilityMeasure_foldKernel hL) with hPdef
  set e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := Curve) with hedef
  refine (e.comp_continuousAt_iff P (F₀, z₀)).1 ?_
  have hsnd : ContinuousAt (fun z => e (P (F₀, z))) z₀ :=
    e.continuous.continuousAt.comp (continuousAt_foldKernel_snd hL F₀ hz)
  unfold ContinuousAt
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hA : ∀ᶠ x : C(N42_1ChartRead.K, Sph) × Z in 𝓝 (F₀, z₀), dist x.1 F₀ < ε / 4 :=
    (continuous_fst.tendsto (F₀, z₀)).eventually (p := fun F => dist F F₀ < ε / 4)
      (Metric.ball_mem_nhds F₀ (by linarith))
  have hB : ∀ᶠ x : C(N42_1ChartRead.K, Sph) × Z in 𝓝 (F₀, z₀),
      dist (e (P (F₀, x.2))) (e (P (F₀, z₀))) < ε / 2 :=
    (continuous_snd.tendsto (F₀, z₀)).eventually
      (p := fun z => dist (e (P (F₀, z))) (e (P (F₀, z₀))) < ε / 2)
      (Metric.tendsto_nhds.1 hsnd _ (by linarith))
  filter_upwards [hA, hB] with x hx1 hx2
  have h1 : dist (e (P x)) (e (P (F₀, x.2))) ≤ 2 * (ε / 4) :=
    dist_foldKernel_fst_le hL hx1 x.2
  calc dist ((e ∘ P) x) (e (P (F₀, z₀)))
      ≤ dist (e (P x)) (e (P (F₀, x.2))) + dist (e (P (F₀, x.2))) (e (P (F₀, z₀))) :=
        dist_triangle _ _ _
    _ < ε := by linarith

/-- The continuity set in product form. -/
theorem continuousAt_foldKernel_on (hL : ∀ z, IsProbabilityMeasure (L z)) {Cz : Set Z}
    (hCz : ∀ z ∈ Cz, ContinuousAt (N8_2DownCont.toPM L hL) z) :
    ∀ y ∈ (univ : Set C(N42_1ChartRead.K, Sph)) ×ˢ Cz,
      ContinuousAt (N8_2DownCont.toPM (foldKernel L) (isProbabilityMeasure_foldKernel hL)) y := by
  rintro ⟨F, z⟩ ⟨-, hz⟩
  exact continuousAt_foldKernel hL F (hCz z hz)

end Code

end IGBlueprint.Lib.N8_2FoldRead
