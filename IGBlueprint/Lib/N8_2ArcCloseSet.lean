import IGBlueprint.Lib.N8_2ArcCloseWall
import IGBlueprint.Lib.N14_1Region
import IGBlueprint.Lib.N17_2Moves
import IGBlueprint.Lib.N24_5I

/-! Node 8.2 cards 34 to 36: the two statements about the charts and the sets of past charts. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Arc
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Geometry (CodedCursor)
open IGBlueprint.Lib.N42_1ChartRead (K)
open IGBlueprint.Lib.N42_1RecordOperations (mapCurve compCode)

attribute [local irreducible] sdist in
theorem continuous_sdist_of {X : Type*} [TopologicalSpace X] {f g : X → Sph}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => sdist (f x) (g x) :=
  N17_2Moves.continuous_sdist.comp₂ hf hg

attribute [local irreducible] sdist in
theorem tendsto_sdist_of {X : Type*} {l : Filter X} {f g : X → Sph} {a b : Sph}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun x => sdist (f x) (g x)) l (𝓝 (sdist a b)) :=
  (N17_2Moves.continuous_sdist.tendsto (a, b)).comp (hf.prodMk_nhds hg)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

local instance : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact

/-! ## The two statements about the charts -/

/-- The chart of the pocket of a far curve is close to the identity (card 34). -/
def FarChartData (C : ℝ) : Prop := ∀ (R ξ : ℝ) (q : Curve), C ≤ R → FarCurve R ξ q →
  MapsTo (incident q 1).chart (closure half) (closure half) ∧
  (∀ z ∈ closure half, sdist ((incident q 1).chart z) z ≤ C / R) ∧
  (∀ x : ℝ, (incident q 1).chart (realPt x) ≠ pole) ∧
  (∃ h : ℝ → ℝ, StrictMonoOn h (Ici 0) ∧ ContinuousOn h (Ici 0) ∧
    (∀ x, 0 ≤ x → (incident q 1).chart (realPt x) = realPt (h x)) ∧
    ∀ x : ℝ, 0 ≤ x → x ≤ R / C → |h x - x| ≤ C * x * (1 + x) / R) ∧
  ∃ (φ : ℝ → ℝ) (r₁ : ℝ), R / C ≤ r₁ ∧ StrictMonoOn φ (Icc 0 r₁) ∧ ContinuousOn φ (Icc 0 r₁) ∧
    φ 0 = 0 ∧ φ r₁ = -ξ ∧
    (∀ x ∈ Icc 0 r₁, (incident q 1).chart (realPt (-x)) = realPt (-(φ x))) ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ R / C → |φ x - x| ≤ C * x * (1 + x) / R) ∧
    ∀ᵐ x ∂volume.restrict (Ioi r₁), ¬ ∀ᶠ y in 𝓝 x,
      (incident q 1).chart (realPt (-y)) ∈ range realPt

/-- The two charts of the finished arcs read through the chart of the past (card 35). -/
def LastChartData (w : Wall) (z : CodedCursor) : Prop := ∃ l y : ℝ, ∃ σ : ℝ → ℝ, 0 < l ∧ 0 ≤ y ∧
  N42_1ChartRead.eval z.1 (realPt y) = pt 0 ∧
  N42_1ChartRead.eval z.1 (realPt (l + y)) = realPt 1 ∧
  N42_1ChartRead.eval z.1 pole = pole ∧
  (∀ a ∈ closure half, a ≠ pole → N42_1ChartRead.eval z.1 a ≠ pole) ∧
  (∀ a ∈ closure half, N42_1ChartRead.eval z.1 a ∈ range realPt → a ∈ range realPt) ∧
  StrictMonoOn σ (Ici 0) ∧ ContinuousOn σ (Ici 0) ∧ Tendsto σ atTop atTop ∧ 0 ≤ σ 0 ∧
  (∀ t, 0 ≤ t → N42_1ChartRead.eval z.1 (realPt (-t)) = realPt (-(σ t))) ∧
  (∀ u < 0, N42_1ChartRead.eval z.1 (realPt (-u)) ∈ Side.left.physicalRay →
    |(value (N42_1ChartRead.eval z.1 (realPt (-u)))).re| ≤ σ 0) ∧
  (∀ x : K, N7_3Pocket.wallChartAt .right 1 (z.2.2.2.join (mapCurve z.1 (alongRay .left))) x =
    N42_1ChartRead.eval z.1 (affSph l y x)) ∧
  (∃ v0 : Wall, v0.valid ∧ (∀ i, v0.diff i ≠ 0) ∧ ∃ S : Finset ℝ, ∀ r, 0 < r → r ∉ S →
    open Classical in
    (if ∀ᶠ a in 𝓝 r, N42_1ChartRead.eval z.1 (realPt (-(l * a - y))) ∈ Side.left.physicalRay
      then w.val |(value (N42_1ChartRead.eval z.1 (realPt (-(l * r - y))))).re| else 0) = v0.val r) ∧
  ∀ (R ξ : ℝ) (q : Curve), 0 < R → FarCurve R ξ q → ∃ m b : ℝ, 0 < m ∧ 0 ≤ b ∧
    (incident q 1).chart (realPt b) = realPt y ∧
    (incident q 1).chart (realPt (m + b)) = realPt (l + y) ∧
    ∀ x : K, N7_3Pocket.wallChartAt .right 1 (z.2.2.2.join (mapCurve z.1 q)) x =
      N42_1ChartRead.eval z.1 ((incident q 1).chart (affSph m b x))

/-! ## Affine maps of the sphere -/

theorem affSph_realPt (a b x : ℝ) : affSph a b (realPt x) = realPt (a * x + b) := by
  unfold affSph
  rw [if_neg (show realPt x ≠ pole from OnePoint.coe_ne_infty _)]
  show pt ((a : ℂ) * (x : ℂ) + (b : ℂ)) = pt ((a * x + b : ℝ) : ℂ)
  push_cast
  rfl

theorem affSph_mem {m b : ℝ} (hm : 0 ≤ m) {z : Sph} (hz : z ∈ closure half) :
    affSph m b z ∈ closure half := by
  by_cases h : z = pole
  · rw [show affSph m b z = pole from if_pos h]
    exact h ▸ hz
  · have e : pt (value z) = z := N17_2Chart.pt_value h
    have h1 : value z ∈ QuantumZipper.Hbar := N1_1.mem_closure_half (by rw [e]; exact hz)
    rw [show affSph m b z = pt ((m : ℂ) * value z + (b : ℂ)) from if_neg h]
    refine N14_1.mem_closure_half_of_im ?_
    have h2 : 0 ≤ (value z).im := h1
    have h3 : ((m : ℂ) * value z + (b : ℂ)).im = m * (value z).im := by simp
    rw [h3]
    exact mul_nonneg hm h2

theorem continuousAt_affSph {m0 b0 : ℝ} (hm : 0 < m0) (z0 : Sph) :
    ContinuousAt (fun p : (ℝ × ℝ) × Sph => affSph p.1.1 p.1.2 p.2) ((m0, b0), z0) := by
  rcases eq_or_ne z0 pole with h0 | h0
  · subst h0
    have e0 : affSph m0 b0 pole = pole := if_pos rfl
    show Tendsto (fun p : (ℝ × ℝ) × Sph => affSph p.1.1 p.1.2 p.2) (𝓝 ((m0, b0), pole))
      (𝓝 (affSph m0 b0 pole))
    rw [e0, nhds_prod_eq]
    refine (OnePoint.hasBasis_nhds_infty.tendsto_right_iff).2 fun s hs => ?_
    obtain ⟨M, hM⟩ := hs.2.isBounded.exists_norm_le
    set M' := 2 * (|M| + |b0| + 1) / m0 with hM'
    have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (m0, b0), m0 / 2 < q.1 ∧ |q.2| < |b0| + 1 := by
      have a1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (m0, b0), m0 / 2 < q.1 :=
        continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by simp [hm]))
      have a2 : ∀ᶠ q : ℝ × ℝ in 𝓝 (m0, b0), |q.2| < |b0| + 1 :=
        (continuous_abs.comp continuous_snd).continuousAt.preimage_mem_nhds
          (Iio_mem_nhds (show |b0| < |b0| + 1 by linarith))
      exact a1.and a2
    have h2 : ((↑) '' (Metric.closedBall (0 : ℂ) M')ᶜ ∪ {(pole : Sph)} : Set Sph) ∈ 𝓝 (pole : Sph) :=
      OnePoint.hasBasis_nhds_infty.mem_of_mem
        ⟨Metric.isClosed_closedBall, isCompact_closedBall (0 : ℂ) M'⟩
    filter_upwards [prod_mem_prod h1 h2] with p hp
    obtain ⟨⟨hm1, hb1⟩, hz⟩ := hp
    rcases hz with ⟨w, hw, hwz⟩ | hz
    · have hw' : M' < ‖w‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hw
      have e : affSph p.1.1 p.1.2 p.2 = pt ((p.1.1 : ℂ) * w + (p.1.2 : ℂ)) := by
        rw [← hwz]
        exact if_neg (OnePoint.coe_ne_infty _)
      refine Or.inl ⟨(p.1.1 : ℂ) * w + (p.1.2 : ℂ), fun hmem => ?_, e.symm⟩
      have h3 := hM _ hmem
      have h4 : ‖(p.1.1 : ℂ) * w‖ - ‖(p.1.2 : ℂ)‖ ≤ ‖(p.1.1 : ℂ) * w + (p.1.2 : ℂ)‖ :=
        norm_sub_le_norm_add _ _
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by linarith : (0 : ℝ) < p.1.1)] at h4
      have h5 : m0 / 2 * M' = |M| + |b0| + 1 := by rw [hM']; field_simp
      have hM'0 : 0 ≤ M' := by rw [hM']; positivity
      have h6 : m0 / 2 * M' < p.1.1 * ‖w‖ := by
        refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hm1.le hM'0) ?_
        exact mul_lt_mul_of_pos_left hw' (by linarith)
      linarith [le_abs_self M]
    · refine Or.inr ?_
      show affSph p.1.1 p.1.2 p.2 = pole
      exact if_pos hz
  · have e : pt (value z0) = z0 := N17_2Chart.pt_value h0
    rw [← e]
    have h := (IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe).continuousAt_iff
      (g := fun p : (ℝ × ℝ) × Sph => affSph p.1.1 p.1.2 p.2) (x := ((m0, b0), value z0))
    refine h.1 ?_
    have e1 : ((fun p : (ℝ × ℝ) × Sph => affSph p.1.1 p.1.2 p.2) ∘
        Prod.map id ((↑) : ℂ → Sph)) =
        fun q : (ℝ × ℝ) × ℂ => pt ((q.1.1 : ℂ) * q.2 + (q.1.2 : ℂ)) := by
      funext q
      exact if_neg (OnePoint.coe_ne_infty _)
    rw [e1]
    refine (OnePoint.continuous_coe.comp ?_).continuousAt
    fun_prop

theorem affSph_uniform {m1 M ε : ℝ} (hm : 0 < m1) (hε : 0 < ε) : ∃ η > 0, ∀ m b m' b' : ℝ,
    ∀ z : Sph, m ∈ Icc m1 M → b ∈ Icc 0 M → m' ∈ Icc m1 M → b' ∈ Icc 0 M → |m - m'| < η →
      |b - b'| < η → sdist (affSph m b z) (affSph m' b' z) ≤ ε := by
  have hs : IsCompact ((Icc m1 M ×ˢ Icc 0 M) ×ˢ (univ : Set Sph)) :=
    (isCompact_Icc.prod isCompact_Icc).prod isCompact_univ
  have hc : ContinuousOn (fun p : (ℝ × ℝ) × Sph => affSph p.1.1 p.1.2 p.2)
      ((Icc m1 M ×ˢ Icc 0 M) ×ˢ (univ : Set Sph)) := by
    rintro ⟨⟨m, b⟩, z⟩ ⟨⟨h1, -⟩, -⟩
    exact (continuousAt_affSph (hm.trans_le h1.1) z).continuousWithinAt
  obtain ⟨η, hη, h⟩ := Metric.uniformContinuousOn_iff.1
    (hs.uniformContinuousOn_of_continuous hc) (ε / 2) (by positivity)
  refine ⟨η, hη, fun m b m' b' z h1 h2 h3 h4 h5 h6 => ?_⟩
  have hd : dist (((m, b), z) : (ℝ × ℝ) × Sph) ((m', b'), z) < η := by
    rw [Prod.dist_eq, Prod.dist_eq, dist_self]
    simp only [Real.dist_eq]
    exact max_lt (max_lt h5 h6) hη
  have h7 := h ((m, b), z) ⟨⟨h1, h2⟩, mem_univ _⟩ ((m', b'), z) ⟨⟨h3, h4⟩, mem_univ _⟩ hd
  refine (CurveBorel.sdist_le_dist _ _).trans ?_
  have h8 := Real.pi_le_four
  have h9 : dist (affSph m b z) (affSph m' b' z) < ε / 2 := h7
  have h10 : (0 : ℝ) ≤ dist (affSph m b z) (affSph m' b' z) := dist_nonneg
  nlinarith [Real.pi_pos]

/-! ## The set of past charts -/

theorem eval_realPt (F : C(K,Sph)) (x : ℝ) :
    N42_1ChartRead.eval F (realPt x) = F ⟨realPt x, N4_5J.realPt_mem_closure x⟩ := dif_pos _

theorem continuous_sdist_eval (x : ℝ) (c : Sph) :
    Continuous fun F : C(K,Sph) => sdist (N42_1ChartRead.eval F (realPt x)) c := by
  simp only [eval_realPt]
  exact continuous_sdist_of (continuous_eval_const _) continuous_const

theorem exists_uniform_sdist (F : C(K,Sph)) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ a b : K, sdist a.1 b.1 ≤ η → sdist (F a) (F b) ≤ ε := by
  obtain ⟨η, hη, h⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous F.continuous) (ε / 2) (by positivity)
  refine ⟨η / 2, by positivity, fun a b hab => ?_⟩
  have h1 : dist a b < η := by
    have := (CurveBorel.dist_le_sdist a.1 b.1).trans hab
    calc dist a b = dist a.1 b.1 := rfl
      _ < η := by linarith
  refine (CurveBorel.sdist_le_dist _ _).trans ?_
  have h2 := h h1
  have h3 := Real.pi_le_four
  have h4 : (0 : ℝ) ≤ dist (F a) (F b) := dist_nonneg
  nlinarith [Real.pi_pos]

/-- The sum of the positions of a wall. -/
def posSum (w : Wall) : ℝ := (w.steps.map Prod.fst).sum

/-- The far part of the left ray. -/
def farSet (A : ℝ) : Set Sph := closure (realPt '' Iic (-A))

theorem eq_realPt_of_mem_farSet {A : ℝ} {z : Sph} (hz : z ∈ farSet A) (h : z ≠ pole) :
    ∃ x ≤ -A, z = realPt x := by
  have e : pt (value z) = z := N17_2Chart.pt_value h
  have h1 : value z ∈ closure ((fun x : ℝ => (x : ℂ)) '' Iic (-A)) := by
    have h2 := (OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding.closure_eq_preimage_closure_image
      ((fun x : ℝ => (x : ℂ)) '' Iic (-A))
    rw [h2]
    show pt (value z) ∈ closure (((↑) : ℂ → Sph) '' ((fun x : ℝ => (x : ℂ)) '' Iic (-A)))
    rw [e, image_image]
    exact hz
  have h3 : IsClosed ((fun x : ℝ => (x : ℂ)) '' Iic (-A)) :=
    Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ isClosed_Iic
  rw [h3.closure_eq] at h1
  obtain ⟨x, hx, hxz⟩ := h1
  exact ⟨x, hx, e.symm.trans (congrArg pt hxz.symm)⟩

/-- Past charts with quantitative control at level `N`. -/
def chartSet (w : Wall) (θ : ℝ) (N : ℕ) : Set C(K,Sph) :=
  {F | (∀ x : ℝ, (N : ℝ) ≤ x →
      1 / ((N : ℝ) + 1) ≤ sdist (N42_1ChartRead.eval F (realPt x)) (pt 0) ∧
      1 / ((N : ℝ) + 1) ≤ sdist (N42_1ChartRead.eval F (realPt x)) (realPt 1)) ∧
    (∀ x y : ℝ, |x - y| ≤ 1 / ((N : ℝ) + 1) →
      1 / ((N : ℝ) + 1) ≤ sdist (N42_1ChartRead.eval F (realPt y)) (pt 0) +
        sdist (N42_1ChartRead.eval F (realPt x)) (realPt 1)) ∧
    (∀ a b : K, sdist a.1 b.1 ≤ 1 / ((N : ℝ) + 1) → sdist (F a) (F b) ≤ θ / 2) ∧
    ∀ t : ℝ, (N : ℝ) ≤ t → N42_1ChartRead.eval F (realPt (-t)) ∈ farSet (posSum w + 1)}

theorem measurableSet_chartSet (w : Wall) (θ : ℝ) (N : ℕ) : MeasurableSet (chartSet w θ N) := by
  refine IsClosed.measurableSet (IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_ ?_)))
  · simp only [setOf_forall, setOf_and]
    exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      (isClosed_le continuous_const (continuous_sdist_eval _ _)).inter
        (isClosed_le continuous_const (continuous_sdist_eval _ _))
  · simp only [setOf_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_le continuous_const ((continuous_sdist_eval _ _).add (continuous_sdist_eval _ _))
  · simp only [setOf_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_le (continuous_sdist_of (continuous_eval_const a) (continuous_eval_const b))
        continuous_const
  · simp only [setOf_forall, eval_realPt]
    exact isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_closure.preimage (continuous_eval_const _)

theorem monotone_chartSet (w : Wall) (θ : ℝ) : Monotone (chartSet w θ) := by
  intro N N' hN F ⟨h1, h2, h3, h4⟩
  have hc : (N : ℝ) ≤ N' := Nat.cast_le.2 hN
  have hd : 1 / ((N' : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  refine ⟨fun x hx => ?_, fun x y hxy => ?_, fun a b hab => h3 a b (hab.trans hd),
    fun t ht => h4 t (hc.trans ht)⟩
  · have := h1 x (hc.trans hx)
    exact ⟨hd.trans this.1, hd.trans this.2⟩
  · exact hd.trans (h2 x y (hxy.trans hd))

theorem realPt_ne_pole (x : ℝ) : realPt x ≠ pole := OnePoint.coe_ne_infty _

theorem realPt_injective' {a b : ℝ} (h : realPt a = realPt b) : a = b :=
  Complex.ofReal_injective (OnePoint.coe_injective h)

theorem tendsto_realPt_atTop : Tendsto (fun x : ℝ => realPt x) atTop (𝓝 pole) := by
  have h1 : Tendsto (fun x : ℝ => (x : ℂ)) atTop (coclosedCompact ℂ) := by
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_abs_atTop_atTop.congr fun x => ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
  exact (OnePoint.tendsto_coe_infty (X := ℂ)).comp h1

theorem exists_mem_chartSet (w : Wall) {θ : ℝ} (hθ : 0 < θ) {z : CodedCursor}
    (hz : LastChartData w z) : ∃ N, z.1 ∈ chartSet w θ N := by
  obtain ⟨l, y, σ, hl, hy, h0, h1, hpole, hfin, hreal, hσm, hσc, hσt, hσ0, hσ, -, -, -, -⟩ := hz
  set F := z.1 with hF
  have hlim : Tendsto (fun x : ℝ => N42_1ChartRead.eval F (realPt x)) atTop (𝓝 pole) := by
    have h2 : Tendsto (fun x : ℝ => (⟨realPt x, N4_5J.realPt_mem_closure x⟩ : K)) atTop
        (𝓝 ⟨pole, N1_1.pole_mem_closure_half⟩) := tendsto_subtype_rng.2 tendsto_realPt_atTop
    have h3 := (F.continuous.tendsto _).comp h2
    have e : F ⟨pole, N1_1.pole_mem_closure_half⟩ = pole :=
      (dif_pos N1_1.pole_mem_closure_half).symm.trans hpole
    rw [e] at h3
    exact h3.congr fun x => (eval_realPt F x).symm
  have hpos : ∀ c : Sph, pole ≠ c → 0 < sdist pole c := fun c hc =>
    (dist_pos.2 hc).trans_le (CurveBorel.dist_le_sdist _ _)
  have hc0 : 0 < sdist pole (pt 0) := hpos _ (OnePoint.infty_ne_coe _)
  have hc1 : 0 < sdist pole (realPt 1) := hpos _ (OnePoint.infty_ne_coe _)
  have hd : 0 < sdist (pt 0) (realPt 1) := by
    have : (pt 0 : Sph) ≠ realPt 1 := fun h =>
      zero_ne_one (realPt_injective' (show realPt 0 = realPt 1 from h))
    exact (dist_pos.2 this).trans_le (CurveBorel.dist_le_sdist _ _)
  have hev : ∀ᶠ x in atTop, sdist pole (pt 0) / 2 < sdist (N42_1ChartRead.eval F (realPt x)) (pt 0) ∧
      sdist pole (realPt 1) / 2 < sdist (N42_1ChartRead.eval F (realPt x)) (realPt 1) := by
    have t0' : Tendsto (fun x : ℝ => sdist (N42_1ChartRead.eval F (realPt x)) (pt 0)) atTop
        (𝓝 (sdist pole (pt 0))) :=
      tendsto_sdist_of hlim tendsto_const_nhds
    have t1' : Tendsto (fun x : ℝ => sdist (N42_1ChartRead.eval F (realPt x)) (realPt 1)) atTop
        (𝓝 (sdist pole (realPt 1))) :=
      tendsto_sdist_of hlim tendsto_const_nhds
    exact (t0'.eventually (Ioi_mem_nhds (half_lt_self hc0))).and
      (t1'.eventually (Ioi_mem_nhds (half_lt_self hc1)))
  obtain ⟨X, hX⟩ := eventually_atTop.1 hev
  obtain ⟨ηC, hηC, huC⟩ := exists_uniform_sdist F (half_pos hθ)
  obtain ⟨ηB, hηB, huB⟩ := exists_uniform_sdist F (show 0 < sdist (pt 0) (realPt 1) / 4 by positivity)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hσt.eventually_ge_atTop (posSum w + 1))
  set δ0 := min (min (sdist pole (pt 0) / 2) (sdist pole (realPt 1) / 2))
    (min (min ηC (ηB / 4)) (sdist (pt 0) (realPt 1) / 4)) with hδ0
  have hδ0pos : 0 < δ0 := by rw [hδ0]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (max (max X 0) (max T (1 / δ0)))
  have hNX : X ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN.le
  have hNt0 : (0 : ℝ) ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN.le
  have hNT : T ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN.le
  have hNδ : 1 / δ0 < N := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hN
  have hδ : 1 / ((N : ℝ) + 1) ≤ δ0 := by
    have h2 : 1 / δ0 < (N : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ hδ0pos] at h2
    rw [div_le_iff₀ (by positivity)]
    linarith
  have d1 : δ0 ≤ sdist pole (pt 0) / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have d2 : δ0 ≤ sdist pole (realPt 1) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have d3 : δ0 ≤ ηC := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have d4 : δ0 ≤ ηB / 4 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have d5 : δ0 ≤ sdist (pt 0) (realPt 1) / 4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨N, fun x hx => ?_, fun x x' hxx => ?_, fun a b hab => huC a b (hab.trans (hδ.trans d3)),
    fun t ht => ?_⟩
  · have h2 := hX x (hNX.trans hx)
    exact ⟨(hδ.trans d1).trans h2.1.le, (hδ.trans d2).trans h2.2.le⟩
  · by_contra hcon
    push Not at hcon
    have h2 : sdist (realPt x') (realPt x) ≤ ηB := by
      refine (N24_5.sdist_pt_le _ _).trans ?_
      rw [show ((x' : ℂ) - (x : ℂ)) = ((x' - x : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_sub_comm]
      have h3 : |x - x'| ≤ ηB / 4 := hxx.trans (hδ.trans d4)
      have h4 := Real.pi_le_four
      have h5 := abs_nonneg (x - x')
      nlinarith [Real.pi_pos]
    have h3 := huB ⟨realPt x', N4_5J.realPt_mem_closure x'⟩ ⟨realPt x, N4_5J.realPt_mem_closure x⟩ h2
    rw [← eval_realPt, ← eval_realPt] at h3
    have h4 := CurveBorel.sdist_triangle (pt 0) (N42_1ChartRead.eval F (realPt x')) (realPt 1)
    have h5 := CurveBorel.sdist_triangle (N42_1ChartRead.eval F (realPt x'))
      (N42_1ChartRead.eval F (realPt x)) (realPt 1)
    have h6 := hδ.trans d5
    linarith [CurveBorel.sdist_comm (pt 0) (N42_1ChartRead.eval F (realPt x'))]
  · rw [hσ t (hNt0.trans ht)]
    refine subset_closure ⟨-(σ t), ?_, rfl⟩
    have := hT t (hNT.trans ht)
    exact neg_le_neg this

end IGBlueprint.Lib.N8_2Arc
