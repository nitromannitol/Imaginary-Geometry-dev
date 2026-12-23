import IGBlueprint.Lib.N80_5FinGrwVer
import IGBlueprint.Lib.N79_1PosStaEqv
import IGBlueprint.Lib.N79HalfDiscLine
import IGBlueprint.Lib.N79_1EdgeWord
import IGBlueprint.Lib.N79_1EdgeRead
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N1_2Mark
import IGBlueprint.Lib.N62_4ReadyCarrier
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.N43_3FinField

/-!
# Node 80.5, `EdgeBorel`: the clause of the inner edge is Borel up to null sets

The name space `IGBlueprint.QEdge` is taken over from the other group (`OP79_1_EdgeBorelRoot.lean`, lines 1643 to 2123; text and names unchanged); what stands
before it there is in `N80_5FinGrwRay` and `GaMeasurable79`. New, at the end: `lineReader`, `edgeAC`, and `edgeBorel` without hypotheses besides `p.good`.
-/

set_option autoImplicit false

namespace IGBlueprint.QEdge
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.QMeas IGBlueprint.Lib
open IGBlueprint.Lib.N79_1RingVersion

/-- PIECE: the field of the strip in a half disc of the left edge is absolutely continuous to the field with
the step data of that edge. -/
def EdgeAC (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, GoodCut p I → ∀ c ε : ℝ, 0 < ε → 2*ε < min π I.modulus →
    (I.gaussian p).map (fun h => I.edgeField p h c ε) ≪
      (I.edgeSteps p c ε).law.map (restrictField (AnnularCut.halfDisc c ε))

theorem edge_spec (p : PairParameters) (I : AnnularCut) (c ε : ℝ) :
    (I.edgeSteps p c ε).valid ∧ ∀ x ∉ (I.edgeSteps p c ε).changes, (I.edgeSteps p c ε).value x =
      EdgeWord.edgeData 0 (-lam p.q) (lam p.q-p.r) p.r c ε I.driver I.force x := by
  have hval : ∀ x, EdgeWord.edgeData 0 (-lam p.q) (lam p.q-p.r) p.r c ε I.driver I.force x =
      I.leftHeight p (max (c-2*ε) (min (c+2*ε) (-x)))+π*chi p.q/2 := fun x => by
    unfold EdgeWord.edgeData EdgeWord.stair AnnularCut.leftHeight
    dsimp only
    ring
  have hT : (0 : ℝ) < fullTurn := EdgeWord.fullTurn_pos'
  set N : ℝ → Finset ℤ := fun d => Finset.Icc ⌈(c-2*ε-d)/fullTurn⌉ ⌊(c+2*ε-d)/fullTurn⌋ with hN
  set J : Finset ℝ := (N I.driver).image (fun n : ℤ => -(I.driver+fullTurn*n)) ∪
    (N I.force).image (fun n : ℤ => -(I.force+fullTurn*n)) with hJ
  have mem : ∀ (d x : ℝ) (n : ℤ), c-2*ε ≤ -x → -x ≤ c+2*ε → -x = d+fullTurn*n → n ∈ N d := by
    intro d x n h1 h2 h
    refine Finset.mem_Icc.2 ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩
    · rw [div_le_iff₀ hT]; linarith
    · rw [le_div_iff₀ hT]; linarith
  have hv : InteractingSLE.IsPiecewiseConstantBoundaryData
      (EdgeWord.edgeData 0 (-lam p.q) (lam p.q-p.r) p.r c ε I.driver I.force) J := by
    refine EdgeWord.edgeData_valid _ _ _ _ _ _ _ _ J (fun x n h1 h2 h => ?_) (fun x n h1 h2 h => ?_)
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨n, mem _ _ _ h1 h2 h, by rw [← h, neg_neg]⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨n, mem _ _ _ h1 h2 h, by rw [← h, neg_neg]⟩)
  have h := Classical.epsilon_spec (p := fun b : Steps => b.valid ∧ ∀ x : ℝ, x ∉ b.changes →
      b.value x = I.leftHeight p (max (c-2*ε) (min (c+2*ε) (-x)))+π*chi p.q/2)
    ⟨⟨_, J⟩, hv, fun x _ => hval x⟩
  exact ⟨h.1, fun x hx => (h.2 x hx).trans (hval x).symm⟩

section CurveMap
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

theorem measurable_map_cont {Φ : Sph → Sph} (hΦ : Continuous Φ) : Measurable fun c : Curve => c.map Φ := by
  let R : RawCurve → RawCurve := fun f => ⟨fun s => Φ (f s), hΦ.comp f.continuous⟩
  have hR : Continuous R := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact hΦ.comp (continuous_eval.comp (continuous_fst.prodMk continuous_snd))
  have e : (fun c : Curve => c.map Φ) = fun c => Curve.ofRaw (R c.rep) := by
    funext c
    change Curve.ofFun (Φ ∘ c.run) = _
    unfold Curve.ofFun
    congr 1
    ext s
    rw [Lib.N1_2.ofFun_spec (hΦ.comp_continuousOn (Lib.N1_2.continuousOn_run c)) s]
    change Φ (c.run s) = Φ (c.rep s)
    rw [CurveMeas.run_rep c s.2]
  rw [e]
  exact (CurveBorel.continuous_ofRaw.comp hR).measurable.comp CurveRepMeasurable.measurable_rep

theorem measurableSet_traceIn {K : Set Sph} (hK : IsClosed K) : MeasurableSet {c : Curve | c.trace ⊆ K} :=
  (N17_2Chart.isClosed_traceIn hK).measurableSet

end CurveMap

/-- The quarter turn of the sphere. -/
def turnSph : Sph → Sph := (Homeomorph.mulLeft₀ (-Complex.I) (by simp)).onePointCongr

theorem continuous_turnSph : Continuous turnSph :=
  (Homeomorph.mulLeft₀ (-Complex.I) (by simp)).onePointCongr.continuous

theorem map_turn {u : Curve} {c : ℂ} {ε : ℝ} (hu : u.trace ⊆ pt '' Metric.closedBall c ε) :
    u.map (fun x => pt (-Complex.I*value x)) = u.map turnSph := by
  refine Lib.N1_2.ofFun_congr fun t ht => ?_
  obtain ⟨z, -, hz⟩ := hu ⟨t, ht, rfl⟩
  show pt (-Complex.I*value (u.run t)) = turnSph (u.run t)
  rw [← hz]
  rfl

theorem points_halfDisc (c ε : ℝ) :
    points (AnnularCut.halfDisc c ε) = {ζ : ℂ | 0 < ζ.im ∧ ‖ζ+c‖ < ε} :=
  IsOpen.interior_eq ((isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt (continuous_norm.comp (continuous_id.add continuous_const)) continuous_const))

/-- The code of the field of the strip in a half disc of the edge is Borel in the cut and the code. -/
theorem exists_edge_code (p : PairParameters) {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    (J : X → AnnularCut) (hF : ∀ x, StripFacts (J x)) (L : X × ℂ → Sph) (D : X × ℂ → ℂ) (T : X × ℂ → ℝ)
    (hL : Measurable L) (hD : Measurable D) (hT : Measurable T)
    (hv : ∀ x, ∀ w ∈ (J x).openStrip,
      (J x).logPoint w = L (x, w) ∧ (J x).diskLift w = D (x, w) ∧ (J x).diskTurn w = T (x, w))
    (hs : Measurable fun x => (J x).modulus) (c ε : ℝ) :
    ∃ G : X × N79_1Field.Code → N79_1Field.Code, Measurable G ∧ ∀ x (h : Fld (J x).window),
      2*ε < min π (J x).modulus →
      G (x, N79_1Field.code (J x).window h) =
        N79_1Field.code (AnnularCut.halfDisc c ε) ((J x).edgeField p h c ε) := by
  set V := AnnularCut.halfDisc c ε with hV
  set S : Set X := {x | 2*ε < min π (J x).modulus} with hS
  have hSm : MeasurableSet S := measurableSet_lt measurable_const (measurable_const.min hs)
  have : StandardBorelSpace S := hSm.standardBorel
  have hmem : ∀ x : S, ∀ ζ ∈ points V, -Complex.I*ζ ∈ (J x.1).openStrip := by
    intro x ζ hζ
    rw [hV, points_halfDisc] at hζ
    have h1 : ζ.im ≤ ‖ζ+c‖ := by
      have := Complex.abs_im_le_norm (ζ+c)
      simp only [Complex.add_im, Complex.ofReal_im, add_zero] at this
      exact (le_abs_self _).trans this
    have h2 : 2*ε < (J x.1).modulus := lt_of_lt_of_le x.2 (min_le_right _ _)
    have h3 : (-Complex.I*ζ).re = ζ.im := by simp
    show (-Complex.I*ζ).re ∈ Ioo 0 (J x.1).modulus
    rw [h3]
    have h4 := hζ.1
    have h5 := hζ.2
    exact ⟨h4, by linarith⟩
  have hd : Differentiable ℂ fun ζ : ℂ => -Complex.I*ζ := differentiable_id.const_mul _
  obtain ⟨G1, hG1, h1⟩ := N79_1PullCode.exists_pull_code (Ω := S) (V := V) (U := fun x => (J x.1).window)
    (f := fun x ζ => localCoord ((J x.1).logPoint ∘ value) (-Complex.I*ζ))
    (g := fun x ζ => -AnnularCut.γ p * ((J x.1).diskLift (-Complex.I*ζ)).im
      - chi p.q * (J x.1).diskTurn (-Complex.I*ζ) + π*chi p.q/2)
    (fun x => (hF x.1).diff.comp hd.differentiableOn (hmem x))
    (fun x ζ₁ h₁ ζ₂ h₂ he => by
      have e := (hF x.1).inj _ (hmem x ζ₁ h₁) _ (hmem x ζ₂ h₂) (by
        rw [← mul_sub, norm_mul, norm_neg, Complex.norm_I, one_mul]
        rw [hV, points_halfDisc] at h₁ h₂
        have h3 := norm_sub_le (ζ₁+c) (ζ₂+c)
        rw [show ζ₁+c-(ζ₂+c) = ζ₁-ζ₂ by ring] at h3
        have h4 : 2*ε < π := lt_of_lt_of_le x.2 (min_le_left _ _)
        have h5 := h₁.2
        have h6 := h₂.2
        linarith [Real.pi_pos]) he
      exact mul_left_cancel₀ (by simp) e)
    (fun x ζ hζ => (hF x.1).maps _ (hmem x ζ hζ))
    (fun ζ hζ => by
      have e : (fun x : S => localCoord ((J x.1).logPoint ∘ value) (-Complex.I*ζ)) =
          fun x => value (L (x.1, -Complex.I*ζ)) :=
        funext fun x => congrArg value (hv x.1 _ (hmem x ζ hζ)).1
      rw [e]
      exact N79_1Cross.measurable_value.comp (hL.comp (measurable_subtype_coe.prodMk measurable_const)))
    (fun x => by
      have hc : ContinuousOn (fun ζ : ℂ => -Complex.I*ζ) (points V) := hd.continuous.continuousOn
      exact ((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn
        ((hF x.1).lift.continuousOn.comp hc (hmem x)))).sub
        (continuousOn_const.mul ((hF x.1).turn.comp hc (hmem x)))).add continuousOn_const)
    (fun ζ hζ => by
      have e : (fun x : S => -AnnularCut.γ p * ((J x.1).diskLift (-Complex.I*ζ)).im
          - chi p.q * (J x.1).diskTurn (-Complex.I*ζ) + π*chi p.q/2) =
          fun x => -AnnularCut.γ p * (D (x.1, -Complex.I*ζ)).im
            - chi p.q * T (x.1, -Complex.I*ζ) + π*chi p.q/2 :=
        funext fun x => by rw [(hv x.1 _ (hmem x ζ hζ)).2.1, (hv x.1 _ (hmem x ζ hζ)).2.2]
      rw [e]
      have m : Measurable fun x : S => (x.1, -Complex.I*ζ) :=
        measurable_subtype_coe.prodMk measurable_const
      exact ((measurable_const.mul (Complex.measurable_im.comp (hD.comp m))).sub
        (measurable_const.mul (hT.comp m))).add measurable_const)
  set G : X × N79_1Field.Code → N79_1Field.Code := fun q =>
    if hq : q ∈ Prod.fst ⁻¹' S then G1 (⟨q.1, hq⟩, q.2) else fun _ => 0 with hG
  have hGm : Measurable G := by
    refine Measurable.dite (s := Prod.fst ⁻¹' S) (f := fun q => G1 (⟨q.1.1, q.2⟩, q.1.2))
      (g := fun _ _ => 0) ?_ measurable_const (measurable_fst hSm)
    exact hG1.comp (((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk
      (measurable_snd.comp measurable_subtype_coe))
  refine ⟨G, hGm, fun x h hx => ?_⟩
  have hxS : (x, N79_1Field.code (J x).window h) ∈ Prod.fst ⁻¹' S := hx
  simp only [hG, dif_pos hxS]
  exact h1 ⟨x, hx⟩ h

/-- For fixed indices the edge line is Borel in the cut and the code of the field, up to null sets. -/
theorem exists_edge_line (p : PairParameters) (hp : p.good) (hLR : EdgeRead.LineReader p.q) (hAC : EdgeAC p)
    {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    (J : X → AnnularCut) (hJ : Measurable J) (hg : ∀ x, GoodCut p (J x)) (hF : ∀ x, StripFacts (J x))
    (L : X × ℂ → Sph) (D : X × ℂ → ℂ) (T : X × ℂ → ℝ)
    (hL : Measurable L) (hD : Measurable D) (hT : Measurable T)
    (hv : ∀ x, ∀ w ∈ (J x).openStrip,
      (J x).logPoint w = L (x, w) ∧ (J x).diskLift w = D (x, w) ∧ (J x).diskTurn w = T (x, w))
    (s : Bool) (c ε : ℝ) (hε : 0 < ε) (y : X → ℝ) (hy : Measurable y) :
    ∃ R : X × N79_1Field.Code → Curve, Measurable R ∧
      Measurable (fun x => ((J x).edgeSteps p c ε).word p.q (-y x) (AnnularCut.pathAngle p s)) ∧
      ∀ x, 2*ε < min π (J x).modulus → |y x - c| < ε →
        (((J x).edgeSteps p c ε).word p.q (-y x) (AnnularCut.pathAngle p s)).ready →
        ∀ᵐ h ∂(J x).gaussian p,
          R (x, N79_1Field.code (J x).window h) = (J x).edgeLine p s c ε (y x) h := by
  have hq : (0 : ℝ) < p.q := hp.1.1
  set θ := AnnularCut.pathAngle p s with hθ
  have key0 : ∀ b : X → Steps, (∀ x, (b x).valid) →
      (∀ x z, z ∉ (b x).changes → (b x).value z =
        EdgeWord.edgeData 0 (-lam p.q) (lam p.q-p.r) p.r c ε (J x).driver (J x).force z) →
      Measurable fun x => (b x).word p.q (-y x) θ := fun b h1 h2 => by
    have h := EdgeWord.measurable_edge_word (α := X) (d := fun x => (J x).driver)
      (f := fun x => (J x).force) (cut_driver.comp hJ) (cut_force.comp hJ) 0 (-lam p.q) (lam p.q-p.r)
      p.r c ε p.q θ (b := b) h1 h2
    have gen : ∀ W : X × ℝ → Word, Measurable W → Measurable fun x => W (x, y x) :=
      fun W hW => hW.comp (measurable_id.prodMk hy)
    exact gen (fun q => (b q.1).word p.q (-q.2) θ) h
  have hw : Measurable fun x => ((J x).edgeSteps p c ε).word p.q (-y x) θ :=
    key0 (fun x => (J x).edgeSteps p c ε) (fun x => (edge_spec p (J x) c ε).1)
      (fun x => (edge_spec p (J x) c ε).2)
  obtain ⟨g, hgm, hgr⟩ := EdgeRead.exists_uniform_line hq hLR c ε
  obtain ⟨G, hGm, hGv⟩ := exists_edge_code p J hF L D T hL hD hT hv (cut_modulus.comp hJ) c ε
  set key : X → Word × (ℝ × ℝ) := fun x =>
    (((J x).edgeSteps p c ε).word p.q (-y x) θ, (-y x, θ * chi p.q)) with hkey
  have hkm : Measurable key := hw.prodMk (hy.neg.prodMk measurable_const)
  refine ⟨fun q => (g (key q.1, G q)).map turnSph,
    (measurable_map_cont continuous_turnSph).comp (hgm.comp ((hkm.comp measurable_fst).prodMk hGm)),
    hw, fun x hx hyc hready => ?_⟩
  set b := (J x).edgeSteps p c ε with hb
  set V := AnnularCut.halfDisc c ε with hV
  have hbv : b.valid := (edge_spec p (J x) c ε).1
  have hxc : |-y x + c| < ε := by rwa [show -y x + c = -(y x - c) by ring, abs_neg]
  have hbprob : IsProbabilityMeasure b.law := N43_3Fin.prob_steps hbv
  have hmember : ∃ E : Fld V → Curve, (J x).EdgeVersion p s c ε (y x) E :=
    hLR b hbv (-y x) θ c ε hready hxc
  set E : Fld V → Curve := Classical.epsilon ((J x).EdgeVersion p s c ε (y x)) with hE
  have hEs : (J x).EdgeVersion p s c ε (y x) E := Classical.epsilon_spec hmember
  have hVH : V ≤ hWin := fun z hz => by
    have h : z ∈ points V := hz
    rw [hV, points_halfDisc] at h
    exact h.1
  set K : Set Sph := pt '' Metric.closedBall (-(c : ℂ)) ε with hK
  have hKc : IsClosed K := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
  have hon : ∀ᵐ u ∂b.law.map (restrictField V),
      E u = g (key x, N79_1Field.code V u) ∧ (E u).trace ⊆ K := by
    have hm : MeasurableSet {u : Fld V | E u = g (key x, N79_1Field.code V u) ∧ (E u).trace ⊆ K} := by
      refine (measurableSet_eq_fun hEs.1
        (hgm.comp (measurable_const.prodMk (N79_1Field.measurable_code V)))).inter ?_
      exact hEs.1 (measurableSet_traceIn hKc)
    refine (ae_map_iff (N2_3R.measurable_restrictField hVH).aemeasurable hm).2 ?_
    filter_upwards [hEs.2, hgr b hbv (-y x) θ hready hxc,
      EdgeRead.trace_stopped hq ⟨hq, hp.1.2.le⟩ hbv (-y x) θ c ε hready hxc] with h h1 h2 h3
    have h1' : E (restrictField V h) = (b.line p.q (-y x) θ h).through (EdgeRead.rim c ε) := h1
    exact ⟨h1'.trans h2.symm, by rw [h1']; exact h3⟩
  have hfield : ∀ h : Fld (J x).window,
      (J x).edgeField p h c ε = N79_1Field.decode V (G (x, N79_1Field.code (J x).window h)) := fun h => by
    rw [hGv x h hx, N79_1Field.decode_code]
  have hfm : Measurable fun h : Fld (J x).window => (J x).edgeField p h c ε := by
    have h : Measurable fun h : Fld (J x).window =>
        N79_1Field.decode V (G (x, N79_1Field.code (J x).window h)) :=
      (N79_1Field.measurable_decode V).comp (hGm.comp
        (measurable_const.prodMk (N79_1Field.measurable_code (J x).window)))
    exact (funext hfield : (fun h : Fld (J x).window => (J x).edgeField p h c ε) = _) ▸ h
  have hac := (hAC (J x) (hg x) c ε hε hx).ae_le hon
  filter_upwards [ae_of_ae_map hfm.aemeasurable hac] with h hh
  show (g (key x, G (x, N79_1Field.code (J x).window h))).map turnSph =
    (E ((J x).edgeField p h c ε)).map (fun z => pt (-Complex.I*value z))
  rw [map_turn hh.2, hh.1, hGv x h hx]

/-- **The edge clause is Borel up to null sets**, from the line reader in a half disc, the absolute continuity of
the edge field and the turning of the strip map. -/
theorem edgeBorel_of (p : PairParameters) (hp : p.good) (hLR : EdgeRead.LineReader p.q) (hAC : EdgeAC p)
    (hTS : TurnSpec p) : EdgeBorel p := by
  intro μ _ hμ s
  obtain ⟨S, hSm, hSg, hSμ⟩ : ∃ S : Set AnnularCut, MeasurableSet S ∧ (∀ I ∈ S, GoodCut p I) ∧
      ∀ᵐ I ∂μ, I ∈ S := by
    refine ⟨(toMeasurable μ {I | ¬ GoodCut p I})ᶜ, (measurableSet_toMeasurable _ _).compl,
      fun I hI => not_not.1 fun h => hI (subset_toMeasurable _ _ h), ?_⟩
    rw [ae_iff]
    simp only [mem_compl_iff, not_not, setOf_mem_eq, measure_toMeasurable]
    exact ae_iff.1 hμ
  have := cut_standard
  have : StandardBorelSpace S := hSm.standardBorel
  set J : S → AnnularCut := Subtype.val with hJdef
  have hJ : Measurable J := measurable_subtype_coe
  have hg : ∀ x : S, GoodCut p (J x) := fun x => hSg x.1 x.2
  obtain ⟨hF, L, D, T, hL, hD, hT, hv⟩ := strip_maps p hTS J hJ hg
  have hmod : Measurable fun x => (J x).modulus := cut_modulus.comp hJ
  set st : S → ℝ := fun x => startHeight (J x) s with hst
  have hstm : Measurable st := by
    have e : st = fun x => if s then (J x).force else (J x).driver := rfl
    rw [e]
    cases s
    · exact cut_driver.comp hJ
    · exact cut_force.comp hJ
  -- the height of an index: the start, or a rational
  set ht : Option ℚ → S → ℝ := fun o x => o.elim (st x) (fun z => (z : ℝ)) with hht
  have htm : ∀ o, Measurable (ht o) := by
    rintro (_ | z)
    exacts [hstm, measurable_const]
  have hR : ∀ i : {i : (ℚ × ℚ) × Option ℚ // 0 < i.1.2}, ∃ R : S × N79_1Field.Code → Curve,
      Measurable R ∧ Measurable (fun x => ((J x).edgeSteps p i.1.1.1 i.1.1.2).word p.q (-ht i.1.2 x)
          (AnnularCut.pathAngle p s)) ∧
      ∀ x, 2*(i.1.1.2 : ℝ) < min π (J x).modulus → |ht i.1.2 x - i.1.1.1| < i.1.1.2 →
        (((J x).edgeSteps p i.1.1.1 i.1.1.2).word p.q (-ht i.1.2 x) (AnnularCut.pathAngle p s)).ready →
        ∀ᵐ h ∂(J x).gaussian p, R (x, N79_1Field.code (J x).window h) =
          (J x).edgeLine p s i.1.1.1 i.1.1.2 (ht i.1.2 x) h := fun i =>
    exists_edge_line p hp hLR hAC J hJ hg hF L D T hL hD hT hv s i.1.1.1 i.1.1.2
      (by exact_mod_cast i.2) (ht i.1.2) (htm i.1.2)
  choose R hRm hwm hRv using hR
  set Z := (S × N79_1Field.Code) × Curve
  set Geo : {i : (ℚ × ℚ) × Option ℚ // 0 < i.1.2} → Set Z := fun i =>
    {v | 2*(i.1.1.2 : ℝ) < min π (J v.1.1).modulus ∧ |ht i.1.2 v.1.1 - i.1.1.1| < i.1.1.2 ∧
      (((J v.1.1).edgeSteps p i.1.1.1 i.1.1.2).word p.q (-ht i.1.2 v.1.1) (AnnularCut.pathAngle p s)).ready}
    with hGeo
  have hx : Measurable fun v : Z => v.1.1 := measurable_fst.comp measurable_fst
  have hGm : ∀ i, MeasurableSet (Geo i) := by
    intro i
    refine (measurableSet_lt measurable_const (measurable_const.min (hmod.comp hx))).inter
      ((measurableSet_lt (((htm _).comp hx).sub_const _).norm measurable_const).inter ?_)
    exact (hwm i).comp hx (N62_4.measurableSet_ready_word)
  set P : {i : (ℚ × ℚ) × Option ℚ // 0 < i.1.2} → ℚ × ℚ × ℚ × ℚ → Set Z := fun i r =>
    Geo i ∩ {v | ∃ a ∈ Icc (r.1 : ℝ) r.2.1, ∃ b ∈ Icc (r.2.2.1 : ℝ) r.2.2.2,
      (v.2.part a b).subarc (R i v.1)} with hPdef
  have hPm : ∀ i r, MeasurableSet (P i r) := fun i r =>
    (hGm i).inter (N79_1Cover.measurableSet_subarc measurable_snd ((hRm i).comp measurable_fst) _ _ _ _)
  have hrun : ∀ t : ℝ, Measurable fun v : Z => v.2.run t := fun t =>
    N27_4.measurable_curve_run_uncurry.comp (measurable_const.prodMk measurable_snd)
  have : BorelSpace Sph := CurveMeas.sph_borel
  have hbase : MeasurableSet (pt '' {z : ℂ | z.re = 0}) :=
    OnePoint.isOpenEmbedding_coe.measurableEmbedding.measurableSet_image.2
      (isClosed_eq Complex.continuous_re continuous_const).measurableSet
  -- the start
  set W0 : Set Z := {v | v.2.run 0 ∈ pt '' {z : ℂ | z.re = 0} → ∃ q : {i : (ℚ × ℚ) × Option ℚ // 0 < i.1.2} × ℚ × ℚ,
    q.1.1.2 = none ∧ 0 < q.2.1 ∧ q.2.2 < 1 ∧ v ∈ P q.1 (0, 0, q.2.1, q.2.2)} with hW0
  have hW0m : MeasurableSet W0 := by
    have e : W0 = ((fun v : Z => v.2.run 0) ⁻¹' (pt '' {z : ℂ | z.re = 0}))ᶜ ∪
        ⋃ q : {i : (ℚ × ℚ) × Option ℚ // 0 < i.1.2} × ℚ × ℚ,
          ⋃ _ : q.1.1.2 = none ∧ 0 < q.2.1 ∧ q.2.2 < 1, P q.1 (0, 0, q.2.1, q.2.2) := by
      ext v
      simp only [hW0, mem_setOf_eq, mem_union, mem_compl_iff, mem_preimage, mem_iUnion, exists_prop,
        ← imp_iff_not_or, and_assoc]
    rw [e]
    exact (hrun 0 hbase).compl.union (.iUnion fun q => .iUnion fun _ => hPm _ _)
  -- the later times
  set ι := {i : (ℚ × ℚ) × Option ℚ // 0 < i.1.2} × ℚ × ℚ × ℚ × ℚ
  set Q : ι → Set Z := fun q =>
    {_v | q.1.1.2 ≠ none ∧ 0 < q.2.1 ∧ q.2.2.2.2 < 1} ∩ P q.1 q.2 with hQ
  have hQm : ∀ q, MeasurableSet (Q q) := fun q => (MeasurableSet.const _).inter (hPm _ _)
  set δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 3) with hδ
  set box : ℕ → Z → unitInterval → Sph := fun n _ u =>
    pt (Complex.I * ((((n : ℝ) + 3) * (2 * (u : ℝ) - 1) : ℝ) : ℂ)) with hbox
  set W1 : Set Z := {v | ∀ n, v ∈ (univ : Set Z) → ∀ t ∈ Icc (δ n) (1 - δ n), (∃ u, v.2.run t = box n v u) →
    ∃ q, v ∈ Q q ∧ t ∈ Ioo (q.2.2.1 : ℝ) q.2.2.2.1} with hW1
  have hW1m : MeasurableSet W1 :=
    N79_1Cover.measurableSet_cover (Z := Z) (Q := unitInterval) (ι := ι) (fun v => v.2.run)
      (fun v => N79_1Cross.continuous_run v.2) hrun box
      (fun n _ => N79_1Cover.continuous_pt'.comp (by fun_prop)) (fun n u => measurable_const)
      (fun _ => univ) (fun _ => MeasurableSet.univ) δ Q hQm (fun q => (q.2.2.1 : ℝ)) (fun q => (q.2.2.2.1 : ℝ))
  have hcover : ∀ v : Z, v ∈ W1 ↔ ∀ t ∈ Ioo (0 : ℝ) 1, v.2.run t ∈ pt '' {z : ℂ | z.re = 0} →
      ∃ q, v ∈ Q q ∧ t ∈ Ioo (q.2.2.1 : ℝ) q.2.2.2.1 := by
    intro v
    constructor
    · rintro h t ht1 ⟨w, hw0, hw⟩
      have hmin : 0 < min t (1 - t) := lt_min ht1.1 (by linarith [ht1.2])
      obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt hmin
      obtain ⟨n₂, hn₂⟩ := exists_nat_ge |w.im|
      set n := max n₁ n₂ with hn
      have hle : δ n ≤ 1 / ((n₁ : ℝ) + 1) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        have : (n₁ : ℝ) ≤ n := by exact_mod_cast le_max_left n₁ n₂
        linarith
      have hd := hle.trans hn₁.le
      have h1 : δ n ≤ t := hd.trans (min_le_left _ _)
      have h2 : δ n ≤ 1 - t := hd.trans (min_le_right _ _)
      have him : |w.im| ≤ (n : ℝ) + 3 := by
        have : (n₂ : ℝ) ≤ n := by exact_mod_cast le_max_right n₁ n₂
        linarith
      have hn3 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
      have hu : (w.im / ((n : ℝ) + 3) + 1) / 2 ∈ unitInterval := by
        have h5 : w.im / ((n : ℝ) + 3) ≤ 1 := (div_le_one hn3).2 (abs_le.1 him).2
        have h6 : -1 ≤ w.im / ((n : ℝ) + 3) := (le_div_iff₀ hn3).2 (by linarith [(abs_le.1 him).1])
        exact ⟨by linarith, by linarith⟩
      refine h n (mem_univ _) t ⟨h1, by linarith⟩ ⟨⟨_, hu⟩, ?_⟩
      have e2 : ((n:ℝ)+3)*(2*((w.im/((n:ℝ)+3)+1)/2)-1) = w.im := by
        field_simp
        ring
      rw [← hw]
      show pt w = pt (Complex.I * ((((n:ℝ)+3) * (2*((w.im/((n:ℝ)+3)+1)/2) - 1) : ℝ) : ℂ))
      rw [e2]
      refine congrArg pt (Complex.ext ?_ ?_) <;> simp [show w.re = 0 from hw0]
    · rintro h n - t ht1 ⟨u, hu⟩
      have hδ0 : 0 < δ n := by positivity
      refine h t ⟨hδ0.trans_le ht1.1, by linarith [ht1.2]⟩ ?_
      rw [hu]
      exact ⟨_, by simp, rfl⟩
  set W := W0 ∩ W1 with hW
  have hemb : MeasurableEmbedding fun q : Z => ((q.1.1.1, q.1.2), q.2) :=
    ((MeasurableEmbedding.subtype_coe hSm).prodMap MeasurableEmbedding.id).prodMap MeasurableEmbedding.id
  refine ⟨(fun q : Z => ((q.1.1.1, q.1.2), q.2)) '' W,
    hemb.measurableSet_image.2 (hW0m.inter hW1m), ?_⟩
  filter_upwards [hSμ] with I hI
  set x : S := ⟨I, hI⟩ with hxdef
  have hae : ∀ᵐ h ∂I.gaussian p, ∀ i : {i : (ℚ × ℚ) × Option ℚ // 0 < i.1.2},
      2*(i.1.1.2 : ℝ) < min π I.modulus → |ht i.1.2 x - i.1.1.1| < i.1.1.2 →
      ((I.edgeSteps p i.1.1.1 i.1.1.2).word p.q (-ht i.1.2 x) (AnnularCut.pathAngle p s)).ready →
      R i (x, N79_1Field.code I.window h) = I.edgeLine p s i.1.1.1 i.1.1.2 (ht i.1.2 x) h := by
    refine ae_all_iff.2 fun i => ?_
    by_cases h : 2*(i.1.1.2 : ℝ) < min π I.modulus ∧ |ht i.1.2 x - i.1.1.1| < i.1.1.2 ∧
        ((I.edgeSteps p i.1.1.1 i.1.1.2).word p.q (-ht i.1.2 x) (AnnularCut.pathAngle p s)).ready
    · filter_upwards [hRv i x h.1 h.2.1 h.2.2] with f hf _ _ _
      exact hf
    · exact Eventually.of_forall fun _ h1 h2 h3 => (h ⟨h1, h2, h3⟩).elim
  filter_upwards [hae] with h hh A
  set v : Z := ((x, N79_1Field.code I.window h), A) with hvdef
  rw [show ((I, N79_1Field.code I.window h), A) = (fun q : Z => ((q.1.1.1, q.1.2), q.2)) v from rfl,
    hemb.injective.mem_set_image]
  have hP : ∀ (i : {i : (ℚ × ℚ) × Option ℚ // 0 < i.1.2}) (r : ℚ × ℚ × ℚ × ℚ), v ∈ P i r ↔
      (2*(i.1.1.2 : ℝ) < min π I.modulus ∧ |ht i.1.2 x - i.1.1.1| < i.1.1.2 ∧
        ((I.edgeSteps p i.1.1.1 i.1.1.2).word p.q (-ht i.1.2 x) (AnnularCut.pathAngle p s)).ready) ∧
      ∃ a ∈ Icc (r.1 : ℝ) r.2.1, ∃ b ∈ Icc (r.2.2.1 : ℝ) r.2.2.2,
        (A.part a b).subarc (I.edgeLine p s i.1.1.1 i.1.1.2 (ht i.1.2 x) h) := by
    intro i r
    constructor
    · rintro ⟨hgeo, a, ha, b, hb, hsub⟩
      have e : R i v.1 = I.edgeLine p s i.1.1.1 i.1.1.2 (ht i.1.2 x) h := hh i hgeo.1 hgeo.2.1 hgeo.2.2
      rw [e] at hsub
      exact ⟨hgeo, a, ha, b, hb, hsub⟩
    · rintro ⟨hgeo, a, ha, b, hb, hsub⟩
      have e : R i v.1 = I.edgeLine p s i.1.1.1 i.1.1.2 (ht i.1.2 x) h := hh i hgeo.1 hgeo.2.1 hgeo.2.2
      refine ⟨hgeo, a, ha, b, hb, ?_⟩
      rw [e]
      exact hsub
  have hsplit : EdgeClause p I h s A ↔
      (A.run 0 ∈ I.base → ∃ (c ε : ℚ) (b : ℝ), 0 < ε ∧ 2*(ε : ℝ) < min π I.modulus ∧
        |st x - c| < ε ∧ ((I.edgeSteps p c ε).word p.q (-st x) (AnnularCut.pathAngle p s)).ready ∧
        0 < b ∧ b < 1 ∧ (A.part 0 b).subarc (I.edgeLine p s c ε (st x) h)) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, A.run t ∈ I.base → ∃ (c ε z : ℚ) (a b : ℝ), 0 < ε ∧
        2*(ε : ℝ) < min π I.modulus ∧ |(z : ℝ) - c| < ε ∧
        ((I.edgeSteps p c ε).word p.q (-(z : ℝ)) (AnnularCut.pathAngle p s)).ready ∧
        0 < a ∧ a < t ∧ t < b ∧ b < 1 ∧ (A.part a b).subarc (I.edgeLine p s c ε z h)) := by
    have hstx : st x = if s then I.force else I.driver := rfl
    constructor
    · intro H
      constructor
      · intro h0
        obtain ⟨c, ε, y, a, b, h1, h2, h3, h4, h5, h6, h7, h8⟩ := H 0 ⟨le_rfl, zero_lt_one⟩ h0
        rcases h4 with ⟨-, rfl, rfl⟩ | ⟨ha, ha', -⟩
        · exact ⟨c, ε, b, h1, h2, by rwa [hstx], by rwa [hstx], h6, h7, by rwa [hstx]⟩
        · exact absurd (ha.trans ha') (lt_irrefl _)
      · intro t ht1 h0
        obtain ⟨c, ε, y, a, b, h1, h2, h3, h4, h5, h6, h7, h8⟩ := H t ⟨ht1.1.le, ht1.2⟩ h0
        rcases h4 with ⟨h, -, -⟩ | ⟨ha, ha', z, rfl⟩
        · exact absurd h ht1.1.ne'
        · exact ⟨c, ε, z, a, b, h1, h2, h3, h5, ha, ha', h6, h7, h8⟩
    · rintro ⟨H0, H1⟩ t ht1 h0
      rcases eq_or_lt_of_le ht1.1 with h | h
      · subst h
        obtain ⟨c, ε, b, h1, h2, h3, h5, h6, h7, h8⟩ := H0 h0
        exact ⟨c, ε, st x, 0, b, h1, h2, h3, Or.inl ⟨rfl, rfl, hstx⟩, h5, h6, h7, h8⟩
      · obtain ⟨c, ε, z, a, b, h1, h2, h3, h5, ha, ha', h6, h7, h8⟩ := H1 t ⟨h, ht1.2⟩ h0
        exact ⟨c, ε, z, a, b, h1, h2, h3, Or.inr ⟨ha, ha', z, rfl⟩, h5, h6, h7, h8⟩
  rw [hsplit]
  refine and_congr (imp_congr Iff.rfl ?_) ?_
  · constructor
    · rintro ⟨⟨⟨⟨⟨c, ε⟩, o⟩, hε⟩, q2, q3⟩, ho, h2, h3, hPv⟩
      dsimp only at ho
      subst ho
      obtain ⟨hgeo, a, ha, b, hb, hsub⟩ := (hP _ _).1 hPv
      have ha0 : a = 0 := by
        have h1 := ha.1
        have h2 := ha.2
        push_cast at h1 h2
        exact le_antisymm h2 h1
      subst ha0
      refine ⟨c, ε, b, hε, hgeo.1, hgeo.2.1, hgeo.2.2, ?_, ?_, hsub⟩
      · exact lt_of_lt_of_le (by exact_mod_cast h2) hb.1
      · exact lt_of_le_of_lt hb.2 (by exact_mod_cast h3)
    · rintro ⟨c, ε, b, h1, h2, h3, h5, h6, h7, h8⟩
      obtain ⟨q2, hq2, hq2b⟩ := exists_rat_btwn h6
      obtain ⟨q3, hq3b, hq3⟩ := exists_rat_btwn h7
      refine ⟨⟨⟨((c, ε), none), h1⟩, q2, q3⟩, rfl, by exact_mod_cast hq2, by exact_mod_cast hq3,
        (hP _ _).2 ⟨⟨h2, h3, h5⟩, 0, by simp, b, ⟨hq2b.le, hq3b.le⟩, h8⟩⟩
  · rw [hcover v]
    refine forall₂_congr fun t ht1 => imp_congr Iff.rfl ?_
    constructor
    · rintro ⟨⟨⟨⟨⟨c, ε⟩, o⟩, hε⟩, q0, q1, q2, q3⟩, ⟨⟨ho, h0, h3⟩, hPv⟩, ht2⟩
      obtain ⟨z, rfl⟩ := Option.ne_none_iff_exists'.1 ho
      obtain ⟨hgeo, a, ha, b, hb, hsub⟩ := (hP _ _).1 hPv
      refine ⟨c, ε, z, a, b, hε, hgeo.1, hgeo.2.1, hgeo.2.2, ?_, ha.2.trans_lt ht2.1,
        ht2.2.trans_le hb.1, ?_, hsub⟩
      · exact lt_of_lt_of_le (by exact_mod_cast h0) ha.1
      · exact lt_of_le_of_lt hb.2 (by exact_mod_cast h3)
    · rintro ⟨c, ε, z, a, b, h1, h2, h3, h5, ha, hat, htb, hb, h8⟩
      obtain ⟨q0, hq0, hq0a⟩ := exists_rat_btwn ha
      obtain ⟨q1, hq1a, hq1t⟩ := exists_rat_btwn hat
      obtain ⟨q2, hq2t, hq2b⟩ := exists_rat_btwn htb
      obtain ⟨q3, hq3b, hq3⟩ := exists_rat_btwn hb
      refine ⟨⟨⟨((c, ε), some z), h1⟩, q0, q1, q2, q3⟩,
        ⟨⟨by simp, by exact_mod_cast hq0, by exact_mod_cast hq3⟩,
          (hP _ _).2 ⟨⟨h2, h3, h5⟩, a, ⟨hq0a.le, hq1a.le⟩, b, ⟨hq2b.le, hq3b.le⟩, h8⟩⟩, hq1t, hq2t⟩

end
end IGBlueprint.QEdge

namespace IGBlueprint.QMeas

open IGBlueprint IGBlueprint.Lib

theorem lineReader {k : ℝ} (hk : flowing k) : EdgeRead.LineReader k := fun _ hb x θ c ε hr hx =>
  HalfDiscLine.exists_stopped_line_reader hk hb x θ c ε hr hx

theorem edgeAC (p : PairParameters) : QEdge.EdgeAC p := fun _ hI _ _ h0 hε =>
  (N79_1PosSta.edge_equiv p hI.1 h0 hε).1

/-- **The edge clause is Borel up to null sets.** -/
theorem edgeBorel {p : PairParameters} (hp : p.good) : EdgeBorel p :=
  QEdge.edgeBorel_of p hp (lineReader hp.1) (edgeAC p) (turnSpec p)

end IGBlueprint.QMeas
