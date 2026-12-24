import IGBlueprint.Lib.GaMeasurable79
import IGBlueprint.Lib.N79_1RingVersion
import IGBlueprint.Lib.N79_1PullCode
import IGBlueprint.Lib.N79_1EdgeLog
import IGBlueprint.Lib.N27_5FinLRRead
import IGBlueprint.Lib.N79_1Cover
import IGBlueprint.Lib.N27_4LocalRecMeas
import IGBlueprint.Lib.N79_1RingMarked

/-! # Taken over from `80.5/GrowRoot.lean` of the other group, part 2 (lines 718 to 1320), text and names unchanged

Part 1 of that file (up to `edgeAngle_borel`) is `Lib/GaMeasurable79.lean`, apart from `GrowNull`, see `N80_5FinGrwNul`.
`RayExists`, `TurnSpec`, `EdgeClause`, `EdgeBorel`; `strip_maps` (the strip maps of a cut are Borel in the cut), `exists_ray`,
`interior_borel` (the interior clause of `follows` is Borel), `graphBorel_of`. -/

set_option autoImplicit false
noncomputable section

/-! ## `GraphBorel`: the interior clause is proved; the left edge clause is a named piece -/

namespace IGBlueprint.QMeas

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1RingCode IGBlueprint.Lib.N79_1Disk IGBlueprint.Lib.N79_1RingVersion
open scoped ENNReal Real

attribute [local instance] IGBlueprint.Lib.CurveMeas.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-- PIECE: a measurable function of the field gives the ray up to its exit from a disc. -/
def RayExists (p : PairParameters) : Prop :=
  ∀ (c z : ℂ) (δ η ε : ℚ), ratPoint c → ratPoint z → δ < η → η < ε → 2*(ε : ℝ) < π →
    z ∈ points (win (Metric.ball c δ)) →
    ∃ F, AnnularCut.RayVersion p (win (Metric.ball c δ)) (win (Metric.ball c η)) (win (Metric.ball c ε)) z F

/-- PIECE (w2, `cut_lift`): the turning of the logarithm of a marked cut exists. -/
def TurnSpec (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, GoodCut p I → ∃ a, Lift I.openStrip I.diskLift a ∧
    Tendsto a (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 0)

/-- The last clause of `follows`. -/
def EdgeClause (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (s : Bool) (A : Curve) : Prop :=
  ∀ t ∈ Ico (0 : ℝ) 1, A.run t ∈ I.base →
    ∃ (c ε : ℚ) (y a b : ℝ), 0 < ε ∧ 2*(ε : ℝ) < min π I.modulus ∧ |y-c| < ε ∧
      ((t = 0 ∧ a = 0 ∧ y = if s then I.force else I.driver) ∨
        (0 < a ∧ a < t ∧ ∃ x : ℚ, y = x)) ∧
      ((I.edgeSteps p c ε).word p.q (-y) (AnnularCut.pathAngle p s)).ready ∧ t < b ∧ b < 1 ∧
        (A.part a b).subarc (I.edgeLine p s c ε y h)

/-- PIECE: the edge clause is Borel up to null sets. -/
def EdgeBorel (p : PairParameters) : Prop :=
  ∀ μ : Measure AnnularCut, IsFiniteMeasure μ → (∀ᵐ I ∂μ, GoodCut p I) → ∀ s : Bool,
    ∃ T : Set ((AnnularCut × N79_1Field.Code) × Curve), MeasurableSet T ∧
      ∀ᵐ I ∂μ, ∀ᵐ h ∂I.gaussian p, ∀ A,
        (((I, N79_1Field.code I.window h), A) ∈ T ↔ EdgeClause p I h s A)

/-- What the pull back needs from a marked cut, with its strip maps. -/
structure StripFacts (I : AnnularCut) : Prop where
  lift : DifferentiableOn ℂ I.diskLift I.openStrip
  turn : ContinuousOn I.diskTurn I.openStrip
  diff : DifferentiableOn ℂ (localCoord (I.logPoint ∘ value)) I.openStrip
  inj : ∀ w₁ ∈ I.openStrip, ∀ w₂ ∈ I.openStrip, ‖w₁ - w₂‖ < 2*π →
    localCoord (I.logPoint ∘ value) w₁ = localCoord (I.logPoint ∘ value) w₂ → w₁ = w₂
  maps : ∀ w ∈ I.openStrip, localCoord (I.logPoint ∘ value) w ∈ points I.window

theorem isOpen_openStrip (I : AnnularCut) : IsOpen I.openStrip :=
  isOpen_Ioo.preimage Complex.continuous_re

theorem value_pt (w : ℂ) : value (pt w) = w := rfl

theorem pt_value {x : Sph} (hx : x ≠ pole) : pt (value x) = x := by
  induction x using OnePoint.rec with
  | infty => exact absurd rfl hx
  | coe z => rfl

theorem strip_one {X : Type} (p : PairParameters) (hT : TurnSpec p) (J : X → AnnularCut) (x : X)
    (hgx : GoodCut p (J x)) : ∃ (f : Maps) (κ : Code),
      (x, f, κ) ∈ Graph (fun x => (J x).outer.paths.1) (fun x => (J x).outer.paths.2) (fun x => (J x).stub)
        (fun x => (J x).modulus) ∧ StripFacts (J x) ∧ ∀ w ∈ (J x).openStrip,
      (J x).logPoint w = f (ret (sfun κ (J x).modulus w)) ∧
      (J x).diskLift w = liftApprox (sfun κ (J x).modulus) (J x).modulus w ∧
      (J x).diskTurn w = (liftApprox (fun z =>
        derivApprox (liftApprox (sfun κ (J x).modulus) (J x).modulus) z /
          ‖derivApprox (liftApprox (sfun κ (J x).modulus) (J x).modulus) z‖) (J x).modulus w).im := by
    have hI := hgx.1
    obtain ⟨hgood, hfill, hfc, hs0, hmap, -, -, -, hfits⟩ := id hI
    obtain ⟨h1, -, h0, hDc, hre, him, -⟩ := hgood
    have hpole : pole ∈ N79_1Disk.cut (fun x => (J x).outer.paths.1) (fun x => (J x).outer.paths.2) x :=
      Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩
    obtain ⟨f, κ, hGr, -, hw, hsd, hne⟩ := N79_1RingMarked.exists_code_map (fun x => (J x).outer.paths.1)
      (fun x => (J x).outer.paths.2) (fun x => (J x).stub) (fun x => (J x).modulus) x (J x).outer.diskChart
      (J x).map hpole h0 hDc hre him hs0 (zero_mem_fill (J x) hI) hfill hfc hmap hfits.1 hfits.2.2
    refine ⟨f, κ, hGr, ?_⟩
    obtain ⟨F, hFdef⟩ : ∃ F : ℂ → ℂ, F = sfun κ (J x).modulus := ⟨_, rfl⟩
    rw [← hFdef] at hw hsd hne ⊢
    have hfits1 := hfits.1
    have hstrip : (J x).openStrip = N79_1Edge.strip (J x).modulus := rfl
    have hlog : ∀ w ∈ (J x).openStrip, (J x).diskLog w = F w := by
      intro w hw'
      exact ((hw w hw').1).symm
    have hL' : ∀ w ∈ (J x).openStrip, (J x).logPoint w = f (ret (F w)) := by
      intro w hw'
      exact (hw w hw').2
    have hF1 : Tendsto (F) (𝓝[(J x).openStrip] ((J x).modulus : ℂ)) (𝓝 1) :=
      hfits1.congr' (mem_of_superset self_mem_nhdsWithin fun w hw' => hlog w hw')
    have hlift : DifferentiableOn ℂ (J x).diskLift (J x).openStrip ∧
        (∀ w ∈ (J x).openStrip, Complex.exp ((J x).diskLift w) = (J x).diskLog w) ∧
        Tendsto (J x).diskLift (𝓝[(J x).openStrip] ((J x).modulus : ℂ)) (𝓝 0) := by
      obtain ⟨a1, a2, a3⟩ := N79_1Edge.lift_spec hs0 hsd hne hF1
      exact Classical.epsilon_spec (p := fun ζ => DifferentiableOn ℂ ζ (J x).openStrip ∧
        (∀ w ∈ (J x).openStrip, Complex.exp (ζ w) = (J x).diskLog w) ∧
        Tendsto ζ (𝓝[(J x).openStrip] ((J x).modulus : ℂ)) (𝓝 0))
        ⟨_, a1, fun w hw' => (a2 w hw').trans (hlog w hw').symm, a3⟩
    have hD' : ∀ w ∈ (J x).openStrip, (J x).diskLift w = liftApprox F (J x).modulus w := fun w hw' =>
      (liftApprox_eq hs0 hne hlift.1.continuousOn (fun v hv => (hlift.2.1 v hv).trans (hlog v hv))
        hlift.2.2 hw').symm
    have hturn : Lift (J x).openStrip (J x).diskLift (J x).diskTurn ∧
        Tendsto (J x).diskTurn (𝓝[(J x).openStrip] ((J x).modulus : ℂ)) (𝓝 0) :=
      Classical.epsilon_spec (p := fun a => Lift (J x).openStrip (J x).diskLift a ∧
        Tendsto a (𝓝[(J x).openStrip] ((J x).modulus : ℂ)) (𝓝 0)) (hT (J x) hgx)
    obtain ⟨D, hDdef⟩ : ∃ D : ℂ → ℂ, D = liftApprox F (J x).modulus := ⟨_, rfl⟩
    rw [← hDdef] at hD' ⊢
    obtain ⟨G, hGdef⟩ : ∃ G : ℂ → ℂ, G = derivApprox D := ⟨_, rfl⟩
    rw [← hGdef]
    have hG' : ∀ w ∈ (J x).openStrip, G w = deriv (J x).diskLift w := by
      intro w hw'
      have he : (J x).diskLift =ᶠ[𝓝 w] D :=
        Filter.eventuallyEq_of_mem ((isOpen_openStrip _).mem_nhds hw') hD'
      have hd : DifferentiableAt ℂ (J x).diskLift w :=
        hlift.1.differentiableAt ((isOpen_openStrip _).mem_nhds hw')
      rw [hGdef, derivApprox_eq (hd.congr_of_eventuallyEq he.symm), he.deriv_eq]
    have hT' : ∀ w ∈ (J x).openStrip, (J x).diskTurn w =
        (liftApprox (fun z => G z / ‖G z‖) (J x).modulus w).im := by
      intro w hw'
      have hg0 : ∀ v ∈ (J x).openStrip, G v ≠ 0 := fun v hv => by
        rw [hG' v hv]; exact (hturn.1.2 v hv).1
      refine arg_eq hs0 hg0 hturn.1.1 (fun v hv => ?_) hturn.2 hw'
      rw [hG' v hv]
      exact (hturn.1.2 v hv).2
    have hmapsTo : ∀ w ∈ (J x).openStrip, pt (Complex.exp (w - (J x).modulus)) ∈
        pt '' AnnularCut.ring (J x).modulus := by
      intro w hw'
      have h1 : ‖Complex.exp (w - (J x).modulus)‖ = Real.exp (w.re - (J x).modulus) := by
        rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
      refine ⟨_, ⟨?_, ?_⟩, rfl⟩
      · rw [h1]
        exact Real.exp_lt_exp.2 (by linarith [hw'.1])
      · rw [h1]
        exact Real.exp_lt_one_iff.2 (by linarith [hw'.2])
    have hpr : pole ∉ (J x).region := fun h =>
      connectedComponentIn_subset _ _ h.1 (Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩)
    have hreg : ∀ w ∈ (J x).openStrip, (J x).logPoint w ∈ (J x).region := fun w hw' =>
      hmap.1.2.2.1.mapsTo (hmapsTo w hw')
    have hcoord : ∀ w, localCoord ((J x).logPoint ∘ value) w =
        localCoord (J x).map (Complex.exp (w - (J x).modulus)) := fun w => rfl
    have hopen : IsOpen (J x).region := by
      have h2 : IsOpen (J x).outer.region := hDc.1.2.1.1
      exact h2.sdiff (show IsCompact (J x).fill from hfc).isClosed
    refine ⟨⟨hlift.1, hturn.1.1, fun w hw' => ?_, fun w₁ h₁ w₂ h₂ hn he => ?_, fun w hw' => ?_⟩,
      fun w hw' => ⟨hL' w hw', hD' w hw', hT' w hw'⟩⟩
    · have hne' : (J x).map (pt (Complex.exp (w - (J x).modulus))) ≠ pole := fun h =>
        hpr (h ▸ hreg w hw')
      have hd := hmap.1.2.2.2.2 _ (hmapsTo w hw') hne'
      exact (hd.comp w ((differentiableAt_id.sub_const _).cexp)).differentiableWithinAt
    · have n1 : (J x).logPoint w₁ ≠ pole := fun h => hpr (h ▸ hreg w₁ h₁)
      have n2 : (J x).logPoint w₂ ≠ pole := fun h => hpr (h ▸ hreg w₂ h₂)
      have e1 : (J x).logPoint w₁ = (J x).logPoint w₂ := by
        rw [← pt_value n1, ← pt_value n2]
        exact congrArg pt he
      have e2 := hmap.1.2.2.1.injOn (hmapsTo w₁ h₁) (hmapsTo w₂ h₂) e1
      have e3 : Complex.exp (w₁ - (J x).modulus) = Complex.exp (w₂ - (J x).modulus) := OnePoint.coe_injective e2
      obtain ⟨n, hn'⟩ := Complex.exp_eq_exp_iff_exists_int.1 e3
      have e4 : w₁ - w₂ = n * (2 * π * Complex.I) := by linear_combination hn'
      have e5 : ‖w₁ - w₂‖ = |(n : ℝ)| * (2 * π) := by
        rw [e4]
        simp [abs_of_pos Real.pi_pos]
      have e6 : |(n : ℝ)| < 1 := by
        refine lt_of_mul_lt_mul_right (a := 2 * π) ?_ Real.two_pi_pos.le
        rw [one_mul, ← e5]; exact hn
      have e7 : n = 0 := by
        have : |n| < 1 := by exact_mod_cast e6
        exact Int.abs_lt_one_iff.1 this
      rw [e7, Int.cast_zero, zero_mul, sub_eq_zero] at e4
      exact e4
    · have n1 : (J x).logPoint w ≠ pole := fun h => hpr (h ▸ hreg w hw')
      show value ((J x).logPoint w) ∈ interior (pt ⁻¹' (J x).region)
      have ho : IsOpen (pt ⁻¹' (J x).region) := hopen.preimage OnePoint.continuous_coe
      rw [ho.interior_eq, mem_preimage, pt_value n1]
      exact hreg w hw'

theorem strip_maps {X : Type} [MeasurableSpace X] [StandardBorelSpace X] (p : PairParameters) (hT : TurnSpec p)
    (J : X → AnnularCut) (hJ : Measurable J) (hg : ∀ x, GoodCut p (J x)) :
    (∀ x, StripFacts (J x)) ∧ ∃ (L : X × ℂ → Sph) (D : X × ℂ → ℂ) (T : X × ℂ → ℝ),
      Measurable L ∧ Measurable D ∧ Measurable T ∧ ∀ x, ∀ w ∈ (J x).openStrip,
        (J x).logPoint w = L (x, w) ∧ (J x).diskLift w = D (x, w) ∧ (J x).diskTurn w = T (x, w) := by
  have hpa : Measurable (fun I : AnnularCut => I.outer.paths) := measurable_outer_data.fst.comp measurable_cut.fst
  have ha : Measurable (fun x => (J x).outer.paths.1) := hpa.fst.comp hJ
  have hb : Measurable (fun x => (J x).outer.paths.2) := hpa.snd.comp hJ
  have hc : Measurable (fun x => (J x).stub) := measurable_cut.snd.fst.comp hJ
  have hs : Measurable (fun x => (J x).modulus) := cut_modulus.comp hJ
  obtain ⟨θ, hθ, hθu⟩ := exists_ring_code ha hb hc hs
  obtain ⟨F, hFdef⟩ : ∃ F : X → ℂ → ℂ, F = fun x z => sfun (θ x).2 (J x).modulus z := ⟨_, rfl⟩
  have hF : Measurable fun q : X × ℂ => F q.1 q.2 := by
    rw [hFdef]
    exact measurable_sfun.comp (((hθ.comp measurable_fst).snd.prodMk (hs.comp measurable_fst)).prodMk measurable_snd)
  obtain ⟨D, hDdef⟩ : ∃ D : X × ℂ → ℂ, D = fun q => liftApprox (F q.1) (J q.1).modulus q.2 := ⟨_, rfl⟩
  have hD : Measurable D := by rw [hDdef]; exact measurable_liftApprox (F := F) (s := fun x => (J x).modulus) hF hs
  obtain ⟨G, hGdef⟩ : ∃ G : X → ℂ → ℂ, G = fun x z => derivApprox (fun w => D (x, w)) z := ⟨_, rfl⟩
  have hG : Measurable fun q : X × ℂ => G q.1 q.2 := by
    rw [hGdef]
    exact measurable_derivApprox (F := fun x w => D (x, w)) hD
  obtain ⟨T, hTdef⟩ : ∃ T : X × ℂ → ℝ, T = fun q =>
      (liftApprox (fun z => G q.1 z / ‖G q.1 z‖) (J q.1).modulus q.2).im := ⟨_, rfl⟩
  have hTm : Measurable T := by
    rw [hTdef]
    exact Complex.measurable_im.comp (measurable_liftApprox
      (F := fun x z => G x z / ‖G x z‖) (s := fun x => (J x).modulus)
      (hG.div (Complex.measurable_ofReal.comp hG.norm)) hs)
  obtain ⟨L, hLdef⟩ : ∃ L : X × ℂ → Sph, L = fun q => (θ q.1).1 (ret (F q.1 q.2)) := ⟨_, rfl⟩
  have hL : Measurable L := by
    have : BorelSpace Maps := ⟨rfl⟩
    have := maps_standard
    have hev : Measurable fun q : Maps × Ball => q.1 q.2 := continuous_eval.measurable
    have hret : Measurable ret := by
      refine Measurable.subtype_mk ?_
      exact measurable_id.div (Complex.measurable_ofReal.comp (measurable_const.max measurable_norm))
    rw [hLdef]
    exact hev.comp ((hθ.comp measurable_fst).fst.prodMk (hret.comp hF))
  have key : ∀ x, StripFacts (J x) ∧ ∀ w ∈ (J x).openStrip,
      (J x).logPoint w = L (x, w) ∧ (J x).diskLift w = D (x, w) ∧ (J x).diskTurn w = T (x, w) := by
    intro x
    obtain ⟨f, κ, hGr, hfacts, hv⟩ := strip_one p hT J x (hg x)
    have hθx : θ x = (f, κ) := hθu x f κ hGr
    have eF : F x = sfun κ (J x).modulus := by rw [hFdef]; simp only [hθx]
    have eD : (fun w => D (x, w)) = liftApprox (sfun κ (J x).modulus) (J x).modulus := by
      rw [hDdef]; simp only [eF]
    have eG : G x = derivApprox (liftApprox (sfun κ (J x).modulus) (J x).modulus) := by
      rw [hGdef]; simp only [eD]
    refine ⟨hfacts, fun w hw => ⟨?_, ?_, ?_⟩⟩
    · rw [(hv w hw).1, hLdef]; simp only [eF, hθx]
    · rw [(hv w hw).2.1]; exact (congrFun eD w).symm
    · rw [(hv w hw).2.2, hTdef]; simp only [eG]
  exact ⟨fun x => (key x).1, L, D, T, hL, hD, hTm, fun x => (key x).2⟩

theorem points_win_ball (c : ℂ) (r : ℝ) : points (win (Metric.ball c r)) = Metric.ball c r :=
  Metric.isOpen_ball.interior_eq

theorem measurableSet_ball_strip (c : ℂ) (r : ℝ) {X : Type} [MeasurableSpace X] {m : X → ℝ} (hm : Measurable m) :
    MeasurableSet {x | Metric.ball c r ⊆ {w : ℂ | w.re ∈ Ioo 0 (m x)}} := by
  have h : IsUpperSet {a : ℝ | Metric.ball c r ⊆ {w : ℂ | w.re ∈ Ioo 0 a}} := fun a b hab h w hw =>
    ⟨(h hw).1, (h hw).2.trans_le hab⟩
  exact hm h.ordConnected.measurableSet

/-- One ray, as a Borel function of the cut and the code of the field. -/
theorem exists_ray {X : Type} [MeasurableSpace X] [StandardBorelSpace X] (p : PairParameters) (J : X → AnnularCut)
    (hF : ∀ x, StripFacts (J x)) (L : X × ℂ → Sph) (D : X × ℂ → ℂ) (T : X × ℂ → ℝ) (hL : Measurable L)
    (hD : Measurable D) (hT : Measurable T) (hv : ∀ x, ∀ w ∈ (J x).openStrip,
      (J x).logPoint w = L (x, w) ∧ (J x).diskLift w = D (x, w) ∧ (J x).diskTurn w = T (x, w))
    (hs : Measurable fun x => (J x).modulus) (s : Bool) (c z : ℂ) (η ε : ℝ) (hηε : η < ε) (hη : η < π/2)
    (V : Window) (hex : ∃ F, AnnularCut.RayVersion p V (win (Metric.ball c η)) (win (Metric.ball c ε)) z F) :
    ∃ R : X × N79_1Field.Code → Curve, Measurable R ∧ ∀ x (h : Fld (J x).window),
      Metric.ball c ε ⊆ (J x).openStrip →
      R (x, N79_1Field.code (J x).window h) =
        (J x).localRay p s V (win (Metric.ball c η)) (win (Metric.ball c ε)) z h := by
  classical
  set O := win (Metric.ball c η) with hO
  set U := win (Metric.ball c ε) with hU
  set F := Classical.epsilon (AnnularCut.RayVersion p V O U z) with hFdef
  have hFm : Measurable F := (Classical.epsilon_spec hex).1
  set S : Set X := {x | Metric.ball c ε ⊆ (J x).openStrip} with hS
  have hSm : MeasurableSet S := measurableSet_ball_strip c ε hs
  have : StandardBorelSpace S := hSm.standardBorel
  have hOs : ∀ x : S, points O ⊆ (J x.1).openStrip := fun x w hw => by
    rw [hO, points_win_ball] at hw
    exact x.2 (Metric.ball_subset_ball hηε.le hw)
  have hmem : ∀ w ∈ points O, ∀ x : S, w ∈ (J x.1).openStrip := fun w hw x => hOs x hw
  obtain ⟨G1, hG1, h1⟩ := N79_1PullCode.exists_pull_code (Ω := S) (V := O) (U := fun x => (J x.1).window)
    (f := fun x => localCoord ((J x.1).logPoint ∘ value))
    (g := fun x w => -AnnularCut.γ p * ((J x.1).diskLift w).im - chi p.q * (J x.1).diskTurn w)
    (fun x => (hF x.1).diff.mono (hOs x))
    (fun x w₁ hw₁ w₂ hw₂ he => by
      refine (hF x.1).inj w₁ (hOs x hw₁) w₂ (hOs x hw₂) ?_ he
      rw [hO, points_win_ball, Metric.mem_ball] at hw₁ hw₂
      have := dist_triangle_right w₁ w₂ c
      rw [← dist_eq_norm]
      linarith [Real.pi_pos])
    (fun x w hw => (hF x.1).maps w (hOs x hw))
    (fun w hw => by
      have e : (fun x : S => localCoord ((J x.1).logPoint ∘ value) w) = fun x => value (L (x.1, w)) :=
        funext fun x => congrArg value (hv x.1 w (hmem w hw x)).1
      rw [e]
      exact N79_1Cross.measurable_value.comp (hL.comp (measurable_subtype_coe.prodMk measurable_const)))
    (fun x => (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn
      ((hF x.1).lift.continuousOn.mono (hOs x)))).sub (continuousOn_const.mul ((hF x.1).turn.mono (hOs x))))
    (fun w hw => by
      have e : (fun x : S => -AnnularCut.γ p * ((J x.1).diskLift w).im - chi p.q * (J x.1).diskTurn w) =
          fun x => -AnnularCut.γ p * (D (x.1, w)).im - chi p.q * T (x.1, w) :=
        funext fun x => by rw [(hv x.1 w (hmem w hw x)).2.1, (hv x.1 w (hmem w hw x)).2.2]
      rw [e]
      have m : Measurable fun x : S => (x.1, w) := measurable_subtype_coe.prodMk measurable_const
      exact (measurable_const.mul (Complex.measurable_im.comp (hD.comp m))).sub
        (measurable_const.mul (hT.comp m)))
  have hne : O ≠ ⊤ := by
    intro h
    have hsub : points O ⊆ Metric.ball c η := by rw [hO, points_win_ball]
    have hbig : c + (|η| + 1 : ℝ) ∈ points O := by rw [h]; exact mem_univ _
    have := hsub hbig
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] at this
    rw [abs_of_nonneg (by positivity)] at this
    linarith [le_abs_self η]
  have har : ∀ w ∈ points (around O z), w + z ∈ points O := by
    intro w hw
    unfold around at hw
    rw [if_neg hne] at hw
    exact interior_subset (s := {w | w + z ∈ points O}) hw
  obtain ⟨G2, hG2, h2⟩ := N79_1PullCode.exists_pull_code (Ω := Unit) (V := around O z) (U := fun _ => O)
    (f := fun _ w => w + z) (g := fun _ _ => AnnularCut.pathAngle p s * chi p.q)
    (fun _ => (differentiable_id.add_const z).differentiableOn) (fun _ => (add_left_injective z).injOn)
    (fun _ => har) (fun _ _ => measurable_const) (fun _ => continuousOn_const) (fun _ _ => measurable_const)
  set R : X × N79_1Field.Code → Curve := fun q => if hq : q.1 ∈ S then
    (F (N79_1Field.decode (around O z) (G2 ((), G1 (⟨q.1, hq⟩, q.2))))).map (translate z)
    else Curve.ofFun fun _ => pole with hR
  refine ⟨R, ?_, fun x h hx => ?_⟩
  · have hm : Measurable fun q : (Prod.fst ⁻¹' S : Set (X × N79_1Field.Code)) =>
        (F (N79_1Field.decode (around O z) (G2 ((), G1 (⟨q.1.1, q.2⟩, q.1.2))))).map (translate z) := by
      refine (N27_5FinLR.measurable_map_translate z).comp (hFm.comp ((N79_1Field.measurable_decode _).comp
        (hG2.comp (measurable_const.prodMk (hG1.comp ?_)))))
      exact ((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk
        (measurable_snd.comp measurable_subtype_coe)
    exact Measurable.dite (s := Prod.fst ⁻¹' S) hm measurable_const (measurable_fst hSm)
  · have hx' : x ∈ S := hx
    simp only [hR, dif_pos hx']
    rw [h1 ⟨x, hx'⟩ h, h2 () _, N79_1Field.decode_code]
    rfl

/-- The interior clause of `follows` is Borel in the cut, the code of the field and the curve. -/
theorem interior_borel (p : PairParameters) (hR : RayExists p) (hTS : TurnSpec p) {X : Type}
    [MeasurableSpace X] [StandardBorelSpace X] (J : X → AnnularCut) (hJ : Measurable J)
    (hg : ∀ x, GoodCut p (J x)) (s : Bool) :
    ∃ W : Set ((X × N79_1Field.Code) × Curve), MeasurableSet W ∧ ∀ x (h : Fld (J x).window) (A : Curve),
      (((x, N79_1Field.code (J x).window h), A) ∈ W ↔
        ∀ t ∈ Ioo (0 : ℝ) 1, A.run t ∈ (J x).strip →
          ∃ (c z : ℂ) (δ η ε : ℚ) (a b : ℝ), ratPoint c ∧ ratPoint z ∧ δ < η ∧ η < ε ∧ 2*(ε : ℝ) < π ∧
            let V := win (Metric.ball c δ)
            let O := win (Metric.ball c η)
            let U := win (Metric.ball c ε)
            z ∈ points V ∧ onSphere U ⊆ (J x).strip ∧ 0 < a ∧ a < t ∧ t < b ∧ b < 1 ∧
              (A.part a b).subarc ((J x).localRay p s V O U z h)) := by
  obtain ⟨hF, L, D, T, hL, hD, hT, hv⟩ := strip_maps p hTS J hJ hg
  have hs : Measurable fun x => (J x).modulus := cut_modulus.comp hJ
  set ι := (ℚ × ℚ) × (ℚ × ℚ) × (ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ × ℚ)
  set cc : ι → ℂ := fun i => (i.1.1 : ℂ) + i.1.2 * Complex.I
  set zz : ι → ℂ := fun i => (i.2.1.1 : ℂ) + i.2.1.2 * Complex.I
  set δ : ι → ℚ := fun i => i.2.2.1.1
  set η : ι → ℚ := fun i => i.2.2.1.2.1
  set ε : ι → ℚ := fun i => i.2.2.1.2.2
  set r0 : ι → ℚ := fun i => i.2.2.2.1
  set r1 : ι → ℚ := fun i => i.2.2.2.2.1
  set r2 : ι → ℚ := fun i => i.2.2.2.2.2.1
  set r3 : ι → ℚ := fun i => i.2.2.2.2.2.2
  set Geo : ι → Prop := fun i => δ i < η i ∧ η i < ε i ∧ 2*(ε i : ℝ) < π ∧
    zz i ∈ points (win (Metric.ball (cc i) (δ i))) ∧ 0 < r0 i ∧ r3 i < 1
  set ray : (i : ι) → (x : X) → Fld (J x).window → Curve := fun i x h =>
    (J x).localRay p s (win (Metric.ball (cc i) (δ i))) (win (Metric.ball (cc i) (η i)))
      (win (Metric.ball (cc i) (ε i))) (zz i) h
  have hsub : ∀ (x : X) (i : ι), onSphere (win (Metric.ball (cc i) (ε i))) ⊆ (J x).strip ↔
      Metric.ball (cc i) (ε i) ⊆ (J x).openStrip := by
    intro x i
    unfold onSphere
    rw [points_win_ball]
    exact image_subset_image_iff OnePoint.coe_injective
  have hrat : ∀ a b : ℚ, ratPoint ((a : ℂ) + b * Complex.I) := fun a b => ⟨a, b, rfl⟩
  have hC : ∀ i, ∃ C : Set ((X × N79_1Field.Code) × Curve), MeasurableSet C ∧
      ∀ x (h : Fld (J x).window) (A : Curve), (((x, N79_1Field.code (J x).window h), A) ∈ C ↔
        Geo i ∧ Metric.ball (cc i) (ε i) ⊆ (J x).openStrip ∧
          ∃ a ∈ Icc (r0 i : ℝ) (r1 i), ∃ b ∈ Icc (r2 i : ℝ) (r3 i), (A.part a b).subarc (ray i x h)) := by
    intro i
    by_cases hi : Geo i
    · obtain ⟨h1, h2, h3, h4, -, -⟩ := id hi
      have hη : (η i : ℝ) < π/2 := by
        have : (η i : ℝ) < ε i := by exact_mod_cast h2
        linarith
      obtain ⟨R, hRm, hRv⟩ := exists_ray p J hF L D T hL hD hT hv hs s (cc i) (zz i) (η i) (ε i)
        (by exact_mod_cast h2) hη (win (Metric.ball (cc i) (δ i)))
        (hR (cc i) (zz i) (δ i) (η i) (ε i) (hrat _ _) (hrat _ _) h1 h2 h3 h4)
      refine ⟨{q | q.1.1 ∈ {x | Metric.ball (cc i) (ε i) ⊆ (J x).openStrip}} ∩
        {q | ∃ a ∈ Icc (r0 i : ℝ) (r1 i), ∃ b ∈ Icc (r2 i : ℝ) (r3 i), (q.2.part a b).subarc (R q.1)},
        ((measurable_fst.comp measurable_fst) (measurableSet_ball_strip _ _ hs)).inter
          (N79_1Cover.measurableSet_subarc measurable_snd (hRm.comp measurable_fst) _ _ _ _),
        fun x h A => ?_⟩
      constructor
      · rintro ⟨hb, a, ha, b, hb', hsa⟩
        refine ⟨hi, hb, a, ha, b, hb', ?_⟩
        dsimp only at hsa
        rwa [hRv x h hb] at hsa
      · rintro ⟨-, hb, a, ha, b, hb', hsa⟩
        refine ⟨hb, a, ha, b, hb', ?_⟩
        dsimp only
        rwa [hRv x h hb]
    · exact ⟨∅, MeasurableSet.empty, fun x h A => ⟨fun h => h.elim, fun h => (hi h.1).elim⟩⟩
  choose C hCm hCv using hC
  have hrun : ∀ t : ℝ, Measurable fun v : (X × N79_1Field.Code) × Curve => v.2.run t := fun t =>
    N27_4.measurable_curve_run_uncurry.comp (measurable_const.prodMk measurable_snd)
  refine ⟨_, N79_1Cover.measurableSet_cover_strip (ι := ι) (fun v : (X × N79_1Field.Code) × Curve => v.2.run)
    (fun v => N79_1Cross.continuous_run v.2) hrun C hCm (fun i => (r1 i : ℝ)) (fun i => (r2 i : ℝ))
    (fun v => (J v.1.1).modulus) (hs.comp (measurable_fst.comp measurable_fst)), fun x h A => ?_⟩
  refine forall₂_congr fun t ht => imp_congr Iff.rfl ?_
  constructor
  · rintro ⟨i, hi, ht1, ht2⟩
    obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, hb, a, ha, b, hb', hsa⟩ := (hCv i x h A).1 hi
    refine ⟨cc i, zz i, δ i, η i, ε i, a, b, hrat _ _, hrat _ _, h1, h2, h3, h4, (hsub x i).2 hb,
      ?_, ha.2.trans_lt ht1, ht2.trans_le hb'.1, ?_, hsa⟩
    · exact lt_of_lt_of_le (by exact_mod_cast h5) ha.1
    · exact lt_of_le_of_lt hb'.2 (by exact_mod_cast h6)
  · rintro ⟨c, z, δ', η', ε', a, b, ⟨c1, c2, rfl⟩, ⟨z1, z2, rfl⟩, h1, h2, h3, h4, h5, ha, hat, htb, hb, hsa⟩
    obtain ⟨q0, hq0, hq0a⟩ := exists_rat_btwn ha
    obtain ⟨q1, hq1a, hq1t⟩ := exists_rat_btwn hat
    obtain ⟨q2, hq2t, hq2b⟩ := exists_rat_btwn htb
    obtain ⟨q3, hq3b, hq3⟩ := exists_rat_btwn hb
    set i : ι := ((c1, c2), (z1, z2), (δ', η', ε'), (q0, q1, q2, q3))
    refine ⟨i, (hCv i x h A).2 ⟨⟨h1, h2, h3, h4, by exact_mod_cast hq0, by exact_mod_cast hq3⟩,
      (hsub x i).1 h5, a, ⟨hq0a.le, hq1a.le⟩, b, ⟨hq2b.le, hq3b.le⟩, hsa⟩, hq1t, hq2t⟩

/-- `GraphBorel` from the three pieces. -/
theorem graphBorel_of (p : PairParameters) (hR : RayExists p) (hTS : TurnSpec p) (hE : EdgeBorel p) :
    GraphBorel p := by
  intro μ _ hμ s
  obtain ⟨S, hSm, hSg, hSμ⟩ : ∃ S : Set AnnularCut, MeasurableSet S ∧ (∀ I ∈ S, GoodCut p I) ∧ ∀ᵐ I ∂μ, I ∈ S := by
    refine ⟨(toMeasurable μ {I | ¬ GoodCut p I})ᶜ, (measurableSet_toMeasurable _ _).compl,
      fun I hI => not_not.1 fun h => hI (subset_toMeasurable _ _ h), ?_⟩
    rw [ae_iff]
    simp only [mem_compl_iff, not_not, setOf_mem_eq, measure_toMeasurable]
    exact ae_iff.1 hμ
  set Z := (AnnularCut × N79_1Field.Code) × Curve
  have := cut_standard
  have : StandardBorelSpace S := hSm.standardBorel
  obtain ⟨W, hWm, hW⟩ := interior_borel p hR hTS (X := S) Subtype.val measurable_subtype_coe
    (fun x => hSg x.1 x.2) s
  obtain ⟨TE, hTEm, hTE⟩ := hE μ inferInstance hμ s
  have hemb : MeasurableEmbedding fun q : (S × N79_1Field.Code) × Curve => ((q.1.1.1, q.1.2), q.2) :=
    ((MeasurableEmbedding.subtype_coe hSm).prodMap MeasurableEmbedding.id).prodMap MeasurableEmbedding.id
  have hA : Measurable fun q : Z => q.2 := measurable_snd
  have hrun : ∀ t : ℝ, Measurable fun q : Z => q.2.run t := fun t =>
    N27_4.measurable_curve_run_uncurry.comp (measurable_const.prodMk measurable_snd)
  have hmod : Measurable fun q : Z => q.1.1.modulus := cut_modulus.comp (measurable_fst.comp measurable_fst)
  have hstart : Measurable fun q : Z => pt ((startHeight q.1.1 s : ℝ) * Complex.I) := by
    have h : Measurable fun q : Z => startHeight q.1.1 s := by
      cases s
      · exact cut_driver.comp (measurable_fst.comp measurable_fst)
      · exact cut_force.comp (measurable_fst.comp measurable_fst)
    exact OnePoint.continuous_coe.measurable.comp ((Complex.measurable_ofReal.comp h).mul_const _)
  have hre : Measurable fun q : Z × ℝ => (value (q.1.2.run q.2)).re :=
    Complex.measurable_re.comp (N79_1Cross.measurable_value.comp
      (N27_4.measurable_curve_run_uncurry.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
  have hone : ∀ (q : Z) (t : ℝ), q.2.run t ∈ q.1.1.oneEdge ↔
      q.2.run t ≠ pole ∧ (value (q.2.run t)).re = q.1.1.modulus := by
    intro q t
    constructor
    · rintro ⟨w, hw, he⟩
      rw [← he]
      exact ⟨OnePoint.coe_ne_infty _, hw⟩
    · rintro ⟨hn, he⟩
      exact ⟨_, he, pt_value hn⟩
  have hpole : ∀ t : ℝ, MeasurableSet {q : Z | q.2.run t ≠ pole} := fun t =>
    ((hrun t) (measurableSet_singleton pole)).compl
  have hfin : MeasurableSet {q : Z | q.2.finish ∈ q.1.1.oneEdge} := by
    have e : {q : Z | q.2.finish ∈ q.1.1.oneEdge} = {q | q.2.run 1 ≠ pole} ∩
        {q | (value (q.2.run 1)).re = q.1.1.modulus} := Set.ext fun q => hone q 1
    rw [e]
    exact (hpole 1).inter (measurableSet_eq_fun
      (hre.comp (measurable_id.prodMk (measurable_const (a := (1 : ℝ))))) hmod)
  have htr : MeasurableSet {q : Z | pole ∈ q.2.trace} := hA (N15_3.measurableSet_mem_trace' pole)
  have hclosed : ∀ q : Z, q.2.trace ⊆ q.1.1.strip ∪ q.1.1.base ∪ q.1.1.oneEdge → 0 ≤ q.1.1.modulus →
      pole ∉ q.2.trace := by
    intro q h _ hp
    rcases h hp with (⟨w, -, he⟩ | ⟨w, -, he⟩) | ⟨w, -, he⟩ <;> exact OnePoint.coe_ne_infty _ he
  obtain ⟨DQ, hDQ, hDQd⟩ := TopologicalSpace.exists_countable_dense unitInterval
  have htrace : MeasurableSet {q : Z | 0 < q.1.1.modulus →
      q.2.trace ⊆ q.1.1.strip ∪ q.1.1.base ∪ q.1.1.oneEdge} := by
    have e : {q : Z | 0 < q.1.1.modulus → q.2.trace ⊆ q.1.1.strip ∪ q.1.1.base ∪ q.1.1.oneEdge} =
        {q | 0 < q.1.1.modulus}ᶜ ∪ ({q | pole ∈ q.2.trace}ᶜ ∩ ⋂ t ∈ DQ,
          {q : Z | 0 ≤ (value (q.2.run (t : ℝ))).re ∧ (value (q.2.run (t : ℝ))).re ≤ q.1.1.modulus}) := by
      ext q
      rw [mem_union, mem_compl_iff, ← imp_iff_not_or]
      refine imp_congr_right fun hm => ⟨fun h => ?_, fun ⟨hp, h⟩ => ?_⟩
      · have hp := hclosed q h hm.le
        refine ⟨hp, mem_iInter₂.2 fun t _ => ?_⟩
        have hmem : q.2.run (t : ℝ) ∈ q.2.trace := mem_image_of_mem _ t.2
        rcases h hmem with (⟨w, hw, he⟩ | ⟨w, hw, he⟩) | ⟨w, hw, he⟩
        all_goals
          change 0 ≤ (value (q.2.run (t : ℝ))).re ∧ (value (q.2.run (t : ℝ))).re ≤ q.1.1.modulus
          rw [← he, value_pt]
        · exact ⟨hw.1.le, hw.2.le⟩
        · exact ⟨le_of_eq hw.symm, le_of_eq_of_le hw hm.le⟩
        · exact ⟨hm.le.trans_eq hw.symm, le_of_eq hw⟩
      · have hn : ∀ t : unitInterval, q.2.run (t : ℝ) ≠ pole := fun t h' => hp ⟨t, t.2, h'⟩
        have hc : Continuous fun t : unitInterval => (value (q.2.run (t : ℝ))).re := by
          refine Complex.continuous_re.comp (continuous_iff_continuousAt.2 fun t => ?_)
          have h1 : ContinuousAt (fun t : unitInterval => q.2.run (t : ℝ)) t :=
            ((N79_1Cross.continuous_run q.2).comp continuous_subtype_val).continuousAt
          have h2 : ContinuousAt value (q.2.run (t : ℝ)) := by
            rw [← pt_value (hn t)]
            exact OnePoint.continuousAt_coe.2 continuousAt_id
          exact ContinuousAt.comp (f := fun t : unitInterval => q.2.run (t : ℝ)) h2 h1
        have hall : ∀ t : unitInterval, 0 ≤ (value (q.2.run (t : ℝ))).re ∧
            (value (q.2.run (t : ℝ))).re ≤ q.1.1.modulus := by
          have hcl : IsClosed {t : unitInterval | 0 ≤ (value (q.2.run (t : ℝ))).re ∧
              (value (q.2.run (t : ℝ))).re ≤ q.1.1.modulus} :=
            (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
          intro t
          exact (hcl.closure_subset_iff.2 fun d hd => mem_iInter₂.1 h d hd) (hDQd t)
        rintro _ ⟨t, ht, rfl⟩
        have h3 := hall ⟨t, ht⟩
        have h4 := pt_value (hn ⟨t, ht⟩)
        rcases h3.1.eq_or_lt with h0 | h0
        · exact Or.inl (Or.inr ⟨_, h0.symm, h4⟩)
        · rcases h3.2.eq_or_lt with h5 | h5
          · exact Or.inr ⟨_, h5, h4⟩
          · exact Or.inl (Or.inl ⟨_, ⟨h0, h5⟩, h4⟩)
    rw [e]
    refine (measurableSet_lt measurable_const hmod).compl.union (htr.compl.inter
      (MeasurableSet.biInter hDQ fun t _ => ?_))
    have hm : Measurable fun q : Z => (value (q.2.run (t : ℝ))).re :=
      hre.comp (measurable_id.prodMk (measurable_const (a := (t : ℝ))))
    exact (measurableSet_le measurable_const hm).inter (measurableSet_le hm hmod)
  have hfirst : MeasurableSet {q : Z | ∀ t ∈ Ioo (0 : ℝ) 1, q.2.run t ∈ q.1.1.oneEdge → False} := by
    have hrc : ∀ q : Z, Continuous q.2.run := fun q => N79_1Cross.continuous_run q.2
    have h := N79_1Cover.measurableSet_cover (Z := Z) (Q := unitInterval) (ι := Empty) (fun q => q.2.run) hrc hrun
      (fun n q v => pt ((q.1.1.modulus : ℂ) + ((((n : ℝ) + 3) * (2 * (v : ℝ) - 1) : ℝ) : ℂ) * Complex.I))
      (fun n q => OnePoint.continuous_coe.comp (by fun_prop))
      (fun n v => OnePoint.continuous_coe.measurable.comp ((Complex.measurable_ofReal.comp hmod).add_const _))
      (fun _ => univ) (fun _ => MeasurableSet.univ) (fun n => 1 / ((n : ℝ) + 3)) (fun i => i.elim)
      (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
    refine (congrArg MeasurableSet ?_).mp h
    ext q
    constructor
    · intro h t ht hrun'
      obtain ⟨w, hw, he⟩ := hrun'
      have hmin : 0 < min t (1 - t) := lt_min ht.1 (by linarith [ht.2])
      obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt hmin
      obtain ⟨n₂, hn₂⟩ := exists_nat_ge |w.im|
      set n := max n₁ n₂ with hn
      have hle : 1 / ((n : ℝ) + 3) ≤ min t (1 - t) := by
        refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) hn₁.le
        have : (n₁ : ℝ) ≤ n := by exact_mod_cast le_max_left n₁ n₂
        linarith
      have him : |w.im| ≤ (n : ℝ) + 3 := by
        have : (n₂ : ℝ) ≤ n := by exact_mod_cast le_max_right n₁ n₂
        linarith
      have hn3 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
      have hv' : (w.im / ((n : ℝ) + 3) + 1) / 2 ∈ unitInterval := by
        have h5 : w.im / ((n : ℝ) + 3) ≤ 1 := (div_le_one hn3).2 (abs_le.1 him).2
        have h6 : -1 ≤ w.im / ((n : ℝ) + 3) := (le_div_iff₀ hn3).2 (by linarith [(abs_le.1 him).1])
        exact ⟨by linarith, by linarith⟩
      have h1 := hle.trans (min_le_left _ _)
      have h2 := hle.trans (min_le_right _ _)
      obtain ⟨i, -⟩ := h n (mem_univ _) t ⟨h1, by linarith⟩ ⟨⟨_, hv'⟩, by
        rw [← he]
        refine congrArg pt ?_
        have e2 : ((n : ℝ) + 3) * (2 * ((w.im / ((n : ℝ) + 3) + 1) / 2) - 1) = w.im := by
          field_simp
          ring
        simp only
        rw [e2, ← hw, Complex.re_add_im]⟩
      exact i.elim
    · intro h n _ t ht ⟨v, hv'⟩
      have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
      refine (h t ⟨h0.trans_le ht.1, by linarith [ht.2]⟩ ?_).elim
      rw [hv']
      exact ⟨_, by simp, rfl⟩
  set Q : Set Z := {q | q.2.Simple} ∩ {q | q.2.run 0 = pt ((startHeight q.1.1 s : ℝ) * Complex.I)} ∩
    {q | q.2.finish ∈ q.1.1.oneEdge} ∩ {q | ∀ t ∈ Ioo (0 : ℝ) 1, q.2.run t ∈ q.1.1.oneEdge → False} ∩
    {q | 0 < q.1.1.modulus → q.2.trace ⊆ q.1.1.strip ∪ q.1.1.base ∪ q.1.1.oneEdge} with hQ
  have hQm : MeasurableSet Q :=
    ((((hA N15_6P.measurableSet_simple).inter (measurableSet_eq_fun (hrun 0) hstart)).inter hfin).inter
      hfirst).inter htrace
  refine ⟨Q ∩ TE ∩ (fun q : (S × N79_1Field.Code) × Curve => ((q.1.1.1, q.1.2), q.2)) '' W,
    (hQm.inter hTEm).inter (hemb.measurableSet_image.2 hWm), ?_⟩
  filter_upwards [hSμ, hTE, hμ] with I hIS hIE hIg
  filter_upwards [hIE] with h hh A
  set q : Z := ((I, N79_1Field.code I.window h), A) with hq
  have hWq : q ∈ (fun q : (S × N79_1Field.Code) × Curve => ((q.1.1.1, q.1.2), q.2)) '' W ↔
      ((((⟨I, hIS⟩ : S), N79_1Field.code I.window h), A) ∈ W) :=
    hemb.injective.mem_set_image (a := (((⟨I, hIS⟩ : S), N79_1Field.code I.window h), A))
  rw [mem_inter_iff, mem_inter_iff, hWq, hW ⟨I, hIS⟩ h A, hh A]
  have hm0 : 0 < I.modulus := hIg.1.2.2.2.1
  have hft : A.run 0 = pt ((startHeight I s : ℝ) * Complex.I) →
      (A.firstTime I.oneEdge = 1 ↔ ∀ t ∈ Ioo (0 : ℝ) 1, A.run t ∈ I.oneEdge → False) := by
    intro h0
    have hbdd : BddBelow (insert 1 {t ∈ unitInterval | A.run t ∈ I.oneEdge}) :=
      ⟨0, fun t ht => by
        rcases ht with rfl | ht
        · exact zero_le_one
        · exact ht.1.1⟩
    have hz : A.run 0 ∉ I.oneEdge := by
      rw [h0]
      rintro ⟨w, hw, he⟩
      have e : w = (startHeight I s : ℝ) * Complex.I := OnePoint.coe_injective he
      rw [e] at hw
      simp at hw
      exact hm0.ne hw
    constructor
    · intro h1 t ht hm
      have : A.firstTime I.oneEdge ≤ t := csInf_le hbdd (mem_insert_of_mem _ ⟨⟨ht.1.le, ht.2.le⟩, hm⟩)
      linarith [ht.2]
    · intro h1
      refine le_antisymm (csInf_le hbdd (mem_insert _ _)) (le_csInf (insert_nonempty _ _) fun t ht => ?_)
      rcases ht with rfl | ⟨ht, hm⟩
      · exact le_rfl
      by_contra hlt
      rcases ht.1.eq_or_lt with h2 | h2
      · exact hz (h2 ▸ hm)
      · exact h1 t ⟨h2, not_le.1 hlt⟩ hm
  unfold AnnularCut.graphAt AnnularCut.follows
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h7⟩, h6⟩
    exact ⟨h1, h2, h3, (hft h2).2 h4, h5 hm0, h6, h7⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, (hft h2).1 h4⟩, fun _ => h5⟩, h7⟩, h6⟩

end IGBlueprint.QMeas
