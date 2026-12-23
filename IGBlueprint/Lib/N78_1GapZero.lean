import IGBlueprint.Lib.N78_1GapSep
import IGBlueprint.Lib.N25_1Locality
import IGBlueprint.Lib.N25_1FinRays
import IGBlueprint.Lib.N27_5FinKer
import IGBlueprint.Lib.N27_5SeedFields

/-! The transport of a near landing keeps the integer of the landing (78.1, GapZero). -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_1

open IGBlueprint IGBlueprint.Lib LQGMetric

attribute [local instance] CurveBorel.sphMetric
attribute [-instance] IGBlueprint.curveTopology

open IGBlueprint.Lib.N22_1Fin (exitCurve measurable_exitCurve Starts starts_of exitCurve_eq
  RayPath rayDecode rayCode rayDecode_rayCode measurable_rayDecode measurable_rayCode Good
  good_absolute)
open IGBlueprint.Lib.N22_1Chg (measurable_exitD)
open IGBlueprint.Lib.N27_3K8 (RefAe upper_Q lower_Q)
open InteractingSLE.GFF (restrictDist)

local instance : BorelSpace Sph := ⟨rfl⟩

local notation "Vw" => IGBlueprint.around IGBlueprint.hWin Complex.I

/-! ### The first lift, read from a stage -/

/-- The number of turns in the driving lift at the exit of the first window. -/
def numE (e : PlaneRay) : ℤ :=
  ⌊(rayDecode (rayCode e)).U ((rayDecode (rayCode e)).exitTime (Wn 0)) / fullTurn⌋

theorem measurable_numE : Measurable numE := by
  have h : Measurable fun s : RayPath =>
      (rayDecode s).U ((rayDecode s).exitTime (Wn 0)) := by
    have h1 : Measurable fun p : C(ℝ, ℝ) × ℝ => p.1 p.2 := continuous_eval.measurable
    exact h1.comp (measurable_fst.prodMk (measurable_exitD (Wn 0)))
  exact Int.measurable_floor.comp ((h.comp measurable_rayCode).div_const _)

theorem numE_eq {e : PlaneRay} (h : e ∈ Good) :
    numE e = ⌊e.U (e.exitTime (Wn 0)) / fullTurn⌋ := by
  unfold numE
  rw [rayDecode_rayCode h]

theorem exit_is {e : PlaneRay} {V : Window} {τ : ℝ} (h1 : e.η τ ∉ points V)
    (h2 : ∀ s < τ, e.η s ∈ points V) : e.exitTime V = τ :=
  IsLeast.csInf_eq (s := {s | e.η s ∉ points V})
    ⟨h1, fun s hs => not_lt.1 fun hlt => hs (h2 s hlt)⟩

/-- The integer read from a ray which agrees with the first stage up to its window exit. -/
theorem numE_of_agree {γ : Ray} (hex : Exhausts Vw (exhauster Vw)) (hg : GoodRay γ)
    {e : PlaneRay} (he : e ∈ Good) (hη : ∀ s ≤ tT γ 0, e.η s = (γ (jn 0)).η s)
    (hU : e.U (tT γ 0) = (γ (jn 0)).U (tT γ 0)) : numE e = num γ := by
  obtain ⟨h1, h2, -⟩ := exit_W hex hg 0
  have hT : e.exitTime (Wn 0) = tT γ 0 := by
    refine exit_is ?_ fun s hs => ?_
    · rw [hη _ le_rfl, points_Wn]
      exact h1
    · rw [hη _ hs.le, points_Wn]
      exact h2 s hs
  rw [numE_eq he, hT, hU]
  rfl

theorem stage_good {γ : Ray} (hg : GoodRay γ) (n : ℕ) : γ n ∈ Good :=
  ⟨(hg.reg n).1.1.1, (hg.reg n).1.1.2, (hg.reg n).1.2⟩

theorem numE_first {γ : Ray} (hex : Exhausts Vw (exhauster Vw)) (hg : GoodRay γ) :
    numE ((N20_0.planeContinuous (γ (jn 0))).exitRay (Wn 0)) = num γ := by
  have hpc : N20_0.planeContinuous (γ (jn 0)) = γ (jn 0) := by
    unfold N20_0.planeContinuous
    rw [if_pos (hg.reg (jn 0)).1]
  rw [hpc]
  obtain ⟨h1, h2, -⟩ := exit_W hex hg 0
  have hT : (γ (jn 0)).exitTime (Wn 0) = tT γ 0 := rfl
  refine numE_of_agree hex hg (good_absolute (stage_good hg (jn 0)) _) (fun s hs => ?_) ?_
  · show (γ (jn 0)).η (min ((γ (jn 0)).exitTime (Wn 0)) s) = _
    rw [hT, min_eq_right hs]
  · show (γ (jn 0)).U (min ((γ (jn 0)).exitTime (Wn 0)) (tT γ 0)) = _
    rw [hT, min_self]

/-- A later stage, stopped at any window containing the first one, carries the same integer. -/
theorem numE_later {γ : Ray} (hex : Exhausts Vw (exhauster Vw)) (hg : GoodRay γ)
    (hu : N27_1.Q025.Items.WallReadout.usable Vw γ) {B : Window} {i : ℕ}
    (hsub : points (Wn 0) ⊆ points B) (hBi : points B ⊆ points (exhauster Vw i)) :
    numE ((γ i).exitRay B) = num γ := by
  obtain ⟨h1, h2, h3⟩ := exit_W hex hg 0
  obtain ⟨hst, -⟩ := hg.cons i
  have hagree : ∀ s, s ≤ sS γ i → s ≤ sS γ (jn 0) → (γ i).η s = (γ (jn 0)).η s := by
    intro s hi hj
    have a := path_eq hex hg hi
    have b := path_eq hex hg hj
    exact add_right_cancel (a.symm.trans b)
  have hτ : tT γ 0 ≤ sS γ i := by
    by_contra hc
    rw [not_le] at hc
    have hm : (γ i).η (sS γ i) ∈ points (Wn 0) := by
      rw [hagree _ le_rfl (hc.le.trans h3), points_Wn]
      exact h2 _ hc
    exact hst.1 (hBi (hsub hm))
  have hη : ∀ s ≤ tT γ 0, (γ i).η s = (γ (jn 0)).η s := fun s hs =>
    hagree s (hs.trans hτ) (hs.trans h3)
  have hTB : tT γ 0 ≤ (γ i).exitTime B := by
    refine le_csInf ⟨sS γ i, fun h => hst.1 (hBi h)⟩ fun s hs => ?_
    by_contra hc
    rw [not_le] at hc
    refine hs (hsub ?_)
    rw [hη s hc.le, points_Wn]
    exact h2 s hc
  refine numE_of_agree hex hg (good_absolute (stage_good hg i) _) (fun s hs => ?_) ?_
  · show (γ i).η (min ((γ i).exitTime B) s) = _
    rw [min_eq_right (hs.trans hTB)]
    exact hη s hs
  · show (γ i).U (min ((γ i).exitTime B) (tT γ 0)) = _
    rw [min_eq_right hTB]
    exact U_agree hu hτ h3

/-! ### Moving an event from one field law to another -/

theorem lintegral_cond {Ω X Z : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Z] (μ : Measure Ω) [IsFiniteMeasure μ]
    {F : Ω → X} (hF : Measurable F) {L : X → Z} (hL : Measurable L) {a : Z → ℝ≥0∞}
    (ha : Measurable a) {g : X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, a (L (F x)) * g (F x) ∂μ =
      ∫⁻ x, a (L (F x)) * ∫⁻ h, g h ∂condDistrib F (L ∘ F) μ (L (F x)) ∂μ := by
  have hLF : Measurable (L ∘ F) := hL.comp hF
  have hm : Measurable fun q : Z × X => a q.1 * g q.2 :=
    (ha.comp measurable_fst).mul (hg.comp measurable_snd)
  have hκ : Measurable fun z => ∫⁻ h, g h ∂condDistrib F (L ∘ F) μ z := hg.lintegral_kernel
  calc ∫⁻ x, a (L (F x)) * g (F x) ∂μ
      = ∫⁻ q, a q.1 * g q.2 ∂μ.map (fun x => ((L ∘ F) x, F x)) :=
        (lintegral_map hm (hLF.prodMk hF)).symm
    _ = ∫⁻ q, a q.1 * g q.2 ∂(μ.map (L ∘ F) ⊗ₘ condDistrib F (L ∘ F) μ) := by
        rw [compProd_map_condDistrib hLF.aemeasurable hF.aemeasurable]
    _ = ∫⁻ z, ∫⁻ h, a z * g h ∂condDistrib F (L ∘ F) μ z ∂μ.map (L ∘ F) :=
        Measure.lintegral_compProd hm
    _ = ∫⁻ z, a z * ∫⁻ h, g h ∂condDistrib F (L ∘ F) μ z ∂μ.map (L ∘ F) := by
        refine lintegral_congr fun z => ?_
        rw [lintegral_const_mul _ hg]
    _ = _ := lintegral_map (ha.mul hκ) hLF

theorem move_event {Ω X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (M1 M2 : Measure Ω) {H : Ω → X} (hH : Measurable H) {L : X → Z}
    (hL : Measurable L) {T : X → Y} (hT : Measurable T) {ψ : Y → Z} (hψm : Measurable ψ)
    (hψ : ∀ h, ψ (T h) = L h) (Q1 Q2 : Kernel Z X) {N : Set Ω} (hN : MeasurableSet N)
    (hci1 : ∀ g : X → ℝ≥0∞, Measurable g →
      ∫⁻ x in N, g (H x) ∂M1 = ∫⁻ x in N, ∫⁻ h, g h ∂Q1 (L (H x)) ∂M1)
    (hci2 : ∀ g : X → ℝ≥0∞, Measurable g →
      ∫⁻ x in N, g (H x) ∂M2 = ∫⁻ x in N, ∫⁻ h, g h ∂Q2 (L (H x)) ∂M2)
    (hcd1 : ∀ (a : Z → ℝ≥0∞) (g : X → ℝ≥0∞), Measurable a → Measurable g →
      ∫⁻ x, a (L (H x)) * g (H x) ∂M1 = ∫⁻ x, a (L (H x)) * ∫⁻ h, g h ∂Q1 (L (H x)) ∂M1)
    (hcd2 : ∀ (a : Z → ℝ≥0∞) (g : X → ℝ≥0∞), Measurable a → Measurable g →
      ∫⁻ x, a (L (H x)) * g (H x) ∂M2 = ∫⁻ x, a (L (H x)) * ∫⁻ h, g h ∂Q2 (L (H x)) ∂M2)
    (hac1 : (M1.restrict N).map (L ∘ H) ≪ (M2.restrict N).map (L ∘ H))
    (hac2 : (M1.map H).map T ≪ (M2.map H).map T)
    {F : Set Y} (hF : MeasurableSet F) (h : 0 < M1 (N ∩ (fun x => T (H x)) ⁻¹' F)) :
    0 < M2 (N ∩ (fun x => T (H x)) ⁻¹' F) := by
  set g : X → ℝ≥0∞ := (T ⁻¹' F).indicator 1 with hgdef
  have hg : Measurable g := measurable_const.indicator (hT hF)
  set κ1 : Z → ℝ≥0∞ := fun z => ∫⁻ h, g h ∂Q1 z with hκ1def
  set κ2 : Z → ℝ≥0∞ := fun z => ∫⁻ h, g h ∂Q2 z with hκ2def
  have hκ1 : Measurable κ1 := hg.lintegral_kernel
  have hκ2 : Measurable κ2 := hg.lintegral_kernel
  have hTH : MeasurableSet ((fun x => T (H x)) ⁻¹' F) := (hT.comp hH) hF
  have hP : ∀ M : Measure Ω, ∫⁻ x in N, g (H x) ∂M = M (N ∩ (fun x => T (H x)) ⁻¹' F) := by
    intro M
    have e : (fun x => g (H x)) = ((fun x => T (H x)) ⁻¹' F).indicator 1 := rfl
    rw [e, lintegral_indicator_one hTH, Measure.restrict_apply hTH, inter_comm]
  set Z0 : Set Z := {z | κ2 z = 0} with hZ0
  have hZ0m : MeasurableSet Z0 := hκ2 (measurableSet_singleton 0)
  set a : Z → ℝ≥0∞ := Z0.indicator 1 with hadef
  have ha : Measurable a := measurable_const.indicator hZ0m
  have hjoint : ∀ M : Measure Ω, ∫⁻ x, a (L (H x)) * g (H x) ∂M =
      (M.map H).map T (F ∩ ψ ⁻¹' Z0) := by
    intro M
    have hS : MeasurableSet (F ∩ ψ ⁻¹' Z0) := hF.inter (hψm hZ0m)
    have hS' : MeasurableSet (T ⁻¹' (F ∩ ψ ⁻¹' Z0)) := hT hS
    rw [Measure.map_apply hT hS, Measure.map_apply hH hS',
      ← lintegral_indicator_one (hH hS')]
    refine lintegral_congr fun x => ?_
    have e : a (L (H x)) * g (H x) =
        (T ⁻¹' (F ∩ ψ ⁻¹' Z0)).indicator (1 : X → ℝ≥0∞) (H x) := by
      have e1 : a (L (H x)) = (T ⁻¹' (ψ ⁻¹' Z0)).indicator (1 : X → ℝ≥0∞) (H x) := by
        rw [← hψ]
        rfl
      rw [e1, hgdef, preimage_inter, inter_comm (T ⁻¹' F), inter_indicator_one]
      rfl
    exact e
  have h2 : ∫⁻ x, a (L (H x)) * g (H x) ∂M2 = 0 := by
    rw [hcd2 a g ha hg]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun x => ?_)
    show a (L (H x)) * κ2 (L (H x)) = 0
    by_cases hz : L (H x) ∈ Z0
    · rw [show κ2 (L (H x)) = 0 from hz, mul_zero]
    · rw [hadef, indicator_of_notMem hz, zero_mul]
  have h1 : ∫⁻ x, a (L (H x)) * g (H x) ∂M1 = 0 := by
    rw [hjoint] at h2 ⊢
    exact hac2 h2
  rw [hcd1 a g ha hg] at h1
  have h1' : ∀ᵐ x ∂M1, a (L (H x)) * κ1 (L (H x)) = 0 :=
    (lintegral_eq_zero_iff ((ha.mul hκ1).comp (hL.comp hH))).1 h1
  rw [← hP M2, hci2 g hg]
  rw [← hP M1, hci1 g hg] at h
  refine pos_iff_ne_zero.2 fun h0 => h.ne' ?_
  have h3 : ∀ᵐ x ∂M2.restrict N, κ2 (L (H x)) = 0 :=
    (lintegral_eq_zero_iff (hκ2.comp (hL.comp hH))).1 h0
  have h4 : (M2.restrict N).map (L ∘ H) Z0ᶜ = 0 := by
    rw [Measure.map_apply (hL.comp hH) hZ0m.compl]
    exact ae_iff.1 h3
  have h5 := hac1 h4
  rw [Measure.map_apply (hL.comp hH) hZ0m.compl] at h5
  have h6 : ∀ᵐ x ∂M1.restrict N, κ2 (L (H x)) = 0 := ae_iff.2 h5
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [h6, ae_restrict_of_ae h1'] with x hx hx'
  have hz : L (H x) ∈ Z0 := hx
  rw [hadef, indicator_of_mem hz, Pi.one_apply, one_mul] at hx'
  exact hx'

/-! ### The field on a smaller window and the first stage -/

theorem exit_ac' {p : Seed} {U U' V O : Window} {m m' : ℂ → ℝ} (hp : p.good)
    (hU : properData U m) (hU' : properData U' m') (h0 : 0 ∈ points V)
    (hc : IsConnected (points V)) (hVO : insideCompactly V O) (hO : insideCompactly O U)
    (hO' : insideCompactly O U') :
    (exitJoint p m V U).map (fun x => (restrictField O x.2, x.1)) ≪
      (exitJoint p m' V U').map (fun x => (restrictField O x.2, x.1)) := by
  have hOU : O ≤ U := subset_closure.trans hO.2
  have hOU' : O ≤ U' := subset_closure.trans hO'.2
  have hV : exitWindow V U := ⟨h0, hc, hVO.1, hVO.2.trans hOU⟩
  have hV' : exitWindow V U' := ⟨h0, hc, hVO.1, hVO.2.trans hOU'⟩
  have hm : ∀ {W : Window}, O ≤ W →
      Measurable fun x : ExitPair W => (restrictField O x.2, x.1) := fun hOW =>
    ((N25_2.measurable_restrictField hOW).comp measurable_snd).prodMk measurable_fst
  refine Measure.AbsolutelyContinuous.mk fun A hA hz => ?_
  rw [Measure.map_apply (hm hOU) hA]
  rw [Measure.map_apply (hm hOU') hA] at hz
  let R : Fld O → PlaneRay → Prop := fun g e => (g, e) ∉ A
  obtain ⟨T, M₁, S⟩ := N22_1Fin.exists_setup hp hU h0 hO hVO
  obtain ⟨T', M₁', S'⟩ := N22_1Fin.exists_setup hp hU' h0 hO' hVO
  have h1 : RefAe p V O R := by
    refine lower_Q S' (S'.of_law (R := fun y => R (restrictField O y.2) y.1) ?_)
    rw [N22_1Fin.eq_exitJoint (N22_1Fin.uniqueExit p hp _ _ hU' V hV') S'.prescription]
    exact measure_eq_zero_iff_ae_notMem.1 hz
  have h2 : ∀ᵐ y ∂S.law, R (restrictField O y.2) y.1 := S.ae_law (upper_Q S h1)
  rw [N22_1Fin.eq_exitJoint (N22_1Fin.uniqueExit p hp _ _ hU V hV) S.prescription] at h2
  exact measure_eq_zero_iff_ae_notMem.2 h2

/-- The first stage is conditionally independent of the field, given the field on the second
window. -/
theorem ci_window {p : Seed} {m : ℂ → ℝ} (hp : p.good) (hU : properData Vw m)
    (M : Measure (Ray × Fld Vw)) [IsProbabilityMeasure M] (hM : maximal p Vw m = M)
    (hsnd : M.map Prod.snd = gffLaw Vw m) (hex : Exhausts Vw (exhauster Vw)) (k : ℕ)
    {f : PlaneRay → ℝ≥0∞} (hf : Measurable f) {g : Fld Vw → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, f (N25_1.localExit Vw (Wn 1) 0 x.1 k) * g x.2 ∂M =
      ∫⁻ x, f (N25_1.localExit Vw (Wn 1) 0 x.1 k) *
        ∫⁻ h, g h ∂condDistrib Prod.snd (restrictField (Wn 1) ∘ Prod.snd) M
          (restrictField (Wn 1) x.2) ∂M := by
  have hne : (Vw : Window) ≠ ⊤ := hU.2.2.2.1
  have hWU : Wn 1 ≤ Vw := subset_closure.trans (insideC_V 1).2
  set b : Background := Background.proper Vw m with hb
  have hfits : b.fits p :=
    ⟨Or.inl ⟨hU.1, hne, hU.2.2.2.2, rfl⟩, hU.2.1, fun h => absurd h hne⟩
  have hlaw : b.law = gffLaw Vw m := by
    unfold Background.law
    exact if_neg hne
  have hh : HasLawOn M (Prod.snd : Ray × Fld Vw → Fld b.U) b.law :=
    ⟨measurable_snd.aemeasurable, by rw [hlaw]; exact hsnd⟩
  have hfield : (fun w : ℂ => w + 0) = id := funext fun w => add_zero w
  have hS : RaySample b p M 0 0 (Prod.snd : Ray × Fld Vw → Fld b.U) Prod.fst := by
    refine ⟨hU.2.2.1, measurable_fst.aemeasurable, ?_⟩
    dsimp only
    rw [if_neg (show b.U ≠ ⊤ from hne)]
    have hz : around b.U 0 = Vw := N27_5.around_zero _
    rw [hz]
    have hm' : (fun w => b.m (w + 0) + 0 * p.σ) = m := by
      funext w
      show m (w + 0) + 0 * p.σ = m w
      rw [add_zero, zero_mul, add_zero]
    have hmv : (fun x : Ray × Fld Vw => (x.1, moveField (U := Vw) Vw 0 (0 * p.σ) x.2)) =
        id := by
      funext x
      have e : moveField (U := Vw) Vw 0 (0 * p.σ) x.2 = x.2 := by
        unfold moveField
        rw [hfield, zero_mul, N21_2.pullAdd_id_restrict le_rfl]
        exact N21_2.restrictField_self _
      rw [e]
      rfl
    refine ⟨?_, ?_⟩
    · show AEMeasurable (fun x : Ray × Fld Vw =>
        (x.1, moveField (U := Vw) Vw 0 (0 * p.σ) x.2)) M
      rw [hmv]
      exact aemeasurable_id
    · show M.map (fun x : Ray × Fld Vw => (x.1, moveField (U := Vw) Vw 0 (0 * p.σ) x.2)) = _
      rw [hmv, Measure.map_id, hm', hM]
  have h0W : (0 : ℂ) ∈ points (Wn 1) := by
    rw [points_Wn]
    exact zero_Wset 1
  have h := N25_1.condIndep_localExit (b := b) (P := M) (z₀ := 0) (θ := 0) (γ := Prod.fst)
    N25_1.n22_1_hyp hp hfits hh hS (W := Wn 1) hWU h0W
    (show Exhausts (around b.U 0) (exhauster (around b.U 0)) by
      rw [show around b.U 0 = Vw from N27_5.around_zero _]
      exact hex) k f g hf hg
  have hF : hh.1.mk (Prod.snd : Ray × Fld Vw → Fld b.U) =ᵐ[M] Prod.snd := hh.1.ae_eq_mk.symm
  have hshift : ∀ T : Fld b.U, N25_1.pinShift b p.r (Wn 1) T = 0 := fun T =>
    if_neg (show b.U ≠ ⊤ from hne)
  have hQ : condDistrib (hh.1.mk (Prod.snd : Ray × Fld Vw → Fld b.U))
      ((fun T : Fld b.U => b.gauge.localize (Wn 1) T) ∘ hh.1.mk Prod.snd) M =
      condDistrib Prod.snd (restrictField (Wn 1) ∘ Prod.snd) M := by
    refine condDistrib_congr hF ?_
    filter_upwards [hF] with x hx
    exact congrArg (restrictField (Wn 1)) hx
  have e1 : ∫⁻ x, f (N25_1.localExit Vw (Wn 1) 0 x.1 k) * g x.2 ∂M =
      ∫⁻ x, f (N25_1.localExit b.U (Wn 1) 0
        (Ray.addIndex x.1 (N25_1.pinShift b p.r (Wn 1) (hh.1.mk Prod.snd x))) k) *
          g (hh.1.mk Prod.snd x) ∂M := by
    refine lintegral_congr_ae ?_
    filter_upwards [hF] with x hx
    rw [hshift, N25_1.addIndex_zero, hx]
    rfl
  refine e1.trans (h.trans (lintegral_congr_ae ?_))
  filter_upwards [hF] with x hx
  rw [hshift, N25_1.addIndex_zero]
  erw [hQ]
  exact congrArg (fun y : Fld Vw => f (N25_1.localExit Vw (Wn 1) 0 x.1 k) *
    ∫⁻ T, g T ∂condDistrib Prod.snd (restrictField (Wn 1) ∘ Prod.snd) M
      (restrictField (Wn 1) y)) hx

/-- The nodes of the maximal law give fine rays. -/
theorem fine_ae (q : ℝ) (hk : flowing q) (m : ℂ → ℝ) (hU : properData Vw m)
    (hex : Exhausts Vw (exhauster Vw)) :
    ∀ᵐ x ∂maximal (Seed.flow q 0 0) Vw m, FineRay x.1 := by
  have hp := N27_1.flow_good' hk
  have h := N27_1.Q025.Items.Versions.proper_goodRay hp
    (show (Seed.flow q 0 0).q < 4 from hk.2) hU hex
  filter_upwards [good_ae q hk m hU, ae_of_ae_map measurable_fst.aemeasurable h] with x hg hx
  exact ⟨hg, N27_1.Q025.Items.Versions.usable_of_regular
    (N27_1.Q025.Items.Versions.regular_of_goodRay (U := hWin) (z := Complex.I) hex hx)⟩

/-- **The transport of a near landing keeps the integer of the landing.** -/
theorem transport_near_gap (q : ℝ) (hq : q ∈ Ioo (0:ℝ) 4) (L R c : ℝ) (u : ℂ) (hu1 : u.im = 1)
    (hfar : 3 * u.im < |u.re|) (hR : 0 < u.re → R = c) (hL : u.re < 0 → L = c) (j : ℤ)
    (h : 0 < maximal (Seed.flow q 0 0) Vw (fun _ => c)
      {y | NearRay Complex.I y.1 ∧ LandIdx Complex.I y.1 j}) :
    0 < ((maximal (Seed.flow q 0 0) (around hWin u)
      (fun w => R + (L - R) * ((w + u).arg / Real.pi))).map Prod.fst)
        {γ | NearRay u γ ∧ LandIdx u γ j} := by
  have hk : flowing q := ⟨hq.1, hq.2⟩
  have hp := N27_1.flow_good' hk
  set p := Seed.flow q 0 0 with hpdef
  set m1 : ℂ → ℝ := fun _ => c with hm1
  set m2 : ℂ → ℝ := fun w => R + (L - R) * ((w + u).arg / Real.pi) with hm2
  have hU1 : properData Vw m1 := N27_1.properData_aroundI c
  have hU2 : properData Vw m2 := by
    have hm : Harmonic (points hWin) (fun z : ℂ => R + (L - R) * (z.arg / Real.pi)) := by
      intro z hz
      have h := (Lib.N7_4.harmonicOnNhd_arg_H z hz).const_smul (c := (L - R) / Real.pi)
      have h2 := (InnerProductSpace.harmonicAt_const (x := z) R).add h
      have e : (fun z : ℂ => R + (L - R) * (z.arg / Real.pi)) =
          (fun _ => R) + ((L - R) / Real.pi) • fun w : ℂ => w.arg := by
        funext w
        simp [div_mul_eq_mul_div, mul_div_assoc]
      rw [e]; exact h2
    have hc : IsConnected (points hWin) :=
      ⟨⟨Complex.I, by show 0 < Complex.I.im; simp⟩, (convex_halfSpace_im_gt 0).isPreconnected⟩
    have huH : u ∈ points hWin := by show 0 < u.im; rw [hu1]; norm_num
    have h := Lib.N30_2Around.properData_around (U := hWin) (z := u) 0 Lib.N6_4Fin.greenian_hWin
      N27_1.hWin_ne_top hc hm huH
    rw [around_eq hu1] at h
    simpa only [add_zero] using h
  rw [around_eq hu1]
  obtain ⟨hex, -, -, hlaw1⟩ := N27_5.maximal_exit_law hp hU1
  obtain ⟨-, -, -, hlaw2⟩ := N27_5.maximal_exit_law hp hU2
  set M1 := maximal p Vw m1 with hM1
  set M2 := maximal p Vw m2 with hM2
  have hgood1 : ∀ᵐ x ∂M1, GoodRay x.1 := good_ae q hk m1 hU1
  have hgood2 : ∀ᵐ x ∂M2, GoodRay x.1 := good_ae q hk m2 hU2
  have hGraph : PlaneGraph p :=
    (N28_4Fin.graph28_3 N29_12Fin.frozen27_5 N28_2Proof.n28_2 hk).1
  have hreader : ∀ n, ∃ A : Window, A ≤ Wn (n+1) ∧ ∃ k : ModField A p.r → Curve,
      Measurable k ∧ ∀ J : Measure (ExitPair Vw), ExitPrescription p m1 (Wn n) J →
        ∀ᵐ x ∂J, k (reduceField p.r (restrictDist A x.2)) = x.1.exitPath (Wn n) := by
    intro n
    obtain ⟨A, hA, -, k, hkm, hkJ, -⟩ := N29_11.exit_reader_two_sided p hp (U := Vw) (V := Wn n)
      (O := Wn (n+1)) (m := m1) hU1 (exitW n (insideC_V n)) (exitW (n+1) (insideC_V (n+1)))
      (insideC_W n) hGraph
    exact ⟨A, hA, k, hkm, hkJ⟩
  choose A hA k hkm hkJ using hreader
  have hAV : ∀ n, A n ≤ Vw := fun n =>
    (hA n).trans (subset_closure.trans (insideC_V (n+1)).2)
  set D : ℕ → Fld Vw → Curve := fun n h =>
    (k n (reduceField p.r (restrictDist (A n) h))).map (translate Complex.I) with hD
  have hstarts : ∀ e : PlaneRay, e ∈ N22_1.PrefixRegular → Tendsto e.η atBot (𝓝 0) → e ∈ Starts :=
    fun e he h0 => starts_of ⟨he.1.1.1, he.1.1.2, he.1.2⟩ h0
  -- reading of the first family
  have h1 : ∀ n, ∀ᵐ x ∂M1,
      k n (reduceField p.r (restrictDist (A n) x.2)) = exitCurve (Wn n) (x.1 (jn n)) := by
    intro n
    have hV := exitW n (insideC_V n)
    have hl := hlaw1 (Wn n) (jn n) hV (jn_spec hex n)
    have hJ := hkJ n _ (N27_1.exitJoint_spec N30_2Fin.h22 hp hU1 hV)
    rw [← hl.2] at hJ
    filter_upwards [ae_of_ae_map hl.1 hJ, hgood1] with x hx hg
    have hreg := hg.reg (jn n)
    have hpc : N20_0.planeContinuous (x.1 (jn n)) = x.1 (jn n) := by
      unfold N20_0.planeContinuous
      rw [if_pos hreg.1]
    obtain ⟨hc, h0⟩ := ray_cont hex hg (jn n)
    have hst := hstarts _ hreg h0
    rw [hx, exitCurve_eq (Wn n) hst]
    change ((N20_0.planeContinuous (x.1 (jn n))).exitRay (Wn n)).exitPath (Wn n) = _
    rw [hpc]
    refine N35_1.exitPath_exitRay (by rw [points_Wn]; exact zero_Wset n)
      subset_rfl hc h0 ⟨_, by rw [points_Wn]; exact (exit_W hex hg n).1⟩
  -- the exit ray of a regular stage
  have hexit : ∀ (γ : Ray), GoodRay γ → ∀ n,
      exitCurve (Wn n) ((N20_0.planeContinuous (γ (jn n))).exitRay (Wn n)) =
        exitCurve (Wn n) (γ (jn n)) := by
    intro γ hg n
    have hreg := hg.reg (jn n)
    have hpc : N20_0.planeContinuous (γ (jn n)) = γ (jn n) := by
      unfold N20_0.planeContinuous
      rw [if_pos hreg.1]
    obtain ⟨hc, h0⟩ := ray_cont hex hg (jn n)
    have hst := hstarts _ hreg h0
    rw [hpc]
    have hst' : (γ (jn n)).exitRay (Wn n) ∈ Starts := by
      have hm : Continuous (min ((γ (jn n)).exitTime (Wn n))) :=
        continuous_const.min continuous_id
      refine starts_of ⟨hreg.1.1.1.comp hm, hreg.1.1.2.comp hm, hreg.1.2.comp hm⟩ ?_
      refine h0.congr' ?_
      filter_upwards [eventually_le_atBot ((γ (jn n)).exitTime (Wn n))] with t ht
      show _ = (γ (jn n)).η (min ((γ (jn n)).exitTime (Wn n)) t)
      rw [min_eq_right ht]
    rw [exitCurve_eq (Wn n) hst', exitCurve_eq (Wn n) hst]
    refine N35_1.exitPath_exitRay (by rw [points_Wn]; exact zero_Wset n)
      subset_rfl hc h0 ⟨_, by rw [points_Wn]; exact (exit_W hex hg n).1⟩
  -- transfer to the second family
  have h2 : ∀ n, ∀ᵐ x ∂M2,
      k n (reduceField p.r (restrictDist (A n) x.2)) = exitCurve (Wn n) (x.1 (jn n)) := by
    intro n
    have hV := exitW n (insideC_V n)
    have hl1 := hlaw1 (Wn n) (jn n) hV (jn_spec hex n)
    have hl2 := hlaw2 (Wn n) (jn n) hV (jn_spec hex n)
    set J1 := exitJoint p m1 (Wn n) Vw with hJ1
    set J2 := exitJoint p m2 (Wn n) Vw with hJ2
    have hOV : Wn (n+1) ≤ Vw := subset_closure.trans (insideC_V (n+1)).2
    have hres : ∀ h : Fld Vw, restrictDist (A n) (restrictField (Wn (n+1)) h) =
        restrictDist (A n) h := fun h => by
      rw [N25_2.restrictField_eq hOV, N25_2.restrictDist_restrictDist (hA n) hOV]
    have hkmeas : Measurable fun z : Fld (Wn (n+1)) =>
        k n (reduceField p.r (restrictDist (A n) z)) :=
      (hkm n).comp ((show Measurable (reduceField (U := A n) p.r) from fun _ h => h).comp
        (InteractingSLE.GFF.measurable_restrictDist (A n)))
    set E : Set (Fld (Wn (n+1)) × Curve) :=
      {z | k n (reduceField p.r (restrictDist (A n) z.1)) = z.2} with hE
    have hEm : MeasurableSet E := measurableSet_eq_fun (hkmeas.comp measurable_fst) measurable_snd
    have hkmeas' : Measurable fun x : ExitPair Vw =>
        k n (reduceField p.r (restrictDist (A n) x.2)) :=
      (hkm n).comp ((show Measurable (reduceField (U := A n) p.r) from fun _ h => h).comp
        ((InteractingSLE.GFF.measurable_restrictDist (A n)).comp measurable_snd))
    have hF : MeasurableSet {x : ExitPair Vw |
        k n (reduceField p.r (restrictDist (A n) x.2)) = exitCurve (Wn n) x.1} :=
      measurableSet_eq_fun hkmeas' ((measurable_exitCurve (Wn n)).comp measurable_fst)
    have hJ1a : ∀ᵐ x ∂J1,
        k n (reduceField p.r (restrictDist (A n) x.2)) = exitCurve (Wn n) x.1 := by
      rw [← hl1.2]
      refine (ae_map_iff hl1.1 hF).2 ?_
      filter_upwards [h1 n, hgood1] with x hx hg
      change _ = exitCurve (Wn n) ((N20_0.planeContinuous (x.1 (jn n))).exitRay (Wn n))
      rw [hexit x.1 hg n]
      exact hx
    have hac := N27_5Fin.exit_ac hp (U := Vw) (U' := Vw) (V := Wn n) (O := Wn (n+1))
      (m := m2) (m' := m1) hU2 hU1 (by rw [points_Wn]; exact zero_Wset n)
      (exitW n (insideC_V n)).2.1 (insideC_W n) (insideC_V (n+1)) (insideC_V (n+1))
    have hobs : Measurable (N27_5Fin.obs (U := Vw) (Wn n) (Wn (n+1))) :=
      N27_5Fin.measurable_obs hOV
    have hE1 : ∀ᵐ z ∂J1.map (N27_5Fin.obs (Wn n) (Wn (n+1))), z ∈ E := by
      refine (ae_map_iff hobs.aemeasurable hEm).2 ?_
      filter_upwards [hJ1a] with x hx
      show k n (reduceField p.r (restrictDist (A n) (restrictField (Wn (n+1)) x.2))) =
        exitCurve (Wn n) x.1
      rw [hres]; exact hx
    have hE2 := (ae_map_iff hobs.aemeasurable hEm).1 (hac.ae_le hE1)
    have hJ2a : ∀ᵐ x ∂J2,
        k n (reduceField p.r (restrictDist (A n) x.2)) = exitCurve (Wn n) x.1 := by
      filter_upwards [hE2] with x hx
      have hx' : k n (reduceField p.r (restrictDist (A n) (restrictField (Wn (n+1)) x.2))) =
        exitCurve (Wn n) x.1 := hx
      rwa [hres] at hx'
    rw [← hl2.2] at hJ2a
    filter_upwards [ae_of_ae_map hl2.1 hJ2a, hgood2] with x hx hg
    rw [hx]
    exact hexit x.1 hg n
  have hread : ∀ (M : Measure (Ray × Fld Vw)), (∀ᵐ x ∂M, GoodRay x.1) →
      (∀ n, ∀ᵐ x ∂M,
        k n (reduceField p.r (restrictDist (A n) x.2)) = exitCurve (Wn n) (x.1 (jn n))) →
      ∀ᵐ x ∂M, (dseq x.1 ∈ event ↔ (fun n => D n x.2) ∈ event) := by
    intro M _ h
    filter_upwards [ae_all_iff.2 h] with x hx
    have e : dseq x.1 = fun n => D n x.2 := by
      funext n
      rw [hD]
      beta_reduce
      rw [hx n]
      rfl
    rw [e]
  -- the two field laws on the window
  have hs1 : M1.map Prod.snd = gffLaw Vw m1 := snd_law q hk m1 hU1 hex
  have hs2 : M2.map Prod.snd = gffLaw Vw m2 := snd_law q hk m2 hU2 hex
  set C : Corridor := ⟨win (H ∩ Metric.ball 0 (23/8)), win (H ∩ Metric.ball 0 (11/4)), -1, 1,
    fun z => z - Complex.I, fun _ => 0⟩ with hC
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hpo : points C.outer = H ∩ Metric.ball 0 (23/8) := (hHo.inter Metric.isOpen_ball).interior_eq
  have hpb : points C.obs = H ∩ Metric.ball 0 (11/4) := (hHo.inter Metric.isOpen_ball).interior_eq
  have hconn : ∀ r : ℝ, 1 < r → IsConnected (H ∩ Metric.ball (0:ℂ) r) := fun r hr => by
    refine ⟨⟨Complex.I, show 0 < Complex.I.im by simp, ?_⟩,
      ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected⟩
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_I]; exact hr
  have hcontact : ∀ x : ℝ, x ∈ C.contacts → |x| ≤ 11/4 := by
    intro x hx
    have h1 : (x:ℂ) ∈ closure (points C.obs) := hx
    rw [hpb] at h1
    have h2 := Metric.closure_ball_subset_closedBall (closure_mono inter_subset_right h1)
    rwa [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at h2
  have hIoo : Ioo (-2:ℝ) 2 ⊆ C.contacts := by
    intro x hx
    show (x:ℂ) ∈ closure (points C.obs)
    rw [hpb]
    have hlim : Tendsto (fun s : ℝ => (x:ℂ) + s * Complex.I) (𝓝[>] 0) (𝓝 (x:ℂ)) := by
      have h : Continuous fun s : ℝ => (x:ℂ) + s * Complex.I :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have := h.tendsto 0
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)] with s hs
    refine ⟨?_, ?_⟩
    · show 0 < ((x:ℂ) + s * Complex.I).im
      simpa using hs.1
    · rw [Metric.mem_ball, dist_zero_right]
      refine lt_of_le_of_lt (norm_add_le _ _) ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs.1]
      have := abs_lt.2 hx
      linarith [hs.2]
  have hfV : ∀ z ∈ H, z - Complex.I ∈ points Vw := by
    intro z hz
    refine N27_1.mem_aroundI.2 ?_
    have h : 0 < z.im := hz
    rw [Complex.sub_im, Complex.I_im]; linarith
  have hfits : C.fits Vw := by
    refine ⟨hU1.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hpo]; exact ⟨hHo.inter Metric.isOpen_ball, hconn _ (by norm_num)⟩
    · rw [hpo]; exact inter_subset_left
    · rw [hpb]; exact ⟨hHo.inter Metric.isOpen_ball, hconn _ (by norm_num)⟩
    · rw [hpb]
      exact (isCompact_closedBall (0:ℂ) (11/4)).of_isClosed_subset isClosed_closure
        ((closure_mono inter_subset_right).trans Metric.closure_ball_subset_closedBall)
    · rw [hpb, hpo]
      rintro z ⟨hz, hzH⟩
      have h2 := Metric.closure_ball_subset_closedBall (closure_mono inter_subset_right hz)
      exact ⟨hzH, Metric.closedBall_subset_ball (by norm_num) h2⟩
    · rw [hpb, hpo]
      exact inter_subset_inter_right _ (Metric.ball_subset_ball (by norm_num))
    · show (-1:ℝ) ≠ 1
      norm_num
    · exact interior_maximal hIoo isOpen_Ioo (show (-1:ℝ) ∈ Ioo (-2:ℝ) 2 by norm_num)
    · exact interior_maximal hIoo isOpen_Ioo (show (1:ℝ) ∈ Ioo (-2:ℝ) 2 by norm_num)
    · exact (differentiable_id.sub_const _).differentiableOn
    · exact sub_left_injective.injOn
    · intro z hz
      rw [hpo] at hz
      exact hfV z hz.1
    · refine ⟨continuousOn_const, fun z _ => ?_⟩
      have e : deriv C.f z = 1 := ((hasDerivAt_id z).sub_const Complex.I).deriv
      rw [e]
      refine ⟨one_ne_zero, ?_⟩
      rw [norm_one, Complex.ofReal_one, one_mul]
      show (1:ℂ) = cis 0
      simp [cis]
    · intro x hx
      have hx' := hcontact x hx
      refine ⟨1/16, by norm_num, ?_, ?_⟩
      · rw [hpo]
        rintro z ⟨hz1, hz2⟩
        refine ⟨hz2, ?_⟩
        rw [Metric.mem_ball] at hz1 ⊢
        have h3 := dist_triangle z (x:ℂ) 0
        rw [dist_zero_right (x:ℂ), Complex.norm_real, Real.norm_eq_abs] at h3
        linarith
      · intro t _ K hK hKc
        have ht : (t:ℂ) - Complex.I ∉ K := fun h => by
          have h2 := N27_1.mem_aroundI.1 (hK h)
          simp at h2
        have h3 : Tendsto (fun z : ℂ => z - Complex.I) (𝓝[H] (t:ℂ)) (𝓝 ((t:ℂ) - Complex.I)) :=
          ((continuous_id.sub continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
        exact h3.eventually (hKc.isClosed.isOpen_compl.mem_nhds ht)
  set lm : ℝ := Real.pi / Real.sqrt q with hlm
  have hlm0 : 0 < lm := div_pos Real.pi_pos (Real.sqrt_pos.2 hq.1)
  set w : Word := ⟨[(0, -1 - c/lm)], [(0, c/lm - 1)]⟩ with hw
  have hword : w.ordered := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b _
      have : a = b := by
        have h1 : w.left.length = 1 := rfl
        exact Fin.ext (by have := a.2; have := b.2; omega)
      rw [this]
    · intro i
      have h1 : w.left.length = 1 := rfl
      have e : i = ⟨0, by omega⟩ := Fin.ext (by have := i.2; omega)
      rw [e]; exact le_of_eq rfl
    · intro a b _
      have : a = b := by
        have h1 : w.right.length = 1 := rfl
        exact Fin.ext (by have := a.2; have := b.2; omega)
      rw [this]
    · intro i
      have h1 : w.right.length = 1 := rfl
      have e : i = ⟨0, by omega⟩ := Fin.ext (by have := i.2; omega)
      rw [e]; exact le_of_eq rfl
  have hheights : ∀ x : ℝ, x ≠ 0 → w.heights q x = c := by
    intro x hx
    have hl1 : w.left.length = 1 := rfl
    have hr1 : w.right.length = 1 := rfl
    have hxL : ∀ i, w.xL i = 0 ∧ w.ρL i = -1 - c/lm := fun i => by
      have e : i = ⟨0, by omega⟩ := Fin.ext (by have := i.2; omega)
      rw [e]; exact ⟨rfl, rfl⟩
    have hxR : ∀ i, w.xR i = 0 ∧ w.ρR i = c/lm - 1 := fun i => by
      have e : i = ⟨0, by omega⟩ := Fin.ext (by have := i.2; omega)
      rw [e]; exact ⟨rfl, rfl⟩
    have hsum : ∀ (n : ℕ) (hn : n = 1) (f : Fin n → ℝ) (a : ℝ), (∀ i, f i = a) →
        ∑ i, f i = a := by
      intro n hn f a hf
      subst hn
      simp [hf]
    unfold Word.heights InteractingSLE.forceBoundaryData
    rcases lt_or_gt_of_ne hx with h | h
    · rw [if_pos h, Finset.filter_true_of_mem (fun i _ => by rw [(hxL i).1]; exact h),
        hsum _ hl1 w.ρL _ fun i => (hxL i).2, ← hlm]
      rw [show -(Real.pi / Real.sqrt q) = -lm from rfl]
      field_simp
      ring
    · rw [if_neg (not_lt.2 h.le), Finset.filter_true_of_mem (fun i _ => by
        rw [(hxR i).1]; exact h.le), hsum _ hr1 w.ρR _ fun i => (hxR i).2]
      rw [show Real.pi / Real.sqrt q = lm from rfl]
      field_simp
      ring
  have hmean : ∀ z ∈ H, w.mean q z = c := by
    have hspec := Lib.N4_1.mean_spec' q w
    obtain ⟨v, hv, huniq⟩ :=
      InteractingSLE.existsUnique_isBoundedHarmonicExtension_forceBoundaryData
        (κ := q) (ρL := w.ρL) (ρR := w.ρR) (vL := w.xL) (vR := w.xR)
    have hcst : InteractingSLE.IsBoundedHarmonicExtension (w.heights q) w.marks (fun _ => c) := by
      refine ⟨fun z _ => InnerProductSpace.harmonicAt_const c, ⟨|c|, fun _ _ => le_rfl⟩, ?_⟩
      intro x hx
      have hx0 : x ≠ 0 := fun h => hx (by rw [h]; exact mem_insert _ _)
      rw [hheights x hx0]
      exact tendsto_const_nhds
    intro z hz
    exact (huniq _ hspec hz).trans (huniq _ hcst hz).symm
  have hHev : ∀ t : ℂ, ∀ᶠ z in 𝓝[H] t, z ∈ H := fun t => self_mem_nhdsWithin
  have hmatch1 : C.matched q w m1 := by
    intro x _
    refine ⟨1, one_pos, fun t _ => ?_⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hHev t] with z hz
    show (0:ℝ) = c - chi q * 0 - w.mean q z
    rw [hmean z hz]; ring
  have hmatch2 : C.matched q w m2 := by
    intro x hx
    have hx' := hcontact x hx
    refine ⟨1/16, by norm_num, fun t ht => ?_⟩
    have htabs : |t| < 23/8 := by
      have h1 : |t - x| < 1/16 := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h2 := abs_sub_abs_le_abs_sub t x
      linarith
    obtain ⟨ht1, ht2⟩ := abs_lt.1 htabs
    set a : ℝ := u.re with ha
    have hua : u = (a:ℂ) + Complex.I := Complex.ext (by simp [ha]) (by simp [hu1])
    have hfar' : 3 < |a| := by rwa [hu1, mul_one] at hfar
    have hval : ∀ z : ℂ, m2 (C.f z) = R + (L - R) * ((z + a).arg / Real.pi) := by
      intro z
      show R + (L - R) * ((z - Complex.I + u).arg / Real.pi) = _
      rw [show z - Complex.I + u = z + (a:ℂ) by rw [hua]; ring]
    have htend : Tendsto (fun z : ℂ => R + (L - R) * ((z + a).arg / Real.pi)) (𝓝[H] (t:ℂ))
        (𝓝 c) := by
      have hshift : Tendsto (fun z : ℂ => z + (a:ℂ)) (𝓝[H] (t:ℂ)) (𝓝 (((t + a : ℝ)) : ℂ)) := by
        have h : Continuous fun z : ℂ => z + (a:ℂ) := continuous_id.add continuous_const
        have := (h.tendsto (t:ℂ)).mono_left (nhdsWithin_le_nhds (s := H))
        rwa [← Complex.ofReal_add] at this
      rcases lt_abs.1 hfar' with hpos | hneg
      · have hta : 0 < t + a := by linarith
        have h1 : Tendsto (fun z : ℂ => (z + a).arg) (𝓝[H] (t:ℂ)) (𝓝 0) := by
          have h2 := (Complex.continuousAt_arg (x := ((t + a : ℝ) : ℂ))
            (Complex.ofReal_mem_slitPlane.2 hta)).tendsto.comp hshift
          rwa [Complex.arg_ofReal_of_nonneg hta.le] at h2
        have h3 := ((h1.div_const Real.pi).const_mul (L - R)).const_add R
        rw [zero_div, mul_zero, add_zero, hR (by linarith)] at h3
        rw [hR (by linarith)]
        exact h3
      · have hta : t + a < 0 := by linarith
        have h1 : Tendsto (fun z : ℂ => (z + a).arg) (𝓝[H] (t:ℂ)) (𝓝 Real.pi) := by
          have h2 : Tendsto (fun z : ℂ => z + (a:ℂ)) (𝓝[H] (t:ℂ))
              (𝓝[{z : ℂ | 0 ≤ z.im}] (((t + a : ℝ)) : ℂ)) := by
            refine tendsto_nhdsWithin_iff.2 ⟨hshift, ?_⟩
            filter_upwards [hHev t] with z hz
            have h : 0 < z.im := hz
            show 0 ≤ (z + (a:ℂ)).im
            rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact h.le
          exact (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
            (z := ((t + a : ℝ) : ℂ)) (by simpa using hta) (by simp)).comp h2
        have h3 := ((h1.div_const Real.pi).const_mul (L - R)).const_add R
        rw [div_self Real.pi_ne_zero, mul_one, add_sub_cancel] at h3
        rw [← hL (by linarith)]
        exact h3
    have h4 := htend.sub_const c
    rw [sub_self] at h4
    refine h4.congr' ?_
    filter_upwards [hHev t] with z hz
    show R + (L - R) * ((z + a).arg / Real.pi) - c = m2 (C.f z) - chi q * 0 - w.mean q z
    rw [hval, hmean z hz]; ring
  have hcomp := (IGBlueprint.n4_1 q hq.1).2
  have he1 := hcomp C Vw w m1 hfits hword hU1.2.2.2.2 hmatch1
  have he2 := hcomp C Vw w m2 hfits hword hU2.2.2.2.2 hmatch2
  set Tm : Fld Vw → Fld C.obs := coordField C.obs C.f C.a (chi q) with hTm
  have hac : (gffLaw Vw m1).map Tm ≪ (gffLaw Vw m2).map Tm := he1.1.trans he2.2
  have hBV : ∀ n z, z ∈ points (A n) → z + Complex.I ∈ points C.obs := by
    intro n z hz
    have h1 : z ∈ Wset (n+1) := by
      rw [← points_Wn]; exact hA n hz
    rw [hpb]
    refine ⟨?_, ?_⟩
    · have := Wset_im h1
      show 0 < (z + Complex.I).im
      rw [Complex.add_im, Complex.I_im]; linarith
    · have h2 := h1.2
      rw [Metric.mem_ball, Complex.dist_eq, sub_neg_eq_add] at h2
      rw [Metric.mem_ball, dist_zero_right]
      linarith [(third (n+1)).1]
  have hfo : DifferentiableOn ℂ C.f (points C.obs) := (differentiable_id.sub_const _).differentiableOn
  have hfm : MapsTo C.f (points C.obs) (points Vw) := by
    intro z hz
    rw [hpb] at hz
    exact hfV z hz.1
  have hgd : ∀ n, DifferentiableOn ℂ (fun z : ℂ => z + Complex.I) (points (A n)) := fun n =>
    (differentiable_id.add_const _).differentiableOn
  have hcoord : ∀ n (h : Fld Vw),
      pullAdd (A n) (fun z => z + Complex.I) (fun _ => 0) (Tm h) = restrictDist (A n) h := by
    intro n h
    have h1 := N4_6FieldCompose.pullAdd_comp (U := Vw) (V := C.obs) (W := A n) (f := C.f)
      (g := fun z => z + Complex.I) (a := fun z => -chi q * C.a z) (b := fun _ => 0)
      hfo sub_left_injective.injOn hfm
      (show ContinuousOn (fun z => -chi q * C.a z) (points C.obs) from
        (continuousOn_const : ContinuousOn (fun _ : ℂ => -chi q * (0:ℝ)) (points C.obs)))
      (hgd n) (add_left_injective _).injOn (hBV n) continuousOn_const h
    have h2 : (C.f ∘ fun z => z + Complex.I) = id := by
      funext z
      show z + Complex.I - Complex.I = z
      ring
    have h3 : (fun z => (fun z => -chi q * C.a z) ((fun z => z + Complex.I) z) + (0:ℝ)) =
        fun _ => 0 := by
      funext z
      show -chi q * 0 + 0 = 0
      ring
    change pullAdd (A n) (fun z => z + Complex.I) (fun _ => 0)
      (pullAdd C.obs C.f (fun z => -chi q * C.a z) h) = _
    rw [h1, h2, h3, N21_2.pullAdd_id_restrict (hAV n), N25_2.restrictField_eq (hAV n)]
  set D' : Fld C.obs → ℕ → Curve := fun g n =>
    (k n (reduceField p.r (pullAdd (A n) (fun z => z + Complex.I) (fun _ => 0) g))).map
      (translate Complex.I) with hD'
  have hD'm : Measurable D' := by
    refine measurable_pi_iff.2 fun n => measurable_toSeed.comp ((hkm n).comp
      ((show Measurable (reduceField (U := A n) p.r) from fun _ h => h).comp ?_))
    have hm := N27_1.CorridorPlace.measurable_coordField (U := C.obs) (V := A n)
      (f := fun z => z + Complex.I) (a := fun _ => (0:ℝ)) 0 (hgd n) (add_left_injective _).injOn
      (hBV n) continuousOn_const
    have e : coordField (U := C.obs) (A n) (fun z => z + Complex.I) (fun _ => (0:ℝ)) 0 =
        pullAdd (A n) (fun z => z + Complex.I) (fun _ => 0) := by
      funext g
      show pullAdd (A n) (fun z => z + Complex.I) (fun _ => -(0:ℝ) * 0) g = _
      rw [mul_zero]
    rwa [e] at hm
  have hTmm : Measurable Tm := by
    exact N27_1.CorridorPlace.measurable_coordField (chi q) hfo sub_left_injective.injOn hfm continuousOn_const
  have hDD : ∀ h : Fld Vw, (fun n => D n h) = D' (Tm h) := by
    intro h
    funext n
    rw [hD, hD']
    beta_reduce
    rw [hcoord n h]
  set G : Set (Fld C.obs) := D' ⁻¹' event with hG
  have hGm : MeasurableSet G := hD'm measurableSet_event
  have hsame : ∀ (M : Measure (Ray × Fld Vw)) (m : ℂ → ℝ), M.map Prod.snd = gffLaw Vw m →
      (∀ᵐ x ∂M, (dseq x.1 ∈ event ↔ (fun n => D n x.2) ∈ event)) →
      M {x | dseq x.1 ∈ event} = (gffLaw Vw m).map Tm G := by
    intro M m hs hr
    rw [Measure.map_apply hTmm hGm, ← hs, Measure.map_apply measurable_snd (hTmm hGm)]
    refine measure_congr ?_
    filter_upwards [hr] with x hx
    have e : (dseq x.1 ∈ event) = (Tm x.2 ∈ G) := by
      rw [hG, mem_preimage, ← hDD]
      exact propext hx
    exact e
  have hm1' := hsame M1 m1 hs1 (hread M1 hgood1 h1)
  have hm2' := hsame M2 m2 hs2 (hread M2 hgood2 h2)
  -- the integer of the landing
  have hprob1 : IsProbabilityMeasure M1 := (N27_5.maximal_exit_law hp hU1).2.1
  have hprob2 : IsProbabilityMeasure M2 := (N27_5.maximal_exit_law hp hU2).2.1
  have hfine1 : ∀ᵐ x ∂M1, FineRay x.1 := fine_ae q hk m1 hU1 hex
  have hfine2 : ∀ᵐ x ∂M2, FineRay x.1 := fine_ae q hk m2 hU2 hex
  obtain ⟨Rd, hr⟩ := N27_1.Q025.Items.WallReadout.clockReader Vw
  obtain ⟨Ang, ha⟩ := N27_1.Q025.Items.WallReadout.angleReader hr
  obtain ⟨n0, hn0⟩ : ∃ n0 : ℤ, 0 < M1 {x | (NearRay Complex.I x.1 ∧ LandIdx Complex.I x.1 j) ∧
      num x.1 = n0} := by
    by_contra hc
    simp only [not_exists, not_lt, nonpos_iff_eq_zero] at hc
    refine h.ne' ?_
    have e : {y : Ray × Fld Vw | NearRay Complex.I y.1 ∧ LandIdx Complex.I y.1 j} =
        ⋃ n0 : ℤ, {x | (NearRay Complex.I x.1 ∧ LandIdx Complex.I x.1 j) ∧ num x.1 = n0} := by
      ext x
      simp only [mem_setOf_eq, mem_iUnion]
      exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
    rw [e]
    exact measure_iUnion_null hc
  set k0 : ℤ := j - n0 with hk0
  have hfine : ∀ᵐ x ∂(M1 + M2), FineRay x.1 := ae_add_measure_iff.2 ⟨hfine1, hfine2⟩
  obtain ⟨B, hBm, hB⟩ := separate hex hr ha (M1 + M2) hfine k0
  obtain ⟨hB1, hB2⟩ := ae_add_measure_iff.1 hB
  set N : Set (Ray × Fld Vw) := {x | num (dec (enc x.1)) = n0} with hN
  have hNm : MeasurableSet N :=
    (measurable_num_dec.comp (measurable_enc.comp measurable_fst)) (measurableSet_singleton n0)
  set F : Set (Fld C.obs) := D' ⁻¹' (B ∩ event) with hF
  have hFm : MeasurableSet F := hD'm (hBm.inter measurableSet_event)
  have hread' : ∀ (M : Measure (Ray × Fld Vw)), (∀ᵐ x ∂M, GoodRay x.1) →
      (∀ n, ∀ᵐ x ∂M,
        k n (reduceField p.r (restrictDist (A n) x.2)) = exitCurve (Wn n) (x.1 (jn n))) →
      ∀ᵐ x ∂M, dseq x.1 = D' (Tm x.2) := by
    intro M _ h
    filter_upwards [ae_all_iff.2 h] with x hx
    rw [← hDD]
    funext n
    rw [hD]
    beta_reduce
    rw [hx n]
    rfl
  -- the second window
  have hO1 : insideCompactly (Wn 1) Vw := insideC_V 1
  have h0O : (0 : ℂ) ∈ points (Wn 1) := by
    rw [points_Wn]
    exact zero_Wset 1
  have hcomp1 : points (N25_1.aroundComp (Wn 1) 0) = points (Wn 1) := by
    show connectedComponentIn (points (around (Wn 1) 0)) 0 = _
    rw [N27_5.around_zero]
    exact (exitW 1 (insideC_V 1)).2.1.isPreconnected.connectedComponentIn h0O
  have hcomp := N25_1.exhausts_aroundComp h0O
  obtain ⟨kk, hkk⟩ : ∃ kk, closure (points (Wn 0)) ⊆
      points (exhauster (N25_1.aroundComp (Wn 1) 0) kk) :=
    N25_1Fin.exists_level hcomp ⟨(insideC_W 0).1, by rw [hcomp1]; exact (insideC_W 0).2⟩
  set Bw : Window := exhauster (N25_1.aroundComp (Wn 1) 0) kk with hBw
  have hBwV : insideCompactly Bw Vw := by
    have h1 := (hcomp.1 kk).1.2.2
    rw [← hBw] at h1
    refine ⟨h1.1, h1.2.trans ?_⟩
    rw [hcomp1]
    exact subset_closure.trans hO1.2
  obtain ⟨lv, hlv⟩ := N25_1Fin.exists_level hex hBwV
  set iB : ℕ := sInf {i | insideCompactly Bw (exhauster Vw i)} with hiB
  have hiBm : insideCompactly Bw (exhauster Vw iB) :=
    Nat.sInf_mem (s := {i | insideCompactly Bw (exhauster Vw i)}) ⟨lv, hBwV.1, hlv⟩
  have hstage : ∀ (γ : Ray), N25_1.localExit Vw (Wn 1) 0 γ kk = (γ iB).exitRay Bw := by
    intro γ
    unfold N25_1.localExit
    rw [if_pos h0O, N27_5.around_zero]
    rfl
  set fN : PlaneRay → ℝ≥0∞ := {e | numE e = n0}.indicator 1 with hfN
  have hfNm : Measurable fN := measurable_one.indicator (measurable_numE (measurableSet_singleton n0))
  have hfae : ∀ (M : Measure (Ray × Fld Vw)), (∀ᵐ x ∂M, FineRay x.1) →
      ∀ᵐ x ∂M, fN (N25_1.localExit Vw (Wn 1) 0 x.1 kk) = N.indicator (1 : Ray × Fld Vw → ℝ≥0∞) x := by
    intro M hM
    filter_upwards [hM] with x hx
    have e1 : numE (N25_1.localExit Vw (Wn 1) 0 x.1 kk) = num x.1 := by
      rw [hstage]
      exact numE_later hex hx.good hx.use (subset_closure.trans hkk)
        (subset_closure.trans hiBm.2)
    have e2 : (N25_1.localExit Vw (Wn 1) 0 x.1 kk ∈ {e | numE e = n0}) = (x ∈ N) := by
      show (numE _ = n0) = (num (dec (enc x.1)) = n0)
      rw [e1, dec_enc hx.good]
    by_cases hxN : x ∈ N
    · rw [hfN, indicator_of_mem hxN, indicator_of_mem (e2 ▸ hxN)]
      rfl
    · rw [hfN, indicator_of_notMem hxN, indicator_of_notMem (e2 ▸ hxN)]
  have hci : ∀ (M : Measure (Ray × Fld Vw)) [IsProbabilityMeasure M] (m : ℂ → ℝ),
      properData Vw m → maximal p Vw m = M → M.map Prod.snd = gffLaw Vw m →
      (∀ᵐ x ∂M, FineRay x.1) → ∀ g : Fld Vw → ℝ≥0∞, Measurable g →
      ∫⁻ x in N, g x.2 ∂M = ∫⁻ x in N, ∫⁻ h, g h ∂condDistrib Prod.snd
        (restrictField (Wn 1) ∘ Prod.snd) M (restrictField (Wn 1) x.2) ∂M := by
    intro M _ m hm hM hs hfM g hg
    have h := ci_window hp hm M hM hs hex kk hfNm hg
    have key : ∀ φ : Ray × Fld Vw → ℝ≥0∞,
        ∫⁻ x, fN (N25_1.localExit Vw (Wn 1) 0 x.1 kk) * φ x ∂M = ∫⁻ x in N, φ x ∂M := by
      intro φ
      rw [← lintegral_indicator hNm]
      refine lintegral_congr_ae ?_
      filter_upwards [hfae M hfM] with x hx
      rw [hx]
      by_cases hxN : x ∈ N
      · rw [indicator_of_mem hxN, indicator_of_mem hxN, Pi.one_apply, one_mul]
      · rw [indicator_of_notMem hxN, indicator_of_notMem hxN, zero_mul]
    rwa [key, key] at h
  -- the laws on the second window, with the lift fixed
  have hOV : Wn 1 ≤ Vw := subset_closure.trans hO1.2
  have hLm : Measurable fun h : Fld Vw => restrictField (Wn 1) h :=
    N25_2.measurable_restrictField hOV
  set obs' : ExitPair Vw → Fld (Wn 1) × PlaneRay := fun x => (restrictField (Wn 1) x.2, x.1)
    with hobs'
  have hobsm : Measurable obs' := (hLm.comp measurable_snd).prodMk measurable_fst
  have hlaw : ∀ (M : Measure (Ray × Fld Vw)) (m : ℂ → ℝ), (∀ᵐ x ∂M, FineRay x.1) →
      HasLawOn M (fun x => ((N20_0.planeContinuous (x.1 (jn 0))).exitRay (Wn 0), x.2))
        (exitJoint p m (Wn 0) Vw) → ∀ S : Set (Fld (Wn 1)), MeasurableSet S →
      (M.restrict N).map (fun x => restrictField (Wn 1) x.2) S =
        (exitJoint p m (Wn 0) Vw).map obs' (S ×ˢ {e | numE e = n0}) := by
    intro M m hfM hl S hS
    have hSN : MeasurableSet (S ×ˢ {e : PlaneRay | numE e = n0}) :=
      hS.prod (measurable_numE (measurableSet_singleton n0))
    have hmS : Measurable fun x : Ray × Fld Vw => restrictField (Wn 1) x.2 :=
      hLm.comp measurable_snd
    rw [Measure.map_apply hmS hS, Measure.restrict_apply (hmS hS), Measure.map_apply hobsm hSN,
      ← hl.2, Measure.map_apply_of_aemeasurable hl.1 (hobsm hSN)]
    refine measure_congr ?_
    filter_upwards [hfM] with x hx
    have e1 := numE_first hex hx.good
    refine propext ?_
    show (restrictField (Wn 1) x.2 ∈ S ∧ num (dec (enc x.1)) = n0) ↔
      (restrictField (Wn 1) x.2 ∈ S ∧
        numE ((N20_0.planeContinuous (x.1 (jn 0))).exitRay (Wn 0)) = n0)
    rw [e1, dec_enc hx.good]
  have hl1 := hlaw1 (Wn 0) (jn 0) (exitW 0 (insideC_V 0)) (jn_spec hex 0)
  have hl2 := hlaw2 (Wn 0) (jn 0) (exitW 0 (insideC_V 0)) (jn_spec hex 0)
  have hac1 : (M1.restrict N).map (fun x => restrictField (Wn 1) x.2) ≪
      (M2.restrict N).map (fun x => restrictField (Wn 1) x.2) := by
    refine Measure.AbsolutelyContinuous.mk fun S hS hz => ?_
    rw [hlaw M2 m2 hfine2 hl2 S hS] at hz
    rw [hlaw M1 m1 hfine1 hl1 S hS]
    exact exit_ac' hp (U := Vw) (U' := Vw) (V := Wn 0) (O := Wn 1) (m := m1) (m' := m2) hU1 hU2
      (by rw [points_Wn]; exact zero_Wset 0) (exitW 0 (insideC_V 0)).2.1 (insideC_W 0)
      (insideC_V 1) (insideC_V 1) hz
  have hac2 : (M1.map Prod.snd).map Tm ≪ (M2.map Prod.snd).map Tm := by
    rw [hs1, hs2]
    exact hac
  -- the second window is read from the coordinates
  have hBO : ∀ z, z ∈ points (Wn 1) → z + Complex.I ∈ points C.obs := by
    intro z hz
    have h1 : z ∈ Wset 1 := by rwa [points_Wn] at hz
    rw [hpb]
    refine ⟨?_, ?_⟩
    · have := Wset_im h1
      show 0 < (z + Complex.I).im
      rw [Complex.add_im, Complex.I_im]; linarith
    · have h2 := h1.2
      rw [Metric.mem_ball, Complex.dist_eq, sub_neg_eq_add] at h2
      rw [Metric.mem_ball, dist_zero_right]
      linarith [(third 1).1]
  have hgO : DifferentiableOn ℂ (fun z : ℂ => z + Complex.I) (points (Wn 1)) :=
    (differentiable_id.add_const _).differentiableOn
  set ψ : Fld C.obs → Fld (Wn 1) :=
    pullAdd (Wn 1) (fun z => z + Complex.I) (fun _ => 0) with hψdef
  have hψm : Measurable ψ := by
    have hm := N27_1.CorridorPlace.measurable_coordField (U := C.obs) (V := Wn 1)
      (f := fun z => z + Complex.I) (a := fun _ => (0:ℝ)) 0 hgO (add_left_injective _).injOn
      hBO continuousOn_const
    have e : coordField (U := C.obs) (Wn 1) (fun z => z + Complex.I) (fun _ => (0:ℝ)) 0 = ψ := by
      funext g
      show pullAdd (Wn 1) (fun z => z + Complex.I) (fun _ => -(0:ℝ) * 0) g = _
      rw [mul_zero]
    rwa [e] at hm
  have hψ : ∀ h : Fld Vw, ψ (Tm h) = restrictField (Wn 1) h := by
    intro h
    have h1 := N4_6FieldCompose.pullAdd_comp (U := Vw) (V := C.obs) (W := Wn 1) (f := C.f)
      (g := fun z => z + Complex.I) (a := fun z => -chi q * C.a z) (b := fun _ => 0)
      hfo sub_left_injective.injOn hfm
      (show ContinuousOn (fun z => -chi q * C.a z) (points C.obs) from
        (continuousOn_const : ContinuousOn (fun _ : ℂ => -chi q * (0:ℝ)) (points C.obs)))
      hgO (add_left_injective _).injOn hBO continuousOn_const h
    have h2 : (C.f ∘ fun z => z + Complex.I) = id := by
      funext z
      show z + Complex.I - Complex.I = z
      ring
    have h3 : (fun z => (fun z => -chi q * C.a z) ((fun z => z + Complex.I) z) + (0:ℝ)) =
        fun _ => 0 := by
      funext z
      show -chi q * 0 + 0 = 0
      ring
    change pullAdd (Wn 1) (fun z => z + Complex.I) (fun _ => 0)
      (pullAdd C.obs C.f (fun z => -chi q * C.a z) h) = _
    rw [h1, h2, h3, N21_2.pullAdd_id_restrict hOV]
  -- the event on the first side
  have hpos1 : 0 < M1 (N ∩ (fun x => Tm x.2) ⁻¹' F) := by
    refine lt_of_lt_of_le hn0 (measure_mono_ae ?_)
    filter_upwards [hfine1, hB1, hread' M1 hgood1 h1] with x hx hxB hxD
    rintro ⟨⟨hnr, hli⟩, hn⟩
    have hev : dseq x.1 ∈ event := near_mem hex hx.good hnr
    have hli' : LandIdx Complex.I x.1 (k0 + num x.1) := by
      have e : k0 + num x.1 = j := by rw [hn, hk0]; ring
      rw [e]; exact hli
    refine ⟨?_, ?_⟩
    · show num (dec (enc x.1)) = n0
      rw [dec_enc hx.good]; exact hn
    · show D' (Tm x.2) ∈ B ∩ event
      rw [← hxD]
      exact ⟨(hxB hev).1 hli', hev⟩
  have hpos2 : 0 < M2 (N ∩ (fun x => Tm x.2) ⁻¹' F) := by
    refine move_event M1 M2 (H := Prod.snd) measurable_snd (L := fun h => restrictField (Wn 1) h)
      hLm hTmm hψm hψ
      (condDistrib Prod.snd (restrictField (Wn 1) ∘ Prod.snd) M1)
      (condDistrib Prod.snd (restrictField (Wn 1) ∘ Prod.snd) M2) hNm
      (hci M1 m1 hU1 hM1.symm hs1 hfine1) (hci M2 m2 hU2 hM2.symm hs2 hfine2)
      (fun a g ha hg => lintegral_cond M1 measurable_snd hLm ha hg)
      (fun a g ha hg => lintegral_cond M2 measurable_snd hLm ha hg)
      hac1 hac2 hFm hpos1
  refine lt_of_lt_of_le hpos2 ((measure_mono_ae ?_).trans
    (Measure.le_map_apply measurable_fst.aemeasurable _))
  filter_upwards [hfine2, hB2, hread' M2 hgood2 h2] with x hx hxB hxD
  rintro ⟨hxN, hxF⟩
  have hn : num x.1 = n0 := by
    have h : num (dec (enc x.1)) = n0 := hxN
    rwa [dec_enc hx.good] at h
  have hmem : dseq x.1 ∈ B ∩ event := by
    rw [hxD]; exact hxF
  have hli : LandIdx Complex.I x.1 j := by
    have e : k0 + num x.1 = j := by rw [hn, hk0]; ring
    have h := (hxB hmem.2).2 hmem.1
    rwa [e] at h
  have hnr : NearRay Complex.I x.1 := mem_near hex hx.good hmem.2
  refine ⟨near_shift hex hx.good Complex.I_im hu1 hnr, ?_⟩
  -- the integer at the shifted point
  intro y hl
  obtain ⟨y0, -, hl0, -⟩ := hnr
  have hau : around hWin u = Vw := around_eq hu1
  have haI : around hWin Complex.I = Vw := rfl
  have hne : ({t | Ray.live Vw x.1 t} : Set ℝ).Nonempty := hx.use.1.2.1
  have := late_nb hx.use.1.1 hne
  have hIu : (Passage.ray hWin u x.1 1 0).I = {t | Ray.live Vw x.1 t} := by rw [ray_I, hau]
  have hposu : ∀ t, (Passage.ray hWin u x.1 1 0).pos t =
      (Passage.ray hWin Complex.I x.1 1 0).pos t + (u - Complex.I) := by
    intro t
    rw [ray_position, ray_position, hau]
    ring
  have hargu : ∀ s t, (Passage.ray hWin u x.1 1 0).arg s t =
      (Passage.ray hWin Complex.I x.1 1 0).arg s t := by
    intro s t
    rw [ray_arg, ray_arg, hau]
  have hu0 : u - Complex.I = (u.re : ℂ) := by
    apply Complex.ext <;> simp [hu1]
  have hj0 := hli y0 hl0
  have hl1' := pos_tendsto hu1 hx.use hl
  have hl2' : Tendsto (Passage.ray hWin u x.1 1 0).pos (late {t | Ray.live Vw x.1 t})
      (𝓝 ((y0:ℂ) + (u.re : ℂ))) := by
    have h := hj0.1
    rw [passage_I] at h
    have h' := h.add_const (u - Complex.I)
    rw [hu0] at h'
    exact h'.congr fun t => by rw [hposu, hu0]
  have hy : y = y0 + u.re := by
    have h := tendsto_nhds_unique hl1' hl2'
    exact_mod_cast h
  refine ⟨by rw [hIu]; exact hl1', ?_⟩
  have h2 := hj0.2
  rw [passage_I] at h2
  rw [hIu]
  filter_upwards [h2] with t ht
  refine ⟨?_, ?_⟩
  · rw [hposu, hu0]
    have h := ht.1
    change 0 < ((Passage.ray hWin Complex.I x.1 1 0).pos t).im at h
    show 0 < ((Passage.ray hWin Complex.I x.1 1 0).pos t + (u.re:ℂ)).im
    rwa [Complex.add_im, Complex.ofReal_im, add_zero]
  · have e : ((y:ℂ) - (Passage.ray hWin u x.1 1 0).pos t) =
        ((y0:ℂ) - (Passage.ray hWin Complex.I x.1 1 0).pos t) := by
      rw [hposu, hu0, hy]
      push_cast
      ring
    rw [e]
    exact ht.2.congr fun s => (hargu t s).symm

end IGBlueprint.Lib.N78_1
