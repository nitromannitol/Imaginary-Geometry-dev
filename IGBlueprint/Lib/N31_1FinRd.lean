import IGBlueprint.Lib.N31_1FinTrl
import IGBlueprint.Lib.N27_1Q11
import IGBlueprint.Lib.N27_1Q4
import IGBlueprint.Lib.N27_1Q12
import IGBlueprint.Lib.N29_12FinTest

/-!
# Node 31.1: the readers in the plane

`Smp`: the properties of a plane field `u` for which the sample `S` of the ray from `w` is fine and its stops are read by
the ray kernels. `ae_smp`: almost every field has them. `exists_reader_top`: the reader of `N27_1Q11.exists_reader` for a
ray in the plane which is a function of the field, for any law `μ` of the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N31_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N27_1Fin (Sees)
open IGBlueprint.Lib.N28_2Fin (RayStd decR encR Fine measurable_encR decR_encR)
open IGBlueprint.Lib.N22_1Fin (rayCode RayPath Good)
open IGBlueprint.Lib.N27_1Q4 (rayKer)

variable {k : ℝ}

/-- The sample `S` of the ray from `w` is fine at the field `u`, and its stops are read by the ray kernels. -/
structure Smp (hp : (sd k).good) (w : ℂ) (θ : ℝ) (S : PlaneField → Ray) (u : PlaneField) : Prop where
  good : ∀ n, S u n ∈ Good
  fine : Fine (around ⊤ w) (S u)
  stop : ∀ a b, (0 : ℂ) ∈ points (cw a) → IsConnected (points (cw a)) → insideCompactly (cw a) (cw b) →
    Measure.dirac (rayCode (Ray.stop ⊤ (cw a) (S u))) =
      rayKer hp (cw a) (cw b) (moveField (cw b) w (θ * chi k) u)

/-- A conditional law of a function of the data is the unit mass. -/
theorem dirac_of_given {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → X} {g : Ω → Y}
    (hf : Measurable f) {φ : X → Y} (hφ : Measurable φ) (hgφ : ∀ᵐ ω ∂P, g ω = φ (f ω)) {K : X → Measure Y}
    (h : Given P f g K) : ∀ᵐ ω ∂P, Measure.dirac (g ω) = K (f ω) := by
  obtain ⟨κ, hκ, hκK, hj⟩ := N1_1.map_pair_eq_compProd h
  have h1 : ∀ᵐ y ∂P.map (fun ω => (f ω, g ω)), y.2 = φ y.1 :=
    (ae_map_iff (hf.aemeasurable.prodMk h.2.1) (measurableSet_eq_fun measurable_snd (hφ.comp measurable_fst))).2 hgφ
  rw [hj] at h1
  have h2 := Measure.ae_ae_of_ae_compProd h1
  filter_upwards [ae_of_ae_map hf.aemeasurable h2, ae_of_ae_map hf.aemeasurable hκK, hgφ] with ω h3 h4 h6
  rw [← h4]
  have h5 : ∀ᵐ y ∂κ (f ω), y = g ω := by
    filter_upwards [h3] with y hy
    rw [h6]; exact hy
  refine (Measure.ext fun B hB => ?_).symm
  by_cases hB' : g ω ∈ B
  · rw [Measure.dirac_apply' _ hB, indicator_of_mem hB', Pi.one_apply]
    exact (prob_compl_eq_zero_iff hB).1 (measure_mono_null (fun y hy (h : y = g ω) => hy (by rw [h]; exact hB')) h5)
  · rw [Measure.dirac_apply' _ hB, indicator_of_notMem hB']
    exact measure_mono_null (fun y hy (h : y = g ω) => hB' (by rw [← h]; exact hy)) h5

theorem ae_smp (hk : flowing k) {F : WPField (sd k).r → PlaneRay} (hF : PlaneVersion (sd k) F) (w : ℂ) (θ : ℝ)
    {S : PlaneField → Ray} (hSm : Measurable S)
    (hS : RaySample (.plane (sd k).r) (sd k) (plaw (sd k)) w θ id S)
    (hS' : ∀ᵐ h ∂plaw (sd k), ∃ j : ℤ, S h = ((ray F θ w h).addIndex j).sequence) :
    ∀ᵐ u ∂plaw (sd k), Smp (good hk) w θ S u := by
  have hprob := isProb_plaw (good hk)
  have hgood : ∀ᵐ u ∂plaw (sd k), (∀ n, S u n ∈ Good) ∧ Fine (around ⊤ w) (S u) := by
    filter_upwards [hS', ae_ray hk hF θ w] with u ⟨j, hj⟩ hn
    rw [hj]; exact ⟨hn.good_seq j, hn.fine j w⟩
  have hid : HasLawOn (plaw (sd k)) (id : PlaneField → PlaneField) (Background.plane (sd k).r).law :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hst : ∀ᵐ u ∂plaw (sd k), ∀ a b, (0 : ℂ) ∈ points (cw a) → IsConnected (points (cw a)) →
      insideCompactly (cw a) (cw b) → Measure.dirac (rayCode (Ray.stop ⊤ (cw a) (S u))) =
        rayKer (good hk) (cw a) (cw b) (moveField (cw b) w (θ * chi k) u) := by
    refine ae_all_iff.2 fun a => ae_all_iff.2 fun b => ?_
    by_cases h0 : (0 : ℂ) ∈ points (cw a)
    swap
    · exact ae_of_all _ fun _ h => absurd h h0
    by_cases hc : IsConnected (points (cw a))
    swap
    · exact ae_of_all _ fun _ _ h => absurd h hc
    by_cases hab : insideCompactly (cw a) (cw b)
    swap
    · exact ae_of_all _ fun _ _ _ h => absurd h hab
    have h1 := N27_1Q4.plane_given (good hk) h0 hc hab hid hS
    have hm : Measurable fun u => N27_1Q11.stopC ⊤ (cw a) (encR (S u)) :=
      (N27_1Q11.measurable_stopC _ _).comp (measurable_encR.comp hSm)
    have he : ∀ᵐ u ∂plaw (sd k), rayCode (Ray.stop ⊤ (cw a) (S u)) = N27_1Q11.stopC ⊤ (cw a) (encR (S u)) := by
      filter_upwards [hgood] with u hu
      unfold N27_1Q11.stopC
      rw [decR_encR hu.1]
    filter_upwards [dirac_of_given measurable_id hm he h1] with u hu _ _ _
    rw [hu, N29_12Fin.restrict_moveField (U := ⊤) (V := ⊤) le_top (fun _ _ => mem_univ _)]
    rfl
  filter_upwards [hgood, hst] with u h1 h2 using ⟨h1.1, h1.2, h2⟩

/-- **The reader for a ray in the plane which is a function of the field.** The law `μ` of the field is arbitrary. -/
theorem exists_reader_top (hk : flowing k) (c : ℝ) {A : Window} (hA : A ≤ hWin)
    (hAI : Complex.I ∈ points A) (hAs : IsSimplyConnected (points A)) (hAb : Bornology.IsBounded (points A))
    {R : Set Ray} (hR : AnalyticSet (encR '' R)) (hRF : ∀ g ∈ R, Fine (around hWin Complex.I) g) :
    ∃ G : Fld A → ℝ≥0∞, Measurable G ∧ (∀ u, G u ≤ 1) ∧
      maximal (.flow k 0 0) (around hWin Complex.I) (fun _ => c) {x | x.1 ∈ R} ≤
        ∫⁻ h, G (restrictField A h) ∂gffLaw hWin (fun _ => c) ∧
      ∀ {w : ℂ} {θ : ℝ} {S : PlaneField → Ray} {f : ℂ → ℂ} {α : ℂ → ℝ} (_ : Measurable S)
        (_ : DifferentiableOn ℂ f (points A)) (_ : InjOn f (points A)) (_ : f Complex.I = w) (_ : Lift (points A) f α)
        {μ : Measure PlaneField} (_ : ∀ᵐ u ∂μ, Smp (good hk) w θ S u)
        (_ : μ.map (coordField A f (fun w => α w - θ) (chi k)) ≪
          (gffLaw hWin fun _ => c).map (restrictField A)),
        ∀ᵐ u ∂μ, G (coordField A f (fun w => α w - θ) (chi k) u) ≠ 0 →
          ∃ g ∈ R, Sees k ⊤ w θ A f α g (S u) := by
  have hp := good hk
  obtain ⟨T, hT, hTS, hTm⟩ := N27_1Q11.mod_set hp c hR
  have hP : IsProbabilityMeasure (maximal (.flow k 0 0) (around hWin Complex.I) fun _ => c) :=
    (N27_1Q11.laws_half hp c).max.1
  have h1 := N27_1Q11.measurable_seenA hA
  have h2 : Measurable fun x : MaxPair (around hWin Complex.I) => encR x.1 := measurable_encR.comp measurable_fst
  set Λ : Kernel (Fld A) RayStd := condDistrib (fun x => encR x.1) (N27_1Q11.seenA A)
    (maximal (.flow k 0 0) (around hWin Complex.I) fun _ => c)
  have hΛ : N21_2Fin.GivenL (maximal (.flow k 0 0) (around hWin Complex.I) fun _ => c) (N27_1Q11.seenA A)
      (fun x => encR x.1) Λ :=
    N21_2Fin.givenL_of_map_eq h1.aemeasurable h2.aemeasurable
      (compProd_map_condDistrib h1.aemeasurable h2.aemeasurable).symm
  have hG : Measurable fun v => Λ v T := Kernel.measurable_coe _ hT
  refine ⟨fun v => Λ v T, hG, fun v => prob_le_one, hTm.trans (le_of_eq ?_), ?_⟩
  · rw [Measure.map_apply h2 hT, ← lintegral_indicator_one (h2 hT)]
    have h3 := hΛ.test (fun y => T.indicator 1 y.2) ((measurable_one.indicator hT).comp measurable_snd)
    refine Eq.trans h3 ?_
    have h4 : ∀ v, ∫⁻ s, T.indicator 1 s ∂Λ v = Λ v T := fun v => lintegral_indicator_one hT
    simp only [h4]
    rw [← lintegral_map hG h1, N27_1Q11.law_seenA hp c hA, lintegral_map hG (N2_3R.measurable_restrictField hA)]
  · intro w θ S f α hSm hfd hfi hfw hα μ hμ hac
    subst hfw
    let K : Kernel PlaneField RayStd := Kernel.deterministic (fun u => encR (S u)) (measurable_encR.comp hSm)
    have hK : ∀ u, K u = Measure.dirac (encR (S u)) := fun u => Kernel.deterministic_apply _ u
    have h5 := N27_1Q11.reader_chart hk hp c hA hAI hAs hAb hRF hT hTS hΛ hfd hfi (fun _ _ => trivial) hα (U := ⊤)
      (θ := θ) (μ := μ) (K := K) ?_ ?_ hac
    · filter_upwards [h5, hμ] with u hu hs h0
      by_contra hn
      refine h0 (le_antisymm (hu.trans (le_of_eq ?_)) zero_le)
      rw [hK]
      refine measure_mono_null (t := {encR (S u)}ᶜ) (fun s hs' (he : s = encR (S u)) => hn ?_) ?_
      · obtain ⟨g, hg, h6⟩ := hs'
        rw [he, decR_encR hs.good] at h6
        exact ⟨g, hg, h6⟩
      · rw [Measure.dirac_apply' _ (measurableSet_singleton _).compl]; simp
    · filter_upwards [hμ] with u hu
      rw [hK, ae_dirac_eq]
      show Fine _ (decR (encR (S u)))
      rw [decR_encR hu.good]; exact hu.fine
    · intro a b h0 hc hab _
      filter_upwards [hμ] with u hu
      have h6 : (K u).map (N27_1Q11.stopC (around ⊤ (f Complex.I)) (cw a)) =
          rayKer hp (cw a) (cw b) (moveField (cw b) (f Complex.I) (θ * chi k) u) := by
        rw [hK, Measure.map_dirac' (N27_1Q11.measurable_stopC _ _), ← hu.stop a b h0 hc hab]
        unfold N27_1Q11.stopC
        rw [decR_encR hu.good, N25_1Fin.around_top rfl]
      exact h6

end IGBlueprint.Lib.N31_1Fin
