import IGBlueprint.Lib.PrintedP5A4Disc
import IGBlueprint.Lib.PrintedP5A4Rcd
import IGBlueprint.Lib.PrintedP5A4Appr
import IGBlueprint.Lib.PrintedP5A4Transfer
import IGBlueprint.Lib.PrintedP5A4Borel
import IGBlueprint.Lib.N25_1FinRays
import IGBlueprint.Lib.N25_1FinSeq
import IGBlueprint.Lib.N22_1Clip
import IGBlueprint.Lib.N28_2FinCast
import IGBlueprint.Lib.N25_1FinLocP
import IGBlueprint.Lib.N27_3K1One
import IGBlueprint.Lib.N27_3_CandRep
import IGBlueprint.Lib.N27_1RayMarginal
import IGBlueprint.Lib.N22_1AbsoluteRead
import IGBlueprint.Lib.N22_1ExitRead
import IGBlueprint.Lib.N24_5H

/-!
# IG IV, Theorem 1.7: the stopped ray and the field on the disk

The record of the stopped ray is a function `rcd0` of three things: a field on the disk with radius `3ρ/2` which fixes
the constant, a real number which fixes the turn, and a field on the same disk which is the rest of the field. When
the first two are fixed and the third has the law of the field with zero boundary values, this record is the record of
a ray of the background field on the disk. The theorem `disk` says what is known then: the conditional law of the
third field given the record, and the banks of the ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin LQGMetric
open IGBlueprint.Lib.N27_3Fin (Rcd rcdAt)

namespace IGBlueprint.PrintedP5.PrintedP5A4Side

/-- The ray which is read from the three parts. -/
def lift0 (r κ : ℝ) {U O : Window} (T0 : Fld O → PlaneRay) (ins : ℂ → ℝ) (y : (Fld U × ℝ) × Fld U) : PlaneRay :=
  T0 (shift (restrictField O (y.2 + y.1.1) + regular O ins) (-(⌊(y.1.2 + κ) / r⌋ : ℝ) * r))

/-- The record of the stopped ray which is read from the three parts. -/
def rcd0 (o : Option ℝ) (W : Window) (r κ : ℝ) {U O : Window} (T0 : Fld O → PlaneRay) (ins : ℂ → ℝ)
    (y : (Fld U × ℝ) × Fld U) : Rcd :=
  rcdAt (N30_2Fin.stp o W) (N20_0.planeContinuous (lift0 r κ T0 ins y))

private theorem measurable_lift0 (r κ : ℝ) {U O : Window} (hOU : O ≤ U) {T0 : Fld O → PlaneRay}
    (hT0 : Measurable T0) (ins : ℂ → ℝ) : Measurable (lift0 (U := U) r κ T0 ins) := by
  have hadd : Measurable fun y : (Fld U × ℝ) × Fld U => y.2 + y.1.1 := by
    refine (@LQGMetric.measurable_distOn_iff _ _ _ _).2 fun φ => ?_
    change Measurable fun y : (Fld U × ℝ) × Fld U => y.2 φ + y.1.1 φ
    exact ((N25_2.measurable_eval φ).comp measurable_snd).add
      ((N25_2.measurable_eval φ).comp (measurable_fst.comp measurable_fst))
  have h1 : Measurable fun y : (Fld U × ℝ) × Fld U => restrictField O (y.2 + y.1.1) + regular O ins :=
    (N25_2.measurable_add_fld (regular O ins)).comp ((N2_3R.measurable_restrictField hOU).comp hadd)
  have h2 : Measurable fun y : (Fld U × ℝ) × Fld U => -(⌊(y.1.2 + κ) / r⌋ : ℝ) * r :=
    (((measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp (Int.measurable_floor.comp
      (((measurable_snd.comp measurable_fst).add_const κ).div_const r))).neg).mul_const r
  exact hT0.comp (N25_2.measurable_shiftMap.comp (h1.prodMk h2))

/-- The record is measurable in the three parts. -/
theorem measurable_rcd0 (o : Option ℝ) (W : Window) (r κ : ℝ) {U O : Window} (hOU : O ≤ U)
    {T0 : Fld O → PlaneRay} (hT0 : Measurable T0) (ins : ℂ → ℝ) : Measurable (rcd0 (U := U) o W r κ T0 ins) := by
  have hR : Measurable fun y : (Fld U × ℝ) × Fld U => N20_0.planeContinuous (lift0 r κ T0 ins y) :=
    N20_0.measurable_planeContinuous.comp (measurable_lift0 r κ hOU hT0 ins)
  have hT : Measurable fun y : (Fld U × ℝ) × Fld U =>
      N30_2Fin.stp o W (N20_0.planeContinuous (lift0 r κ T0 ins y)) := by
    have h1 : Measurable fun y : (Fld U × ℝ) × Fld U =>
        (N20_0.planeContinuous (lift0 r κ T0 ins y)).exitTime W :=
      (N22_1.measurable_exitTime_version W).comp (measurable_lift0 r κ hOU hT0 ins)
    cases o with
    | none => exact h1
    | some a => exact measurable_const.min h1
  exact hT.prodMk (N22_1.measurable_absolute_cont hR (fun _ => N20_0.planeContinuous_cont _) hT)

private theorem loc_of_harmonic {D : Window} {f : ℂ → ℝ} (hf : Harmonic (points D) f) :
    LocallyIntegrableOn f (points D) :=
  ContinuousOn.locallyIntegrableOn (fun z hz => (hf z hz).1.continuousAt.continuousWithinAt)
    D.isOpen.measurableSet

private theorem regular_add' {D : Window} {f g : ℂ → ℝ} (hf : LocallyIntegrableOn f (points D))
    (hg : LocallyIntegrableOn g (points D)) : regular D (fun z => f z + g z) = regular D f + regular D g := by
  refine N25_2.fld_ext fun φ => ?_
  change _ = regular D f φ + regular D g φ
  have hfg : LocallyIntegrableOn (fun z => f z + g z) (points D) := hf.add hg
  rw [N25_2.regular_apply hfg, N25_2.regular_apply hf, N25_2.regular_apply hg]
  have key : ∀ u : ℂ → ℝ, LocallyIntegrableOn u (points D) → Integrable fun z => u z * φ z := by
    intro u hu
    have h1 := (hu.integrableOn_compact_subset φ.tsupport_subset φ.hasCompactSupport).mul_continuousOn
      φ.contDiff.continuous.continuousOn φ.hasCompactSupport
    refine (integrableOn_iff_integrable_of_support_subset ?_).1 h1
    exact (Function.support_mul_subset_right _ _).trans (subset_tsupport _)
  rw [← integral_add (key f hf) (key g hg)]
  exact integral_congr_ae (ae_of_all _ fun z => add_mul _ _ _)

private theorem restrict_regular {D O : Window} (hOD : O ≤ D) {f : ℂ → ℝ} (hf : LocallyIntegrableOn f (points D)) :
    restrictField O (regular D f) = regular O f := by
  refine N25_2.fld_ext fun φ => ?_
  rw [N2_3R.restrictField_apply hOD, N25_2.regular_apply hf, N25_2.regular_apply (hf.mono_set hOD)]
  exact integral_congr_ae (ae_of_all _ fun w => by simp only [N4_7.asTest_apply hOD])

private theorem restrict_add {D O : Window} (hOD : O ≤ D) (a b : Fld D) :
    restrictField O (a + b) = restrictField O a + restrictField O b := by
  refine N25_2.fld_ext fun φ => ?_
  change restrictField O (a + b) φ = restrictField O a φ + restrictField O b φ
  rw [N2_3R.restrictField_apply hOD, N2_3R.restrictField_apply hOD, N2_3R.restrictField_apply hOD]
  rfl

private theorem cis_add (a b : ℝ) : cis (a + b) = cis a * cis b := by
  unfold cis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem norm_cis (a : ℝ) : ‖cis a‖ = 1 := by
  unfold cis
  exact Complex.norm_exp_ofReal_mul_I a

private theorem measurable_cis : Measurable cis := by
  unfold cis
  fun_prop

/-- The pointwise facts about one sample of the ray on the disk. -/
private theorem sample {p : Seed} (hq : 0 < p.q) {D2 Wρ V9 E : Window} {z : ℂ} {θ : ℝ} {o : Option ℝ} {M : Fld D2}
    {e : PlaneRay} (he : e.generated) (hX : Continuous e.X) {g : Ray} {k : ℕ} (hg : g k = e.exitRay E)
    (hE : (g k).η ((g k).exitTime E) ∉ points E) (h0W : (0 : ℂ) ∈ points Wρ) (h0V : (0 : ℂ) ∈ points V9)
    (hWV : closure (points Wρ) ⊆ points V9) (hVE : closure (points V9) ⊆ points E) (l : ℤ) {a : PlaneRay}
    (ha : a = ((g k).exitRay V9).addIndex (-l)) (hM : HarmonicDist M (points D2 \ (· + z) '' (g k).trace
      (N30_2Fin.stp o Wρ (g k))))
    (hO : OwnAppr D2 z θ p (g k) (N30_2Fin.stp o Wρ (g k)) M) :
    a ∈ N20_0.planeCont ∧ ∃ e' : PlaneRay, e'.generated ∧ Continuous e'.X ∧
      rcdAt (N30_2Fin.stp o Wρ) (N20_0.planeContinuous a) = rcdAt (N30_2Fin.stp o Wρ) e' ∧
      rcdAt (N30_2Fin.stp o Wρ) e' =
        ((rcdAt (N30_2Fin.stp o Wρ) (g k)).1, (rcdAt (N30_2Fin.stp o Wρ) (g k)).2.addIndex (-l)) ∧
      HarmonicDist M (points D2 \ (· + z) '' e'.trace (N30_2Fin.stp o Wρ e')) ∧
      OwnAppr D2 z (θ + ((-l : ℤ) : ℝ) * p.r) p e' (N30_2Fin.stp o Wρ e') M := by
  have hηc : Continuous e.η := N24_5.continuous_η_of_generated he
  have h0 : Tendsto e.η atBot (𝓝 0) := (he 0).1
  have hWV' : points Wρ ⊆ points V9 := subset_closure.trans hWV
  have hVE' : points V9 ⊆ points E := subset_closure.trans hVE
  have h0E : (0 : ℂ) ∈ points E := hVE' h0V
  -- the ray leaves the three windows
  have hxE : ∃ s, e.η s ∉ points E := by
    rw [hg] at hE
    exact ⟨_, hE⟩
  have hxV : ∃ s, e.η s ∉ points V9 := hxE.imp fun s hs h => hs (hVE' h)
  have hxW : ∃ s, e.η s ∉ points Wρ := hxV.imp fun s hs h => hs (hWV' h)
  -- the stop, and where the ray is up to the stop
  set T := N30_2Fin.stp o Wρ e with hT
  have hTW : T ≤ e.exitTime Wρ := by
    rw [hT]
    cases o
    · exact le_rfl
    · exact min_le_right _ _
  obtain ⟨-, hin⟩ := exit_att hηc h0 h0W hxW
  have hcl : ∀ s ≤ T, e.η s ∈ closure (points Wρ) := by
    intro s hs
    have h1 : s ∈ closure (Iio (e.exitTime Wρ)) := by
      rw [closure_Iio]
      exact hs.trans hTW
    exact map_mem_closure hηc h1 fun t ht => hin t ht
  have hinV : ∀ s ≤ T, e.η s ∈ points V9 := fun s hs => hWV (hcl s hs)
  have hinE : ∀ s ≤ T, e.η s ∈ points E := fun s hs => hVE' (hinV s hs)
  obtain ⟨hnV, hbV⟩ := exit_att hηc h0 h0V hxV
  obtain ⟨hnE, -⟩ := exit_att hηc h0 h0E hxE
  have hTV : T < e.exitTime V9 := lt_of_not_ge fun h => hnV (hinV _ h)
  have hTE : T < e.exitTime E := lt_of_not_ge fun h => hnE (hinE _ h)
  have hVE2 : e.exitTime V9 < e.exitTime E := by
    have h1 : e.η (e.exitTime V9) ∈ points E := by
      refine hVE (map_mem_closure hηc (s := Iio (e.exitTime V9)) ?_ fun t ht => hbV t ht)
      rw [closure_Iio]
      exact self_mem_Iic
    refine lt_of_le_of_ne (le_of_not_gt fun h => hnE ?_) fun h => hnE (h ▸ h1)
    exact hVE' (hbV _ h)
  -- the stopped ray up to the exit from `V9`
  have hgV : (g k).exitRay V9 = e.exitRay V9 := by
    rw [hg]
    have h1 : (e.exitRay E).exitTime V9 = e.exitTime V9 := by
      have hη : ∀ s, (e.exitRay E).η s = e.η (min (e.exitTime E) s) := fun _ => rfl
      refine IsLeast.csInf_eq ⟨?_, fun s hs => le_of_not_gt fun h => hs ?_⟩
      · change (e.exitRay E).η (e.exitTime V9) ∉ points V9
        rw [hη, min_eq_right hVE2.le]
        exact hnV
      · rw [hη, min_eq_right (h.le.trans hVE2.le)]
        exact hbV s h
    change (e.exitRay E).absolute ((e.exitRay E).exitTime V9) = e.absolute (e.exitTime V9)
    rw [h1]
    exact absolute_absolute_le e hVE2.le
  set e' : PlaneRay := e.addIndex (-l) with he'
  have he'g : e'.generated := fun S => N26_1Fin.geometricTo_addIndex e (-l) (he S)
  have he'X : Continuous e'.X := hX
  have hηc' : Continuous e'.η := hηc
  have h0' : Tendsto e'.η atBot (𝓝 0) := h0
  have hae : a = e'.exitRay V9 := by
    rw [ha, hgV]
    rfl
  have hac : a ∈ N20_0.planeCont := by
    rw [hae]
    have hU : Continuous e'.U := N24_5.continuous_U_of_generated he'g
    exact ⟨⟨hU.comp (continuous_const.min continuous_id), hηc'.comp (continuous_const.min continuous_id)⟩,
      he'X.comp (continuous_const.min continuous_id)⟩
  have hpc : N20_0.planeContinuous a = a := by
    unfold N20_0.planeContinuous
    exact ite_eq_left hac
  -- the record of the ray which is read
  have hxa : ∃ s, a.η s ∉ points Wρ := by
    refine ⟨e'.exitTime V9, fun h => hnV (hWV' ?_)⟩
    rw [hae] at h
    change e'.η (min (e'.exitTime V9) (e'.exitTime V9)) ∈ points Wρ at h
    rwa [min_self] at h
  have hrd : rd o Wρ a = rcdAt (N30_2Fin.stp o Wρ) a := by
    unfold rd rcdAt
    dsimp only
    rw [ite_eq_left hxa]
  have hin' : ∀ s ≤ N30_2Fin.stp o Wρ e', e'.η s ∈ points V9 := hinV
  have hR : rcdAt (N30_2Fin.stp o Wρ) (N20_0.planeContinuous a) = rcdAt (N30_2Fin.stp o Wρ) e' := by
    rw [hpc, ← hrd, hae]
    exact rd_exit hηc' h0' h0W h0V hxW hxV hin'
  -- the record of the sample of the ray
  have hxg : ∃ s, (g k).η s ∉ points Wρ := ⟨_, fun h => hE (hVE' (hWV' h))⟩
  have hF : rcdAt (N30_2Fin.stp o Wρ) (g k) = rcdAt (N30_2Fin.stp o Wρ) e := by
    have h1 : rd o Wρ (g k) = rcdAt (N30_2Fin.stp o Wρ) (g k) := by
      unfold rd rcdAt
      dsimp only
      rw [ite_eq_left hxg]
    rw [← h1, hg]
    exact rd_exit hηc h0 h0W h0E hxW hxE hinE
  have hTg : N30_2Fin.stp o Wρ (g k) = T := congrArg Prod.fst hF
  have hR' : rcdAt (N30_2Fin.stp o Wρ) e' =
      ((rcdAt (N30_2Fin.stp o Wρ) (g k)).1, (rcdAt (N30_2Fin.stp o Wρ) (g k)).2.addIndex (-l)) := by
    rw [hF]
    rfl
  have hsame : ∀ s ≤ T, (g k).η s = e.η s := fun s hs => by
    rw [hg]
    change e.η (min (e.exitTime E) s) = e.η s
    rw [min_eq_right (hs.trans hTE.le)]
  have htr : (g k).trace T = e.trace T := by
    unfold PlaneRay.trace
    exact congrArg (insert 0) (image_congr fun s hs => hsame s hs)
  have hTe' : N30_2Fin.stp o Wρ e' = T := rfl
  refine ⟨hac, e', he'g, he'X, hR, hR', ?_, ?_⟩
  · rw [hTg, htr] at hM
    exact hM
  · rw [hTe']
    rw [hTg] at hO
    have hgη : (g k).η = e.η ∘ min (e.exitTime E) := by
      rw [hg]
      rfl
    have hg0 : Tendsto (g k).η atBot (𝓝 0) := by
      refine h0.congr' ?_
      filter_upwards [eventually_le_atBot (e.exitTime E)] with s hs
      rw [hgη, Function.comp_apply, min_eq_right hs]
    have hgc : ContinuousOn (g k).η (Iic T) := by
      rw [hgη]
      exact (hηc.comp (continuous_const.min continuous_id)).continuousOn
    have habs : (g k).absolute T = e.absolute T := by
      rw [hg]
      exact absolute_absolute_le e hTE.le
    have h1 := (ownAppr_absolute (e := g k) hg0 hgc).2 hO
    rw [habs] at h1
    have h2 := (ownAppr_absolute (e := e) h0 hηc.continuousOn).1 h1
    exact ownAppr_addIndex hq h0 hηc.continuousOn (-l) h2

/-- **The record and the field on the disk.** -/
theorem disk {p : Seed} (hk : flowing p.q) {q : ℚ × ℚ} {ρ : ℚ} (hρ : 0 < (ρ : ℝ)) {z : ℂ}
    (hz : z ∈ ball (ratC q) (ρ : ℝ)) (φ : ℝ) (o : Option ℝ) {ins g : ℂ → ℝ}
    (hins : Harmonic (points (rayDisc q ρ)) ins) (hg : Harmonic (points (rayDisc q ρ)) g)
    {T0 : Fld (readDisc q ρ) → PlaneRay} (hT0m : Measurable T0)
    (hT0s : ∀ (f : Fld (readDisc q ρ)) (l : ℤ), T0 (shift f (l * (sd p.q).r)) = (T0 f).addIndex l)
    (hT0d : ∀ m : ℂ → ℝ, Harmonic (points (rayDisc q ρ)) m → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      (h : Ω → Fld (rayDisc q ρ)) (γ : Ω → Ray), RaySample (.proper (rayDisc q ρ) m) (sd p.q) P z φ h γ →
      ∀ᵐ x ∂P, T0 (restrictField (readDisc q ρ) (h x)) =
        Ray.stop (around (rayDisc q ρ) z) (around (ballWin (ratC q) (9 / 8 * (ρ : ℝ))) z) (γ x))
    (hex : ∀ m : ℂ → ℝ, Harmonic (points (rayDisc q ρ)) m →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (h : Ω → Fld (rayDisc q ρ)) (γ : Ω → Ray),
        IsProbabilityMeasure P ∧ AEMeasurable h P ∧ HasLawOn P h (gffLaw (rayDisc q ρ) m) ∧
        RaySample (.proper (rayDisc q ρ) m) (sd p.q) P z φ h γ)
    (s : Fld (rayDisc q ρ) × ℝ) (hs : s.1 = regular (rayDisc q ρ) g) (κ : ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (x N : Ω → Fld (rayDisc q ρ)),
      IsProbabilityMeasure P ∧ Measurable x ∧ P.map x = gffLaw (rayDisc q ρ) (fun _ => 0) ∧
      (∀ ψ : Test (rayDisc q ρ),
        P[fun ω => cis (x ω ψ) | MeasurableSpace.comap (fun ω => rcd0 o
          (around (TravelDisk.inside ⟨ratC q, ρ⟩) z) (sd p.q).r κ T0 ins (s, x ω)) inferInstance] =ᵐ[P]
        fun ω => cis (N ω ψ) * charGaussian 0 (greenCov (points (rayDisc q ρ) \ (· + z) ''
          (rcd0 o (around (TravelDisk.inside ⟨ratC q, ρ⟩) z) (sd p.q).r κ T0 ins (s, x ω)).2.trace
            (rcd0 o (around (TravelDisk.inside ⟨ratC q, ρ⟩) z) (sd p.q).r κ T0 ins (s, x ω)).1) ψ ψ)) ∧
      ∀ᵐ ω ∂P, lift0 (sd p.q).r κ T0 ins (s, x ω) ∈ N20_0.planeCont ∧
        ∃ e : PlaneRay, e.generated ∧ Continuous e.X ∧
          rcd0 o (around (TravelDisk.inside ⟨ratC q, ρ⟩) z) (sd p.q).r κ T0 ins (s, x ω) =
            rcdAt (N30_2Fin.stp o (around (TravelDisk.inside ⟨ratC q, ρ⟩) z)) e ∧
          HarmonicDist (s.1 + regular (rayDisc q ρ) ins + N ω) (points (rayDisc q ρ) \ (· + z) ''
            e.trace (N30_2Fin.stp o (around (TravelDisk.inside ⟨ratC q, ρ⟩) z) e)) ∧
          OwnAppr (rayDisc q ρ) z
            (φ * (sd p.q).σ + ((-⌊(s.2 + κ) / (sd p.q).r⌋ : ℤ) : ℝ) * (sd p.q).r) (sd p.q) e
            (N30_2Fin.stp o (around (TravelDisk.inside ⟨ratC q, ρ⟩) z) e)
            (s.1 + regular (rayDisc q ρ) ins + N ω) := by
  classical
  let D2 : Window := rayDisc q ρ
  set Wρ := around (TravelDisk.inside ⟨ratC q, ρ⟩) z with hWρ
  set V9 := around (ballWin (ratC q) (9 / 8 * (ρ : ℝ))) z with hV9
  have hD2p : points D2 = ball (ratC q) (3 / 2 * (ρ : ℝ)) := N28_2Fin.points_ball _ _
  have hO0p : points (readDisc q ρ) = ball (ratC q) (5 / 4 * (ρ : ℝ)) := N28_2Fin.points_ball _ _
  have hOD : readDisc q ρ ≤ D2 := by
    show points (readDisc q ρ) ⊆ points D2
    rw [hO0p, hD2p]
    exact ball_subset_ball (by linarith)
  have h32 : (0 : ℝ) < 3 / 2 * (ρ : ℝ) := by linarith
  obtain ⟨g1, g2, g3⟩ := N28_2Fin.disc_facts (q := ratC q) h32
  set m : ℂ → ℝ := fun w => g w + ins w with hm
  have hmh : Harmonic (points D2) m := hg.add hins
  have hml := loc_of_harmonic hmh
  have hzD : z ∈ points D2 := by
    rw [hD2p]
    exact ball_subset_ball (by linarith) hz
  -- the windows seen from the start point
  have hWpts : points Wρ = ball (ratC q - z) (ρ : ℝ) := by
    ext v
    have h1 : v ∈ points Wρ ↔ v + z ∈ ball (ratC q) (ρ : ℝ) := by
      rw [← N28_2Fin.points_ball]
      exact N25_1Fin.mem_around
    rw [h1, mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, sub_sub_eq_add_sub]
  have hVpts : points V9 = ball (ratC q - z) (9 / 8 * (ρ : ℝ)) := by
    ext v
    have h1 : v ∈ points V9 ↔ v + z ∈ ball (ratC q) (9 / 8 * (ρ : ℝ)) := by
      rw [← N28_2Fin.points_ball]
      exact N25_1Fin.mem_around
    rw [h1, mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, sub_sub_eq_add_sub]
  have hz' : ‖ratC q - z‖ < ρ := by
    rw [← dist_eq_norm, dist_comm]
    exact hz
  have h0W : (0 : ℂ) ∈ points Wρ := by
    rw [hWpts, mem_ball, dist_zero_left]
    exact hz'
  have h0V : (0 : ℂ) ∈ points V9 := by
    rw [hVpts, mem_ball, dist_zero_left]
    linarith
  have hWV : closure (points Wρ) ⊆ points V9 := by
    rw [hWpts, hVpts]
    exact closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))
  have hVc : IsConnected (points V9) := by
    rw [hVpts]
    exact (convex_ball _ _).isConnected (nonempty_ball.2 (by linarith))
  have hVU : insideCompactly V9 (around D2 z) := by
    have hcl : closure (points V9) ⊆ closedBall (ratC q - z) (9 / 8 * (ρ : ℝ)) := by
      rw [hVpts]
      exact closure_ball_subset_closedBall
    refine ⟨(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hcl, fun v hv => ?_⟩
    have h1 := hcl hv
    rw [mem_closedBall, dist_eq_norm, sub_sub_eq_add_sub] at h1
    refine N25_1Fin.mem_around.2 ?_
    rw [hD2p, mem_ball, dist_eq_norm]
    linarith
  -- the ray in the background of the disk
  have hE := N27_3K1.laws_around hk (U := D2) (m := m) ⟨g1, g3, g2, hmh⟩ hzD (φ * (sd p.q).σ)
  obtain ⟨Ω, mΩ, P, h, γ, hPp, hhm, hlaw, hsam⟩ := hex m hmh
  have := hPp
  set k := sInf {j | insideCompactly V9 (exhauster (around D2 z) j)} with hkdef
  have hVk : closure (points V9) ⊆ points (exhauster (around D2 z) k) := by
    have hne : {j | insideCompactly V9 (exhauster (around D2 z) j)}.Nonempty := by
      obtain ⟨n, hn⟩ := N25_1Fin.exists_level hE.ex hVU
      exact ⟨n, hVU.1, hn⟩
    exact (Nat.sInf_mem hne).2
  have hlawR : HasLawOn P (fun x => (γ x, moveField (around D2 z) z (φ * (sd p.q).σ) (h x)))
      (maximal (sd p.q) (around D2 z) (fun w => m (w + z) + φ * (sd p.q).σ)) := by
    have h1 := hsam.2.2
    dsimp only at h1
    rw [ite_eq_right (show (Background.proper D2 m).U ≠ ⊤ from g2)] at h1
    exact h1
  have hrg := N25_1Fin.rg_proper hE hlawR
  have hgood : (sd p.q).good := N25_6.ordinary_seed_good hk
  have hgen : ∀ᵐ x ∂P, ∃ e : PlaneRay, e.generated ∧ Continuous e.X ∧
      γ x k = e.exitRay (exhauster (around D2 z) k) := by
    have hrep := N27_3.candidateRep_exit hgood hE.data (hE.ex.1 k).1
    have h2 := N27_1.RayMarginal.ae_marginal_generated hgood hrep
    have hl := hE.max.2.2 k
    rw [← hl.2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hl.1] at h2
    have h3 := ae_of_ae_map (measurable_fst.comp_aemeasurable hl.1) h2
    rw [← hlawR.2] at h3
    exact ae_of_ae_map hlawR.1 h3
  have hRS : ∀ᵐ x ∂P, T0 (restrictField (readDisc q ρ) (h x)) = (γ x k).exitRay V9 := hT0d m hmh Ω P h γ hsam
  -- the request which stops the ray
  have hWk : points Wρ ⊆ points (exhauster (around D2 z) k) := (subset_closure.trans hWV).trans
    (subset_closure.trans hVk)
  obtain ⟨M, hM, hMae⟩ := own_appr (n := 1) (z := fun _ => z) (γ := fun x _ => γ x) (θ := fun _ => φ) (i := 0)
    (k := k) (W := Wρ) (U := D2) (m := m) (P := P) (h := h) hgood ⟨g1, g3, g2, hmh⟩ hhm hsam h0W hWk o
  set F : Ω → Rcd := fun x => rcdAt (N30_2Fin.stp o Wρ) (γ x k) with hF
  set G : MeasurableSpace Ω := readSigma P F with hG
  let : MeasurableSpace Ω := mΩ
  obtain ⟨M'', hM''m, hM''⟩ : ∃ X' : Ω → Fld D2, Measurable[G] X' ∧ M =ᵐ[P] X' :=
    @PrintedP5A4Borel.exists_version Ω (Fld D2) G mΩ _ (LQGMetric.standardBorelSpace_distOn D2) ⟨0⟩ P M hM.2.2.1.2
  -- the part of the field with zero boundary values
  set x : Ω → Fld D2 := fun ω => hhm.mk h ω - regular D2 m with hx
  have hxm : Measurable x := (N25_2.measurable_sub_fld _).comp hhm.measurable_mk
  have hxae : x =ᵐ[P] fun ω => h ω - regular D2 m := by
    filter_upwards [hhm.ae_eq_mk] with ω hω
    simp only [hx, ← hω]
  have hxlaw : P.map x = gffLaw D2 (fun _ => 0) := by
    rw [Measure.map_congr hxae, show (fun ω => h ω - regular D2 m) = (fun T => T - regular D2 m) ∘ h from rfl,
      ← AEMeasurable.map_map_of_aemeasurable (N25_2.measurable_sub_fld _).aemeasurable hhm, hlaw.2]
    exact PrintedP5A4Help.map_sub_regular g1.2 hml
  set N : Ω → Fld D2 := fun ω => M'' ω - (s.1 + regular D2 ins) with hN
  have hsum : ∀ ω, s.1 + regular D2 ins + N ω = M'' ω := fun ω => by
    simp only [hN]
    abel
  have hsm : s.1 + regular D2 ins = regular D2 m := by
    rw [hs, hm, regular_add' (loc_of_harmonic hg) (loc_of_harmonic hins)]
  set l := ⌊(s.2 + κ) / (sd p.q).r⌋ with hl
  -- what is read on one sample
  have hpt : ∀ᵐ ω ∂P, lift0 (sd p.q).r κ T0 ins (s, x ω) ∈ N20_0.planeCont ∧
      ∃ e : PlaneRay, e.generated ∧ Continuous e.X ∧
        rcd0 o Wρ (sd p.q).r κ T0 ins (s, x ω) = rcdAt (N30_2Fin.stp o Wρ) e ∧
        rcdAt (N30_2Fin.stp o Wρ) e = ((F ω).1, (F ω).2.addIndex (-l)) ∧
        HarmonicDist (M'' ω) (points D2 \ (· + z) '' e.trace (N30_2Fin.stp o Wρ e)) ∧
        OwnAppr D2 z (φ * (sd p.q).σ + ((-l : ℤ) : ℝ) * (sd p.q).r) (sd p.q) e (N30_2Fin.stp o Wρ e) (M'' ω) ∧
        points (Schedule.outside D2 (fun _ => z) (fun _ => γ ω)
            (N30_2Fin.oneCut (0 : Fin 1) o Wρ k (fun _ => γ ω))) =
          points D2 \ (· + z) '' e.trace (N30_2Fin.stp o Wρ e) := by
    filter_upwards [hgen, hrg, hRS, hMae, hM'', hxae, hhm.ae_eq_mk] with ω h1 h2 h3 h4 h5 h6 h7
    obtain ⟨e, he, heX, hek⟩ := h1
    obtain ⟨h4a, h4b, h4c⟩ := h4
    have hlv := (h2.adm k).leaves
    have hlift : lift0 (sd p.q).r κ T0 ins (s, x ω) = ((γ ω k).exitRay V9).addIndex (-l) := by
      have hsum' : x ω + s.1 = h ω - regular D2 ins := by
        rw [h6, hs]
        have := regular_add' (loc_of_harmonic hg) (loc_of_harmonic hins)
        rw [← hm] at this
        rw [this]
        abel
      have e1 : restrictField (readDisc q ρ) (x ω + s.1) + regular (readDisc q ρ) ins
          = restrictField (readDisc q ρ) (h ω) := by
        rw [hsum', ← restrict_regular hOD (loc_of_harmonic hins), ← restrict_add hOD, sub_add_cancel]
      have h3' : T0 (restrictField (readDisc q ρ) (h ω)) = (γ ω k).exitRay V9 := h3
      unfold lift0
      dsimp only
      rw [e1, ← h3', ← hT0s]
      congr 2
      exact congrArg (· * (sd p.q).r) (Int.cast_neg (R := ℝ) l).symm
    have hMeq : M ω = M'' ω := h5
    rw [hMeq] at h4b h4c
    obtain ⟨c1, e', c2, c3, c4, c5, c6, c7⟩ := sample (p := sd p.q) hk.1 he heX (g := γ ω) (k := k) hek hlv.1
      h0W h0V hWV hVk l hlift h4b h4c
    refine ⟨c1, e', c2, c3, c4, c5, c6, c7, ?_⟩
    rw [h4a]
    have htr : e'.trace (N30_2Fin.stp o Wρ e') = (γ ω k).trace (N30_2Fin.stp o Wρ (γ ω k)) := by
      have a2 := congrArg (fun r : Rcd => r.2.trace r.1) c5
      have b1 : ∀ (a : PlaneRay) (t : ℝ), (a.absolute t).trace t = a.trace t := fun a t => by
        rw [IGBlueprint.Lib.N22_1.trace_absolute, min_self]
      have b2 : ∀ (a : PlaneRay) (n : ℤ) (t : ℝ), (a.addIndex n).trace t = a.trace t := fun _ _ _ => rfl
      simp only [rcdAt, b2, b1] at a2
      exact a2
    rw [htr]
  refine ⟨Ω, mΩ, P, x, N, hPp, hxm, hxlaw, fun ψ => ?_, ?_⟩
  swap
  · filter_upwards [hpt] with ω hω
    obtain ⟨c1, e, c2, c3, c4, -, c6, c7, -⟩ := hω
    refine ⟨c1, e, c2, c3, c4, ?_, ?_⟩
    · rw [hsum]
      exact c6
    · rw [hsum]
      exact c7
  -- the conditional law of the field given the record
  set R : Ω → Rcd := fun ω => rcd0 o Wρ (sd p.q).r κ T0 ins (s, x ω) with hR
  have hRm : Measurable R :=
    (measurable_rcd0 o Wρ (sd p.q).r κ hOD hT0m ins).comp (measurable_const.prodMk hxm)
  set τ : Rcd → Rcd := fun r => (r.1, r.2.addIndex (-l)) with hτ
  set τ' : Rcd → Rcd := fun r => (r.1, r.2.addIndex l) with hτ'
  have hτm : Measurable τ := measurable_fst.prodMk ((N26_1Fin.measurable_addIndex (-l)).comp measurable_snd)
  have hτ'm : Measurable τ' := measurable_fst.prodMk ((N26_1Fin.measurable_addIndex l).comp measurable_snd)
  have hinv : ∀ (r : Rcd) (a b : ℤ), a + b = 0 → ((r.2.addIndex a).addIndex b) = r.2 := by
    intro r a b hab
    rw [N25_1Fin.addIndex_addIndex, hab]
    unfold PlaneRay.addIndex
    simp
  have hττ' : ∀ r, τ (τ' r) = r := fun r => by
    simp only [hτ, hτ', hinv r l (-l) (by ring)]
  have hτ'τ : ∀ r, τ' (τ r) = r := fun r => by
    simp only [hτ, hτ', hinv r (-l) l (by ring)]
  set F' : Ω → Rcd := fun ω => τ' (R ω) with hF'
  have hF'm : Measurable F' := hτ'm.comp hRm
  have hFF' : F =ᵐ[P] F' := by
    filter_upwards [hpt] with ω hω
    obtain ⟨-, e, -, -, c4, c5, -, -, -⟩ := hω
    have h1 : R ω = τ (F ω) := c4.trans c5
    show F ω = τ' (R ω)
    rw [h1, hτ'τ]
  have hcomap : MeasurableSpace.comap F' (inferInstance : MeasurableSpace Rcd) =
      MeasurableSpace.comap R inferInstance := by
    have e1 : F' = τ' ∘ R := rfl
    have e2 : R = τ ∘ F' := funext fun ω => (hττ' (R ω)).symm
    refine le_antisymm ?_ ?_
    · rw [e1, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hτ'm.comap_le
    · conv_lhs => rw [e2]
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hτm.comap_le
  -- first given the sigma algebra of the request
  have hInt : ∀ Y : Ω → ℂ, AEStronglyMeasurable Y P → (∀ ω, ‖Y ω‖ ≤ 1) → Integrable Y P := fun Y hY hb =>
    Integrable.of_bound hY 1 (ae_of_all _ hb)
  have hev : ∀ Z : Ω → Fld D2, AEMeasurable Z P → AEStronglyMeasurable (fun ω => cis (Z ω ψ)) P :=
    fun Z hZ => ((measurable_cis.comp (N25_2.measurable_eval ψ)).comp_aemeasurable hZ).aestronglyMeasurable
  set a : Ω → ℂ := fun ω => cis ((h ω - M ω) ψ) with ha
  set b : Ω → ℂ := fun ω => cis ((M'' ω - regular D2 m) ψ) with hb
  have hsub : ∀ U V : Ω → Fld D2, AEMeasurable U P → AEMeasurable V P →
      AEStronglyMeasurable (fun ω => cis ((U ω - V ω) ψ)) P := by
    intro U V hU hV
    have h1 : AEMeasurable (fun ω => U ω ψ - V ω ψ) P :=
      ((N25_2.measurable_eval ψ).comp_aemeasurable hU).sub ((N25_2.measurable_eval ψ).comp_aemeasurable hV)
    exact (measurable_cis.comp_aemeasurable h1).aestronglyMeasurable
  have hM''a : AEMeasurable M'' P := hM.2.1.congr hM''
  have haInt : Integrable a P := hInt a (hsub h M hhm hM.2.1) fun _ => (norm_cis _).le
  have hbG : AEStronglyMeasurable[G] b P := by
    have h1 : Measurable[G] fun ω => (M'' ω - regular D2 m) ψ :=
      (N25_2.measurable_eval ψ).comp ((N25_2.measurable_sub_fld _).comp hM''m)
    exact (measurable_cis.comp h1).aestronglyMeasurable
  have habInt : Integrable (fun ω => a ω * b ω) P := by
    refine hInt _ ((hsub h M hhm hM.2.1).mul (hsub M'' (fun _ => regular D2 m) hM''a aemeasurable_const))
      fun ω => ?_
    rw [norm_mul]
    simp [ha, hb, norm_cis]
  have hprod : (fun ω => cis (x ω ψ)) =ᵐ[P] fun ω => a ω * b ω := by
    filter_upwards [hxae, hM''] with ω h1 h2
    rw [h1]
    simp only [ha, hb, ← cis_add]
    congr 1
    change h ω ψ - regular D2 m ψ = (h ω ψ - M ω ψ) + (M'' ω ψ - regular D2 m ψ)
    rw [h2]
    ring
  have hpull := condExp_bilin_of_aestronglyMeasurable_right (m := G) (μ := P) (ContinuousLinearMap.mul ℝ ℂ)
    (f := a) (g := b) hbG habInt haInt
  have hgreen := hM.2.2.2.2.2.2 ψ
  have h1 : P[fun ω => cis (x ω ψ)|G] =ᵐ[P] fun ω => cis (N ω ψ) * charGaussian 0 (greenCov
      (points D2 \ (· + z) '' (R ω).2.trace (R ω).1) ψ ψ) := by
    refine (condExp_congr_ae hprod).trans (hpull.trans ?_)
    filter_upwards [hgreen, hpt] with ω h2 h3
    obtain ⟨-, e, -, -, c4, -, -, -, c8⟩ := h3
    change (P[a|G]) ω * b ω = _
    have h4 : (P[a|G]) ω = charGaussian 0 (greenCov (points (Schedule.outside D2 (fun _ => z)
        (fun _ => γ ω) (N30_2Fin.oneCut (0 : Fin 1) o Wρ k (fun _ => γ ω)))) ψ ψ) := h2
    have htr : (R ω).2.trace (R ω).1 = e.trace (N30_2Fin.stp o Wρ e) := by
      have c4' : R ω = rcdAt (N30_2Fin.stp o Wρ) e := c4
      rw [c4']
      change (e.absolute (N30_2Fin.stp o Wρ e)).trace (N30_2Fin.stp o Wρ e) = _
      rw [IGBlueprint.Lib.N22_1.trace_absolute, min_self]
    have hbN : b ω = cis (N ω ψ) := by
      simp only [hb, hN, hsm]
    rw [h4, c8, htr, hbN, mul_comm]
  have hXint : Integrable (fun ω => cis (x ω ψ)) P :=
    hInt _ (hev x hxm.aemeasurable) fun _ => (norm_cis _).le
  have h2 := PrintedP5A4Help.condExp_readSigma (P := P) (F := F) (F' := F') hF'm hFF' hXint
  change P[fun ω => cis (x ω ψ)|MeasurableSpace.comap R inferInstance] =ᵐ[P] _
  rw [← hcomap]
  exact h2.symm.trans h1

end IGBlueprint.PrintedP5.PrintedP5A4Side
