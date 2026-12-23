import IGBlueprint.Lib.N79_1PosFldShf
import IGBlueprint.Lib.N4_1Corr

/-!
# `FieldStep` from its parts

`mean_cost`: the difference of the two means has a cost bounded for all cuts and tubes at once.
`fieldStep_of`: `FieldStep` from `DecayStep`, `RemainderStep`, `StripMeanStep`, `TubeMeanStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Pos.Fld

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Pos LQGMetric N25_2 N4_1

variable {I : AnnularCut} {m : Bool → ℝ} {η : ℝ} {j : Bool}

theorem cost_add {a b : ℂ → ℝ} (ha : ContinuousOn a (band I m j (7 / 4 * η))) :
    cost I m η j (fun z => a z + b z) ≤ 2 * cost I m η j a + 2 * cost I m η j b := by
  have he : Measurable (edge I.modulus) := Complex.measurable_re.min (measurable_const.sub Complex.measurable_re)
  have hm : AEMeasurable (fun z => ENNReal.ofReal (a z ^ 2 / edge I.modulus z ^ 2)) (volume.restrict (band I m j (7 / 4 * η))) :=
    (((ha.aemeasurable (isOpen_band I m j _).measurableSet).pow_const 2).div (he.pow_const 2).aemeasurable).ennreal_ofReal
  unfold cost
  rw [← lintegral_const_mul' _ _ (by simp), ← lintegral_const_mul' _ _ (by simp), ← lintegral_add_left' (hm.const_mul 2)]
  refine lintegral_mono fun z => ?_
  beta_reduce
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  gcongr
  nlinarith [sq_nonneg (a z - b z)]

theorem cost_add_le {a b : ℂ → ℝ} (ha : ContinuousOn a (band I m j (7 / 4 * η))) {q q' : ℝ} (hq : 0 ≤ q) (hq' : 0 ≤ q')
    (h1 : cost I m η j a ≤ ENNReal.ofReal q) (h2 : cost I m η j b ≤ ENNReal.ofReal q') :
    cost I m η j (fun z => a z + b z) ≤ ENNReal.ofReal (2 * q + 2 * q') := by
  refine (cost_add ha).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_ofNat]
  gcongr

/-- **The means.** -/
theorem mean_cost (hD : DecayStep) (m : Bool → ℝ) (hη : 0 < η) (B : ℝ) : ∃ q : ℝ, 0 ≤ q ∧ ∀ (p : PairParameters) (I : AnnularCut) (j : Bool)
    (u r : ℂ → ℝ), 0 < I.modulus → Harmonic (band I m j (2 * η)) u → Harmonic (band I m j (2 * η)) r →
      (∀ w ∈ band I m j (15 / 8 * η), |u w| ≤ B) → (∀ w ∈ band I m j (15 / 8 * η), |r w| ≤ B) →
      EdgeData p I m η j u → EdgeData p I m η j r → cost I m η j (fun z => u z - r z) ≤ ENNReal.ofReal q := by
  choose C hC0 hC using fun j => hD (m j) (7 / 4 * η) (15 / 8 * η) (by positivity) (by linarith)
  set Q : Bool → ℝ := fun j => (C j * (B + B)) ^ 2 * (2 * (|m j| + 7 / 4 * η)) with hQ
  have hQ0 : ∀ j, 0 ≤ Q j := fun j => by simp only [hQ]; positivity
  refine ⟨Q false + Q true, add_nonneg (hQ0 _) (hQ0 _), ?_⟩
  intro p I j u r hs hu hr hub hrb ⟨F, hF, f1, f2⟩ ⟨F', hF', g1, g2⟩
  have hle : Q j ≤ Q false + Q true := by
    cases j
    · exact le_add_of_nonneg_right (hQ0 _)
    · exact le_add_of_nonneg_left (hQ0 _)
  have hsub : band I m j (15 / 8 * η) ⊆ band I m j (2 * η) := band_mono hs (by linarith)
  have hw : 15 / 8 * η * I.modulus ≤ 2 * η * I.modulus := mul_le_mul_of_nonneg_right (by linarith) hs.le
  have key : ∀ z ∈ band I m j (7 / 4 * η), |u z - r z| ≤ C j * (B + B) * (edge I.modulus z / I.modulus) := by
    refine hC j I.modulus (mark I j) (B + B) (fun z => u z - r z) hs ?_ ?_ ⟨F ∪ F', hF.union hF', fun y hy hyw => ?_, fun y hy hyw => ?_⟩
    · exact fun z hz => (hu z (hsub hz)).sub (hr z (hsub hz))
    · exact fun z hz => (abs_sub _ _).trans (add_le_add (hub z hz) (hrb z hz))
    · have h1 := (f1 y (fun h => hy (Or.inl h)) (hyw.trans_le hw)).sub (g1 y (fun h => hy (Or.inr h)) (hyw.trans_le hw))
      rw [sub_self] at h1
      exact h1.mono_left (nhdsWithin_mono _ hsub)
    · have h1 := (f2 y (fun h => hy (Or.inl h)) (lt_of_lt_of_le hyw hw)).sub (g2 y (fun h => hy (Or.inr h)) (lt_of_lt_of_le hyw hw))
      rw [sub_self] at h1
      exact h1.mono_left (nhdsWithin_mono _ hsub)
  exact (cost_le hη hs key).trans (ENNReal.ofReal_le_ofReal hle)

theorem reg_add {U : Window} {a b c d : ℂ → ℝ} (ha : LocallyIntegrableOn a (points U)) (hb : LocallyIntegrableOn b (points U))
    (hc : LocallyIntegrableOn c (points U)) (hd : LocallyIntegrableOn d (points U)) (h : ∀ z, a z + b z = c z + d z) :
    regular U a + regular U b = regular U c + regular U d := by
  refine fld_ext fun φ => ?_
  show regular U a φ + regular U b φ = regular U c φ + regular U d φ
  rw [regular_apply ha, regular_apply hb, regular_apply hc, regular_apply hd, ← integral_add (integrable_mul_test_locW ha φ)
    (integrable_mul_test_locW hb φ), ← integral_add (integrable_mul_test_locW hc φ) (integrable_mul_test_locW hd φ)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [← add_mul, ← add_mul, h z]

/-- The law of the reference pair. -/
theorem ref_eq {p : PairParameters} {T : Bool → Tube} {r : Bool → ℂ → ℝ} (hη : 0 < η) (hs : 0 < I.modulus)
    (hP : ∀ j, IsProbabilityMeasure (paired p.q (T j).word)) (hT : ∀ j, Measurable ((T j).read p (bandWin I m η j)))
    (hr : ∀ j, (paired p.q (T j).word).map (fun x => (T j).read p (bandWin I m η j) x.2) =
      (gffLaw (wide I m η j) fun _ => 0).map fun Z => restrictField (bandWin I m η j) Z + regular (bandWin I m η j) (r j))
    {S : Set (Fld (bandWin I m η false) × Fld (bandWin I m η true))} (hS : MeasurableSet S) :
    ((paired p.q (T false).word).prod (paired p.q (T true).word)) (tubesRead p I m η T ⁻¹' S) =
      both I m η (regular (bandWin I m η false) (r false), regular (bandWin I m η true) (r true)) S := by
  have hP0 := hP false
  have hP1 := hP true
  have hW0 : IsProbabilityMeasure (gffLaw (wide I m η false) fun _ => 0) := wide_prob
  have hW1 : IsProbabilityMeasure (gffLaw (wide I m η true) fun _ => 0) := wide_prob
  have m1 : ∀ j, Measurable fun x : Curve × HField => (T j).read p (bandWin I m η j) x.2 := fun j => (hT j).comp measurable_snd
  have m2 : ∀ j, Measurable fun Z : Fld (wide I m η j) => restrictField (bandWin I m η j) Z + regular (bandWin I m η j) (r j) := fun j =>
    (measurable_add_fld _).comp (measurable_restrictField (win_le hη hs))
  have h := congrArg₂ Measure.prod (hr false) (hr true)
  rw [Measure.map_prod_map _ _ (m1 false) (m1 true), Measure.map_prod_map _ _ (m2 false) (m2 true)] at h
  have h' := congrArg (fun μ => μ S) h
  rw [Measure.map_apply ((m1 false).prodMap (m1 true)) hS, Measure.map_apply ((m2 false).prodMap (m2 true)) hS] at h'
  exact h'

/-- **`FieldStep` from its parts.** -/
theorem fieldStep_of (hD : DecayStep) (hR : RemainderStep) (hM : StripMeanStep) (hT : TubeMeanStep) : FieldStep := by
  intro p hp M hMg hMm a b K η m ha hab hη
  obtain ⟨q, hq0, hq⟩ := hR m η hη
  obtain ⟨B₁, hB₁⟩ := hM p hp M hMg hMm a b K η m ha hab hη
  obtain ⟨B₂, hB₂⟩ := hT p hp M hMg hMm a b K η m ha hab hη
  obtain ⟨q', hq'0, hq'⟩ := mean_cost hD m hη (max B₁ B₂)
  obtain ⟨C, -, hC⟩ := two_shift m hη
  set e := Real.exp (C * (2 * q + 2 * q')) with he
  refine ⟨2 * e.toNNReal, fun I i1 i2 i3 i4 i5 i6 T hfit => ?_⟩
  have hI : Cut p M a b K η m I := ⟨i1, i2, i3, i4, i5, i6⟩
  have hs : 0 < I.modulus := ha.trans_le i4.1
  obtain ⟨hmr, hP, Z, R, hZm, hRm, hZl, hind, hgood, hfin, hread⟩ := hq p I hp i1 i2 i6
  have hmeas : Measurable (bothRead p I m η) := (hmr false).prodMk (hmr true)
  refine ⟨hmeas, fun S hS => ?_⟩
  choose hPj hTm r hrh hrb hre hrl using fun j => hB₂ I hI j (T j) (hfit j)
  -- the difference of the means
  set u := stripMean p I with hu
  have hub := fun j => hB₁ I hI j
  have hdc : ∀ j, cost I m η j (fun z => u j z - r j z) ≤ ENNReal.ofReal q' := fun j =>
    hq' p I j (u j) (r j) hs (hub j).1 (hrh j) (fun w hw => ((hub j).2.1 w hw).trans (le_max_left _ _))
      (fun w hw => (hrb j w hw).trans (le_max_right _ _)) (hub j).2.2 (hre j)
  have h74 : ∀ j, band I m j (7 / 4 * η) ⊆ band I m j (2 * η) := fun j => band_mono hs (by linarith)
  have h32 : ∀ j, band I m j (3 / 2 * η) ⊆ band I m j (7 / 4 * η) := fun j => band_mono hs (by linarith)
  have hdh : ∀ j, Harmonic (band I m j (7 / 4 * η)) (fun z => u j z - r j z) := fun j z hz =>
    ((hub j).1 z (h74 j hz)).sub (hrh j z (h74 j hz))
  have lu : ∀ j, LocallyIntegrableOn (u j) (points (bandWin I m η j)) := fun j =>
    loc_win ((harm_cont (hub j).1).mono ((h32 j).trans (h74 j)))
  have lr : ∀ j, LocallyIntegrableOn (r j) (points (bandWin I m η j)) := fun j =>
    loc_win ((harm_cont (hrh j)).mono ((h32 j).trans (h74 j)))
  set c : Fld (bandWin I m η false) × Fld (bandWin I m η true) :=
    (regular (bandWin I m η false) (u false), regular (bandWin I m η true) (u true)) with hc
  set ρ : Fld (bandWin I m η false) × Fld (bandWin I m η true) :=
    (regular (bandWin I m η false) (r false), regular (bandWin I m η true) (r true)) with hρ
  set V : Fld I.window → Fld (bandWin I m η false) × Fld (bandWin I m η true) := fun h => (R false h + c.1, R true h + c.2) with hV
  -- the reference against one value of the remainder
  have fwd : ∀ t : ℝ, 0 ≤ t → ∀ h, (∀ j, Small I m η j t (R j h)) →
      both I m η ρ S ^ 2 ≤ ENNReal.ofReal (Real.exp (C * (2 * t + 2 * q'))) * both I m η (V h) S ∧
      both I m η (V h) S ^ 2 ≤ ENNReal.ofReal (Real.exp (C * (2 * t + 2 * q'))) * both I m η ρ S := by
    intro t ht h hh
    choose k hk hkc hkR using hh
    set d : Bool → ℂ → ℝ := fun j z => k j z + (u j z - r j z) with hd
    have hdH : ∀ j, Harmonic (band I m j (7 / 4 * η)) (d j) := fun j z hz => (hk j z hz).add (hdh j z hz)
    have hdC : ∀ j, cost I m η j (d j) ≤ ENNReal.ofReal (2 * t + 2 * q') := fun j =>
      cost_add_le (harm_cont (hk j)) ht hq'0 (hkc j) (hdc j)
    have lk : ∀ j, LocallyIntegrableOn (k j) (points (bandWin I m η j)) := fun j => loc_win ((harm_cont (hk j)).mono (h32 j))
    have ld : ∀ j, LocallyIntegrableOn (d j) (points (bandWin I m η j)) := fun j => loc_win ((harm_cont (hdH j)).mono (h32 j))
    have hdN : ∀ j, Harmonic (band I m j (7 / 4 * η)) (-(d j)) := fun j z hz => (hdH j z hz).neg
    have ld' : ∀ j, LocallyIntegrableOn (-(d j)) (points (bandWin I m η j)) := fun j => loc_win ((harm_cont (hdN j)).mono (h32 j))
    have l0 : ∀ j, LocallyIntegrableOn (fun _ => (0 : ℝ)) (points (bandWin I m η j)) := fun j => locallyIntegrableOn_zero
    have hp : ∀ j, R j h + regular (bandWin I m η j) (u j) = regular (bandWin I m η j) (r j) + regular (bandWin I m η j) (d j) := fun j => by
      rw [hkR j]
      exact reg_add (lk j) (lu j) (lr j) (ld j) fun z => by simp only [hd]; ring
    have hz : ∀ j, regular (bandWin I m η j) (d j) + regular (bandWin I m η j) (-(d j)) = 0 := fun j => by
      refine fld_ext fun φ => ?_
      show regular _ (d j) φ + regular _ (-(d j)) φ = 0
      rw [regular_apply (ld j), regular_apply (ld' j)]
      simp only [Pi.neg_apply, neg_mul, integral_neg, add_neg_cancel]
    have e1 : V h = (ρ.1 + regular (bandWin I m η false) (d false), ρ.2 + regular (bandWin I m η true) (d true)) :=
      Prod.ext (hp false) (hp true)
    have e2 : ρ = ((V h).1 + regular (bandWin I m η false) (-(d false)), (V h).2 + regular (bandWin I m η true) (-(d true))) := by
      rw [e1]
      refine Prod.ext ?_ ?_
      · show ρ.1 = ρ.1 + _ + _
        rw [add_assoc, hz false, add_zero]
      · show ρ.2 = ρ.2 + _ + _
        rw [add_assoc, hz true, add_zero]
    have ht' : 0 ≤ 2 * t + 2 * q' := by positivity
    refine ⟨?_, ?_⟩
    · rw [e1]; exact hC I hs d hdH _ ht' hdC ρ S hS
    · have := hC I hs (fun j => -(d j)) hdN _ ht' (fun j => by rw [cost_neg]; exact hdC j) (V h) S hS
      rwa [← e2] at this
  -- the field of the strip, from the values of the remainder
  have hW0 : IsProbabilityMeasure (gffLaw (wide I m η false) fun _ => 0) := wide_prob
  have hW1 : IsProbabilityMeasure (gffLaw (wide I m η true) fun _ => 0) := wide_prob
  have hZp : Measurable fun h => (Z false h, Z true h) := (hZm false).prodMk (hZm true)
  have hRp : Measurable fun h => (R false h, R true h) := (hRm false).prodMk (hRm true)
  have hres : ∀ j, Measurable (restrictField (bandWin I m η j) : Fld (wide I m η j) → _) := fun j =>
    measurable_restrictField (win_le hη hs)
  have ad : ∀ j, MeasurableAdd₂ (Fld (bandWin I m η j)) := fun j => measurableAdd₂_fld
  have ad0 := ad false
  have ad1 := ad true
  set S' : Set ((Fld (wide I m η false) × Fld (wide I m η true)) × (Fld (bandWin I m η false) × Fld (bandWin I m η true))) :=
    {x | (restrictField (bandWin I m η false) x.1.1 + (x.2.1 + c.1), restrictField (bandWin I m η true) x.1.2 + (x.2.2 + c.2)) ∈ S} with hS'
  have hS'm : MeasurableSet S' := by
    refine Measurable.prodMk (f := fun x : (Fld (wide I m η false) × Fld (wide I m η true)) ×
      (Fld (bandWin I m η false) × Fld (bandWin I m η true)) => restrictField (bandWin I m η false) x.1.1 + (x.2.1 + c.1))
      (g := fun x => restrictField (bandWin I m η true) x.1.2 + (x.2.2 + c.2)) ?_ ?_ hS
    · exact ((hres false).comp (measurable_fst.comp measurable_fst)).add
        ((measurable_add_fld c.1).comp (measurable_fst.comp measurable_snd))
    · exact ((hres true).comp (measurable_snd.comp measurable_fst)).add
        ((measurable_add_fld c.2).comp (measurable_snd.comp measurable_snd))
  have hG : I.gaussian p (bothRead p I m η ⁻¹' S) = ∫⁻ h, both I m η (V h) S ∂I.gaussian p := by
    have h1 : I.gaussian p (bothRead p I m η ⁻¹' S) = I.gaussian p {h | ((Z false h, Z true h), (R false h, R true h)) ∈ S'} := by
      refine measure_congr ?_
      filter_upwards [hread] with h hh
      refine propext ?_
      show (stripRead p I false _ h, stripRead p I true _ h) ∈ S ↔ _
      rw [hh false, hh true, add_assoc, add_assoc]
      rfl
    have h2 := (indepFun_iff_map_prod_eq_prod_map_map hZp.aemeasurable hRp.aemeasurable).1 hind
    have h3 := congrArg (fun μ => μ S') h2
    rw [Measure.map_apply (hZp.prodMk hRp) hS'm, hZl, Measure.prod_apply_symm hS'm,
      lintegral_map (measurable_measure_prodMk_right hS'm) hRp] at h3
    exact h1.trans h3
  have hVm : Measurable fun h => both I m η (V h) S := by
    have := (measurable_measure_prodMk_right (μ := (gffLaw (wide I m η false) fun _ => 0).prod (gffLaw (wide I m η true) fun _ => 0)) hS'm).comp hRp
    exact this
  rw [ref_eq hη hs hPj hTm hrl hS]
  refine ⟨?_, fun h0 => ?_⟩
  · -- the good values
    set N := toMeasurable (I.gaussian p) {h | ¬ ∀ j, Small I m η j q (R j h)} with hN
    have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
    have hhalf : (1 / 2 : ℝ≥0∞) ≤ I.gaussian p Nᶜ := by
      rw [prob_compl_eq_one_sub hNm, hN, measure_toMeasurable]
      refine ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top (by simp) hgood) ?_
      refine (add_le_add_left hgood _).trans (le_of_eq ?_)
      rw [one_div, ENNReal.inv_two_add_inv_two]
    have h1 : both I m η ρ S ^ 2 * (1 / 2) ≤ ENNReal.ofReal e * ∫⁻ h, both I m η (V h) S ∂I.gaussian p := by
      calc both I m η ρ S ^ 2 * (1 / 2) ≤ both I m η ρ S ^ 2 * I.gaussian p Nᶜ := by gcongr
        _ = ∫⁻ _ in Nᶜ, both I m η ρ S ^ 2 ∂I.gaussian p := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ h in Nᶜ, ENNReal.ofReal e * both I m η (V h) S ∂I.gaussian p := by
            refine setLIntegral_mono' hNm.compl fun h hh => ?_
            refine (fwd q hq0 h ?_).1
            by_contra hc
            exact hh (subset_toMeasurable _ _ hc)
        _ ≤ ∫⁻ h, ENNReal.ofReal e * both I m η (V h) S ∂I.gaussian p := setLIntegral_le_lintegral _ _
        _ = _ := lintegral_const_mul _ hVm
    rw [hG]
    calc both I m η ρ S ^ 2 = 2 * (both I m η ρ S ^ 2 * (1 / 2)) := by
          rw [mul_comm, mul_assoc, one_div, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
      _ ≤ 2 * (ENNReal.ofReal e * ∫⁻ h, both I m η (V h) S ∂I.gaussian p) := by gcongr
      _ = _ := by rw [← mul_assoc]; rfl
  · rw [hG, lintegral_eq_zero_iff hVm]
    filter_upwards [hfin] with h hh
    choose t ht using hh
    have hbig : ∀ j, Small I m η j (max 0 (max (t false) (t true))) (R j h) := fun j => by
      obtain ⟨k, h1, h2, h3⟩ := ht j
      refine ⟨k, h1, h2.trans (ENNReal.ofReal_le_ofReal ?_), h3⟩
      cases j
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    have h1 := (fwd _ (le_max_left _ _) h hbig).2
    rw [h0, mul_zero] at h1
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 bot_le)

end IGBlueprint.Lib.N79_1Pos.Fld
