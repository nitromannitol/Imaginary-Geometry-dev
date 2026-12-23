import IGBlueprint.Lib.N50_2FinYTrf
import IGBlueprint.Lib.N50_2FinSit
import IGBlueprint.Lib.N48_3FinCelEnd

/-!
# Node 50.2, step `LowStep`: a random dilation of the critical field

`Good K Ψ t g`: the property `Ψ` holds for the field `scaleField t g`, and the paired filling follows the dilation. `bad_set`: there is a measurable set
of bad pairs `(t, g)`; almost every field has a Lebesgue null set of bad factors.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N50_2Fin.LowY

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin

variable {K : ℝ} {Ψ : HField → Prop}

/-- The factor `t` is good for the field `g`. -/
def Good (K : ℝ) (Ψ : HField → Prop) (t : ℝ) (g : HField) : Prop :=
  Ψ (scaleField t g) ∧ (pairedFill K (scaleField t g)).map (dilation t) = pairedFill K g

theorem rev_scale (K : ℝ) {s : ℝ} (hs : 0 < s) (g : HField) : reverseSigned K (scaleField s g) = scaleField s⁻¹ (reverseSigned K g) := by
  have h1 := in_scale (dual K) (inv_pos.2 hs) (-(reverseSigned K g))
  have neg : ∀ {r : ℝ}, 0 < r → ∀ f : HField, scaleField r (-f) = -scaleField r f := fun {r} hr f => by
    obtain ⟨k1, k2⟩ := N36_2Fin.Scl.bij_scale hr
    refine (N34_5FinDsk.pull_neg (U := hWin) (V := hWin) (b := fun _ => 0) k1 k2.injOn k2.mapsTo continuousOn_const f).trans ?_
    show -(pullAdd hWin _ _ _) = -(pullAdd hWin _ _ _)
    congr 2; funext z; simp
  have h2 : ∀ f : HField, signedIn (dual K) (-(reverseSigned K f)) = f := fun f => by
    have := N48_1Fin.rev_in K (signedIn (dual K) (-(reverseSigned K f)))
    have e := N48_1Fin.rev_in K (-(reverseSigned K f))
    rw [neg_neg] at e
    have := congrArg (reverseSigned K) e
    rwa [N48_1Fin.rev_rev, N48_1Fin.rev_rev] at this
  rw [inv_inv, h2] at h1
  rw [← h1, N48_1Fin.rev_in, neg (inv_pos.2 hs), neg_neg]

theorem crit_scale (hK : 0 < K) {s : ℝ} (hs : 0 < s) : ((criticalPair K).field K).map (scaleField s) = (criticalPair K).field K := by
  have m : ∀ {t : ℝ}, 0 < t → Measurable (scaleField t) := fun ht => (N36_2Fin.Scl.law_scale K ht).1
  rw [← N48_1Fin.law_rev hK, Measure.map_map (m hs) (N48_1Fin.meas_revSigned K)]
  have e : scaleField s ∘ reverseSigned K = reverseSigned K ∘ scaleField s⁻¹ := funext fun g => by
    show _ = reverseSigned K (scaleField s⁻¹ g)
    rw [rev_scale K (inv_pos.2 hs), inv_inv]; rfl
  rw [e, ← Measure.map_map (N48_1Fin.meas_revSigned K) (m (inv_pos.2 hs)), (N36_2Fin.Scl.law_scale K (inv_pos.2 hs)).2]

theorem good_ae (hF : N48_3Fin.Fill K (plainFill K)) (hK : 0 < K) (hΨ : ∀ᵐ g ∂(criticalPair K).field K, Ψ g) {s : ℝ} (hs : 0 < s) :
    ∀ᵐ g ∂(criticalPair K).field K, Good K Ψ s g := by
  have h1 : ∀ᵐ g ∂(criticalPair K).field K, Ψ (scaleField s g) := by
    rw [← crit_scale hK hs] at hΨ
    exact ae_of_ae_map (N36_2Fin.Scl.law_scale K hs).1.aemeasurable hΨ
  have h2 := hF.scale s⁻¹ (inv_pos.2 hs)
  rw [← N48_1Fin.law_rev' hK] at h2
  filter_upwards [h1, ae_of_ae_map (N48_1Fin.meas_revSigned K).aemeasurable h2] with g g1 g2
  refine ⟨g1, ?_⟩
  have hd := N36_2Fin.Scl.cont_dil hs
  have hd' := N36_2Fin.Scl.cont_dil (inv_pos.2 hs)
  have ex := N17_2Rev.continuous_exchange
  show (((plainFill K (reverseSigned K (scaleField s g))).map exchange).rev).map (dilation s) = ((plainFill K (reverseSigned K g)).map exchange).rev
  rw [← g2, rev_scale K hs, ← N3_2.rev_map isCompact_univ (subset_univ _) hd.continuousOn,
    N17_2Chart.map_map isCompact_univ isCompact_univ (subset_univ _) ex.continuousOn (mapsTo_univ _ _) hd.continuousOn,
    N17_2Chart.map_map isCompact_univ isCompact_univ (subset_univ _) hd'.continuousOn (mapsTo_univ _ _) ex.continuousOn]
  congr 2
  funext x
  exact N17_2Rev.dilation_exchange hs x

/-- **The bad factors.** -/
theorem bad_set (hF : N48_3Fin.Fill K (plainFill K)) (hK : 0 < K) (hΨ : ∀ᵐ g ∂(criticalPair K).field K, Ψ g) :
    ∃ B : Set (ℝ × HField), MeasurableSet B ∧ (∀ t g, 0 < t → (t, g) ∉ B → Good K Ψ t g) ∧
      ∀ᵐ g ∂(criticalPair K).field K, ∀ᵐ t ∂(volume : Measure ℝ), (t, g) ∉ B := by
  have : IsProbabilityMeasure ((criticalPair K).field K) := N7_1F.isProb_word K _
  obtain ⟨N, hN, mN, nN⟩ := exists_measurable_superset_of_null (ae_iff.1 hΨ)
  let σ : ℝ → ℝ := fun t => if 0 < t then t else 1
  have hσ : Measurable σ := Measurable.ite measurableSet_Ioi measurable_id measurable_const
  have hp : ∀ t, 0 < σ t := fun t => by show 0 < ite _ _ _; split_ifs with h; exacts [h, one_pos]
  have mP : Measurable (pairedFill K) := N48_1Fin.meas_pairG hF.meas
  have m1 := N48_3Fin.crv_meas hσ hp mP
  have m2 := N48_3Fin.scale_meas hσ hp
  let B : Set (ℝ × HField) := {p | scaleField (σ p.1) p.2 ∈ N} ∪ {p | (pairedFill K (scaleField (σ p.1) p.2)).map (dilation (σ p.1)) = pairedFill K p.2}ᶜ
  have mB : MeasurableSet B := (m2 mN).union (N48_3Fin.eq_set m1 (mP.comp measurable_snd)).compl
  refine ⟨B, mB, fun t g ht h => ?_, ?_⟩
  · have e : σ t = t := ite_eq_left ht
    obtain ⟨h1, h2⟩ := not_or.1 h
    simp only [mem_ofPred_eq, mem_compl_iff, not_not, e] at h1 h2
    exact ⟨not_not.1 fun hn => h1 (hN hn), h2⟩
  · have h1 : ∀ᵐ p ∂(volume : Measure ℝ).prod ((criticalPair K).field K), p ∉ B := by
      refine ae_iff.2 ?_
      simp only [not_not]
      refine (Measure.measure_prod_null mB).2 (ae_of_all _ fun t => ?_)
      have h2 := good_ae hF hK (Ψ := fun g => g ∉ N) (measure_eq_zero_iff_ae_notMem.1 nN) (hp t)
      refine measure_mono_null (fun g hg => ?_) (ae_iff.1 h2)
      rcases hg with h | h
      · exact fun h3 => h3.1 h
      · exact fun h3 => h h3.2
    have h2 := (Measure.measurePreserving_swap (μ := (criticalPair K).field K) (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae h1
    exact Measure.ae_ae_of_ae_prod h2

end IGBlueprint.Lib.N50_2Fin.LowY
