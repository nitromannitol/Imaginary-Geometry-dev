import IGBlueprint.Lib.N37_4FinBnkRadD
import IGBlueprint.Lib.N8_1FinMart
import IGBlueprint.Lib.N20_1InteriorLaw
import IGBlueprint.Lib.N23_1FinGen
import IGBlueprint.Lib.N56_1FinRst

/-!
# Node 37.4, parts of `BankPath`: the radial path misses each set which does not separate

`missStep : MissStep`. At a rational time shortly after the first visit of a small ball the preimage of `K` is off the radius to the driver point
(`rad_pick`). Restart there: with `NeverBack` the rest misses the preimage. If the whole path visited `K` almost surely, then for almost every past
the restarted path would visit the preimage almost surely (`given_null` for the measurable set `hitW K` of joined drivers).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)

variable {q ρ μ w x : ℝ} {K : Set ℂ}

/-- **The restart at a fixed time.** If the path visits `K` almost surely, then almost surely the path which is restarted at `T` from the record at
`T` visits the preimage of `K`, unless `K` was visited before. -/
theorem rad_restart (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Icc (0 : ℝ) (2 * π)) (hK : IsCompact K)
    (hhit : ∀ᵐ r ∂OneRadial q ρ μ w x, ∃ t, r.tip t ∈ K) (T : ℝ≥0) :
    ∀ᵐ r ∂OneRadial q ρ μ w x, r.oneGap T ∈ Icc (0 : ℝ) (2 * π) → (∀ t ≤ T, r.tip t ∉ K) →
      ∀ᵐ r' ∂OneRadial q ρ μ (r.W T) (r.oneGap T), ∃ t, r'.tip t ∈ closure D ∩ radialInv r.W T ⁻¹' K := by
  set a := CircleWord.one w (w + x) ρ
  set P := OneRadial q ρ μ w x with hP
  have hτ : RecordStop (radial q μ a) Radial.past (fun _ => T) :=
    ⟨aemeasurable_const, fun t => ⟨{r | T ≤ t}, MeasurableSet.const _, ae_of_all _ fun _ => Iff.rfl⟩⟩
  have hg := RMk.markov_given (μ := μ) (w := w) hq hρ hx (fun _ => T) hτ
  have hgood := N20_1G.good (q := q) (ρ := ρ) (μ := μ) (w := w) hq hρ hx
  have hν : (radial q μ a).restrict {r | (((fun _ : Radial => T) r : ℝ≥0) : ℝ≥0∞) < r.life} = P :=
    Measure.restrict_eq_self_of_ae_mem (hgood.mono fun r h => by
      show (T : ℝ≥0∞) < r.life
      rw [h.1]; exact ENNReal.coe_lt_top)
  rw [hν] at hg
  have hAG := N23_1Fin.ae_allGen (μ := μ) (w := w) hq hρ hx
  -- the null set of joined drivers
  let J : (ℝ≥0 × ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞) × CircleWord) × Radial → ℝ≥0 → ℝ := fun z => joinW T z.1.2.1.1 z.2.W
  have hJ : Measurable J := (measurable_joinW T).comp
    ((measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk (N20_1T.measurable_W.comp measurable_snd))
  have hN : MeasurableSet (J ⁻¹' (hitW K)ᶜ) := hJ measurableSet_hitW.compl
  have hself : ∀ r : Radial, J (r.record a T, r.rest T) = r.W := fun r => joinW_self T r.W
  have h0 : P.map (fun r => (r.record a T, r.rest T)) (J ⁻¹' (hitW K)ᶜ) = 0 := by
    rw [Measure.map_apply_of_aemeasurable (hg.1.prodMk hg.2.1) hN, measure_eq_zero_iff_ae_notMem]
    filter_upwards [hhit, hAG] with r h1 h2 h3
    refine h3 ?_
    rw [hself]
    exact (mem_hitW h2.cont h2.gen0 h2.tip0 hK).2 h1
  have hprob : IsProbabilityMeasure P := N20_1G.prob (w := w) (μ := μ) hρ hx
  have key := N8_1Fin.given_null hg hN h0
  filter_upwards [key, hAG] with r h1 hA hI hno
  have h2 : radial q μ (r.record a T).2.2 = OneRadial q ρ μ (r.W T) (r.oneGap T) := N20_1X.radial_atCut q ρ μ w x r T
  rw [h2] at h1
  filter_upwards [h1, N23_1Fin.ae_allGen (μ := μ) (w := r.W T) hq hρ hI, N56_1Fin.ae_W_zero (μ := μ) (w := r.W T) hq hρ hI] with r' h3 hA' h4
  have h5 : joinW T (fun s => r.W (min T s)) r'.W ∈ hitW K := by
    by_contra h; exact h3 h
  obtain ⟨c1, c2, c3, c4, c5⟩ := joinW_flow hA hA' h4
  obtain ⟨t, ht⟩ := (mem_hitW c1 c2 c3 hK).1 h5
  rcases le_total t T with h | h
  · rw [c4 t h] at ht
    exact absurd ht (hno t h)
  · obtain ⟨u, rfl⟩ := exists_add_of_le h
    rw [c5] at ht
    exact ⟨u, RadSew.tip_mem_closure hA'.cont (hA'.gen0 _), ht⟩

/-- **The radial path misses each compact set which does not separate.** -/
theorem missStep : MissStep := by
  intro hN hR hApp q ρ μ w x hq hρ hx K hK hKD hO
  have hx' : x ∈ Icc (0 : ℝ) (2 * π) := ⟨hx.1.le, hx.2.le⟩
  have h0K : (0 : ℂ) ∉ K := by
    obtain ⟨γ, -, -, h1, -, h2⟩ := hO
    rw [← h1]; exact (h2 1 ⟨one_pos, le_rfl⟩).2
  obtain ⟨d, hd, hdK⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl 0 h0K
  set ε := min (d / 2) (1 / 2)
  have hε0 : 0 < ε := by positivity
  have hεd : ε < d := (min_le_left _ _).trans_lt (half_lt_self hd)
  have hε1 : ε < 1 := (min_le_right _ _).trans_lt one_half_lt_one
  have hoff : ∀ z : ℂ, ‖z‖ ≤ ε → z ∉ K := fun z hz => hdK (mem_ball_zero_iff.2 (hz.trans_lt hεd))
  refine pos_iff_ne_zero.2 fun hzero => (hApp q ρ μ w x hq hρ hx K hK hKD hO ε ⟨hε0, hε1⟩).ne' ?_
  have hhit : ∀ᵐ r ∂OneRadial q ρ μ w x, ∃ t, r.tip t ∈ K :=
    (measure_eq_zero_iff_ae_notMem.1 hzero).mono fun r hr => by
      by_contra! h; exact hr h
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [N23_1Fin.ae_allGen (μ := μ) (w := w) hq.1 hρ hx', N20_1.ae_force_regularity (μ := μ) (w := w) hq.1 hρ hx',
    ae_all_iff.2 fun p : ℚ => rad_restart hq.1 hρ hx' hK hhit (p : ℝ).toNNReal] with r hA hF hres hmem
  obtain ⟨S, h1, h2, h3⟩ := hmem
  obtain ⟨p, hp1, hp2, hp3⟩ := rad_pick hA hF.2.1 (fun t => (hF.2.2 t).1) hK
    (fun a ha => hoff _ (hR r.W hA S ε hε0 hε1 h1 h2 a ha)) h3
  have h4 := hres p ⟨hp2.1.le, hp2.2.le⟩ hp1
  refine (hN q ρ μ (r.W (p : ℝ).toNNReal) _ hq hρ hp2 _ (rad_pre hA _ hK) inter_subset_left fun a ha h => hp3 a ha h.2).ne' ?_
  rw [measure_eq_zero_iff_ae_notMem]
  exact h4.mono fun r' ⟨t, ht⟩ hno => hno t ht

end IGBlueprint.Lib.N37_4Fin
