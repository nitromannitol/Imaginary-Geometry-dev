import IGBlueprint.Lib.N19_4FinTouch
import IGBlueprint.Lib.N19_4FinDefs
import IGBlueprint.Lib.N4_5CompactObservation
import IGBlueprint.Lib.N17_3FinDet

/-!
# Node 19.4: a negative weight breaks the symmetry

`future`: with negative left weights the future of a filling chord after its visit of `-1` does not return to `-1` and
visits a point of `(-1,0)`. `neg`: the reversed reflection of such a path visits a point beyond `-1` before `-1`,
which a filling chord does not do.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N19_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N19_1Cor IGBlueprint.Lib.N19_1Rep
open IGBlueprint.Lib.N15_8Fin
open IGBlueprint.Lib.N16_1Fin (stopAt)
open IGBlueprint.Lib.N3_2 (starPath measurable_starPath)
open IGBlueprint.Lib.N17_1Fin (Front tn parts mob_tn land_of)
open IGBlueprint.Lib.N17_3Fin (Clocked clocked_fun map_fun rev_map_fun back_run homeo_run antiH)

local notation "I" => unitInterval

variable {K : ℝ} {w : Word}

/-- The path does not return to `0`. -/
def Rooted (q : Curve) : Prop := ∀ t ∈ I, q.run t = pt 0 → t = 0

theorem measurableSet_rooted : MeasurableSet {q : Curve | Rooted q} := by
  have e : {q : Curve | Rooted q} = ⋂ n : ℕ, {q | ∃ t ∈ Icc (1 / ((n : ℝ) + 1)) 1, q.run t = pt 0}ᶜ := by
    ext q
    simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff]
    constructor
    · rintro h n ⟨t, ht, he⟩
      have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have := h t ⟨h0.le.trans ht.1, ht.2⟩ he
      linarith [ht.1]
    · intro h t ht he
      by_contra h0
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_of_le_of_ne ht.1 (Ne.symm h0))
      exact h n ⟨t, ⟨hn.le, ht.2⟩, he⟩
  rw [e]
  exact MeasurableSet.iInter fun n => (N4_5CompactObservation.measurableSet_hits_compact isCompact_Icc
    measurable_const).compl

theorem clock_zero {c : Curve} {q : ℝ → Sph} {φ : ℝ → ℝ} (h : Clocked c q φ) : φ 0 = 0 := by
  obtain ⟨s, hs, he⟩ := h.surj N16_1Fin.mem_I0
  exact le_antisymm (he ▸ h.mono N16_1Fin.mem_I0 hs hs.1) (h.maps N16_1Fin.mem_I0).1

theorem rooted_map {d : Curve} (h : Rooted d) (hd : d.trace ⊆ closure half) {f : SphereMap}
    (hf : ContinuousOn f (closure half)) (hi : InjOn f (closure half)) (h0 : f (pt 0) = pt 0) : Rooted (d.map f) := by
  have hq : ContinuousOn (f ∘ d.run) I :=
    hf.comp (N1_2.continuousOn_run d) fun t ht => hd ⟨t, ht, rfl⟩
  obtain ⟨φ, hφ⟩ := clocked_fun hq
  rw [← map_fun] at hφ
  intro t ht he
  obtain ⟨s, hs, rfl⟩ := hφ.surj ht
  rw [hφ.run s hs] at he
  have h1 : d.run s = pt 0 := hi (hd ⟨s, hs, rfl⟩) N17_2Chart.pt_zero_mem (he.trans h0.symm)
  rw [h s hs h1, clock_zero hφ]

/-- **The future of a filling chord with negative left weights.** -/
theorem future (hK : 8 ≤ K) (hw : w.filling K) (hn : ∀ r, 0 ≤ r → w.cum .left r < 0) :
    ∀ᵐ c ∂chordal K w, Rooted (parts c).2 ∧ ∃ u > 0, realPt u ∈ (parts c).2.trace := by
  have hK0 : 0 < K := by linarith
  have hK4 : 4 < K := by linarith
  obtain ⟨hparts, m, hm, κ, hκ, h1, h2, h3⟩ := joint_law hK hw
  have hR := measurableSet_rooted
  have a1 : ∀ᵐ z ∂m ⊗ₘ κ, Rooted z.2.2 := by
    refine Measure.ae_compProd_of_ae_ae ((measurable_snd.comp measurable_snd) hR) ?_
    filter_upwards [h2, Measure.ae_ae_of_ae_compProd h3] with a ⟨μ, ν, hμ, hν, e, _, v, hv, hN⟩ ha
    obtain ⟨z₀, hz₀, -⟩ := ha.exists
    have hg := gg_strip hz₀.1.land
    have hb : ∀ᵐ q ∂ν, Rooted q := by
      rw [hN]
      refine (ae_map_iff (N14_1.aemeasurable_map_chordal hK0 hv.fill.1.1 hg.1.1.2) hR).2 ?_
      filter_upwards [fill_facts hK4 hv.fill] with d hd
      exact rooted_map hd.root hd.half.2.2 hg.1.1.2 hg.2 hg.1.2.1
    show ∀ᵐ y ∂κ a, Rooted y.2
    rw [e]
    have e2 : (μ.prod ν).map Prod.snd = ν := by simp [Measure.map_snd_prod]
    rw [← e2] at hb
    exact ae_of_ae_map measurable_snd.aemeasurable hb
  have a2 : ∀ᵐ z ∂m ⊗ₘ κ, ∀ L, Front L (alongRay .right) z.2.1 → ∃ u > 0, realPt u ∈ L.trace := by
    have h4 := touch hK4 hw hn
    have e : (m ⊗ₘ κ).map (fun z => z.2.1) = (chordal K w).map fun c => ((stopAt 1).cut c).map tn := by
      have e1 : (m ⊗ₘ κ).map (fun z => z.2.1) = ((m ⊗ₘ κ).map Prod.snd).map Prod.fst :=
        (Measure.map_map measurable_fst measurable_snd).symm
      rw [e1, h1, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hparts]
      rfl
    rw [← e] at h4
    exact ae_of_ae_map (measurable_fst.comp measurable_snd).aemeasurable h4
  have a3 : ∀ᵐ z ∂m ⊗ₘ κ, Rooted z.2.2 ∧ ∃ u > 0, realPt u ∈ z.2.2.trace := by
    filter_upwards [a1, a2, h3] with z b1 b2 ⟨b3, d, hd, hq⟩
    refine ⟨b1, ?_⟩
    obtain ⟨u, hu, hm⟩ := b2 _ b3.2.2
    refine ⟨u, hu, ?_⟩
    have hl := b3.1.land
    obtain ⟨y, hy, hfin, hL⟩ := land_of hl
    rw [esc_trace hL] at hm
    have hmem : realPt u ∈ z.1.trace := by
      rcases hm with h | h | ⟨x, hx, h⟩
      · exact h
      · exact absurd h (OnePoint.coe_ne_infty _)
      · have : x ≤ y := hx
        have := N9_8.realPt_injective h
        linarith
    obtain ⟨t, ht, he⟩ := hmem
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [show z.1.run 0 = pt 0 from hl.2.1, N17_1Fin.pt_zero_real] at he
      have := N9_8.realPt_injective he
      linarith
    have ht1 : t ≠ 1 := by
      rintro rfl
      rw [show z.1.run 1 = realPt y from hfin] at he
      have := N9_8.realPt_injective he
      linarith
    have h5 := arc_rim hl ⟨lt_of_le_of_ne ht.1 ht0.symm, lt_of_le_of_ne ht.2 ht1⟩
    rw [he] at h5
    rw [hq]
    exact (fut_sub hl hd).2 h5
  have a4 : ∀ᵐ y ∂(chordal K w).map parts, Rooted y.2 ∧ ∃ u > 0, realPt u ∈ y.2.trace := by
    rw [← h1]
    exact AeFactor.ae_map_of_ae measurable_snd a3
  exact ae_of_ae_map hparts a4

/-- The path visits a point of `(-1,0)` after its last visit of `-1`. -/
theorem fold_of {c : Curve} (h : Facts c) (h1 : Rooted (parts c).2) {u : ℝ} (hu : 0 < u)
    (h2 : realPt u ∈ (parts c).2.trace) :
    ∃ y : ℝ, -1 < y ∧ y < 0 ∧ ∃ t ∈ I, c.run t = realPt y ∧ ∀ s ∈ I, c.run s = realPt (-1) → s < t := by
  obtain ⟨g1, g2, g3⟩ := N16_1Fin.tail_run h.half (h.real (-1))
  set τ := c.firstTime {realPt (-1)} with hτ
  have hτI : τ ∈ I := N15_4Fin.ft_mem _ _
  have hin : ∀ r ∈ I, τ + (1 - τ) * r ∈ I := fun r hr =>
    ⟨by nlinarith [hr.1, hτI.1, hτI.2], by nlinarith [hr.2, hτI.2]⟩
  obtain ⟨φ, hφ⟩ := clocked_fun (q := fun r => c.run (τ + (1 - τ) * r))
    ((N1_2.continuousOn_run c).comp (by fun_prop) hin)
  obtain ⟨ψ, hψ⟩ := clocked_fun (q := tn ∘ (c.part τ 1).run)
    (mob_tn.cont.comp_continuousOn (N1_2.continuousOn_run _))
  have e2 : (parts c).2 = (c.part τ 1).map tn := by rw [parts, g3]
  rw [← map_fun, ← e2] at hψ
  have hrun : ∀ r ∈ I, (parts c).2.run (ψ (φ r)) = tn (c.run (τ + (1 - τ) * r)) := fun r hr => by
    rw [hψ.run _ (hφ.maps hr)]
    exact congrArg tn (hφ.run r hr)
  obtain ⟨t, ht, he⟩ := h2
  obtain ⟨s, hs, rfl⟩ := hψ.surj ht
  obtain ⟨r, hr, rfl⟩ := hφ.surj hs
  rw [hrun r hr] at he
  have hy1 : -1 < -(u + 1)⁻¹ := by
    have := inv_lt_one_of_one_lt₀ (show 1 < u + 1 by linarith)
    linarith
  have hy0 : -(u + 1)⁻¹ < 0 := neg_lt_zero.2 (inv_pos.2 (by linarith))
  have he' : c.run (τ + (1 - τ) * r) = realPt (-(u + 1)⁻¹) := by
    refine mob_tn.bij.1 (he.trans ?_)
    rw [tn, N16_1Fin.turn_real 1 hy0.ne]
    congr 1
    rw [inv_neg, inv_inv]; ring
  refine ⟨_, hy1, hy0, _, hin r hr, he', fun s hs hs' => ?_⟩
  by_contra hn
  have hτs : τ ≤ s := N16_1Fin.firstTime_le hs hs'
  have hle := not_lt.1 hn
  have hτ1 : τ < 1 := by
    refine lt_of_le_of_ne hτI.2 fun e => ?_
    have h3 := g1
    rw [e] at h3
    rw [show c.run 1 = pole from h.half.2.1] at h3
    exact OnePoint.coe_ne_infty _ h3.symm
  set r' := (s - τ) / (1 - τ) with hr'
  have h1τ : 0 < 1 - τ := by linarith
  have er : τ + (1 - τ) * r' = s := by rw [hr']; field_simp; ring
  have hr'I : r' ∈ I := ⟨div_nonneg (by linarith) h1τ.le, (div_le_one h1τ).2 (by linarith [hs.2])⟩
  have hrr : r ≤ r' := by
    have : (1 - τ) * r ≤ (1 - τ) * r' := by linarith
    exact le_of_mul_le_mul_left this h1τ
  have h4 := h1 _ (hψ.maps (hφ.maps hr'I)) (by rw [hrun r' hr'I, er, hs', N17_1Fin.tn_mark])
  have h5 : ψ (φ r) = 0 := le_antisymm
    (h4 ▸ hψ.mono (hφ.maps hr) (hφ.maps hr'I) (hφ.mono hr hr'I hrr)) (hψ.maps (hφ.maps hr)).1
  have h6 := hrun r hr
  have h7 := hrun r' hr'I
  rw [h5, he] at h6
  rw [h4, er, hs', N17_1Fin.tn_mark, h6, N17_1Fin.pt_zero_real] at h7
  have := N9_8.realPt_injective h7
  linarith

/-- The reversed reflection of a folded path is not a filling path. -/
theorem no_star {c : Curve} (hs : Facts (starPath c)) {y t : ℝ} (hy : -1 < y) (hy0 : y < 0) (ht : t ∈ I)
    (he : c.run t = realPt y) (hl : ∀ s ∈ I, c.run s = realPt (-1) → s < t) : False := by
  obtain ⟨φ, hφ⟩ := clocked_fun (back_run (homeo_run (c := c) antiH))
  rw [← rev_map_fun c antiH] at hφ
  change Clocked (starPath c) _ φ at hφ
  have hsym : ∀ {s : ℝ}, s ∈ I → 1 - s ∈ I := fun hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have h1 : (starPath c).run (φ (1 - t)) = realPt y⁻¹ := by
    rw [hφ.run _ (hsym ht)]
    show antiExchange (c.run (1 - (1 - t))) = _
    rw [sub_sub_cancel, he, N3_2.anti_real hy0.ne]
  have hy' : y⁻¹ < -1 := by
    have := (inv_lt_inv_of_neg hy0 (show (-1 : ℝ) < 0 by norm_num)).2 hy
    rwa [inv_neg, inv_one] at this
  obtain ⟨s, hsI, hst, hse⟩ := hs.run_order (x := y⁻¹) (y := -1) (Or.inl ⟨hy', by norm_num⟩) (hφ.maps (hsym ht)) h1
  obtain ⟨r, hr, rfl⟩ := hφ.surj hsI
  rw [hφ.run r hr] at hse
  have h2 : c.run (1 - r) = realPt (-1) := by
    have h3 : antiExchange (c.run (1 - r)) = realPt (-1) := hse
    rw [← N3_2.anti_invol (c.run (1 - r)), h3, N3_2.anti_real (by norm_num), inv_neg, inv_one]
  have h4 := hl _ (hsym hr) h2
  have h5 : φ (1 - t) = φ r := le_antisymm (hφ.mono (hsym ht) hr (by linarith)) hst
  rw [h5, hφ.run r hr, hse] at h1
  have := N9_8.realPt_injective h1
  linarith

/-- **A negative weight breaks the symmetry.** -/
theorem neg : Neg := by
  intro K l r hK hl hr hl' hr' hl0 h
  have hK0 : 0 < K := by linarith
  have hw : (Word.adjacent l r).filling K := by
    refine ⟨N7_1.legal_adj hl hr, fun s x hx => ?_⟩
    cases s
    · rw [N7_1.cum_adj_left _ _ hx]; exact hl'
    · rw [N7_1.cum_adj_right _ _ hx]; exact hr'
  have hp := N3_2.prob_adj hK0 l r
  have h1 : ∀ᵐ c ∂adjLaw K l r, Facts c := fill_facts (by linarith) hw
  have h2 := h1
  rw [← h] at h2
  have h3 := future hK hw fun x hx => by rw [N7_1.cum_adj_left _ _ hx]; exact hl0
  obtain ⟨c, c1, c2, c3, u, hu, c4⟩ := (h1.and ((ae_of_ae_map measurable_starPath.aemeasurable h2).and h3)).exists
  obtain ⟨y, y1, y2, t, ht, he, hs⟩ := fold_of c1 c3 hu c4
  exact no_star c2 y1 y2 ht he hs

end IGBlueprint.Lib.N19_4Fin
