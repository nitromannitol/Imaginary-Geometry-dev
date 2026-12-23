import IGBlueprint.Lib.N56_11FinDefs
import IGBlueprint.Lib.N29_1InteriorEvent
import IGBlueprint.Lib.N38_3FinNoh
import IGBlueprint.Lib.N38_6FinDC

/-!
# Node 56.11: the open gap and the simple path

`openStep`: `OpenStep`, by restarts at rational times as in 38.3. `simpleStep`: `SimpleStep`. For `q ≤ 4` and `avoid q ≤ ρ` the path restarted
at any rational time is inside the disk at positive times (29.1), so it does not touch its past.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N56_11Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.RadSew (shiftW)
open IGBlueprint.Lib.N38_3Fin (Free noHit_rest ae_gap_good)
open IGBlueprint.Lib.N38_6Fin (tip_split radFun continuous_radFun)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N29_1

variable {q ρ μ w x : ℝ}

theorem openStep : OpenStep := by
  intro q ρ μ w x hq hρ ha hx
  have h1 : ∀ᵐ r ∂OneRadial q ρ μ w x, ∀ s : ℚ, r.oneGap (s : ℝ).toNNReal ∈ Ioo 0 (2 * π) →
      r.rest (s : ℝ).toNNReal ∈ Free := ae_all_iff.2 fun s => noHit_rest hq hρ ha hx _
  filter_upwards [h1, ae_gap_good (w := w) (μ := μ) hq hρ hx] with r hr hg t ht
  have hc' : Continuous fun s : ℝ => r.oneGap s.toNNReal := hg.1.comp continuous_real_toNNReal
  have ht0 : (0 : ℝ) < t := ht
  have hsub : Ioo (0 : ℝ) t ⊆ Icc 0 t := Ioo_subset_Icc_self
  have h2 : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) t), r.oneGap u.toNNReal ∈ Ioo 0 (2 * π) :=
    ae_restrict_of_ae_restrict_of_subset hsub (hg.2 t).1
  have hne : NeBot (ae (volume.restrict (Ioo (0 : ℝ) t))) := by
    refine ae_neBot.2 fun h => ?_
    have := congrArg (fun m : Measure ℝ => m univ) h
    simp at this
    exact ht.ne' this
  obtain ⟨u, hu, hu0⟩ := (h2.and (ae_restrict_mem measurableSet_Ioo)).exists
  have hO : IsOpen ({v : ℝ | r.oneGap v.toNNReal ∈ Ioo 0 (2 * π)} ∩ Ioo 0 t) :=
    (isOpen_Ioo.preimage hc').inter isOpen_Ioo
  obtain ⟨e, he, hb⟩ := Metric.isOpen_iff.1 hO u ⟨hu, hu0⟩
  obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (show u < u + e by linarith)
  obtain ⟨h3, h4⟩ := hb (show (s : ℝ) ∈ Metric.ball u e by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hs1)]; linarith)
  have hst : (s : ℝ).toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 h4.2.le
  have hcr : Continuous (r.rest (s : ℝ).toNNReal).oneGap := hg.1.comp (continuous_const.add continuous_id)
  have := Free.interior hcr (hr s h3) (t - (s : ℝ).toNNReal)
  have e1 : (r.rest (s : ℝ).toNNReal).oneGap (t - (s : ℝ).toNNReal) = r.oneGap t := by
    simp only [Radial.oneGap, Radial.rest, add_tsub_cancel_of_le hst]
  rwa [e1] at this

/-- **The restarted path is inside the disk.** -/
theorem inside_rest (hq : 0 < q) (hq4 : q ≤ 4) (hρ : -2 < ρ) (ha : avoid q ≤ ρ) (hx : x ∈ Icc 0 (2 * π)) (s : ℝ≥0) :
    ∀ᵐ r ∂OneRadial q ρ μ w x, shiftW r.W s ∈ InteriorDriverEvent := by
  have hτ : RecordStop (radial q μ (CircleWord.one w (w + x) ρ)) Radial.past (fun _ => s) :=
    ⟨aemeasurable_const, fun u => ⟨{_r | s ≤ u}, MeasurableSet.const _, ae_of_all _ fun _ => Iff.rfl⟩⟩
  have hprob : IsProbabilityMeasure (radial q μ (CircleWord.one w (w + x) ρ)) := N20_1G.prob (w := w) (μ := μ) hρ hx
  have hgood := N20_1G.good (w := w) (μ := μ) hq hρ hx
  have hG := RMk.markov_given (w := w) (μ := μ) hq hρ hx _ hτ
  rw [Measure.restrict_eq_self_of_ae_mem] at hG
  swap
  · filter_upwards [hgood] with r hr
    show (s : ℝ≥0∞) < r.life
    rw [hr.1]; exact ENNReal.coe_lt_top
  have h := N8_1Fin.ae_of_given hG (E := {p | p.2.W ∈ InteriorDriverEvent})
    ((N20_1R.measurable_W.comp measurable_snd) measurableSet_interiorDriverEvent) (by
      filter_upwards [hgood] with r hr
      have e : (r.record (CircleWord.one w (w + x) ρ) s).2.2 = CircleWord.one (r.W s) (r.W s + r.oneGap s) ρ :=
        N20_1Z.atCut_one ..
      show ∀ᵐ y ∂radial q μ (r.record (CircleWord.one w (w + x) ρ) s).2.2, _
      rw [e]
      filter_upwards [ae_radial_interior (μ := μ) (w := r.W s) hq hq4 hρ ha (hr.2.2.2 s),
        N20_1G.good (μ := μ) (w := r.W s) hq hρ (hr.2.2.2 s)] with y h1 h2 using
        mem_interiorDriverEvent h2.2.2.1 h2.2.1 h2.1 h1)
  exact h

theorem simpleStep : SimpleStep := by
  intro q ρ μ w x hq ha hx
  have hρ : -2 < ρ := by have := hq.1; unfold avoid at ha; linarith
  filter_upwards [N23_1Fin.ae_allGen (μ := μ) (w := w) hq.1 hρ hx, ae_radial_interior (μ := μ) (w := w) hq.1 hq.2 hρ ha hx,
    ae_all_iff.2 fun s : ℚ => inside_rest (μ := μ) (w := w) hq.1 hq.2 hρ ha hx (s : ℝ).toNNReal,
    (N20_1.n20_1_from_planeLaw q ρ μ hq.1 hρ (N20_0.exists_planeLaw hq.1 hρ)).1 w x hx] with r hA hin hrest hlim
  have hsep : ∀ s t : ℝ≥0, s < t → r.tip s ≠ r.tip t := fun s t hst he => by
    obtain ⟨u, hu1, hu2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 hst)
    set v : ℝ≥0 := (u : ℝ).toNNReal with hv
    have hvu : (v : ℝ) = u := Real.coe_toNNReal _ (s.2.trans hu1.le)
    have hsv : s < v := by rw [← NNReal.coe_lt_coe, hvu]; exact hu1
    have hvt : v < t := by rw [← NNReal.coe_lt_coe, hvu]; exact hu2
    have hA' := N28_1Fin.allGen_shift hA v
    have h1 : radialTip (shiftW r.W v) (t - v) ∈ D := by
      let a : Radial := ⟨shiftW r.W v, fun _ => shiftW r.W v, ⊤⟩
      have hval : a.valid := ⟨hA'.tip0.continuousOn, fun t _ => hA'.gen0 t⟩
      exact interior_of_mem_interiorDriverEvent (r := a) hA'.cont hval rfl (hrest u) _ (tsub_pos_of_lt hvt)
    have h2 := (hA.gen0 v).2.2.1.mapsTo h1
    have h3 : r.tip t = radialInv r.W v (radialTip (shiftW r.W v) (t - v)) := tip_split hA hvt.le
    rw [← h3, ← he, (hA.gen0 v).2.2.2.2.2] at h2
    exact (connectedComponentIn_subset _ _ h2).2 ⟨s, ⟨bot_le, hsv.le⟩, rfl⟩
  let p : RawCurve := ⟨fun u => radFun r u, continuous_radFun hA.tip0 hlim.1⟩
  have hp : r.path = Curve.ofRaw p := N17_2Chart.ofFun_eq fun u => rfl
  have hval : ∀ {u : unitInterval}, (u : ℝ) < 1 → p u = pt (r.tip ((u : ℝ) / (1 - u)).toNNReal) := fun hu => ite_eq_left hu
  have hmono : ∀ {u v : unitInterval}, u < v → (v : ℝ) < 1 → ((u : ℝ) / (1 - u)).toNNReal < ((v : ℝ) / (1 - v)).toNNReal := fun {u v} huv hv => by
    have huv' : (u : ℝ) < v := huv
    have h1 : (0 : ℝ) < 1 - v := by linarith
    have h2 : (0 : ℝ) < 1 - u := by linarith
    rw [Real.toNNReal_lt_toNNReal_iff_of_nonneg (div_nonneg u.2.1 h2.le), div_lt_div_iff₀ h2 h1]
    nlinarith
  have hne : ∀ u v : unitInterval, u < v → p u ≠ p v := fun u v huv he => by
    have huv' : (u : ℝ) < v := huv
    have hu1 : (u : ℝ) < 1 := huv'.trans_le v.2.2
    rcases v.2.2.lt_or_eq with hv | hv
    · rw [hval hu1, hval hv] at he
      exact hsep _ _ (hmono huv hv) (OnePoint.coe_injective he)
    · have e : p v = pt 0 := ite_eq_right (by rw [hv]; exact lt_irrefl _)
      rw [hval hu1, e] at he
      have h0 := OnePoint.coe_injective he
      have h1 : radialTip r.W ((u : ℝ) / (1 - u)).toNNReal ≠ 0 := by
        rw [← N23_1.radialCoverTip_exp hA.cont (hA.gen0 _)]; exact Complex.exp_ne_zero _
      exact h1 h0
  have hinj : Function.Injective p := fun u v he => by
    rcases lt_trichotomy u v with h | h | h
    · exact absurd he (hne _ _ h)
    · exact h
    · exact absurd he.symm (hne _ _ h)
  rw [hp]
  refine ⟨N4_5B.simple_ofRaw hinj, ?_⟩
  rw [N4_5B.openTrace_ofRaw hinj]
  rintro _ ⟨t, ht, rfl⟩
  rw [hval ht.2]
  exact ⟨_, hin _ (Real.toNNReal_pos.2 (div_pos ht.1 (by linarith [ht.2]))), rfl⟩

end IGBlueprint.Lib.N56_11Fin
