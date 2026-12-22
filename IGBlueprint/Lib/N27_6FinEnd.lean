import IGBlueprint.Lib.N27_6FinChr
import IGBlueprint.Lib.N25_6LandFol
import IGBlueprint.Lib.N6_3FinKer

/-!
# Node 27.6: the end of the chord with a weight outside the contact range

With one mark at `b` of weight `ρ ∉ (crit k, avoid k)` the chord ends at the pole or at the mark. So it
leaves each bounded region whose closure misses the mark.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N2_4

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

theorem run_one {a : Stage} (hg : a.generated) : a.path.run 1 = a.endPoint :=
  N6_3Fin.path_finish_eq hg

theorem end_avoid {k b ρ : ℝ} (hk : flowing k) (hb : 0 < b) (hρ : avoid k ≤ ρ) :
    ∀ᵐ c ∂chordal k (.one .right b ρ), c.run 1 = pole := by
  have hr := one_ready (ρ := ρ) hb
  have hc : ∀ (s : Side) (r : ℝ), avoid k ≤ (Word.one .right b ρ).cum s r := by
    have h0 : avoid k ≤ 0 := by unfold avoid; linarith [hk.2]
    intro s r
    cases s
    · rw [one_cum_left]; exact h0
    · rw [one_cum_right]; split_ifs
      exacts [hρ, h0]
  have hs := ae_strand hk hr fun s x _ => (N2_7.crit_lt_avoid k).trans_le (hc s |x|)
  obtain ⟨G, hG, hmap, hae⟩ := N4_5ObservableMean.exists_stage_reader ⟨hk.1, hk.2.le⟩ hr
  have h1 : ∀ᵐ c ∂chordal k (.one .right b ρ), StrandOK k (.one .right b ρ) (G c) :=
    ae_of_ae_map hG.aemeasurable (by rw [hmap]; exact hs)
  have hl : (Word.one .right b ρ).legal := by
    have h2 : -2 < avoid k := by unfold avoid; linarith [hk.1]
    exact ⟨hr.1, fun s r _ => h2.trans_le (hc s r)⟩
  filter_upwards [hae, h1] with c h2 h3
  have h4 := run_one h3.reg.gen
  rw [h2.1] at h4
  rw [h4, Stage.endPoint, ite_eq_left (h2.2.2.2.2.2.2 hl)]

theorem end_crit {k b ρ : ℝ} (hk : flowing k) (hb : 0 < b) (hρ : ρ ≤ crit k) :
    ∀ᵐ c ∂chordal k (.one .right b ρ), c.run 1 = realPt b := by
  have hρ' : ρ < avoid k := hρ.trans_lt (N2_7.crit_lt_avoid k)
  have hρ2 : ρ ≤ -2 := by unfold crit at hρ; linarith [hk.2]
  have ho : (w1 b ρ).ordered := ordered_one hb.le
  have hS : IsStageLaw k (w1 b ρ) (stageLaw k (w1 b ρ)) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 ho)
  rw [one_right]
  obtain ⟨e, X, hR, hXa, hlaw⟩ := hS
  rw [N6_3.chordal_eq_raw hk.1 ho hR]
  have hP : AEMeasurable (fun ω => Curve.ofRaw (PathMeasurable.raw (X ω))) e.law :=
    (PathMeasurable.measurable_path'.comp hR.1).aemeasurable
  have hms : MeasurableSet {c : Curve | c.run 1 = realPt b} :=
    N1_1.measurable_run 1 (measurableSet_singleton _)
  refine (ae_map_iff hP hms).2 ?_
  have hexp := ae_rat_exposed_general hk.1 hρ hb hR
  have htip := N2_4Swallow.ae_tip_of_runs hk.1 hb hρ' hR
  obtain ⟨-, ⟨F, B, -, hE⟩, hae⟩ := hR
  filter_upwards [hE.2.2.2.2, hae, hexp, htip] with ω hp hfg hq ht
  obtain ⟨hgs, τ, hsig, hcon, hre, hbel, -⟩ := ht
  have hW : Continuous (X ω).W := hfg.1.1
  have hW0 : (X ω).W 0 = 0 := hp.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hthr, -⟩ := hp
  have hex : ∀ y : ℝ, b < y → (X ω).toDrive.exposed y τ := fun y hy => by
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hy
    exact N2_5.exposed_of_lt _ hW (by rw [hW0]; exact hb.trans hr1) hr2 (hq τ hcon r hr1)
  have hlife : (X ω).life = τ := by
    refine le_antisymm (not_lt.1 fun hlt => ?_) hcon.1
    refine hthr τ hlt (Or.inr ?_)
    let i0 : Fin (w1 b ρ).right.length := ⟨0, by simp [w1]⟩
    have : (Finset.univ.filter fun i : Fin (w1 b ρ).right.length =>
        (X ω).toDrive.right (w1 b ρ) i τ = (X ω).W τ) = {i0} := by
      ext i
      have hi : i = i0 := Fin.ext (by have := i.2; simp [w1] at this; simpa [i0] using this)
      subst hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, iff_true]
      exact hcon.2.1
    refine le_of_eq_of_le ?_ hρ2
    refine Eq.trans (b := ∑ i ∈ ({i0} : Finset (Fin (w1 b ρ).right.length)), (w1 b ρ).ρR i) ?_ ?_
    · exact Finset.sum_congr this fun _ _ => rfl
    · exact Finset.sum_singleton _ _
  have him := (N2_4Swallow.facts_of_mem hb hgs).2.2
  rw [hsig, ENNReal.toNNReal_coe] at him
  have hτ : (X ω).η τ = (b : ℂ) := by
    refine Complex.ext ?_ (by rw [him, Complex.ofReal_im])
    rw [Complex.ofReal_re]
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun y hy => (hbel y hy (hex y hy)).le) hre
  show (Curve.ofRaw (PathMeasurable.raw (X ω))).run 1 = _
  rw [← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hfg.2), run_one hfg.2,
    Stage.endPoint, ite_eq_right (by rw [hlife]; exact ENNReal.coe_ne_top), hlife, ENNReal.toNNReal_coe, hτ]
  rfl

/-- **The end of the chord.** -/
theorem ae_end {k b ρ : ℝ} (hk : flowing k) (hb : 0 < b) (hρ : ρ ∉ Ioo (crit k) (avoid k)) :
    ∀ᵐ c ∂chordal k (.one .right b ρ), c.run 1 = pole ∨ c.run 1 = realPt b := by
  rcases le_or_gt ρ (crit k) with h | h
  · exact (end_crit hk hb h).mono fun c hc => Or.inr hc
  · exact (end_avoid hk hb (not_lt.1 fun h' => hρ ⟨h, h'⟩)).mono fun c hc => Or.inl hc

/-- Such a chord leaves a bounded region whose closure misses the mark, before it meets the pole. -/
theorem exists_out' {c : Curve} (hs : c.Simple) (h0 : c.start = pt 0) {b : ℝ}
    (h1 : c.run 1 = pole ∨ c.run 1 = realPt b) {B : Set ℂ} (hB : Bornology.IsBounded B)
    (hbB : (b : ℂ) ∉ B) :
    ∃ bc ∈ Ioc (0 : ℝ) 1, value (c.run bc) ∉ B ∧ ∀ t ∈ Icc 0 bc, c.run t ≠ pole := by
  rcases h1 with h1 | h1
  · obtain ⟨bc, h2, h3, h4⟩ := N25_6Land.exists_out hs h1 hB
    exact ⟨bc, ⟨h2.1, h2.2.le⟩, h3, h4⟩
  by_cases hp : ∃ s ∈ Icc (0 : ℝ) 1, c.run s = pole
  · obtain ⟨s, hs1, hs2⟩ := hp
    have hs0 : 0 < s := lt_of_le_of_ne hs1.1 fun h => by
      rw [← h] at hs2
      have : c.run 0 = pt 0 := h0
      rw [this] at hs2; exact OnePoint.coe_ne_infty _ hs2
    obtain ⟨M, hM⟩ := hB.subset_closedBall 0
    have hcl : IsClosed (pt '' Metric.closedBall (0 : ℂ) M) :=
      ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
    have h2 : ∀ᶠ t in 𝓝[<] s, c.run t ∈ (pt '' Metric.closedBall (0 : ℂ) M)ᶜ :=
      (((N17_2Window.continuous_run c).tendsto s).mono_left nhdsWithin_le_nhds).eventually
        (hcl.isOpen_compl.mem_nhds (by rw [hs2]; rintro ⟨w, -, h⟩; exact OnePoint.coe_ne_infty _ h))
    obtain ⟨t, ht, ht'⟩ := (h2.and (Ioo_mem_nhdsLT hs0)).exists
    have hne : ∀ v ∈ Icc 0 t, c.run v ≠ pole := fun v hv h => by
      have := hs ⟨hv.1, hv.2.trans (ht'.2.le.trans hs1.2)⟩ hs1 (h.trans hs2.symm)
      linarith [hv.2, ht'.2]
    exact ⟨t, ⟨ht'.1, ht'.2.le.trans hs1.2⟩,
      fun h => ht ⟨_, hM h, N4_5.pt_value' (hne t ⟨ht'.1.le, le_rfl⟩)⟩, hne⟩
  · refine ⟨1, ⟨zero_lt_one, le_rfl⟩, ?_, fun t ht h => hp ⟨t, ht, h⟩⟩
    rw [h1]; exact hbB

end IGBlueprint.Lib.N27_6Fin
