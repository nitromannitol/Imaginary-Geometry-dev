import IGBlueprint.Lib.N57_1FinOrd
import IGBlueprint.Lib.N17_3FinGen
import IGBlueprint.Lib.N15_7FinProb
import IGBlueprint.Lib.N15_5FinLaw

/-!
# Node 57.1: the two walks of the root chord meet near infinity

`far_left`: a chord with left weight below `κ/2 - 2` meets the left ray arbitrarily close to infinity. `contact_join`: in the single pocket of an
open walk these contacts are on the walk. `glued_far`, `pair_far`: the same for the pair of walks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N57_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (Good)
open IGBlueprint.Lib.N3_2 (good_adjacent prob_adj)
open IGBlueprint.Lib.N15_5Fin (Open join join_eq glued measurable_pair spec_side adj_open holder_join glued_of_comp)

/-- Contacts with the left ray in every neighborhood of infinity. -/
def FarLeft (c : Curve) : Prop := ∀ r : ℝ, ∃ x : ℝ, x < -r ∧ realPt x ∈ c.trace

variable {k l r : ℝ} {c y : Curve}

theorem far_left (hk : flowing k) (hl : -2 < l) (hr : -2 < r) (h : l < avoid k) : ∀ᵐ c ∂adjLaw k l r, FarLeft c := by
  have p := prob_adj hk.1 r l
  have hm : Measurable fun c : Curve => c.map mirror := N61_1.measurable_cmap N3_2.continuous_mirror
  have h1 : ∀ n : ℕ, ∀ᵐ c ∂adjLaw k r l, ∃ x : ℝ, (n : ℝ) + 1 < x ∧ realPt x ∈ c.trace := fun n => by
    have hu : (0 : ℝ) < n + 1 := by positivity
    have hd : Measurable fun c : Curve => c.map (dilation (n + 1)) := N61_1.measurable_cmap (N61_1.continuous_dilation hu.ne')
    rw [← N16_1Fin.adj_dil hk.1 hu]
    refine AeFactor.ae_map_of_ae hd ?_
    filter_upwards [N15_7Fin.far_ae hk hr hl h] with c ⟨t, ht, x, hx, he⟩
    refine ⟨(n + 1) * x, by nlinarith, ?_⟩
    rw [N6_3Fin.map_trace_of (N61_1.continuous_dilation hu.ne')]
    refine ⟨c.run t, N9_8.run_mem_trace c t, ?_⟩
    rw [he]
    show pt _ = pt _
    congr 1; push_cast; ring
  rw [← N3_2.adj_mirror k l r hk.1]
  refine AeFactor.ae_map_of_ae hm ?_
  filter_upwards [ae_all_iff.2 h1] with c hc a
  obtain ⟨n, hn⟩ := exists_nat_gt a
  obtain ⟨x, hx, hx'⟩ := hc n
  refine ⟨-x, by linarith, ?_⟩
  rw [N6_3Fin.map_trace_of N3_2.continuous_mirror]
  exact ⟨realPt x, hx', N5_4.mirror_realPt x⟩

/-- **Contacts in the pocket are contacts with the walk.** -/
theorem contact_join (hc : Open .right c) (hy : Good y) (h : FarLeft y) : FarContact c (join .right (c, y)) := by
  have hp := hc.spec
  set p := incident c Side.right.sign
  have hfit := (N3_2.wallChart_and_fit hp).2
  have hpole : p.chart pole = pole := (N3_2.free_ends hc.2.2 hc.1 hc.2.1 hp.1 (spec_side hp)).2
  have hcont : ContinuousOn p.chart (closure half) := hp.1.2.2.2.2.1.1.1.2
  rw [join_eq hp hy.2]
  intro a
  have hreal : ∀ x : ℝ, realPt x ∈ closure half := fun x => N9_8.realPt_mem_closure_half x
  have hpc : pole ∈ closure half := by rw [← hy.2.2.1]; exact hy.2.2.2 (N15_8Fin.finish_mem y)
  have h1 : Tendsto (fun x : ℝ => p.chart (realPt x)) atBot (𝓝 pole) := by
    have h2 : Tendsto (fun x : ℝ => realPt x) atBot (𝓝[closure half] pole) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hreal⟩
      have h3 : Tendsto pt (cocompact ℂ) (𝓝 pole) := by
        rw [← coclosedCompact_eq_cocompact]; exact OnePoint.tendsto_coe_infty
      refine h3.comp ?_
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      simpa using tendsto_abs_atBot_atTop
    have h4 := (hcont pole hpc).tendsto.comp h2
    rwa [hpole] at h4
  have h2 : ∀ᶠ x : ℝ in atBot, p.chart (realPt x) ∈ (pt '' Metric.closedBall 0 a)ᶜ := by
    refine h1.eventually (IsOpen.mem_nhds ?_ ?_)
    · exact ((isCompact_closedBall (0 : ℂ) a).image OnePoint.continuous_coe).isClosed.isOpen_compl
    · rintro ⟨z, -, e⟩; exact OnePoint.coe_ne_infty z e
  obtain ⟨B, hB⟩ := eventually_atBot.1 h2
  obtain ⟨x, hx, hxy⟩ := h (max (-B) 0)
  have hx0 : x < 0 := by have := le_max_right (-B) 0; linarith
  have h3 := hB x (by have := le_max_left (-B) 0; linarith)
  have h4 : p.chart (realPt x) ∈ c.trace := hfit.opposite x (by show 0 < (-1 : ℝ) * x; linarith)
  have h5 : p.chart (realPt x) ≠ pole := fun e =>
    OnePoint.coe_ne_infty _ (hfit.inj (hreal x) hpc (e.trans hpole.symm))
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 h5
  have hz' : pt z = p.chart (realPt x) := hz
  refine ⟨z, ?_, hz' ▸ h4, ?_⟩
  · by_contra hn
    exact h3 ⟨z, by simpa using not_lt.1 hn, hz'⟩
  · rw [hz', N19_2.trace_map_eq hy.2.2.2 hcont]
    exact mem_image_of_mem _ hxy

/-- **The pair of a walk open on the right and a chord in its pocket.** -/
theorem glued_far {ρ σ b σ' : ℝ} (hk : flowing k) (hρ : -2 < ρ) (hσ : avoid k ≤ σ) (hσ2 : -2 < σ) (hb : -2 < b) (hb2 : b < avoid k)
    (hσ' : -2 < σ') : ∀ᵐ z ∂glued .right (adjLaw k ρ σ) (adjLaw k b σ'), FarContact z.1 z.2 := by
  have ho : ordinary k := ⟨hk.1, hk.2.le⟩
  have p1 := prob_adj hk.1 ρ σ
  have p2 := prob_adj hk.1 b σ'
  refine AeFactor.ae_map_of_ae (measurable_pair .right) ?_
  have h1 : ∀ᵐ x ∂(adjLaw k ρ σ).prod (adjLaw k b σ'), Open .right x.1 :=
    Measure.quasiMeasurePreserving_fst.ae (adj_open ho hρ hσ2 .right hσ)
  have h2 : ∀ᵐ x ∂(adjLaw k ρ σ).prod (adjLaw k b σ'), Good x.2 ∧ FarLeft x.2 :=
    Measure.quasiMeasurePreserving_snd.ae ((good_adjacent ho hb hσ').and (far_left hk hb hσ' hb2))
  filter_upwards [h1, h2] with x h3 h4
  exact contact_join h3 h4.1 h4.2

/-- **A walk open on the right and a conditional chord on its right side meet near infinity.** -/
theorem pair_far {ρ σ ρ' σ' b : ℝ} (hk : flowing k) (hρ : -2 < ρ) (hσ : avoid k ≤ σ) (hσ2 : -2 < σ) (hσ' : -2 < σ')
    (hb : -2 < b) (hb2 : b < avoid k) {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {P : Measure Ω}
    [IsProbabilityMeasure P] {L R : Ω → Curve} {G : Ω → Y} (hL : HasLawOn P L (adjLaw k ρ σ))
    (h : Conditional P L (fun ω => (R ω, G ω)) fun c μ => HolderLaw k (.adjacent ρ' σ') .right b c (μ.map Prod.fst)) :
    ∀ᵐ ω ∂P, FarContact (L ω) (R ω) := by
  obtain ⟨K, hG, hR⟩ := h
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have : Nonempty Y := ⟨G (Classical.arbitrary Ω)⟩
  have hko : ordinary k := ⟨hk.1, hk.2.le⟩
  obtain ⟨κ, hκ, hκK, hlaw⟩ := N1_1.map_pair_eq_compProd hG
  have hP := prob_adj hk.1 ρ σ
  have hP' := prob_adj hk.1 b σ'
  have h1 : P.map (fun ω => (L ω, R ω)) = adjLaw k ρ σ ⊗ₘ (κ.map Prod.fst) := by
    have e : P.map (fun ω => (L ω, R ω)) = (P.map fun ω => (L ω, (R ω, G ω))).map (Prod.map id Prod.fst) := by
      rw [AEMeasurable.map_map_of_aemeasurable (measurable_id.prodMap measurable_fst).aemeasurable (hG.1.prodMk hG.2.1)]
      rfl
    rw [e, hlaw, hL.2, Measure.compProd_map measurable_fst]
  have hM : IsMarkovKernel (κ.map (Prod.fst : Curve × Y → Curve)) := Kernel.IsMarkovKernel.map _ measurable_fst
  rw [hL.2] at hκK hR
  have hs : ∀ᵐ c ∂adjLaw k ρ σ, κ.map Prod.fst c = (adjLaw k b σ').map fun y => join .right (c, y) := by
    filter_upwards [hκK, hR, adj_open hko hρ hσ2 .right hσ] with c h2 h3 h4
    rw [Kernel.map_apply _ measurable_fst, h2]
    exact holder_join (s := .right) (a := σ') (b := b) hko hb hσ' (fun r hr => N3_2.cum_adjacent_side _ _ _ hr) h4 h3
  rw [glued_of_comp hs] at h1
  have h2 := glued_far hk hρ hσ hσ2 hb hb2 hσ'
  rw [← h1] at h2
  exact ae_of_ae_map (hL.1.prodMk hG.2.1.fst) h2

end IGBlueprint.Lib.N57_1Fin
