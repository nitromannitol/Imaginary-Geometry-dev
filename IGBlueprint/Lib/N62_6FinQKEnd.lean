import IGBlueprint.Lib.N62_6FinQKLaw
import IGBlueprint.Lib.N62_6FinDefsC
import IGBlueprint.Lib.N62_6FinLin
import IGBlueprint.Lib.N6_3FinCover
import IGBlueprint.Lib.N5_2FinS

/-!
# Node 62.6: the corner of a pocket

**`cornerStep`**: for constant data, the lines from rational points near the left end of a pocket of the line `c` join the boundary of the pocket near this end. By
`ae_near` one such line `D` meets `c` before it leaves a small neighbourhood `F` of the entry. By 5.2 (`ae_hits`) its first contact is on the open arc of the pocket, hence at a
time `r` of `c` in `(p.first, p.last)`; `F` avoids the arc after `r₀`, so `r < r₀`, and `c` stays in `U` until `r₀`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin

namespace Qk

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_2Fin

variable {p : Pocket} {c : Curve} {k c₀ φ v : ℝ}

/-- **A real interval free of `c` with one point on the base lies on the base.** -/
theorem base_cross (hp : p.ofChord c) {x y : ℝ} (hy : realPt y ∈ p.base) (hf : Fre x y c) : realPt x ∈ p.base := by
  have hcR : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  have hoff : ∀ z ∈ uIcc x y, realPt z ∉ c.trace := fun z hz h => disjoint_left.1 hf h ⟨z, hz, rfl⟩
  set u : Set ℝ := {z | realPt z ∈ closure (onSphere p.dom) ∧ realPt z ∉ c.trace} with hu
  have hub : ∀ z ∈ u, realPt z ∈ p.base := by
    rintro z ⟨h1, h2⟩
    rcases N6_6Region.closed_cases hp h1 with h | h | ⟨t, ht, h⟩
    · exact absurd (N6_6Region.dom_in hp h).1 (N4_5B.realPt_mem_frontier z).2
    · exact h
    · exact absurd ⟨t, ⟨hp.1.trans ht.1, ht.2.trans hp.2.2.1⟩, h⟩ h2
  have huo : IsOpen u := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨h1, h2⟩
    obtain ⟨O, hO, hzO, hOd⟩ := N6_6Region.half_near (N6_6Region.dom_region hp).1 (N6_6Region.dom_closed hp) h2 h1
      ((N6_6Region.dom_in hp).trans sdiff_subset)
    filter_upwards [hcR.continuousAt.preimage_mem_nhds (hO.mem_nhds hzO),
      hcR.continuousAt.preimage_mem_nhds ((N9_8.isClosed_trace c).isOpen_compl.mem_nhds h2)] with w hw hw'
    refine ⟨mem_closure_iff.2 fun V hV hwV => ?_, hw'⟩
    obtain ⟨q, ⟨h3, h4⟩, h5⟩ := mem_closure_iff.1 (N9_8.realPt_mem_closure_half w) (V ∩ O) (hV.inter hO) ⟨hwV, hw⟩
    exact ⟨q, h3, hOd ⟨h4, h5⟩⟩
  have hyu : y ∈ u := ⟨N6_6Region.base_closure hp hy, hoff y right_mem_uIcc⟩
  have hcl : closure u ⊆ {z | realPt z ∈ closure (onSphere p.dom)} := closure_minimal (fun z hz => hz.1) (isClosed_closure.preimage hcR)
  exact hub x (isPreconnected_uIcc.subset_of_closure_inter_subset huo ⟨y, right_mem_uIcc, hyu⟩
    (fun z hz => ⟨hcl hz.1, hoff z hz.2⟩) left_mem_uIcc)

/-- **The first contact, from the two events.** -/
theorem first_contact (hp : p.ofChord c) {d : Curve} {y : ℝ} {F : Set Sph} (h0 : d.run 0 = pt 0) (hd : d.trace ⊆ closure half) (hy : realPt y ∈ p.base)
    (hn : Nea y F c d) (hh : Hits y (flk p.side 0) c d) :
    ∃ t ∈ unitInterval, ∃ r ∈ Ioo p.first p.last, translate y (d.run t) = c.run r ∧ ∀ s ∈ Icc 0 t, translate y (d.run s) ∈ F := by
  obtain ⟨t₁, h1, h2⟩ := hn
  obtain ⟨t, h3, h4, h5⟩ := hh
  have hle : t ≤ t₁ := not_lt.1 fun h => h5 _ h h1
  have hr : ∀ t : unitInterval, d.run t = d.rep t := N17_2Chart.run_coe d
  have hct := N5_2.continuous_translate (y : ℂ)
  have h6 := hits_bank (D := fun s => translate y (d.run s)) hp (hct.comp (run_c d)).continuousOn
    (by show translate y (d.run 0) ∈ _; rw [h0]; simpa [realPt, translate, atInfinity, pt] using hy)
    (fun s hs => N5_2L.translate_closure (Complex.ofReal_im y) (hd ⟨s, hs, rfl⟩)) t.2
    (fun r hr' => by
      have hrI : r ∈ unitInterval := ⟨hr'.1, hr'.2.le.trans t.2.2⟩
      show translate y (d.run r) ∉ _
      rw [show d.run r = d.rep ⟨r, hrI⟩ from hr ⟨r, hrI⟩, range_trace]
      exact h5 ⟨r, hrI⟩ hr'.2)
    (by show translate y (d.run t) ∈ _; rw [hr, range_trace]; exact h3) (by show translate y (d.run t) ∉ _; rw [hr]; exact h4)
  rw [hp.2.2.2.2.2.2.2.1] at h6
  obtain ⟨τ, hτ, hτe⟩ := N5_2.exists_of_mem_openTrace_part c hp.1 hp.2.1 hp.2.2.1 (ends_closure hp).2.2 h6
  refine ⟨t, t.2, τ, hτ, hτe.symm, fun s hs => ?_⟩
  have hsI : s ∈ unitInterval := ⟨hs.1, hs.2.trans t.2.2⟩
  rw [show d.run s = d.rep ⟨s, hsI⟩ from hr ⟨s, hsI⟩]
  exact h2 ⟨s, hsI⟩ (le_trans (show (⟨s, hsI⟩ : unitInterval) ≤ t from hs.2) hle)

/-- **A small set at the entry**: the curve is in `U` until `r₀`, and after `r₀` the arc is away from the set. -/
theorem entry_set (hp : p.ofChord c) (hc : c.Simple) {U : Set Sph} (hU : U ∈ 𝓝 (c.run p.first)) :
    ∃ r₀, c.run '' Icc p.first r₀ ⊆ U ∧ U ∩ (c.run '' Icc r₀ p.last)ᶜ ∈ 𝓝 (c.run p.first) := by
  have h1 : c.run ⁻¹' U ∈ 𝓝 p.first := (run_c c).continuousAt.preimage_mem_nhds hU
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 h1
  refine ⟨p.first + ε/2, ?_, inter_mem hU ?_⟩
  · rintro _ ⟨r, hr, rfl⟩
    refine hεU ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hr.1])]
    linarith [hr.2]
  · refine (isCompact_Icc.image (run_c c)).isClosed.isOpen_compl.mem_nhds ?_
    rintro ⟨r, hr, he⟩
    have h2 := hp.1; have h3 := hp.2.1; have h4 := hp.2.2.1
    have h5 := hc ⟨by linarith [hr.1], hr.2.trans h4⟩ ⟨h2, (h3.trans_le h4).le⟩ he
    linarith [hr.1]

/-- The line seen from another root. -/
theorem line_back (d : Steps) (k v v' φ : ℝ) (h : HField) : (d.line k v' φ h).map (translate (-(v : ℂ))) = (chd d k v' φ h).map (translate ((v' - v : ℝ) : ℂ)) := by
  rw [line_chd, N61_1.map_comp_curve (N5_2.continuous_translate _) (N5_2.continuous_translate _)]
  congr 1
  funext q
  induction q using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show pt (z + (v' : ℂ) + -(v : ℂ)) = pt (z + ((v' - v : ℝ) : ℂ))
    congr 1; push_cast; ring

/-- **The lines first meet `c` off the real line**, for all rational roots at once (5.2). -/
theorem ae_hits_two (hk : flowing k) (hC : |c₀ + φ * chi k| < lam k) (v : ℝ) :
    ∀ᵐ h ∂(two c₀ c₀).law, ∀ (v' : ℚ) (p : Pocket), p.ofChord (chd (two c₀ c₀) k v φ h) → p.last < 1 → realPt (v' - v) ∈ p.base →
      Hits (v' - v) (flk p.side 0) (chd (two c₀ c₀) k v φ h) (chd (two c₀ c₀) k v' φ h) := by
  have hd := two_valid c₀ c₀
  have hD : IsProbabilityMeasure (two c₀ c₀).law := N42_1Fin.prob_law hk hd
  have hl := legal_two hk.1 hC v
  have hT : ∀ᵐ h ∂(two c₀ c₀).law, Tame (chd (two c₀ c₀) k v φ h) := by
    have h1 := N4_5I.C3a k _ ⟨hk.1, hk.2.le⟩ (N5_2.ready_of_legal hl) hl
    rw [← N15_6.paired_fst hk.1 hl.1, ← (law_line hk hd v φ).2] at h1
    exact (ae_of_ae_map (law_line hk hd v φ).1 (ae_of_ae_map measurable_fst.aemeasurable h1)).mono fun h hg => N6_3Fin.tame_of_good hg
  refine ae_all_iff.2 fun v' => ?_
  filter_upwards [ae_hits hk (N4_1Final.n4_1 k hk.1).1 hd (N5_2.ready_of_legal hl) (h₁ := mvf k v φ) (h₂ := mvf k v' φ) (mvf_shift k v v' φ)
    (law_line hk hd v φ) (law_line hk hd v' φ) hT] with h h1 p hp hl hb
  exact h1 p ⟨hp, Or.inl hl⟩ (Or.inl hl) hb (leg_two hk.1 hC v')

end Qk

open Qk

/-- **The corner of a pocket.** -/
theorem cornerStep {k : ℝ} (hk : flowing k) : CornerStep k := by
  intro c₀ φ hC v
  have hsc : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  have hB := TopologicalSpace.isBasis_countableBasis Sph
  have hd := two_valid c₀ c₀
  filter_upwards [ae_near hk hC v ((TopologicalSpace.countable_countableBasis Sph).image closure) (by rintro _ ⟨V, -, rfl⟩; exact isClosed_closure),
    ae_hits_two hk hC v, ae_facts hk hd (legal_two hk.1 hC v), ae_all_iff.2 fun v' : ℚ => ae_facts hk hd (legal_two hk.1 hC (v' : ℝ))] with h H1 H2 H3 H4
  intro c p hp hps hl U hU
  obtain ⟨r₀, hr₀, hN⟩ := entry_set hp H3.1.1 hU
  obtain ⟨V, hV, hxV, hVU⟩ := hB.exists_closure_subset hN
  obtain ⟨a, ha, -, q, hq⟩ := exists_scale hp v one_pos
  have hqb : realPt (q - v) ∈ p.base := by rw [← hq]; exact N5_2Fin.base_atReal hp (sign_mem p.side ha)
  obtain ⟨v', h1, h2⟩ := H1 q (closure V) ⟨V, hV, rfl⟩ p hp hl hqb (mem_of_superset ((hB.isOpen hV).mem_nhds hxV) subset_closure)
  have hb := base_cross hp hqb h1
  obtain ⟨⟨hs, h0, hlast, hup⟩, -⟩ := H4 v'
  obtain ⟨t, ht, r, hr, hrt, hin⟩ := first_contact hp h0 hup hb h2 (H2 v' p hp hl hb)
  refine ⟨v', hb, ?_⟩
  intro D
  have hDe : D = (chd (two c₀ c₀) k v' φ h).map (translate ((v' - v : ℝ) : ℂ)) := line_back _ _ _ _ _ _
  obtain ⟨ψ, g1, g2, -, g3, g4⟩ := trn_clock hs ((v' : ℝ) - v)
  rw [← hDe] at g3 g4
  have hct : c.run r ∈ c.trace := ⟨r, ⟨hp.1.trans hr.1.le, hr.2.le.trans hp.2.2.1⟩, rfl⟩
  have e1 : D.run (ψ t) = c.run r := (g3 t ht).trans hrt
  have hsub : D.run '' Icc 0 (ψ t) ⊆ closure V := by
    rw [g4 t ht]
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact hin s hs
  have hrr : r < r₀ := by
    by_contra h5
    have h6 : c.run r ∈ closure V := by rw [← hrt]; exact hin t ⟨ht.1, le_rfl⟩
    exact (hVU h6).2 ⟨r, ⟨not_lt.1 h5, hr.2.le⟩, rfl⟩
  have hD0 : D.run 0 = realPt (v' - v) := by
    rw [← g2, g3 0 ⟨le_rfl, zero_le_one⟩, show (chd (two c₀ c₀) k v' φ h).run 0 = pt 0 from h0]
    simp [realPt, translate, atInfinity, pt]
  have hD1 : D.run 1 = pole := by
    rw [hDe]
    exact (N6_3Fin.map_finish_of (N5_2.continuous_translate _) _).trans (congrArg (translate ((v' - v : ℝ) : ℂ)) hlast)
  refine ⟨r, hr, ψ t, ⟨lt_of_le_of_ne (g1 t ht).1 fun h5 => ?_, lt_of_le_of_ne (g1 t ht).2 fun h5 => ?_⟩, e1,
    (image_mono (Icc_subset_Icc le_rfl hrr.le)).trans hr₀, hsub.trans (hVU.trans inter_subset_left)⟩
  · rw [← h5, hD0] at e1
    exact disjoint_left.1 hp.2.2.2.2.2.2.1 hb (e1 ▸ hct)
  · rw [h5, hD1] at e1
    have h6 : r = 1 := H3.1.1 ⟨hp.1.trans hr.1.le, hr.2.le.trans hp.2.2.1⟩ ⟨zero_le_one, le_rfl⟩ (e1.symm.trans H3.1.2.2.1.symm)
    linarith [hr.2, hp.2.2.1]

end IGBlueprint.Lib.N62_6Fin
