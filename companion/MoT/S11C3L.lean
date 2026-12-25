import MoT.S11C3A
import MoT.S11C3K

/-!
# 11.C3, part L: the law of the two fields, the limit
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.TV
open QuantumZipper (IsSimpleChord)
open IGBlueprint.Lib
open IGBlueprint.Lib.CurveBorel
open scoped Classical NNReal ENNReal

namespace MoT.S11C3

open Anc Sk11 S11ZA2 S13C2

attribute [local instance] sphMetric sph_secondCountable polish_sph borel_sph

variable {γ w : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {S : Ω → Stage} {G : Ω → HField} {σ : Test hWin} {y : Ω → ℝ}
  {𝒢 : Set Curve} (K : Pick γ 𝒢)

/-- Events which are read in the zoom of `J` near the root and on the chord. -/
theorem seen_set (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) (hS : SlitSample γ w P S G σ) {R : ℝ} (hR : 0 < R) {A : Set (HField × Curve)}
    (hA : MeasurableSet A) (hl : ∀ x x', nearC R x = nearC R x' → x ∈ A → x' ∈ A) :
    Tendsto (fun N : ℝ => (P.prod (heightLaw N)) (seen γ w σ S G ⁻¹' A)) atTop (𝓝 (limLaw γ w A)) := by
  have := Fact.mk (And.intro hγ hw)
  have := hS.field.prob
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace (Fld (Anc.ballWin hWin R)) := LQGMetric.standardBorelSpace_distOn _
  exact read_set (measurable_nearC R) (prob_Q hS) (fun N => aem_height (aem_seen hγ hw hS) N) (terminal_curve hγ hw hS hR) hA hl

theorem roots_set (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) (hS : SlitSample γ w P S G σ) (hy : ∀ᵐ ω ∂P, SlitGeom (S ω) (y ω)) {r : ℝ}
    (hr : 0 < r) {A : Set (HField × HField)}
    (hA : MeasurableSet A) (hl : ∀ x x', Prod.map (near r) (near r) x = Prod.map (near r) (near r) x' → x ∈ A → x' ∈ A) :
    Tendsto (fun N : ℝ => (P.prod (heightLaw N)) (roots γ w σ S G y ⁻¹' A)) atTop (𝓝 (wedges γ w A)) := by
  have := hS.field.prob
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace (Fld (Anc.ballWin hWin r)) := LQGMetric.standardBorelSpace_distOn _
  have hn := S11ZG.measurable_near (U := hWin) r
  exact read_set (hn.prodMap hn) (prob_Q hS) (fun N => aem_height (aem_roots hγ hw hS hy) N) (roots_tendsto hγ hw hS hy hr) hA hl

/-- **The characters of the two fields.** -/
theorem char_two (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) (hS : SlitSample γ w P S G σ) (hy : ∀ᵐ ω ∂P, SlitGeom (S ω) (y ω))
    (h𝒢 : GoodSet γ w 𝒢) (φ φ' : HTest) :
    ∫ p, cis (p.1 φ) * cis (p.2 φ') ∂wedges γ w = ∫ x, cis (K.XI .left x φ) * cis (K.XI .right x φ') ∂limLaw γ w := by
  have := Fact.mk (And.intro hγ hw)
  have := hS.field.prob
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hSB : ∀ r, StandardBorelSpace (Fld (Anc.ballWin hWin r)) := fun r => LQGMetric.standardBorelSpace_distOn _
  obtain ⟨r, hr, hφ, hφ'⟩ := exists_radius φ φ'
  have hn := S11ZG.measurable_near (U := hWin) r
  have hroots := aem_roots hγ hw hS hy
  have hseen := aem_seen hγ hw hS
  have mv : Measurable fun p : HField × HField => cis (p.1 φ) * cis (p.2 φ') :=
    ((meas_cis φ).comp measurable_fst).mul ((meas_cis φ').comp measurable_snd)
  have lv : ∀ p p' : HField × HField, Prod.map (near r) (near r) p = Prod.map (near r) (near r) p' →
      cis (p.1 φ) * cis (p.2 φ') = cis (p'.1 φ) * cis (p'.2 φ') := fun p p' h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [near_apply h1 hφ, near_apply h2 hφ']
  have hU := read_tendsto (hn.prodMap hn) (prob_Q hS) (fun N => aem_height hroots N) (roots_tendsto hγ hw hS hy hr) mv (fun p => norm_two _ _) lv
  refine limit_eq (Q := fun N : ℝ => P.prod (heightLaw N)) (prob_Q hS)
    (U := fun q => cis ((roots γ w σ S G y q).1 φ) * cis ((roots γ w σ S G y q).2 φ'))
    (fun N => (mv.comp_aemeasurable (aem_height hroots N)).aestronglyMeasurable) (fun q => norm_two _ _) hU fun δ hδ => ?_
  -- the constants
  obtain ⟨B, Bm, Ba, Be, Bl, Bo⟩ := MoT.S11C3.oscillation γ φ Metric.isOpen_ball hφ (half_pos hδ)
  obtain ⟨B', Bm', Ba', Be', Bl', Bo'⟩ := MoT.S11C3.oscillation γ φ' Metric.isOpen_ball hφ' (half_pos hδ)
  set d : ℝ≥0∞ := ENNReal.ofReal (δ / 5) with hdef
  have hd : 0 < d := ENNReal.ofReal_pos.2 (by linarith)
  obtain ⟨n, hn1⟩ := pick_level (μ := unitWedge γ w (.len .left)) Bm Ba Be hd
  obtain ⟨n', hn1'⟩ := pick_level (μ := unitWedge γ 2 (.len .right)) Bm' Ba' Be' hd
  obtain ⟨m, hm⟩ := Bo n
  obtain ⟨m', hm'⟩ := Bo' n'
  set ρ : ℝ := 32 + 4 * m + 4 * m' + 32 * m * ((m : ℝ) + 1) ^ 2 + 32 * m' * ((m' : ℝ) + 1) ^ 2 + r with hρdef
  have a1 : (0 : ℝ) ≤ 4 * m := by positivity
  have a2 : (0 : ℝ) ≤ 4 * m' := by positivity
  have a3 : (0 : ℝ) ≤ 32 * m * ((m : ℝ) + 1) ^ 2 := by positivity
  have a4 : (0 : ℝ) ≤ 32 * m' * ((m' : ℝ) + 1) ^ 2 := by positivity
  have hρr : r ≤ ρ := by linarith
  have h32 : 32 ≤ ρ := by linarith
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨R, hR1, hR⟩ := (((ev_full K hγ hw h𝒢 ρ).eventually (gt_mem_nhds hd)).and (eventually_gt_atTop 0)).exists
  have hball := Metric.ball_subset_ball (x := (0 : ℂ)) hρr
  have mV := measurable_chr K h𝒢.meas ρ R φ φ'
  have hV := read_tendsto (measurable_nearC R) (prob_Q hS) (fun N => aem_height hseen N) (terminal_curve hγ hw hS hR) mV
    (norm_chr K ρ R φ φ') (chr_local K h𝒢 hR (hφ.trans hball) (hφ'.trans hball))
  refine ⟨fun q => chr K ρ R φ φ' (seen γ w σ S G q), _, fun N => (mV.comp_aemeasurable (aem_height hseen N)).aestronglyMeasurable,
    fun q => norm_chr K ρ R φ φ' _, hV, ?_, ?_⟩
  · -- the limit of the readings on the event is close to the full integral
    have mI : Measurable fun x : HField × Curve => cis (K.XI .left x φ) * cis (K.XI .right x φ') :=
      ((meas_cis φ).comp (K.measurable_XI .left)).mul ((meas_cis φ').comp (K.measurable_XI .right))
    have i1 : Integrable (chr K ρ R φ φ') (limLaw γ w) := Integrable.of_bound mV.aestronglyMeasurable 1 (ae_of_all _ (norm_chr K ρ R φ φ'))
    have i2 : Integrable (fun x : HField × Curve => cis (K.XI .left x φ) * cis (K.XI .right x φ')) (limLaw γ w) :=
      Integrable.of_bound mI.aestronglyMeasurable 1 (ae_of_all _ fun x => norm_two _ _)
    have mE := (K.measurable_Ev h𝒢.meas ρ R).compl
    rw [← integral_sub i1 i2]
    have h1 : ∀ᵐ x ∂limLaw γ w, ‖chr K ρ R φ φ' x - cis (K.XI .left x φ) * cis (K.XI .right x φ')‖ ≤ (K.Ev ρ R)ᶜ.indicator (fun _ => (1 : ℝ)) x := by
      filter_upwards [ae_lim hγ hw h𝒢] with x hx
      by_cases hx1 : x ∈ K.Ev ρ R
      · rw [indicator_of_notMem (show x ∉ (K.Ev ρ R)ᶜ from fun h => h hx1), chr, indicator_of_mem hx1, nrm_eq hx.1 hR hx1.2.1]
        exact (norm_eq_zero.2 (sub_self _)).le
      · rw [indicator_of_mem (show x ∈ (K.Ev ρ R)ᶜ from hx1), chr, indicator_of_notMem hx1, zero_sub, norm_neg]
        exact norm_two _ _
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae (i1.sub i2).norm ((integrable_const _).indicator mE) h1).trans ?_)
    rw [integral_indicator mE, setIntegral_const, smul_eq_mul, mul_one]
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hR1.le
    rw [ENNReal.toReal_ofReal (by linarith)] at this
    exact this.trans (by linarith)
  · -- the bad event
    have e1 := seen_set hγ hw hS hR (A := (K.Ev ρ R)ᶜ) (K.measurable_Ev h𝒢.meas ρ R).compl fun x x' h h1 h2 => h1 (by
      obtain ⟨g, c⟩ := x
      obtain ⟨g', c'⟩ := x'
      obtain ⟨hg, rfl⟩ := Prod.mk.inj h
      exact Pick.ev_near h2 (Eq.symm hg))
    have e2 := roots_set hγ hw hS hy hr (A := B n ×ˢ univ) ((Bm n).prod MeasurableSet.univ) fun x x' h h1 =>
      ⟨Bl n _ _ (fun g hg => near_apply (Prod.mk.inj h).1 hg) h1.1, trivial⟩
    have e3 := roots_set hγ hw hS hy hr (A := univ ×ˢ B' n') (MeasurableSet.univ.prod (Bm' n')) fun x x' h h1 =>
      ⟨trivial, Bl' n' _ _ (fun g hg => near_apply (Prod.mk.inj h).2 hg) h1.2⟩
    rw [wedges, Measure.prod_prod, measure_univ, mul_one] at e2
    rw [wedges, Measure.prod_prod, measure_univ, one_mul] at e3
    let U : Ω × ℝ → ℂ := fun q => cis ((roots γ w σ S G y q).1 φ) * cis ((roots γ w σ S G y q).2 φ')
    let V : Ω × ℝ → ℂ := fun q => chr K ρ R φ φ' (seen γ w σ S G q)
    let E : Set (Ω × ℝ) := seen γ w σ S G ⁻¹' K.Ev ρ R ∩ roots γ w σ S G y ⁻¹' ((B n)ᶜ ×ˢ (B' n')ᶜ) ∩
      {q | R * scaleJ γ w σ (S q.1) (G q.1) q.2 < ‖tipOf S q.1‖} ∩ {q | δ < ‖U q - V q‖}
    have hE : NullMeasurableSet E (P.prod volume) := by
      have hUm : AEMeasurable U (P.prod volume) := mv.comp_aemeasurable hroots
      have hVm : AEMeasurable V (P.prod volume) := mV.comp_aemeasurable hseen
      refine (((hseen.nullMeasurableSet_preimage (K.measurable_Ev h𝒢.meas ρ R)).inter
        (hroots.nullMeasurableSet_preimage ((Bm n).compl.prod (Bm' n').compl))).inter ?_).inter ?_
      · exact nullMeasurableSet_lt ((aem_scaleJ hγ hw hS).const_mul R) (aem_fst (aem_tip hγ hw hS)).norm
      · exact nullMeasurableSet_lt aemeasurable_const (hUm.sub hVm).norm
    have e4 := finite_late hγ hw hS hy hE (by
      rintro ω b p g l z ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩
      obtain ⟨⟨ψ, s1, s2⟩, ⟨ψ', s1', s2'⟩, -⟩ := finite K g l z (par_scaled g.chord z.scale0) h1 hρ0 hR h4
      have o1 := not_lt.1 fun h => h2 (hm ψ s1.1 (small_osc s1 h32 (by linarith) (by linarith)) (zoomL γ w σ (S ω) (G ω) b) h)
      have o2 := not_lt.1 fun h => h3 (hm' ψ' s1'.1 (small_osc s1' h32 (by linarith) (by linarith)) (zoomR γ w σ (y ω) (S ω) (G ω) b) h)
      have h1 : seen γ w σ S G (ω, b) ∈ K.Ev ρ R := h1
      have h5 : δ < ‖U (ω, b) - V (ω, b)‖ := h5
      have eV : V (ω, b) = cis (chg γ hWin ψ (zoomL γ w σ (S ω) (G ω) b) φ) * cis (chg γ hWin ψ' (zoomR γ w σ (y ω) (S ω) (G ω) b) φ') := by
        show chr K ρ R φ φ' (seen γ w σ S G (ω, b)) = _
        rw [chr, indicator_of_mem h1, ← s2, ← s2']; rfl
      rw [eV] at h5
      have h6 := two_close (zoomL γ w σ (S ω) (G ω) b φ) (chg γ hWin ψ (zoomL γ w σ (S ω) (G ω) b) φ)
        (zoomR γ w σ (y ω) (S ω) (G ω) b φ') (chg γ hWin ψ' (zoomR γ w σ (y ω) (S ω) (G ω) b) φ')
      rw [abs_sub_comm (zoomL γ w σ (S ω) (G ω) b φ), abs_sub_comm (zoomR γ w σ (y ω) (S ω) (G ω) b φ')] at h6
      have h7 := h5.trans_le h6
      linarith)
    filter_upwards [e1.eventually (gt_mem_nhds hR1), e2.eventually (gt_mem_nhds hn1), e3.eventually (gt_mem_nhds hn1'),
      e4.eventually (gt_mem_nhds hd), (tip_late hγ hw hS hR).eventually (gt_mem_nhds hd)] with N f1 f2 f3 f4 f5
    have hsub : {q | δ < ‖U q - V q‖} ⊆ seen γ w σ S G ⁻¹' (K.Ev ρ R)ᶜ ∪ (roots γ w σ S G y ⁻¹' (B n ×ˢ univ) ∪
        (roots γ w σ S G y ⁻¹' (univ ×ˢ B' n') ∪ (E ∪ {q | ‖tipOf S q.1‖ ≤ R * scaleJ γ w σ (S q.1) (G q.1) q.2}))) := fun q hq => by
      by_cases g1 : seen γ w σ S G q ∈ K.Ev ρ R
      · by_cases g2 : (roots γ w σ S G y q).1 ∈ B n
        · exact Or.inr (Or.inl ⟨g2, trivial⟩)
        · by_cases g3 : (roots γ w σ S G y q).2 ∈ B' n'
          · exact Or.inr (Or.inr (Or.inl ⟨trivial, g3⟩))
          · rcases le_or_gt (‖tipOf S q.1‖) (R * scaleJ γ w σ (S q.1) (G q.1) q.2) with g4 | g4
            · exact Or.inr (Or.inr (Or.inr (Or.inr g4)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨⟨g1, g2, g3⟩, g4⟩, hq⟩)))
      · exact Or.inl g1
    have e5 : ENNReal.ofReal δ = d + (d + (d + (d + d))) := by
      rw [hdef, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add]
      · congr 1; ring
      all_goals positivity
    rw [e5]
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add f1.le ((measure_union_le _ _).trans (add_le_add f2.le
      ((measure_union_le _ _).trans (add_le_add f3.le ((measure_union_le _ _).trans (add_le_add f4.le f5.le))))))))

/-- **The law of the two fields.** -/
theorem law_two (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) (hS : SlitSample γ w P S G σ) (hy : ∀ᵐ ω ∂P, SlitGeom (S ω) (y ω))
    (h𝒢 : GoodSet γ w 𝒢) : (limLaw γ w).map (fun x => (K.XI .left x, K.XI .right x)) = wedges γ w := by
  have := Fact.mk (And.intro hγ hw)
  have hm : Measurable fun x => (K.XI .left x, K.XI .right x) := (K.measurable_XI .left).prodMk (K.measurable_XI .right)
  have : IsProbabilityMeasure ((limLaw γ w).map (fun x => (K.XI .left x, K.XI .right x))) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine pair_law_ext fun φ φ' => ?_
  rw [char_two K hγ hw hS hy h𝒢, integral_map hm.aemeasurable]
  exact (((meas_cis φ).comp measurable_fst).mul ((meas_cis φ').comp measurable_snd)).aestronglyMeasurable

end MoT.S11C3
