import IGBlueprint.Lib.N9_4FinRdr

/-!
# Node 9.4: weak continuity of the redraw

`btw_lim`: when middle paths and their shields converge, suitable charts of the regions between the
shields converge. `redraw_lim`: the laws of the redrawn paths converge weakly.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N9_4Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N9_3Fin
open IGBlueprint.Lib.N8_1Fin (CC)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

theorem rep_inj {c : Curve} (h : c.Simple) : Function.Injective c.rep := fun s t e =>
  Subtype.ext (h s.2 t.2 (by rw [N17_2Chart.run_coe, N17_2Chart.run_coe, e]))

theorem range_rep (c : Curve) : range c.rep = c.trace := by
  ext p
  constructor
  · rintro ⟨u, rfl⟩; exact N17_2Chart.rep_mem_trace c u
  · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, (N17_2Chart.run_coe c ⟨t, ht⟩).symm⟩

theorem rep_zero (c : Curve) : c.rep 0 = c.start := (N17_2Chart.run_coe c 0).symm
theorem rep_one (c : Curve) : c.rep 1 = c.finish := (N17_2Chart.run_coe c 1).symm

/-- A reparametrized representative. -/
def rpar (c : Curve) (e : unitInterval ≃o unitInterval) : RawCurve := c.rep.comp ⟨e, e.continuous⟩

theorem rpar_apply (c : Curve) (e : unitInterval ≃o unitInterval) (t : unitInterval) :
    rpar c e t = c.rep (e t) := rfl

theorem rpar_zero (c : Curve) (e : unitInterval ≃o unitInterval) : rpar c e 0 = c.start := by
  rw [rpar_apply, show e 0 = 0 from e.map_bot, rep_zero]

theorem rpar_one (c : Curve) (e : unitInterval ≃o unitInterval) : rpar c e 1 = c.finish := by
  rw [rpar_apply, show e 1 = 1 from e.map_top, rep_one]

theorem range_rpar (c : Curve) (e : unitInterval ≃o unitInterval) : range (rpar c e) = c.trace := by
  rw [← range_rep]
  exact e.surjective.range_comp c.rep

theorem rpar_inj {c : Curve} (h : c.Simple) (e : unitInterval ≃o unitInterval) :
    Function.Injective (rpar c e) := (rep_inj h).comp e.injective

/-- Two simple chords that meet only at their ends. -/
structure Pr (L R : Curve) : Prop where
  chordL : halfChord L
  simpL : L.Simple
  chordR : halfChord R
  simpR : R.Simple
  meet : ∀ p, p ∈ L.trace → p ∈ R.trace → p = pt 0 ∨ p = pole

theorem Pr.of {M L R : Curve} (hM : Middle M) (hL : Shield .left M L) (hR : Shield .right M R) : Pr L R :=
  ⟨hL.chord, hL.simple, hR.chord, hR.simple, fun _ => Shield.meet (s := .left) hM hL hR⟩

/-- The boundary loop of the region between two shields. -/
theorem loop_facts {L R : Curve} {f : SphereMap} (h : Pr L R) (hf : Btw L R f) {w : ℂ} (hw : 0 < w.im) (e e' : unitInterval ≃o unitInterval) :
    ∃ (h0 : rpar L e 0 = rpar R e' 0) (h1 : rpar L e 1 = rpar R e' 1),
      Function.Injective (loopC w hw (rpar L e) (rpar R e') h0 h1) ∧
      range (loopC w hw (rpar L e) (rpar R e') h0 h1) = kap w '' (f '' (closure half \ half)) := by
  obtain ⟨cL, sL, cR, sR, hmt⟩ := h
  have h0 : rpar L e 0 = rpar R e' 0 := by rw [rpar_zero, rpar_zero, cL.1, cR.1]
  have h1 : rpar L e 1 = rpar R e' 1 := by rw [rpar_one, rpar_one, cL.2.1, cR.2.1]
  have mL : ∀ t, rpar L e t ∈ closure half := fun t =>
    cL.2.2 (range_rpar L e ▸ mem_range_self t)
  have mR : ∀ t, rpar R e' t ∈ closure half := fun t =>
    cR.2.2 (range_rpar R e' ▸ mem_range_self t)
  refine ⟨h0, h1, loopC_inj hw h0 h1 mL mR (rpar_inj sL e) (rpar_inj sR e') ?_, ?_⟩
  · intro s t h
    have a1 : rpar L e s ∈ L.trace := range_rpar L e ▸ mem_range_self s
    have a2 : rpar L e s ∈ R.trace := h ▸ range_rpar R e' ▸ mem_range_self t
    rcases hmt _ a1 a2 with h2 | h2
    · refine Or.inl (rpar_inj sL e ?_)
      rw [rpar_zero, cL.1, h2]
    · refine Or.inr (rpar_inj sL e ?_)
      rw [rpar_one, cL.2.1, h2]
  · rw [loopC_range hw h0 h1 mL mR, range_rpar, range_rpar, hf.rim cL cR]

/-- **Convergence of the charts between converging chords.** -/
theorem pair_lim {L R : ℕ → Curve} {L' R' : Curve} (tL : Tendsto L atTop (𝓝 L'))
    (tR : Tendsto R atTop (𝓝 R')) (hP : ∀ n, Pr (L n) (R n)) (hP' : Pr L' R')
    {f : ℕ → SphereMap} {f' : SphereMap} (hf : ∀ n, Btw (L n) (R n) (f n)) (hf' : Btw L' R' f')
    {w : ℕ → ℂ} {w' : ℂ} (hw : ∀ n, 0 < (w n).im) (hw' : 0 < w'.im) (hwl : Tendsto w atTop (𝓝 w'))
    (hmem : ∀ n, pt (w n) ∈ f n '' half) (hmem' : pt w' ∈ f' '' half) :
    ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ ∃ b : ℝ, 0 < b ∧
      CC (fun n => f n ∘ N17_2Chart.aff (a n) 0) (f' ∘ N17_2Chart.aff b 0) := by
  obtain ⟨eL, heL⟩ := rep_close tL
  obtain ⟨eR, heR⟩ := rep_close tR
  choose a ha ζ β Φ hD using fun n => disk_form (hf n).emb (hw n) (hmem n)
  obtain ⟨b, hb, ζ', β', Ψ, hD'⟩ := disk_form hf'.emb hw' hmem'
  refine ⟨a, ha, b, hb, ?_⟩
  -- dilations keep the region and its boundary
  have dil : ∀ {g : SphereMap} {c : ℝ}, 0 < c →
      (g ∘ N17_2Chart.aff c 0) '' (closure half \ half) = g '' (closure half \ half) := by
    intro g c hc
    rw [image_comp]
    congr 1
    have h1 : ∀ {d : ℝ}, 0 < d → N17_2Chart.aff d 0 '' (closure half \ half) ⊆ closure half \ half := by
      rintro d hd _ ⟨p, hp, rfl⟩
      rw [rim_eq] at hp ⊢
      rcases hp with (rfl | rfl) | (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact Or.inl (Or.inl (by rw [N17_2Chart.aff_pt]; simp))
      · exact Or.inl (Or.inr rfl)
      all_goals
        have e : N17_2Chart.aff d 0 (realPt x) = realPt (d * x) := by
          show N17_2Chart.aff d 0 (pt (x : ℂ)) = pt ((d * x : ℝ) : ℂ)
          rw [N17_2Chart.aff_pt]; push_cast; simp
        rw [e]
      · exact Or.inr (Or.inl ⟨_, by
          simp only [Side.ray, Side.sign, mem_ofPred_eq] at hx ⊢; nlinarith, rfl⟩)
      · exact Or.inr (Or.inr ⟨_, by
          simp only [Side.ray, Side.sign, mem_ofPred_eq] at hx ⊢; nlinarith, rfl⟩)
    refine subset_antisymm (h1 hc) fun p hp => ?_
    refine ⟨N17_2Chart.aff c⁻¹ 0 p, h1 (inv_pos.2 hc) ⟨p, hp, rfl⟩, ?_⟩
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    induction p using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show N17_2Chart.aff c 0 (N17_2Chart.aff c⁻¹ 0 (pt z)) = pt z
      rw [N17_2Chart.aff_pt, N17_2Chart.aff_pt]
      congr 1
      push_cast
      field_simp
      ring
  have h00 : ∀ {g : SphereMap} {c : ℝ}, g (pt 0) = pt 0 → (g ∘ N17_2Chart.aff c 0) (pt 0) = pt 0 := by
    intro g c hg
    rw [Function.comp_apply, N17_2Chart.aff_pt]
    simpa using hg
  choose l0 l1 li lr using fun n => loop_facts (hP n) (hf n) (hw n) (eL n) (eR n)
  obtain ⟨l0', l1', li', lr'⟩ := loop_facts hP' hf' hw' (OrderIso.refl _) (OrderIso.refl _)
  exact chart_lim (fun n => (hf n).emb.comp (Emb.aff (ha n) 0)) (hf'.emb.comp (Emb.aff hb 0))
    (fun n => h00 (hf n).zero) (h00 hf'.zero) hw hw' hwl hD hD'
    (loopC_lim hw hw' hwl l0 l1 l0' l1' (fun ε hε => heL ε hε) (fun ε hε => heR ε hε)) li li'
    (fun n => by rw [lr n, dil (ha n)]) (by rw [lr', dil hb])

/-- **Convergence of the charts between converging shields.** -/
theorem btw_lim {M L R : ℕ → Curve} {M' L' R' : Curve} (tM : Tendsto M atTop (𝓝 M'))
    (tL : Tendsto L atTop (𝓝 L')) (tR : Tendsto R atTop (𝓝 R'))
    (hM : ∀ n, Middle (M n)) (hM' : Middle M') (hL : ∀ n, Shield .left (M n) (L n))
    (hL' : Shield .left M' L') (hR : ∀ n, Shield .right (M n) (R n)) (hR' : Shield .right M' R')
    {f : ℕ → SphereMap} {f' : SphereMap} (hf : ∀ n, Btw (L n) (R n) (f n)) (hf' : Btw L' R' f') :
    ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ ∃ b : ℝ, 0 < b ∧
      CC (fun n => f n ∘ N17_2Chart.aff (a n) 0) (f' ∘ N17_2Chart.aff b 0) := by
  obtain ⟨eM, heM⟩ := rep_close tM
  -- base points on the middle paths
  set t₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have ht₀ : t₀ ≠ 0 ∧ t₀ ≠ 1 := by
    constructor <;> intro h <;> have := congrArg Subtype.val h <;> norm_num [t₀] at this
  have hmid : ∀ {c : Curve} (_ : Middle c) (e : unitInterval ≃o unitInterval), c.rep (e t₀) ∈ c.openTrace := by
    intro c hc e
    rw [openTrace_simple hc.2.1]
    refine ⟨N17_2Chart.rep_mem_trace c _, ?_⟩
    rintro (h | h)
    · rw [← rep_zero] at h
      exact ht₀.1 (by rw [← e.symm_apply_apply t₀, rep_inj hc.2.1 h]; exact e.symm.map_bot)
    · rw [mem_singleton_iff, ← rep_one] at h
      exact ht₀.2 (by rw [← e.symm_apply_apply t₀, rep_inj hc.2.1 h]; exact e.symm.map_top)
  have hbase : ∀ n, ∃ w : ℂ, 0 < w.im ∧ pt w = (M n).rep (eM n t₀) := fun n =>
    (hM n).2.2 (hmid (hM n) (eM n))
  obtain ⟨w', hw', ew'⟩ : ∃ w : ℂ, 0 < w.im ∧ pt w = M'.rep t₀ :=
    hM'.2.2 (hmid hM' (OrderIso.refl _))
  choose w hw ew using hbase
  have hwl : Tendsto w atTop (𝓝 w') := by
    have h1 : Tendsto (fun n => pt (w n)) atTop (𝓝 (pt w')) := by
      refine Metric.tendsto_nhds.2 fun ε hε => (heM ε hε).mono fun n hn => ?_
      rw [ew, ew']
      exact hn t₀
    exact OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 h1
  have hmem : ∀ n, pt (w n) ∈ f n '' half := fun n => by
    rw [ew]; exact mid_sub (hM n) (hL n) (hR n) (hf n) (hmid (hM n) (eM n))
  have hmem' : pt w' ∈ f' '' half := by
    rw [ew']; exact mid_sub hM' hL' hR' hf' (hmid hM' (OrderIso.refl _))
  exact pair_lim tL tR (fun n => Pr.of (hM n) (hL n) (hR n)) (Pr.of hM' hL' hR') hf hf' hw hw' hwl hmem hmem'

/-- **Weak continuity of the redraw.** -/
theorem redraw_lim {k : ℝ} (hk : ordinary k) {l r : ℝ} (hl : -2 < l) (hr : -2 < r)
    {M L R : ℕ → Curve} {M' L' R' : Curve} (tM : Tendsto M atTop (𝓝 M'))
    (tL : Tendsto L atTop (𝓝 L')) (tR : Tendsto R atTop (𝓝 R'))
    (hM : ∀ n, Middle (M n)) (hM' : Middle M') (hL : ∀ n, Shield .left (M n) (L n))
    (hL' : Shield .left M' L') (hR : ∀ n, Shield .right (M n) (R n)) (hR' : Shield .right M' R')
    {F : Curve → ℝ} (hF : Continuous F) {C : ℝ} (hC : ∀ c, |F c| ≤ C) :
    Tendsto (fun n => ∫ c, F c ∂betweenLaw (L n) (R n) (adjLaw k l r)) atTop
      (𝓝 (∫ c, F c ∂betweenLaw L' R' (adjLaw k l r))) := by
  have hP : IsProbabilityMeasure (adjLaw k l r) := StageLaw.isProbabilityMeasure_chordal hk.1 (N3_2.ordered_adj l r)
  have htr : ∀ᵐ c ∂adjLaw k l r, c.trace ⊆ closure half :=
    (N3_2.good_adjacent hk hl hr).mono fun c hc => hc.2.2.2
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hdil := ChartChoice.adjLaw_dil hk.1 l r
  -- the law in a chart, after a dilation
  have form : ∀ {g : SphereMap} {c : ℝ}, Emb g → 0 < c → ∫ x, F x ∂inChart g (adjLaw k l r) =
      ∫ x, F (x.map (g ∘ N17_2Chart.aff c 0)) ∂adjLaw k l r := by
    intro g c hg hc
    have m1 : AEMeasurable (fun x : Curve => x.map g) (adjLaw k l r) :=
      N17_2Chart.aemeasurable_map hK hg.cont htr
    have m2 : Measurable fun x : Curve => x.map (N17_2Chart.aff c 0) :=
      (N17_2Chart.continuous_mapCurve (N17_2Chart.continuous_aff hc 0)).measurable
    have e1 : ∫ x, F x ∂inChart g (adjLaw k l r) = ∫ x, F (x.map g) ∂adjLaw k l r :=
      integral_map m1 hF.measurable.aestronglyMeasurable
    rw [e1]
    conv_lhs => rw [← hdil c hc]
    unfold inChart
    rw [N17_2Chart.dilation_eq] at *
    rw [integral_map m2.aemeasurable]
    · refine integral_congr_ae (htr.mono fun x hx => ?_)
      show F _ = F _
      rw [N17_2Chart.map_map hK hK hx (N17_2Chart.continuous_aff hc 0).continuousOn
        (N17_2Chart.mapsTo_aff hc 0) hg.cont]
    · have e2 : (adjLaw k l r).map (fun x => x.map (N17_2Chart.aff c 0)) = adjLaw k l r := by
        have := hdil c hc
        rwa [N17_2Chart.dilation_eq] at this
      rw [e2]
      exact hF.measurable.comp_aemeasurable m1 |>.aestronglyMeasurable
  choose f h1 h2 h3 h4 h5 using fun n => betweenLaw_shields hk (hM n) (hL n) (hR n) l r htr
  obtain ⟨f', h1', h2', h3', h4', h5'⟩ := betweenLaw_shields hk hM' hL' hR' l r htr
  obtain ⟨a, ha, b, hb, hcc⟩ := btw_lim tM tL tR hM hM' hL hL' hR hR'
    (fun n => ⟨h1 n, h2 n, h3 n, h4 n⟩) ⟨h1', h2', h3', h4'⟩
  have hE : ∀ n, Emb (f n ∘ N17_2Chart.aff (a n) 0) := fun n => (h1 n).comp (Emb.aff (ha n) 0)
  have hE' : Emb (f' ∘ N17_2Chart.aff b 0) := h1'.comp (Emb.aff hb 0)
  rw [h5', form h1' hb]
  refine Tendsto.congr (fun n => by rw [h5 n, form (h1 n) (ha n)]) ?_
  refine tendsto_integral_of_dominated_convergence (fun _ => C) (fun n => ?_) (integrable_const C)
    (fun n => .of_forall fun x => hC _) (htr.mono fun x hx => ?_)
  · exact (hF.measurable.comp_aemeasurable
      (N17_2Chart.aemeasurable_map hK (hE n).cont htr)).aestronglyMeasurable
  · exact (hF.tendsto _).comp (hcc.map (fun n => (hE n).cont) hE'.cont
      (tendsto_const_nhds (x := x)) (fun _ => hx) hx)

end IGBlueprint.Lib.N9_4Fin
