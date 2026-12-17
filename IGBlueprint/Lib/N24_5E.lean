import IGBlueprint.Lib.N24_5D

/-!
# Node 24.5, step 7: point masses and Borel inversion

IG.tex 10242-10243 ("Testing a countable separating algebra gives point masses `Q_h`, with
Borel inversion"). The σ-field of `PlaneRay` is the comap of `(U, X, η)` (cylinder σ-fields) and
of two continuity flags. On rays with continuous coordinates (`Good`, a measurable set by the
flags), equality is tested by the coordinates at rational times (`Agree`, a measurable set).

* `exists_point`: if two independent samples of `ν` agree almost surely, `ν` is a point mass at
  a ray of `Good`;
* `recovers_of_ae_eq`: if, given the field, two conditionally independent rays are a.s. equal
  and the ray is a.s. in `Good`, the ray is a measurable function of the field. The function is
  the conditional mean of the coordinates (computed with a Markov version of the
  disintegration) on the measurable set of fields where the version is a point mass.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N24_5

open IGBlueprint

/-- Rays with continuous coordinates. -/
def Good : Set PlaneRay := {a | Continuous a.U ∧ Continuous a.η ∧ Continuous a.X}

theorem measurable_obs : Measurable fun a : PlaneRay =>
    (a.U, a.X, a.η, decide (Continuous a.U ∧ Continuous a.η), decide (Continuous a.X)) :=
  Measurable.of_comap_le le_rfl

theorem measurable_rayU (t : ℝ) : Measurable fun a : PlaneRay => a.U t :=
  (measurable_pi_apply t).comp (measurable_fst.comp measurable_obs)

theorem measurable_rayX (t : ℝ) : Measurable fun a : PlaneRay => a.X t :=
  (measurable_pi_apply t).comp (measurable_fst.comp (measurable_snd.comp measurable_obs))

theorem measurable_rayη (t : ℝ) : Measurable fun a : PlaneRay => a.η t :=
  (measurable_pi_apply t).comp
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_obs)))

theorem measurableSet_good : MeasurableSet Good := by
  have h1 : Measurable fun a : PlaneRay => decide (Continuous a.U ∧ Continuous a.η) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      measurable_obs)))
  have h2 : Measurable fun a : PlaneRay => decide (Continuous a.X) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      measurable_obs)))
  have e : Good = (fun a : PlaneRay => decide (Continuous a.U ∧ Continuous a.η)) ⁻¹' {true} ∩
      (fun a : PlaneRay => decide (Continuous a.X)) ⁻¹' {true} := by
    ext a
    simp only [Good, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_singleton_iff,
      decide_eq_true_eq, and_assoc]
  rw [e]
  exact (h1 (measurableSet_singleton true)).inter (h2 (measurableSet_singleton true))

/-- Two rays of `Good` with equal coordinates at rational times. -/
def Agree : Set (PlaneRay × PlaneRay) :=
  {z | z.1 ∈ Good ∧ z.2 ∈ Good ∧
    ∀ q : ℚ, z.1.U q = z.2.U q ∧ z.1.X q = z.2.X q ∧ z.1.η q = z.2.η q}

theorem measurableSet_agree : MeasurableSet Agree := by
  have e : Agree = (Prod.fst ⁻¹' Good) ∩ ((Prod.snd ⁻¹' Good) ∩
      ⋂ q : ℚ, ({z : PlaneRay × PlaneRay | z.1.U q = z.2.U q} ∩
        ({z : PlaneRay × PlaneRay | z.1.X q = z.2.X q} ∩
          {z : PlaneRay × PlaneRay | z.1.η q = z.2.η q}))) := by
    ext z
    simp only [Agree, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_iInter]
  rw [e]
  refine (measurableSet_good.preimage measurable_fst).inter
    ((measurableSet_good.preimage measurable_snd).inter (MeasurableSet.iInter fun q => ?_))
  refine (measurableSet_eq_fun ((measurable_rayU q).comp measurable_fst)
    ((measurable_rayU q).comp measurable_snd)).inter
    ((measurableSet_eq_fun ((measurable_rayX q).comp measurable_fst)
      ((measurable_rayX q).comp measurable_snd)).inter
    (measurableSet_eq_fun ((measurable_rayη q).comp measurable_fst)
      ((measurable_rayη q).comp measurable_snd)))

theorem eq_of_agree {x y : PlaneRay} (h : (x, y) ∈ Agree) : x = y := by
  obtain ⟨hx, hy, hq⟩ := h
  have hd : Dense (range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast
  have hU : x.U = y.U := Continuous.ext_on hd hx.1 hy.1 (by
    rintro _ ⟨q, rfl⟩; exact (hq q).1)
  have hX : x.X = y.X := Continuous.ext_on hd hx.2.2 hy.2.2 (by
    rintro _ ⟨q, rfl⟩; exact (hq q).2.1)
  have hη : x.η = y.η := Continuous.ext_on hd hx.2.1 hy.2.1 (by
    rintro _ ⟨q, rfl⟩; exact (hq q).2.2)
  obtain ⟨U1, X1, η1⟩ := x
  obtain ⟨U2, X2, η2⟩ := y
  simp only at hU hX hη
  subst hU hX hη
  rfl

theorem agree_self {x : PlaneRay} (hx : x ∈ Good) : (x, x) ∈ Agree :=
  ⟨hx, hx, fun _ => ⟨rfl, rfl, rfl⟩⟩

/-- **Point masses.** -/
theorem exists_point {ν : Measure PlaneRay} [IsProbabilityMeasure ν]
    (h : ν.prod ν Agreeᶜ = 0) : ∃ a ∈ Good, ∀ᵐ y ∂ν, y = a := by
  have hae : ∀ᵐ z ∂ν.prod ν, z ∈ Agree := ae_iff.2 h
  have h2 := Measure.ae_ae_of_ae_prod hae
  obtain ⟨a, ha⟩ := h2.exists
  obtain ⟨y, hy⟩ := ha.exists
  exact ⟨a, hy.1, ha.mono fun y hy => (eq_of_agree hy).symm⟩

/-- The conditional mean of the coordinates. -/
def meanRay {Hf : Type} [MeasurableSpace Hf] (κ : Kernel Hf PlaneRay) (h : Hf) : PlaneRay :=
  ⟨fun t => ∫ x, x.U t ∂κ h, fun t => ∫ x, x.X t ∂κ h, fun t => ∫ x, x.η t ∂κ h⟩

theorem meanRay_eq {Hf : Type} [MeasurableSpace Hf] (κ : Kernel Hf PlaneRay) (h : Hf)
    [IsProbabilityMeasure (κ h)] {a : PlaneRay} (ha : ∀ᵐ y ∂κ h, y = a) : meanRay κ h = a := by
  have e1 : (fun t => ∫ x, x.U t ∂κ h) = a.U := funext fun t => by
    rw [integral_congr_ae (g := fun _ => a.U t) (ha.mono fun y hy => by rw [hy]), integral_const, probReal_univ,
      one_smul]
  have e2 : (fun t => ∫ x, x.X t ∂κ h) = a.X := funext fun t => by
    rw [integral_congr_ae (g := fun _ => a.X t) (ha.mono fun y hy => by rw [hy]), integral_const, probReal_univ,
      one_smul]
  have e3 : (fun t => ∫ x, x.η t ∂κ h) = a.η := funext fun t => by
    rw [integral_congr_ae (g := fun _ => a.η t) (ha.mono fun y hy => by rw [hy]), integral_const, probReal_univ,
      one_smul]
  unfold meanRay
  rw [e1, e2, e3]

theorem ae_fst_of {ν : Measure PlaneRay} [IsProbabilityMeasure ν] {P : PlaneRay → Prop}
    (h : ∀ᵐ x ∂ν, P x) : ∀ᵐ z ∂ν.prod ν, P z.1 := by
  have h' : ∀ᵐ x ∂(ν.prod ν).map Prod.fst, P x := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
    exact h
  exact ae_of_ae_map measurable_fst.aemeasurable h'

theorem ae_snd_of {ν : Measure PlaneRay} [IsProbabilityMeasure ν] {P : PlaneRay → Prop}
    (h : ∀ᵐ x ∂ν, P x) : ∀ᵐ z ∂ν.prod ν, P z.2 := by
  have h' : ∀ᵐ x ∂(ν.prod ν).map Prod.snd, P x := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
    exact h
  exact ae_of_ae_map measurable_snd.aemeasurable h'

/-- **Step 7 of 24.5: Borel inversion.** -/
theorem recovers_of_ae_eq {Hf : Type} [MeasurableSpace Hf] {J : Measure (PlaneRay × Hf)}
    [IsProbabilityMeasure J] {Q : Hf → Measure PlaneRay} (hQ : Given J Prod.snd Prod.fst Q)
    (heq : ∀ᵐ h ∂J.map Prod.snd, ∀ᵐ x ∂(Q h).prod (Q h), x.1 = x.2)
    (hgood : ∀ᵐ z ∂J, z.1 ∈ Good) : Recovers J Prod.snd Prod.fst := by
  obtain ⟨κ, hκ, hκQ, hlaw⟩ := N1_1.map_pair_eq_compProd hQ
  have hsw : Measurable fun ω : PlaneRay × Hf => (ω.2, ω.1) := measurable_snd.prodMk measurable_fst
  -- the ray is a.s. good under the version
  have hgoodK : ∀ᵐ h ∂J.map Prod.snd, ∀ᵐ x ∂κ h, x ∈ Good := by
    have h1 : ∀ᵐ w ∂J.map (fun ω : PlaneRay × Hf => (ω.2, ω.1)), w.2 ∈ Good := by
      rw [ae_map_iff hsw.aemeasurable (measurableSet_good.preimage measurable_snd)]
      exact hgood
    rw [hlaw] at h1
    exact Measure.ae_ae_of_ae_compProd h1
  -- the measurable set of fields where the version is a point mass
  set G : Set Hf := {h | (κ ×ₖ κ) h Agreeᶜ = 0} with hGdef
  have hGm : MeasurableSet G :=
    (Kernel.measurable_coe (κ ×ₖ κ) measurableSet_agree.compl) (measurableSet_singleton 0)
  have hG : ∀ᵐ h ∂J.map Prod.snd, h ∈ G := by
    filter_upwards [heq, hgoodK, hκQ] with h e1 e2 e3
    rw [← e3] at e1
    show (κ ×ₖ κ) h Agreeᶜ = 0
    rw [Kernel.prod_apply]
    have hA : ∀ᵐ z ∂(κ h).prod (κ h), z ∈ Agree := by
      filter_upwards [e1, ae_fst_of e2, ae_snd_of e2] with z hz h1 h2
      obtain ⟨x, y⟩ := z
      simp only at hz h1 h2
      subst hz
      exact agree_self h1
    exact ae_iff.1 hA
  have hpt : ∀ h ∈ G, ∃ a ∈ Good, ∀ᵐ y ∂κ h, y = a := fun h hh => by
    have hh' : (κ h).prod (κ h) Agreeᶜ = 0 := by
      rw [← Kernel.prod_apply]
      exact hh
    exact exists_point hh'
  -- the inversion
  set f : Hf → PlaneRay := fun h => if h ∈ G then meanRay κ h else default with hfdef
  have hfG : ∀ h ∈ G, ∃ a ∈ Good, f h = a ∧ ∀ᵐ y ∂κ h, y = a := fun h hh => by
    obtain ⟨a, ha, hy⟩ := hpt h hh
    refine ⟨a, ha, ?_, hy⟩
    rw [hfdef]
    simp only [hh, if_true]
    exact meanRay_eq κ h hy
  have hmU : ∀ t, Measurable fun h => ∫ x, x.U t ∂κ h := fun t =>
    (StronglyMeasurable.integral_kernel_prod_right' (κ := κ)
      (f := fun z : Hf × PlaneRay => z.2.U t)
      ((measurable_rayU t).comp measurable_snd).stronglyMeasurable).measurable
  have hmX : ∀ t, Measurable fun h => ∫ x, x.X t ∂κ h := fun t =>
    (StronglyMeasurable.integral_kernel_prod_right' (κ := κ)
      (f := fun z : Hf × PlaneRay => z.2.X t)
      ((measurable_rayX t).comp measurable_snd).stronglyMeasurable).measurable
  have hmη : ∀ t, Measurable fun h => ∫ x, x.η t ∂κ h := fun t =>
    (StronglyMeasurable.integral_kernel_prod_right' (κ := κ)
      (f := fun z : Hf × PlaneRay => z.2.η t)
      ((measurable_rayη t).comp measurable_snd).stronglyMeasurable).measurable
  have hfm : Measurable f := by
    refine measurable_comap_iff.2 ?_
    have e : (fun h => ((f h).U, (f h).X, (f h).η, decide (Continuous (f h).U ∧ Continuous (f h).η),
        decide (Continuous (f h).X))) = G.piecewise
        (fun h => ((meanRay κ h).U, (meanRay κ h).X, (meanRay κ h).η, true, true))
        (fun _ => ((default : PlaneRay).U, (default : PlaneRay).X, (default : PlaneRay).η,
          decide (Continuous (default : PlaneRay).U ∧ Continuous (default : PlaneRay).η),
          decide (Continuous (default : PlaneRay).X))) := by
      funext h
      by_cases hh : h ∈ G
      · obtain ⟨a, ha, hfa, -⟩ := hfG h hh
        have hfm : f h = meanRay κ h := by
          rw [hfdef]
          simp only [hh, if_true]
        rw [piecewise_eq_of_mem _ _ _ hh]
        rw [← hfm, hfa]
        simp only [Prod.mk.injEq, decide_eq_true_eq, true_and]
        exact ⟨⟨ha.1, ha.2.1⟩, ha.2.2⟩
      · rw [piecewise_eq_of_notMem _ _ _ hh]
        have hfd : f h = default := by
          rw [hfdef]
          simp only [hh, if_false]
        rw [hfd]
    change Measurable fun h => ((f h).U, (f h).X, (f h).η,
      decide (Continuous (f h).U ∧ Continuous (f h).η), decide (Continuous (f h).X))
    rw [e]
    refine Measurable.piecewise hGm ?_ measurable_const
    refine Measurable.prodMk (Measurable.of_eval hmU) (Measurable.prodMk (Measurable.of_eval hmX)
      (Measurable.prodMk (Measurable.of_eval hmη) measurable_const))
  refine ⟨measurable_snd.aemeasurable, f, hfm, ?_⟩
  have hAm : MeasurableSet {w : Hf × PlaneRay | (f w.1, w.2) ∈ Agree} :=
    measurableSet_agree.preimage ((hfm.comp measurable_fst).prodMk measurable_snd)
  have h1 : ∀ᵐ w ∂(J.map Prod.snd) ⊗ₘ κ, (f w.1, w.2) ∈ Agree := by
    refine Measure.ae_compProd_of_ae_ae hAm ?_
    filter_upwards [hG] with h hh
    obtain ⟨a, ha, hfa, hy⟩ := hfG h hh
    filter_upwards [hy] with y hy'
    rw [hfa, hy']
    exact agree_self ha
  rw [← hlaw] at h1
  have h2 := ae_of_ae_map hsw.aemeasurable h1
  filter_upwards [h2] with ω hω
  exact eq_of_agree hω

/-- **Steps 1-5 with the tie clause.** Under the hypotheses of `ae_tie_of_inverse`, a relation
implied by ties (for 24.5: `sameTail` of the paths) holds a.s. for two conditionally independent
rays. -/
theorem ae_rel_of_inverse {Hf S : Type} [MeasurableSpace Hf] [MeasurableSpace S] [Nonempty S]
    {J : Measure (S × Hf)} [IsProbabilityMeasure J] {ρ : S → S} {D E : Hf → Hf}
    (hρ : Measurable ρ) (hD : Measurable D) (hE : Measurable E)
    (hED : ∀ᵐ h ∂J.map Prod.snd, E (D h) = h)
    (hT : HasLawOn J (fun z : S × Hf => (ρ z.1, D z.2)) J)
    (hmix : ∀ A B : Set (S × Hf), MeasurableSet A → MeasurableSet B →
      Tendsto (fun n : ℕ => J.real (A ∩ ((fun z : S × Hf => (ρ z.1, D z.2))^[n]) ⁻¹' B))
        atTop (𝓝 (J.real A * J.real B)))
    {Q : Hf → Measure S} (hQ : Given J Prod.snd Prod.fst Q)
    {lt : Hf → S → S → Prop} (hlt : MeasurableSet {z : Hf × S × S | lt z.1 z.2.1 z.2.2})
    {R : S → S → Prop}
    (hcl : ∀ᵐ h ∂J.map Prod.snd, ∀ᵐ x ∂(Q h).prod (Q h),
      ¬ (lt h x.1 x.2 ∧ lt h x.2 x.1) ∧ (¬ lt h x.1 x.2 → ¬ lt h x.2 x.1 → R x.1 x.2) ∧
      (lt h x.1 x.2 ↔ lt (D h) (ρ x.1) (ρ x.2)))
    (htr : ∀ᵐ h ∂J.map Prod.snd, ∀ᵐ x ∂(Q h).prod ((Q h).prod (Q h)),
      lt h x.1 x.2.1 → lt h x.2.1 x.2.2 → lt h x.1 x.2.2) :
    ∀ᵐ h ∂J.map Prod.snd, ∀ᵐ x ∂(Q h).prod (Q h), R x.1 x.2 := by
  have hasym : ∀ᵐ h ∂J.map Prod.snd, ∀ᵐ x ∂(Q h).prod (Q h), ¬ (lt h x.1 x.2 ∧ lt h x.2 x.1) :=
    hcl.mono fun h hh => hh.mono fun x hx => hx.1
  have hinv : ∀ᵐ h ∂J.map Prod.snd, ∀ᵐ x ∂(Q h).prod (Q h),
      (lt h x.1 x.2 ↔ lt (D h) (ρ x.1) (ρ x.2)) :=
    hcl.mono fun h hh => hh.mono fun x hx => hx.2.2
  have hti := ae_tie_of_inverse hρ hD hE hED hT hmix hQ hlt hasym hinv htr
  filter_upwards [hti, hcl] with h h1 h2
  filter_upwards [h1, h2] with x hx1 hx2
  exact hx2.2.1 hx1.1 hx1.2

end IGBlueprint.Lib.N24_5
