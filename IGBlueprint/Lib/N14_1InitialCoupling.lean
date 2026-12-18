import IGBlueprint.Lib.N14_1InitialPair

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N14_1
open IGBlueprint

/-- Two matched identity launches make the same initial segment when their
middle-cap observations agree. The marginal field laws may be absolutely
continuous with respect to the full-word laws. -/
theorem identity_launch_same_segment {N : Nest} (hN : N.valid) {k : ℝ} (hk : 0 < k)
    {w v : Word} (hw : w.ready) (hv : v.ready)
    (hmatch : (N37_3.idLaunch w).matchesOn N k (N37_3.idLaunch v))
    (J : Measure (HField × HField))
    (hJ1 : J.map Prod.fst ≪ w.field k) (hJ2 : J.map Prod.snd ≪ v.field k)
    (hfield : ∀ᵐ z ∂J, restrictField N.middle.inside z.1 = restrictField N.middle.inside z.2) :
    ∀ᵐ z ∂J,
      (graphPath k w z.1).through N.inner.edge.trace = (graphPath k v z.2).through N.inner.edge.trace := by
  obtain ⟨_,G,hG,hA,hB⟩ := (n4_1 k hk).1 N _ _ hN
    (N37_3.idLaunch_valid hN hw) (N37_3.idLaunch_valid hN hv) hmatch
  have hlaunch {u : Word} (hu : u.ready) (h : (N37_3.idLaunch u).agreement N k G) :
      ∀ᵐ H ∂u.field k, G (restrictField N.middle.inside H) = (graphPath k u H).through N.inner.edge.trace := by
    let A := N37_3.idLaunch u
    have hpath := pathOf_graphPath hk hu.1 (hasLawOn_id (u.field k))
    have hreg : ∀ᵐ z ∂paired k u, z.1.start = pt 0 ∧ z.1.trace ⊆ closure half := by
      refine ae_of_ae_map (μ := paired k u) measurable_fst.aemeasurable
        (p := fun c : Curve => c.start = pt 0 ∧ c.trace ⊆ closure half) ?_
      rw [N15_6.paired_fst hk hu.1]
      have hstart := N4_3Start.ae_start hk hu.1 (PathMeasurable.aemeasurable_path hk hu.1)
      simpa only [realPt,Complex.ofReal_zero] using hstart.and (N3_2.ae_trace hk hu.1)
    have h' : ∀ᵐ z ∂paired k u, G (restrictField N.middle.inside z.2) = z.1.through N.inner.edge.trace := by
      filter_upwards [h.1,hreg] with z hz hreg'
      rw [N37_3.localField_id hN k u z.2,N37_3.segment_id hN u hreg'.1 hreg'.2] at hz
      exact hz
    rw [← hpath.2] at h'
    exact ae_of_ae_map hpath.1 h'
  have hAw := ae_of_ae_map measurable_fst.aemeasurable (hJ1.ae_le (hlaunch hw hA))
  have hBv := ae_of_ae_map measurable_snd.aemeasurable (hJ2.ae_le (hlaunch hv hB))
  filter_upwards [hAw,hBv,hfield] with z ha hb hf
  rw [← ha,← hb,hf]

/-- The field restriction commutes with adding any real constant. -/
theorem restrictField_shift_H {V : Window} (hV : V ≤ hWin) (H : HField) (d : ℝ) :
    restrictField V (shift H d) = shift (restrictField V H) d := by
  refine N25_2Pin.fld_ext fun φ => ?_
  rw [N2_3R.restrictField_apply hV (shift H d) φ,N25_2Pin.shift_apply,N25_2Pin.shift_apply,
    N2_3R.restrictField_apply hV H φ]
  have hm : mass (asTest hWin φ) = mass φ := by
    unfold mass
    apply integral_congr_ae
    exact ae_of_all _ fun z => by rw [N2_3R.asTest_eq hV]; simp [N2_3R.incl,TestFunction.monoCLM_apply,hV]
  rw [hm]

/-- The original pair of graph openings can be coupled in one fixed physical
cap with the pair for the constant-ray extension. The second full field has
a law absolutely continuous with respect to the constant-ray word field,
and both left and right segments agree in the same cap. -/
theorem exists_initial_pair_coupling {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) :
    let v := Word.adjacent (w.cum .left 0) (w.cum .right 0)
    ∃ ρ > 0, let N := N6_3Nest.semiNest ρ
      ∃ J : Measure (HField × HField), IsProbabilityMeasure J ∧
        J.map Prod.fst = (w.more 0 2).field k ∧ J.map Prod.snd ≪ (v.more 0 2).field k ∧
        ∀ᵐ z ∂J, restrictField N.middle.inside z.1 = restrictField N.middle.inside z.2 ∧
          (pathL k w z.1).through N.inner.edge.trace = (pathL k v z.2).through N.inner.edge.trace ∧
          (pathR k w z.1).through N.inner.edge.trace = (pathR k v z.2).through N.inner.edge.trace := by
  intro v
  obtain ⟨ρ,hρ,hN,hWL,hVL,hWR,hVR,hmL,hmR⟩ := exists_initial_pair_matching_launch hw k
  let N := N6_3Nest.semiNest ρ
  let μ := (w.more 0 2).field k
  let ν := (v.more 0 2).field k
  haveI : IsProbabilityMeasure μ := isProb_field w
  haveI : IsProbabilityMeasure ν := isProb_field v
  let R := restrictField (U := hWin) N.middle.inside
  have hV := N37_3.inside_le_hWin hN.2.1
  have hR : Measurable R := N25_2.measurable_restrictField hV
  have hobs := (identity_launch_field_equiv hN hk.1 hWL.1 hVL.1 hmL).1
  obtain ⟨J,hJP,hJμ,hJν,hEq⟩ := exists_common_observation μ ν R hR R hR hobs
  have hJ1 : J.map Prod.fst ≪ μ := by rw [hJμ]
  have hleft := identity_launch_same_segment hN hk.1 hWL.1 hVL.1 hmL J hJ1 hJν hEq
  let T := fun H : HField => shift H (-(2*lam k))
  have hT : Measurable T := measurable_shift_c _
  let S := fun z : HField × HField => (T z.1,T z.2)
  have hS : Measurable S := (hT.comp measurable_fst).prodMk (hT.comp measurable_snd)
  let J' := J.map S
  have h1 : J'.map Prod.fst ≪ (w.more 2 0).field k := by
    dsimp [J']
    rw [Measure.map_map measurable_fst hS]
    change J.map (T ∘ Prod.fst) ≪ _
    rw [← Measure.map_map hT measurable_fst,hJμ,← field_more k w]
  have h2 : J'.map Prod.snd ≪ (v.more 2 0).field k := by
    dsimp [J']
    rw [Measure.map_map measurable_snd hS]
    change J.map (T ∘ Prod.snd) ≪ _
    rw [← Measure.map_map hT measurable_snd,field_more k v]
    exact hJν.map hT
  have heq : ∀ᵐ z ∂J', R z.1 = R z.2 := by
    have hMeas : MeasurableSet {z : HField × HField | R z.1 = R z.2} :=
      measurableSet_eq_fun (hR.comp measurable_fst) (hR.comp measurable_snd)
    refine (ae_map_iff hS.aemeasurable hMeas).2 ?_
    filter_upwards [hEq] with z hz
    change restrictField N.middle.inside (T z.1) = restrictField N.middle.inside (T z.2)
    unfold T
    rw [restrictField_shift_H hV,restrictField_shift_H hV,show restrictField N.middle.inside z.1 =
      restrictField N.middle.inside z.2 from hz]
  have hright := identity_launch_same_segment hN hk.1 hWR.1 hVR.1 hmR J' h1 h2 heq
  have hright' := ae_of_ae_map hS.aemeasurable hright
  refine ⟨ρ,hρ,J,hJP,hJμ,hJν,?_⟩
  filter_upwards [hEq,hleft,hright'] with z he hL hR'
  exact ⟨he,hL,hR'⟩

end IGBlueprint.Lib.N14_1
