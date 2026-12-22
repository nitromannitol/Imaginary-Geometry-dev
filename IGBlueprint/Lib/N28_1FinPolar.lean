import IGBlueprint.Lib.N28_1FinKnown
import IGBlueprint.Lib.N23_1HarmonicRestart
import IGBlueprint.Lib.N20_0UnboundedStop

/-! The value of the plane ray at a record stop is never visited again. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N28_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 RadSew IGBlueprint.Lib.N23_1Fin
open IGBlueprint.Lib.SphereTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- A boundary value of a simple lifted strand has finitely many lifted
accesses. -/
theorem finite_lifted_accesses {W : Angle} (hA : AllGen W) (hi : Function.Injective (radialCoverTip W)) (d : ℝ≥0)
    (p : ℂ) : {θ : ℝ | radialCoverInv W d θ = p}.Finite := by
  let A := {θ : ℝ | radialCoverInv W d θ = p}
  have hpi := Real.two_pi_pos
  have hg : ∀ r ≤ d, diskGenerated W r := fun r _ => hA.gen0 r
  have hc : ContinuousOn (radialTip W) (Icc 0 d) := hA.tip0.continuousOn
  rcases A.eq_empty_or_nonempty with h | ⟨x₀,hx₀⟩
  · change A.Finite
    rw [h]
    exact finite_empty
  let f : ℝ → ℤ := fun θ => ⌊(θ-W d)/(2*π)⌋
  have hinj : InjOn f A := by
    have key : ∀ x ∈ A, ∀ y ∈ A, x < y → f x < f y := by
      intro x hx y hy hxy
      obtain ⟨j,hj1,hj2⟩ := tip_between hA.cont hg hc (continuous_coverTip hA).continuousOn hi.injOn hxy (hx.trans hy.symm)
      have h1 : f x < j := Int.floor_lt.2 (by rw [div_lt_iff₀ hpi]; linarith)
      have h2 : j ≤ f y := Int.le_floor.2 (by rw [le_div_iff₀ hpi]; linarith)
      exact h1.trans_le h2
    intro x hx y hy hxy
    rcases lt_trichotomy x y with h | h | h
    · exact absurd hxy (key x hx y hy h).ne
    · exact h
    · exact absurd hxy (key y hy x hx h).ne'
  refine Set.Finite.of_finite_image ((finite_Icc (⌊(x₀-2*π-W d)/(2*π)⌋) (⌊(x₀+2*π-W d)/(2*π)⌋)).subset ?_) hinj
  rintro _ ⟨θ,hθ,rfl⟩
  have h1 := abs_lt.1 (dist_lt_turn hA.cont hg hc (hθ.trans hx₀.symm))
  constructor <;> refine Int.floor_mono (div_le_div_of_nonneg_right ?_ hpi.le) <;> linarith [h1.1,h1.2]

/-- An earlier point of the plane ray has finitely many accesses in the later
exterior chart. -/
theorem finite_accesses {e : PlaneRay} (h : GoodPlane e) {s c : ℝ} (hsc : s ≤ c) :
    (accesses (e.inv c) (pt (e.η s))).Finite := by
  have hg := h.gen
  let d : ℝ≥0 := ⟨c-s,by linarith⟩
  have hd : s+(d : ℝ) = c := by change s+(c-s) = c; ring
  let W := (e.inward s).W
  have hA : AllGen W := inward_allGen hg s
  refine ((finite_lifted_accesses hA (inward_coverTip_injective h s) d (W 0 : ℂ)).image cpt).subset ?_
  rintro _ ⟨⟨z,hz,rfl⟩,hzp⟩
  obtain ⟨-,-,h2⟩ := step_at hg s d
  rw [hd] at h2
  have hzc : z ∈ closure D := by
    rw [D,closure_ball _ one_ne_zero]
    exact mem_closedBall_zero_iff.2 (mem_sphere_zero_iff_norm.1 hz).le
  rw [h2 z hzc] at hzp
  change e.inv s (pt (radialInv W d z)) = _ at hzp
  have hy : radialInv W d z ∈ closure D := RadSew.radialInv_mem_closure hA.cont (hA.gen0 d).1 hzc
  have hyc : radialInv W d z ∈ circle := by
    refine (closure_D_cases hy).resolve_left fun hy2 => ?_
    have hm := (N24_5Ray.atTip_of_generated hg s).1.1.1.2.2.1.mapsTo (mem_image_of_mem pt hy2)
    rw [hzp] at hm
    exact connectedComponentIn_subset _ _ hm (mem_image_of_mem pt (mem_insert_of_mem _ ⟨s,mem_Iic.2 le_rfl,rfl⟩))
  have h3 := access_unique h s hyc hzp
  obtain ⟨θ,-,rfl⟩ := exists_angle 0 hz
  have h5 : Complex.exp (Complex.I*radialCoverInv W d θ) = Complex.exp (Complex.I*(W 0 : ℂ)) := by
    rw [show Complex.exp (Complex.I*(W 0 : ℂ)) = cis (W 0) by rw [cis_eq_exp,mul_comm],
      show W 0 = e.w s from inward_W0 e s,←h3]
    exact ((radialCoverInv_spec hA.cont (hA.gen0 d)).2.2.2.2.2.1 (θ : ℂ) (by simp)).trans (by rw [cis_eq_exp,mul_comm])
  obtain ⟨m,hm⟩ := deck_eq_of_cover_exp_eq h5
  refine ⟨θ+2*π*(-m : ℤ),?_,by simp only [cpt]; rw [cis_add_turn]⟩
  have h6 := (radialCoverInv_spec hA.cont (hA.gen0 d)).2.2.2.2.2.2 (θ : ℂ) (-m)
  change radialCoverInv W d ((θ+2*π*(-m : ℤ) : ℝ) : ℂ) = _
  push_cast at h6 ⊢
  rw [h6,hm]
  ring

/-- At a deterministic time the separator is not at the driver. -/
theorem ae_interior {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) {P : Measure PlaneRay} (hP : PlaneLaw q ρ μ P) (c : ℝ) :
    ∀ᵐ a ∂P, a.X c ∈ Ioo 0 (2*π) := by
  obtain ⟨-,⟨h1,h2⟩,-⟩ := hP.2.2 c
  obtain ⟨_,hsupp⟩ := N20_0.gapLaw_probability (μ := μ) hq hρ
  have h3 : ∀ᵐ z ∂(uniformPhase.prod (gapLaw q ρ μ)), z.2 ∈ Ioo 0 (2*π) := by
    refine Measure.quasiMeasurePreserving_snd.ae (p := fun x : ℝ => x ∈ Ioo 0 (2*π)) ?_
    exact mem_ae_iff.2 hsupp
  rw [←h2] at h3
  exact ae_of_ae_map h1 h3

/-- **A record stop has no later repeat.** -/
theorem ae_no_return {p : Seed} (hp : p.good) (hq : p.q < 4) {σ : PlaneRay → ℝ}
    (hσ : RecordStop p.rayLaw PlaneRay.past σ) : ∀ᵐ a ∂p.rayLaw, ∀ t > σ a, a.η t ≠ a.η (σ a) := by
  have hP := N24_5.planeLaw_rayLaw hp
  have := hP.1
  have hgood := ae_goodPlane hp hq
  have hcont : ∀ᵐ a ∂p.rayLaw, Continuous a.η := hgood.mono fun a h => N24_5.continuous_η_of_generated h.gen
  suffices h : ∀ c : ℚ, ∀ᵐ a ∂p.rayLaw, σ a < c → ∀ v : ℝ≥0, a.η (c+v) ≠ a.η (σ a) by
    filter_upwards [ae_all_iff.2 h] with a ha t ht
    obtain ⟨c,h1,h2⟩ := exists_rat_btwn ht
    have h3 := ha c h1 (t-c).toNNReal
    rwa [Real.coe_toNNReal _ (by linarith),add_sub_cancel] at h3
  intro c
  obtain ⟨g,hgm,hg⟩ := exists_read_stop hσ (c : ℝ)
  obtain ⟨G,hGm,hG⟩ := exists_read_eta hcont hgm hg
  obtain ⟨F,hF,hread⟩ := exists_record_chart (c : ℝ)
  let R : PlaneRay → CutRecord := fun a => a.record p.ρ c
  let K : CutRecord → Measure Radial := fun b => radial p.q (-p.μ) b.2.2
  have hH : Measurable fun b : CutRecord × Radial => b.1.2.1 := measurable_fst.comp (measurable_snd.comp measurable_fst)
  let obs : CutRecord × Radial → (CutRecord × Angle) × Sph := fun b => ((b.1,b.2.W),pt (G b.1.2.1))
  have hobs : Measurable obs := (measurable_fst.prodMk (N20_1R.measurable_W.comp measurable_snd)).prodMk
    (OnePoint.continuous_coe.measurable.comp (hGm.comp hH))
  let E : Set (CutRecord × Radial) := {b | (c : ℝ) ≤ g b.1.2.1} ∪ (obs ⁻¹' futureTargetHit F)ᶜ
  have hE : MeasurableSet E := (measurableSet_le measurable_const (hgm.comp hH)).union
    (hobs (measurableSet_futureTargetHit hF)).compl
  have hGiven : Given p.rayLaw R (fun a => a.inward c) K := (hP.2.2 (c : ℝ)).2.2
  have hcond : ∀ᵐ a ∂p.rayLaw, ∀ᵐ r ∂K (R a), (R a,r) ∈ E := by
    filter_upwards [hgood,hg,hG,ae_interior hp.1 hp.2 hP (c : ℝ)] with a h h1 h2 hX
    have hRg : (R a).2.1 = a.past c := rfl
    rcases le_or_gt (c : ℝ) (σ a) with hs | hs
    · refine .of_forall fun r => Or.inl ?_
      change (c : ℝ) ≤ g (R a).2.1
      rw [hRg,←h1,min_eq_right hs]
    rw [min_eq_left hs.le] at h1 h2
    have hf := (N24_5Ray.atTip_of_generated h.gen (c : ℝ)).1.1
    have hpU : pt (a.η (σ a)) ∉ a.domain c := fun hm => connectedComponentIn_subset _ _ hm
      (mem_image_of_mem pt (mem_insert_of_mem _ ⟨σ a,mem_Iic.2 hs.le,rfl⟩))
    have hw : a.inv c (cpt (a.w c)) ≠ pt (a.η (σ a)) := by
      rw [(N24_5Ray.atTip_of_generated h.gen (c : ℝ)).2]
      intro he
      rcases collision_of_repeat h hs (OnePoint.coe_injective he).symm with h3 | h3
      · linarith [hX.1]
      · unfold fullTurn at h3
        linarith [hX.2]
    have hXc : a.v c+2*π-a.w c ∈ Icc 0 (2*π) := by
      unfold PlaneRay.v
      constructor <;> linarith [hX.1,hX.2]
    let B : Set Angle := {W | ((R a,W),pt (a.η (σ a))) ∉ futureTargetHit F}
    have hB : MeasurableSet B :=
      (((measurable_const.prodMk measurable_id).prodMk measurable_const) (measurableSet_futureTargetHit hF)).compl
    have h4 : ∀ᵐ W ∂(OneRadial p.q p.ρ (-p.μ) (a.w c) (a.v c+2*π-a.w c)).map Radial.W, W ∈ B := by
      refine (ae_map_iff N20_1R.measurable_W.aemeasurable hB).2 ?_
      filter_upwards [ae_chart_avoids_finite_access (μ := -p.μ) hf hpU (finite_accesses h hs.le) ⟨hp.1,hq⟩ hp.2 hXc hw,
        N20_1G.good (μ := -p.μ) (w := a.w c) hp.1 hp.2 hXc] with r hr hgd
      intro hhit
      obtain ⟨t,ht⟩ := (futureTargetHit_iff h.gen (hread a h.gen p.ρ) hgd.2.2.1 hgd.2.1 hgd.1 _).1 hhit
      exact hr t ht
    rw [←N20_1R.REC p.q p.ρ (-p.μ) (a.w c) (a.v c) hp.2 hXc] at h4
    filter_upwards [ae_of_ae_map N20_1R.measurable_W.aemeasurable h4] with r hr
    refine Or.inr fun hh => hr ?_
    change ((R a,r.W),pt (G (R a).2.1)) ∈ futureTargetHit F at hh
    rwa [hRg,←h2] at hh
  filter_upwards [ae_of_given_on_samples hGiven hE hcond,hgood,hg,hG] with a ha h h1 h2 hs v hv
  rw [min_eq_left hs.le] at h1 h2
  rcases ha with h3 | h3
  · change (c : ℝ) ≤ g (a.past c) at h3
    rw [←h1] at h3
    linarith
  · refine h3 ?_
    change ((R a,(a.inward c).W),pt (G (a.past c))) ∈ futureTargetHit F
    rw [←h2]
    obtain ⟨hc,hv',hl⟩ := N29_1.inward_good_at h.gen (c : ℝ)
    refine (futureTargetHit_iff h.gen (hread a h.gen p.ρ) hc hv' hl _).2 ⟨v,?_⟩
    rw [(step_at h.gen (c : ℝ) v).2.1,hv]

end IGBlueprint.Lib.N28_1Fin
