import IGBlueprint.Lib.N7_3FinTwo
import IGBlueprint.Lib.PocketExist
import IGBlueprint.Lib.N14_1RecordLimit
import IGBlueprint.Lib.N6_3Open
import IGBlueprint.Lib.N14_1Det
import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.DefectA03Arc
import IGBlueprint.Lib.AeFactor

/-!
# Node 7.3: the walks drawn beside a middle chord

`safe_of_good`: two good passes, placed in the pocket beside a middle chord, are safe walks.
`buffered`: the last clause of node 7.3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N7_3Fin

open IGBlueprint
open IGBlueprint.Lib.N8_1Fin (bk imgB measurable_imgB)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-! ### The pocket beside a middle chord -/

theorem middle_off {M : Curve} (hM : Middle M) (s : Side) : Disjoint M.trace s.physicalRay := by
  refine disjoint_left.2 fun x hx hr => ?_
  obtain ⟨y, hy, rfl⟩ := hr
  rcases N6_3.trace_sub M hx with h | h | h
  · obtain ⟨z, hz, e⟩ := hM.2.2 h
    have h1 : z = (y : ℂ) := OnePoint.coe_injective e
    have h2 : 0 < z.im := hz
    rw [h1, Complex.ofReal_im] at h2
    exact lt_irrefl _ h2
  · rw [hM.1.1, ← realPt_zero] at h
    have h1 : 0 < s.sign * y := hy
    rw [realPt_inj h, mul_zero] at h1
    exact lt_irrefl _ h1
  · have h1 : realPt y = pole := h.trans hM.1.2.1
    exact OnePoint.coe_ne_infty _ h1

theorem middle_side {M : Curve} (hM : Middle M) (s : Side) : Side1 s.opp M (incident M s.sign) := by
  have h1 := PocketExist.incident_spec_middle hM s
  refine ⟨⟨hM.1.1, hM.1.2.2, middle_off hM _⟩, hM.2.1, hM.1.2.1, h1.1, ?_⟩
  have h2 := ChartChoice.sign_mul_pos h1
  generalize (incident M s.sign).side = t at h2 ⊢
  cases s <;> cases t <;> first | rfl | (norm_num [Side.sign] at h2)

/-- The middle chord is the image of the ray on its side. -/
theorem middle_open {M : Curve} (hM : Middle M) (s : Side) {z : Sph} (hz : z ∈ closure half)
    (h : (incident M s.sign).chart z ∈ M.openTrace) : z ∈ s.opp.physicalRay := by
  have hS := middle_side hM s
  have h1 := PocketExist.incident_spec_middle hM s
  obtain ⟨h2, h3⟩ := ChartChoice.ends_of_ofChord h1.1 hM.2.2
  have h4 := h1.1.2.2.2.2.2.2.2.1
  unfold Pocket.arc at h4
  rw [h2, h3, N1_1.part_zero_one, hS.side] at h4
  rw [← h4] at h
  obtain ⟨_, ⟨y, hy, rfl⟩, e⟩ := h
  rw [← hS.emb.inj (realPt_mem y) hz e]
  exact ⟨y, by cases s <;> exact hy, rfl⟩

/-! ### The second arc -/

theorem exchange_ray {s : Side} {z : Sph} (h : exchange z ∈ s.physicalRay) : z ∈ s.opp.physicalRay := by
  obtain ⟨y, hy, e⟩ := h
  have hy' : 0 < s.sign * y := hy
  have hy0 : y ≠ 0 := fun e => by rw [e, mul_zero] at hy'; exact lt_irrefl _ hy'
  have h1 : z = realPt (-y⁻¹) := by
    rw [← N3_2.exchange_exchange z, ← e, DefectA03.exchange_realPt hy0]
  rw [h1]
  refine ⟨_, ?_, rfl⟩
  show 0 < s.opp.sign * -y⁻¹
  rw [sign_opp]
  have h5 : -s.sign * -y⁻¹ = s.sign * y * (y⁻¹) ^ 2 := by field_simp
  rw [h5]
  positivity

/-- The second arc of two good passes. -/
theorem down_arc {p : Pass} (hg : p.good) (hd : p.down.good) :
    p.downArc.trace ⊆ closure half ∧ p.downArc.Simple ∧ halfChord p.downArc.rev ∧
      Disjoint p.downArc.trace p.side.opp.physicalRay := by
  obtain ⟨-, g1, g2, g3, -⟩ := hg
  obtain ⟨-, d1, d2, d3, -⟩ := hd
  obtain ⟨-, hr⟩ := side1_incident (s := p.side) ⟨g1.1, g1.2.2, g3⟩ g2 g1.2.1
  change Side1 p.side p.arc p.retained at hr
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hex : ContinuousOn exchange (closure half) := N17_2Rev.continuous_exchange.continuousOn
  have hei : InjOn exchange (closure half) := fun x _ y _ e => by
    rw [← N3_2.exchange_exchange x, e, N3_2.exchange_exchange]
  obtain ⟨m1, m2, m3⟩ := map_facts d1.2.2 hex
  have hsub : (p.down.arc.map exchange).trace ⊆ closure half := by
    rw [m3]
    rintro _ ⟨z, hz, rfl⟩
    exact N17_2Raw.mapsTo_exchange (d1.2.2 hz)
  have hx0 : exchange (pt 0) = pole := N17_2Ends.exchange_pt_zero
  have hdef : p.downArc = (p.down.arc.map exchange).map p.retained.chart :=
    (N17_2Chart.map_map hK hK d1.2.2 hex N17_2Raw.mapsTo_exchange hr.emb.cont).symm
  obtain ⟨n1, n2, n3⟩ := map_facts hsub hr.emb.cont
  have hs1 : (p.down.arc.map exchange).Simple := (N14_1.map_inj hK d1.2.2 hex hei d2).1
  have htr : p.downArc.trace ⊆ closure half := by
    rw [hdef, n3]
    rintro _ ⟨z, hz, rfl⟩
    exact hr.emb.maps (hsub hz)
  refine ⟨htr, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hdef]
    exact (N14_1.map_inj hK hsub hr.emb.cont hr.emb.inj hs1).1
  · show p.downArc.rev.start = pt 0
    rw [N31_6.start_rev, hdef, n2, m2, d1.2.1, ← hr.ends.1]
    congr 1
    rw [← hx0, N3_2.exchange_exchange]
  · show p.downArc.rev.finish = pole
    rw [N31_6.finish_rev, hdef, n1, m1, d1.1, hx0, hr.ends.2]
  · exact N3_2.trace_rev_subset isClosed_closure htr
  · refine disjoint_left.2 fun x hx hray => ?_
    rw [hdef, n3] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hy' := hy
    rw [m3] at hy'
    obtain ⟨z, hz, rfl⟩ := hy'
    have h1 : exchange z ∈ p.side.opp.physicalRay := by
      rw [← hr.base] at hray
      obtain ⟨_, ⟨t, ht, rfl⟩, e⟩ := hray
      rw [← hr.emb.inj (realPt_mem t) (hsub hy) e]
      rw [hr.side] at ht
      exact ⟨t, ht, rfl⟩
    exact disjoint_left.1 d3 hz (exchange_ray h1)

/-! ### The walks beside the middle chord -/

/-- **Two good passes placed beside a middle chord are safe walks.** -/
theorem safe_of_good {M : Curve} (hM : Middle M) {s : Side} {p : Pass} (hps : p.side = s) (hg : p.good)
    (hd : p.down.good) : SafeWalks s M (p.arc.map (incident M s.sign).chart,
      p.downArc.map (incident M s.sign).chart) := by
  have hS := middle_side hM s
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  obtain ⟨e1, e2, e3, e4⟩ := down_arc hg hd
  obtain ⟨-, g1, g2, g3, -⟩ := hg
  rw [hps] at g3 e4
  have hoff : Disjoint M.realTrace s.ray := disjoint_left.2 fun x hx hs =>
    disjoint_left.1 (middle_off hM s) (show realPt x ∈ M.trace from hx) ⟨x, hs, rfl⟩
  have hside : (incident M s.sign).side = s := by rw [hS.side]; cases s <;> rfl
  obtain ⟨f1, f2, f3⟩ := N3_2.map_free_chord hoff hM.2.1 hM.1 hS.chord hside g2 g1
  obtain ⟨-, k2, k3⟩ := N3_2.map_free_chord hoff hM.2.1 hM.1 hS.chord hside (N14_1.simple_rev e2) e3
  have hrev : (p.downArc.map (incident M s.sign).chart).rev =
      p.downArc.rev.map (incident M s.sign).chart := N3_2.rev_map hK e1 hS.emb.cont
  obtain ⟨-, -, t1⟩ := map_facts g1.2.2 hS.emb.cont
  obtain ⟨-, -, t2⟩ := map_facts e1 hS.emb.cont
  refine ⟨f2, ?_, f1, (N14_1.map_inj hK e1 hS.emb.cont hS.emb.inj e2).1, ?_, f3, ?_⟩
  · show halfChord (p.downArc.map _).rev
    rw [hrev]
    exact k2
  · refine disjoint_left.2 fun x hx hm => ?_
    rcases hx with hx | hx
    · rw [t1] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      exact disjoint_left.1 g3 hz (middle_open hM s (g1.2.2 hz) hm)
    · rw [t2] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      exact disjoint_left.1 e4 hz (middle_open hM s (e1 hz) hm)
  · show (p.downArc.map _).trace ⊆ _
    rw [← N14_1.trace_rev_eq, hrev]
    exact k3

/-- **The last clause of node 7.3.** -/
theorem buffered {k : ℝ} {s : Side} {u : Wall} (hk : ordinary k) (hu : u.valid) {M : Curve}
    (hM : Middle M) : IsProbabilityMeasure (bufferedWalks k s u M) ∧
      ∀ᵐ W ∂bufferedWalks k s u M, SafeWalks s M W := by
  set f := (incident M s.sign).chart with hf
  set v := u.inSide (incident M s.sign) with hv
  have hE : ContinuousOn f (closure half) := (middle_side hM s).emb.cont
  have hvv : v.valid := by
    obtain ⟨T, h0, hT⟩ := N8_1Fin.inSide_eq_mv hM s
    rw [hv, hT u hu]
    exact N8_1Fin.mvU_valid h0 hu
  have hB := base k hk s v hvv
  have hD := N8_1Fin.dbl_of hB
  have hp : IsProbabilityMeasure ((passWord k s v).field k) := hB.prob
  let P := (passWord k s v).field k
  -- a measurable form of the placement
  let F : WalkPair → WalkPair := fun ab => (imgB (bk f, ab.1), imgB (bk f, ab.2))
  have hF : Measurable F := (measurable_imgB.comp (measurable_const.prodMk measurable_fst)).prodMk
    (measurable_imgB.comp (measurable_const.prodMk measurable_snd))
  let F₀ : WalkPair → WalkPair := fun ab => (ab.1.map f, ab.2.map f)
  have him : ∀ {d : Curve}, d.trace ⊆ closure half → imgB (bk f, d) = d.map f := fun hd => by
    rw [imgB_eq hd]
    exact N17_2Chart.map_congr hd (N8_1Fin.fill_bk hE)
  have hcl := (N17_2Chart.isClosed_traceIn (K := closure half) isClosed_closure).measurableSet
  have hS : MeasurableSet {ab : WalkPair | ab.1.trace ⊆ closure half ∧ ab.2.trace ⊆ closure half} :=
    (measurable_fst hcl).inter (measurable_snd hcl)
  have hFF : F =ᵐ[directWalkLaw k s v] F₀ := by
    have h1 : ∀ᵐ ab ∂directWalkLaw k s v, ab ∈ {ab : WalkPair | ab.1.trace ⊆ closure half ∧
        ab.2.trace ⊆ closure half} := by
      unfold directWalkLaw
      refine (ae_map_iff hD.meas hS).2 ?_
      filter_upwards [N8_1Fin.down_facts hB] with h hh using ⟨hh.1, hh.2.1⟩
    filter_upwards [h1] with ab hab
    exact Prod.ext (him hab.1) (him hab.2)
  have hlaw : bufferedWalks k s u M = P.map fun h => F (bothPasses k s v h) := by
    show (directWalkLaw k s v).map F₀ = _
    rw [← Measure.map_congr hFF]
    unfold directWalkLaw
    exact AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hD.meas
  have hG : AEMeasurable (fun h => F (bothPasses k s v h)) P := hF.comp_aemeasurable hD.meas
  constructor
  · rw [hlaw]
    exact (Measure.isProbabilityMeasure_map_iff hG).2 hp
  · have hsafe : ∀ᵐ h ∂P, SafeWalks s M (F (bothPasses k s v h)) := by
      filter_upwards [two_good hk hvv, N8_1Fin.down_facts hB] with h hh h2
      have h3 : F (bothPasses k s v h) = ((upPass k s v h).arc.map f, (upPass k s v h).downArc.map f) :=
        Prod.ext (him h2.1) (him h2.2.1)
      rw [h3]
      exact safe_of_good hM rfl hh.1 hh.2.1
    rw [hlaw, Measure.map_congr hG.ae_eq_mk]
    refine AeFactor.ae_map_of_ae hG.measurable_mk ?_
    filter_upwards [hsafe, hG.ae_eq_mk] with h h1 h2
    rwa [h2] at h1

end IGBlueprint.Lib.N7_3Fin
