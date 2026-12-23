import IGBlueprint.Lib.N13_2FinWk
import IGBlueprint.Lib.N6_4FinSpec
import IGBlueprint.Lib.N13_1FinIns
import IGBlueprint.Lib.ChartChoice

/-!
# Node 13.2, first part: the overlap of the walks

`overlap`: for two middle curves with the same initial and the same final stub, the laws of the walks on
both sides have a common part, also before the projection to the shields.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N13_2Fin

open IGBlueprint IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N6_4Fin (realPt_mem fl fl_fl fl_closed Incl Cleft Mid)
open IGBlueprint.Lib.N7_3Fin (Emb Side1 sign_opp sign_sq)
open IGBlueprint.Lib.N5_3Fin (contacts shore end_contacts)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {k : ℝ} {s : Side} {x y : Curve}

theorem prob_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → Y} (hf : AEMeasurable f μ) : IsProbabilityMeasure (μ.map f) :=
  (Measure.isProbabilityMeasure_map_iff hf).2 inferInstance

/-- The pocket of a middle curve on the side `s`. -/
theorem pocket_facts (hx : Middle x) (s : Side) :
    Side1 s.opp x (incident x s.sign) ∧ (incident x s.sign).side = s ∧
      (incident x s.sign).first = 0 ∧ (incident x s.sign).last = 1 := by
  have h1 := N9_3Fin.middle_side1 hx s.opp
  rw [oo] at h1
  have h2 := ChartChoice.ends_of_ofChord h1.chord hx.2.2
  exact ⟨h1, h1.side.trans (oo s), h2⟩

/-- The wall seen from the pocket, with the boundary map of its chart. -/
theorem inSide_theta (hx : Middle x) (s : Side) : ∃ Θ : ℝ ≃o ℝ, Θ 0 = 0 ∧
    (∀ y, 0 ≤ s.sign * y → (incident x s.sign).chart (realPt y) = realPt (Θ y)) ∧
    ∀ u : Wall, u.valid → u.inSide (incident x s.sign) = mvU (reO s Θ.symm) u := by
  obtain ⟨h1, hs, -, -⟩ := pocket_facts hx s
  obtain ⟨Θ, h0, hΘ⟩ := exists_theta h1
  rw [oo] at hΘ
  have h0' : Θ.symm 0 = 0 := by rw [← h0, Θ.symm_apply_apply, h0]
  refine ⟨Θ, h0, hΘ, fun u hu => ?_⟩
  unfold Wall.inSide mvU mvM
  congr 1
  refine List.map_congr_left fun m hm => ?_
  have hm0 : 0 < m.1 := ((N7_3Fin.valid_iff u).1 hu).2 m hm
  have h2 : 0 ≤ s.sign * (s.sign * m.1) := by rw [← mul_assoc, sign_sq, one_mul]; exact hm0.le
  have h3 : 0 ≤ s.sign * Θ.symm (s.sign * m.1) := (sign_mv0 h0' s _).2 h2
  refine Prod.ext ?_ rfl
  show |(incident x s.sign).realInv ((incident x s.sign).side.sign * m.1)| = reO s Θ.symm m.1
  rw [hs, reO_apply, ← abs_side h3]
  congr 1
  unfold Pocket.realInv
  have h4 : (incident x s.sign).chart (realPt (Θ.symm (s.sign * m.1))) = realPt (s.sign * m.1) := by
    rw [hΘ _ h3, Θ.apply_symm_apply]
  rw [← h4, N6_4Fin.inverseOn_eq h1.emb.inj (realPt_mem _)]
  rfl

/-- The contacts of a middle curve are its ends. -/
theorem contacts_mid (hx : Middle x) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : t ∉ contacts s x := by
  rintro ⟨-, h⟩
  exact disjoint_left.1 (ChartChoice.disjoint_half_ray s) (hx.2.2 ⟨t, ht, rfl⟩) h

/-- **Two inclusions into the pockets of two middle curves with the same stubs.** -/
theorem two_incl {e : StubPair} {n : ℝ} (hx : whole.admitted e n x) (hy : whole.admitted e n y)
    (s : Side) : ∃ (L F : SphereMap) (T U : ℝ ≃o ℝ) (a b : ℝ), Inc s L T a b ∧ Inc s F U a b ∧
      ∀ z ∈ closure half, (incident y s.sign).chart (F z) = (incident x s.sign).chart (L z) := by
  obtain ⟨τ, σ, A⟩ := N13_1Fin.adm hx
  obtain ⟨τ', σ', A'⟩ := N13_1Fin.adm hy
  have mx := hx.2.2.1
  have my := hy.2.2.1
  have c1 := A.cut
  have c2 := A'.cut
  obtain ⟨p1, p2, p3, p4⟩ := pocket_facts mx s
  obtain ⟨q1, q2, q3, q4⟩ := pocket_facts my s
  have h00 : x.run 0 = y.run 0 := (show x.run 0 = pt 0 from mx.1.1).trans
    (show y.run 0 = pt 0 from my.1.1).symm
  have h11 : x.run 1 = y.run 1 := (show x.run 1 = pole from mx.1.2.1).trans
    (show y.run 1 = pole from my.1.2.1).symm
  have hC : Cleft s x y 0 1 0 1 := by
    refine ⟨⟨mx.2.1, mx.1⟩, ⟨my.2.1, my.1⟩, (end_contacts mx.1).1, (end_contacts mx.1).2, one_pos, ?_,
      (end_contacts my.1).1, (end_contacts my.1).2, one_pos, ?_, h00, h11, ?_, ?_⟩
    · exact disjoint_left.2 fun t ht => contacts_mid mx ht
    · exact disjoint_left.2 fun t ht => contacts_mid my ht
    · rw [Icc_self, image_singleton, image_singleton, h00]
    · rw [Icc_self, image_singleton, image_singleton, h11]
  have hM : Mid x y 0 1 0 1 τ σ τ' σ' := by
    refine ⟨c1.t0, c1.ts.le, c1.s1, c2.t0, c2.ts.le, c2.s1, ?_, ?_, ?_, ?_⟩
    · rw [← c1.tr1, ← c2.tr1]
    · rw [← c1.tr2, ← c2.tr2]
    · rw [← c1.fin1, ← c2.fin1]
    · rw [← c1.fin2, ← c2.fin2]
  obtain ⟨L, F, a, b, hL, hF, hch⟩ := N6_4Fin.exists_trans hC hM p1.chord p2 p3 p4 q1.chord q2 q3 q4
  have hcon : ∀ G : SphereMap, fl s ∘ (fl s ∘ G ∘ fl s) ∘ fl s = G := fun G => by
    funext z
    simp only [Function.comp_apply, fl_fl]
  obtain ⟨T, hT⟩ := Inc.ofIncl (s := s) (F := fl s ∘ L ∘ fl s) (a := a) (b := b) (by rw [hcon]; exact hL)
  obtain ⟨U, hU⟩ := Inc.ofIncl (s := s) (F := fl s ∘ F ∘ fl s) (a := a) (b := b) (by rw [hcon]; exact hF)
  exact ⟨_, _, T, U, a, b, hT, hU, fun z hz => hch _ (fl_closed s hz)⟩

theorem mvU_comp (f g : ℝ → ℝ) (u : Wall) : mvU f (mvU g u) = mvU (f ∘ g) u := by
  unfold mvU mvM
  simp only [List.map_map]
  rfl

theorem mvU_congr {f g : ℝ → ℝ} {u : Wall} (hu : u.valid) (h : ∀ r, 0 < r → f r = g r) :
    mvU f u = mvU g u := by
  unfold mvU mvM
  congr 1
  refine List.map_congr_left fun m hm => ?_
  exact Prod.ext (h _ (((N7_3Fin.valid_iff u).1 hu).2 m hm)) rfl

theorem pmap_comp {f g : SphereMap} (hg : ContinuousOn g (closure half))
    (hm : MapsTo g (closure half) (closure half)) (hf : ContinuousOn f (closure half)) :
    pmap f ∘ pmap g = pmap (f ∘ g) := by
  have key : ∀ c : Curve, (c.map (g ∘ fold)).map (f ∘ fold) = c.map ((f ∘ g) ∘ fold) := by
    intro c
    rw [N17_2Chart.map_map isCompact_univ isCompact_univ (subset_univ _) (cont_fold hg).continuousOn
      (mapsTo_univ _ _) (cont_fold hf).continuousOn]
    congr 1
    funext z
    simp only [Function.comp_apply]
    rw [fold_eq (hm (fold_mem z))]
  funext ab
  exact Prod.ext (key _) (key _)

theorem pmap_congr {f g : SphereMap} (h : EqOn f g (closure half)) : pmap f = pmap g := by
  have e : f ∘ fold = g ∘ fold := funext fun z => h (fold_mem z)
  unfold pmap
  rw [e]

/-- The law of the walks as an image under a measurable map. -/
theorem buffered_eq (hk : ordinary k) (hx : Middle x) {u : Wall} (hu : u.valid) :
    bufferedWalks k s u x =
      (directWalkLaw k s (u.inSide (incident x s.sign))).map (pmap (incident x s.sign).chart) := by
  obtain ⟨Θ, h0, -, h1⟩ := inSide_theta hx s
  have hv : (u.inSide (incident x s.sign)).valid := by
    rw [h1 u hu]
    refine mvU_valid ?_ hu
    rw [reO_apply, mul_zero, ← h0, Θ.symm_apply_apply, h0, mul_zero]
  have hB := base_of IGBlueprint.n7_3 (s := s) hk hv
  unfold bufferedWalks
  refine Measure.map_congr ?_
  unfold directWalkLaw
  have hcl : MeasurableSet {c : Curve | c.trace ⊆ closure half} :=
    (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet
  have hae := (ae_map_iff (dbl_of hB).meas (p := fun ab => ab.1.trace ⊆ closure half ∧ ab.2.trace ⊆ closure half)
    ((hcl.preimage measurable_fst).inter (hcl.preimage measurable_snd))).2
    ((down_facts hB).mono fun h hh => ⟨hh.1, hh.2.1⟩)
  filter_upwards [hae] with ab h
  exact Prod.ext (map_fold h.1).symm (map_fold h.2).symm

theorem side_overlap (hk : ordinary k) {e : StubPair} {n : ℝ} (hx : whole.admitted e n x)
    (hy : whole.admitted e n y) {u : Wall} (hu : u.valid) :
    CommonPart (bufferedWalks k s u x) (bufferedWalks k s u y) := by
  obtain ⟨L, F, T, U, a, b, hL, hF, hch⟩ := two_incl hx hy s
  have mx := hx.2.2.1
  have my := hy.2.2.1
  obtain ⟨p1, -⟩ := pocket_facts mx s
  obtain ⟨q1, -⟩ := pocket_facts my s
  obtain ⟨Θ, i0, i1, i2⟩ := inSide_theta mx s
  obtain ⟨Ξ, j0, j1, j2⟩ := inSide_theta my s
  have s0 : ∀ {R : ℝ ≃o ℝ}, R 0 = 0 → R.symm 0 = 0 := fun {R} h => by
    rw [← h, R.symm_apply_apply, h]
  have r0 : ∀ {R : ℝ ≃o ℝ}, R 0 = 0 → reO s R 0 = 0 := fun {R} h => by
    rw [reO_apply, mul_zero, h, mul_zero]
  set v := mvU (reO s T.symm) (mvU (reO s Θ.symm) u) with hv
  have hvv : v.valid := mvU_valid (r0 (s0 hL.zero)) (mvU_valid (r0 (s0 i0)) hu)
  have ss : ∀ r : ℝ, s.sign * (s.sign * r) = r := fun r => by rw [← mul_assoc, sign_sq, one_mul]
  have e1 : mvU (reO s T) v = u.inSide (incident x s.sign) := by
    rw [hv, i2 u hu, mvU_comp, mvU_comp]
    congr 1
    funext r
    simp only [Function.comp_apply, reO_apply, ss, OrderIso.apply_symm_apply]
  have e2 : mvU (reO s U) v = u.inSide (incident y s.sign) := by
    rw [hv, j2 u hu, mvU_comp, mvU_comp]
    refine mvU_congr hu fun r hr => ?_
    simp only [Function.comp_apply, reO_apply, ss]
    congr 1
    set z := T.symm (Θ.symm (s.sign * r)) with hz
    have h1 : 0 ≤ s.sign * (s.sign * r) := by rw [ss]; exact hr.le
    have h2 : 0 ≤ s.sign * Θ.symm (s.sign * r) := (sign_mv0 (s0 i0) s _).2 h1
    have h3 : 0 ≤ s.sign * z := (sign_mv0 (s0 hL.zero) s _).2 h2
    have h4 : 0 ≤ s.sign * U z := (sign_mv0 hF.zero s _).2 h3
    have h5 := hch _ (realPt_mem z)
    rw [hL.real z (gap_side hL.incl.apos h3), hF.real z (gap_side hF.incl.apos h3), j1 _ h4,
      show T z = Θ.symm (s.sign * r) from T.apply_symm_apply _, i1 _ h2, Θ.apply_symm_apply] at h5
    rw [← N7_3Fin.realPt_inj h5, Ξ.symm_apply_apply]
  have hD := dbl_of (base_of IGBlueprint.n7_3 (s := s) hk hvv)
  have := hD.prob
  have hP : IsProbabilityMeasure (directWalkLaw k s v) := prob_map hD.meas
  have hc := (p1.emb.cont.comp hL.emb.cont hL.emb.maps)
  refine ⟨(directWalkLaw k s v).map (pmap ((incident x s.sign).chart ∘ L)),
    prob_map (measurable_pmap hc).aemeasurable, ?_, ?_⟩
  · have h := (walk_ac hk hL hvv).map (measurable_pmap p1.emb.cont)
    rw [Measure.map_map (measurable_pmap p1.emb.cont) (measurable_pmap hL.emb.cont),
      pmap_comp hL.emb.cont hL.emb.maps p1.emb.cont, e1] at h
    rwa [buffered_eq hk mx hu]
  · have h := (walk_ac hk hF hvv).map (measurable_pmap q1.emb.cont)
    rw [Measure.map_map (measurable_pmap q1.emb.cont) (measurable_pmap hF.emb.cont),
      pmap_comp hF.emb.cont hF.emb.maps q1.emb.cont, e2] at h
    rw [buffered_eq hk my hu]
    have hE : pmap ((incident y s.sign).chart ∘ F) = pmap ((incident x s.sign).chart ∘ L) := pmap_congr hch
    rwa [hE] at h

theorem kernel_prob (hk : ordinary k) {p : Profile} (hp : p.valid) (hx : Middle x) :
    IsProbabilityMeasure (p.sideKernel k s x) := by
  unfold Profile.sideKernel
  split_ifs with h
  · rw [buffered_eq hk hx (hp.1 s)]
    obtain ⟨Θ, h0, -, h1⟩ := inSide_theta hx s
    have hv : ((p.wall s).inSide (incident x s.sign)).valid := by
      rw [h1 _ (hp.1 s)]
      refine mvU_valid ?_ (hp.1 s)
      rw [reO_apply, mul_zero, ← h0, Θ.symm_apply_apply, h0, mul_zero]
    have hD := dbl_of (base_of IGBlueprint.n7_3 (s := s) hk hv)
    have := hD.prob
    have : IsProbabilityMeasure (directWalkLaw k s ((p.wall s).inSide (incident x s.sign))) :=
      prob_map hD.meas
    exact prob_map (measurable_pmap (pocket_facts hx s).1.emb.cont).aemeasurable
  · infer_instance

theorem measurable_shields : Measurable shields :=
  (N17_2Rev.continuous_rev.measurable.comp (measurable_snd.comp measurable_fst)).prodMk
    (N17_2Rev.continuous_rev.measurable.comp (measurable_snd.comp measurable_snd))

/-- **The overlap of the walks.** -/
theorem overlap (hk : ordinary k) {p : Profile} (hp : p.valid) {e : StubPair} {n : ℝ}
    (hx : whole.admitted e n x) (hy : whole.admitted e n y) :
    CommonPart (p.K k x) (p.K k y) ∧
      CommonPart ((p.K k x).map shields) ((p.K k y).map shields) := by
  have key : ∀ s, CommonPart (p.sideKernel k s x) (p.sideKernel k s y) := by
    intro s
    unfold Profile.sideKernel
    split_ifs with h
    · exact side_overlap hk hx hy (hp.1 s)
    · exact ⟨_, inferInstance, .rfl, .rfl⟩
  obtain ⟨μ, i1, l1, l2⟩ := key .left
  obtain ⟨ν, i2, r1, r2⟩ := key .right
  have hsx : ∀ s, IsProbabilityMeasure (p.sideKernel k s x) := fun s => kernel_prob hk hp hx.2.2.1
  have hsy : ∀ s, IsProbabilityMeasure (p.sideKernel k s y) := fun s => kernel_prob hk hp hy.2.2.1
  have h1 : μ.prod ν ≪ p.K k x := l1.prod r1
  have h2 : μ.prod ν ≪ p.K k y := l2.prod r2
  exact ⟨⟨μ.prod ν, inferInstance, h1, h2⟩, ⟨(μ.prod ν).map shields,
    prob_map measurable_shields.aemeasurable, h1.map measurable_shields,
    h2.map measurable_shields⟩⟩

end IGBlueprint.Lib.N13_2Fin
