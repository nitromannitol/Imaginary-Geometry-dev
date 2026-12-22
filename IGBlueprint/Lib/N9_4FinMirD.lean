import IGBlueprint.Lib.N9_4FinMirC
import IGBlueprint.Lib.N9_4FinInd
import IGBlueprint.Lib.N8_2FinAll

/-!
# Node 9.4: the shields on the two sides are mirror images

`shieldLaw_mir`: the shield along the other side of the mirrored middle path is the mirrored shield.
`hTop`: node 8.2 on both sides.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical BoundedContinuousFunction

namespace IGBlueprint.Lib.N9_4Fin

open IGBlueprint IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N1_1 (iso_mirror continuous_cmap)
open IGBlueprint.Lib.N3_2 (mapsTo_mirror)
open IGBlueprint.Lib.N8_4Fin (mir mir_mir mirE mirror_real swap_twice)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {k : ℝ} {s : Side} {u : Wall}

theorem mir_cont : Continuous mir := continuous_cmap iso_mirror

theorem E_mir (hk : ordinary k) (hF : Fam k) (hu : u.valid) (s : Side) {g : Curve → ℝ≥0∞}
    (hg : Continuous g) : E k s.opp (fun c => g (mir c)) u = E k s g u := by
  have key : ∀ (s : Side) {g : Curve → ℝ≥0∞}, Continuous g →
      E k s g u ≤ E k s.opp (fun c => g (mir c)) u := fun s g hg => by
    refine le_of_forall_lt fun c hc => ?_
    have hD : Dbl k s u := dbl_of (hF.base s u hu)
    obtain ⟨n, m, h⟩ := reach hk hD hg hc
    rw [← W_mir hk hD hg n m] at h
    exact h.trans_le (N8_1Fin.low hk (dbl_of (hF.base s.opp u hu)) (hg.comp mir_cont) n m)
  refine le_antisymm ?_ (key s hg)
  have h := key s.opp (hg.comp mir_cont)
  rw [opp2] at h
  refine h.trans_eq ?_
  congr 1
  funext c
  exact congrArg g (mir_mir c)

/-- **The direct shields.** -/
theorem dirLaw_mir (hk : ordinary k) (hF : Fam k) (hu : u.valid) (s : Side) :
    dirLaw k s.opp u = (dirLaw k s u).map mir := by
  have hD : Dbl k s u := dbl_of (hF.base s u hu)
  have hD' : Dbl k s.opp u := dbl_of (hF.base s.opp u hu)
  have := dirLaw_prob hD
  have := dirLaw_prob hD'
  have : IsProbabilityMeasure ((dirLaw k s u).map mir) :=
    (Measure.isProbabilityMeasure_map_iff mir_cont.measurable.aemeasurable).2 inferInstance
  refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun f => ?_
  have hf : Continuous fun c => (f c : ℝ≥0∞) := ENNReal.continuous_coe.comp f.continuous
  have hf' : Continuous fun c => (f (mir c) : ℝ≥0∞) := hf.comp mir_cont
  rw [lintegral_map hf.measurable mir_cont.measurable, dirLaw_test hD' hf, dirLaw_test hD hf',
    ← E_mir hk hF hu s hf']
  simp only [mir_mir]

theorem middle_mir {M : Curve} (hM : Middle M) : Middle (mir M) := by
  refine ⟨ExtYu.mc_halfChord hM.1, ExtYu.mc_simple hM.2.1, fun x hx => ?_⟩
  exact (ExtYu.mem_mirror_half x).1 (hM.2.2 ((ExtYu.mem_mc_openTrace M).1 hx))

theorem fold_mirror (p : Sph) : fold (mirror p) = mirror (fold p) := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show fold (mirror (pt z)) = mirror (pt ⟨z.re, |z.im|⟩)
    rw [N1_1.mirror_pt, N1_1.mirror_pt]
    show pt _ = pt _
    congr 1
    apply Complex.ext <;> simp

/-- **The shield of the mirrored middle path is the mirrored shield.** -/
theorem shieldLaw_mir (hk : ordinary k) (hF : Fam k) (hu : u.valid) {M : Curve} (hM : Middle M)
    (s : Side) : shieldLaw k s.opp u (mir M) = (shieldLaw k s u M).map mir := by
  have hsp : N9_8.ispec M s.sign (incident M s.sign) := PocketExist.incident_spec_middle hM s
  have es : s.opp.sign = -s.sign := oppsign s
  have h1 := N9_3Fin.middle_side1 hM s.opp
  rw [opp2] at h1
  have hc := h1.emb.cont
  have he : EqOn (incident (mir M) s.opp.sign).chart
      (mirror ∘ (incident M s.sign).chart ∘ mirror) (closure half) := by
    rw [es]
    exact inc_chart hsp
  obtain ⟨T, h0, hT⟩ := inSide_eq_mv hM s
  -- the two walls seen from the pockets agree
  have hT' : ∀ u : Wall, u.valid → u.inSide (incident (mir M) s.opp.sign) = mvU T u := fun u hu => by
    obtain ⟨T', h0', hT'⟩ := inSide_eq_mv (middle_mir hM) s.opp
    rw [← hT u hu]
    unfold Wall.inSide
    congr 1
    refine List.map_congr_left fun m hm => Prod.ext ?_ rfl
    have hsd : (incident (mir M) s.opp.sign).side = (incident M s.sign).side.opp := by
      rw [es]
      exact N6_6.ispec_side (N9_8.incident_spec ⟨_, inc_mir hsp⟩) (inc_mir hsp)
    have hi : InjOn (incident (mir M) s.opp.sign).chart (closure half) := by
      have := N9_3Fin.middle_side1 (middle_mir hM) s.opp.opp
      rw [opp2] at this
      exact this.emb.inj
    have hm0 : 0 < m.1 := ((N7_3Fin.valid_iff u).1 hu).2 m hm
    show |(incident (mir M) s.opp.sign).realInv ((incident (mir M) s.opp.sign).side.sign * m.1)| =
      |(incident M s.sign).realInv ((incident M s.sign).side.sign * m.1)|
    rw [hsd]
    obtain ⟨Θ, hΘ0, hΘ⟩ := exists_theta h1
    rw [opp2] at hΘ
    have hσ : (incident M s.sign).side = s := by rw [h1.side, opp2]
    rw [hσ]
    have h0'' : Θ.symm 0 = 0 := by rw [← hΘ0, Θ.symm_apply_apply, hΘ0]
    have h2 : 0 ≤ s.sign * (s.sign * m.1) := by
      rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]; exact hm0.le
    have h3 : 0 ≤ s.sign * Θ.symm (s.sign * m.1) := (sign_mv0 h0'' s _).2 h2
    set y := Θ.symm (s.sign * m.1) with hy
    have h4 : (incident M s.sign).chart (realPt y) = realPt (s.sign * m.1) := by
      rw [hΘ _ h3, Θ.apply_symm_apply]
    have h5 : (incident (mir M) s.opp.sign).chart (realPt (-y)) = realPt (s.opp.sign * m.1) := by
      rw [he (N7_3Fin.realPt_mem _)]
      show mirror ((incident M s.sign).chart (mirror (realPt (-y)))) = _
      rw [mirror_real, neg_neg, h4, mirror_real, es, neg_mul]
    unfold Pocket.realInv
    rw [← h5, ← h4, N6_4Fin.inverseOn_eq hi (N7_3Fin.realPt_mem _),
      N6_4Fin.inverseOn_eq h1.emb.inj (N7_3Fin.realPt_mem _)]
    show |((-y : ℝ) : ℂ).re| = |((y : ℝ) : ℂ).re|
    rw [Complex.ofReal_re, Complex.ofReal_re, abs_neg]
  have hc' : ContinuousOn (incident (mir M) s.opp.sign).chart (closure half) := (conj_cont hc).congr he
  have hv := mvU_valid h0 hu
  have m1 : Measurable fun d : Curve => (d.rev.map ((incident M s.sign).chart ∘ fold)).rev :=
    (continuous_shield.comp ((N17_2Chart.continuous_mapCurve
      (hc.comp_continuous continuous_fold fold_mem)).comp continuous_shield)).measurable
  have m2 : Measurable fun d : Curve => (d.rev.map ((incident (mir M) s.opp.sign).chart ∘ fold)).rev :=
    (continuous_shield.comp ((N17_2Chart.continuous_mapCurve
      (hc'.comp_continuous continuous_fold fold_mem)).comp continuous_shield)).measurable
  rw [shieldLaw_eq (fun u hu => hF.base s.opp u hu) h0 hT' hc' hu,
    shieldLaw_eq (fun u hu => hF.base s u hu) h0 hT hc hu, dirLaw_mir hk hF hv s,
    Measure.map_map m2 mir_cont.measurable, Measure.map_map mir_cont.measurable m1]
  congr 1
  funext d
  show ((mir d).rev.map _).rev = mir (d.rev.map ((incident M s.sign).chart ∘ fold)).rev
  rw [mir_rev d, ← mir_rev (d.rev.map _)]
  congr 1
  have hfc : Continuous ((incident M s.sign).chart ∘ fold) :=
    hc.comp_continuous continuous_fold fold_mem
  unfold Curve.map
  rw [mir_ofFun (hfc.comp (N17_2Window.continuous_run _)).continuousOn]
  congr 1
  funext t
  show (incident (mir M) s.opp.sign).chart (fold ((mir d.rev).run t)) =
    mirror ((incident M s.sign).chart (fold (d.rev.run t)))
  rw [mir_run, fold_mirror, he (mapsTo_mirror (fold_mem _))]
  show mirror ((incident M s.sign).chart (mirror (mirror _))) = _
  rw [N1_1.mirror_mirror]

/-- **Node 8.2 on both sides.** -/
theorem hTop (hk : ordinary k) : HTop k := by
  intro s M hM u hu ht b hb hbt
  have hF := fam hk
  cases s
  · exact N8_2Fin.n8_2 k hk M hM u hu ht b hb hbt
  · have h := N8_2Fin.n8_2 k hk (mir M) (middle_mir hM) u hu ht b hb hbt
    have key : ∀ v : Wall, v.valid → shieldLaw k .right v M = (shieldLaw k .left v (mir M)).map mir :=
      fun v hv => by
        have := shieldLaw_mir hk hF hv (middle_mir hM) .left
        rwa [mir_mir] at this
    have hv : ∀ n, (u.changeTop (b n)).valid := fun n => N8_2Fin.ct_valid hu (hb n).1 fun m hm => by
      obtain ⟨i, hi⟩ := List.mem_iff_get.1 hm
      rw [← hi]
      exact (hb n).2 i
    intro f hf hC
    have h1 := h (fun c => f (mir c)) (fun x ε hε => ?_) ?_
    · have h2 : ∀ v : Wall, v.valid → ∫ c, f c ∂shieldLaw k .right v M =
          ∫ c, f (mir c) ∂shieldLaw k .left v (mir M) := fun v hv => by
        rw [key v hv]
        exact integral_map_equiv mirE f
      rw [h2 u hu]
      exact h1.congr fun n => (h2 _ (hv n)).symm
    · obtain ⟨δ, hδ, h2⟩ := hf (mir x) ε hε
      refine ⟨δ, hδ, fun y hy => h2 _ ?_⟩
      rw [← CurveBorel.dist_eq_fd] at hy ⊢
      show dist (N1_1.cmap iso_mirror x) (N1_1.cmap iso_mirror y) < δ
      rwa [N1_1.dist_cmap]
    · obtain ⟨C, hC⟩ := hC
      exact ⟨C, fun x => hC _⟩

end IGBlueprint.Lib.N9_4Fin
