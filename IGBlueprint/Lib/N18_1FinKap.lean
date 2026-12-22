import IGBlueprint.Lib.N9_5Fin
import IGBlueprint.Lib.N18_1FinSid
import IGBlueprint.Lib.N22_1FinMeas
import IGBlueprint.Lib.N5_2FinN

/-!
# Node 18.1: the coupling at the dual parameter

`strip_coupling_dual`: the third conclusion of the frozen `n18_1`. For `0 < k < 4` let `S` be the strip
field with mean `λ' Re z`, `c` its path from the lower end, and `T = S - E_c`, where `E_c` is the
bounded function of `N9_5Fin.coupling` at the walls `(λ', λ')`. Then `T` has mean `-λ' Re z` and its
downward path is `c` reversed. For equal walls `λ'` the function `E_c` is `-2λ'` on the left pocket and
`2λ'` on the right one, and the left pocket is the winding side by `sideIndex`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N18_1Fin

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N9_5Fin

variable {k : ℝ}

theorem flowing_dual {K : ℝ} (hK : narrow K) : flowing (dual K) := by
  have h0 : 0 < K := by linarith [hK.1]
  exact ⟨div_pos (by norm_num) h0, (div_lt_iff₀ h0).2 (by linarith [hK.1])⟩

theorem weight_lp (hk : 0 < k) : stripWeight k (lp k) = avoid k := by
  have h1 := lam_quarter hk
  have h2 := (lam_pos hk).ne'
  have h3 : lp k / lam k = k / 4 := by rw [← h1]; field_simp
  unfold stripWeight avoid
  rw [h3]; ring

theorem vert_eq (a : ℝ) (z : ℂ) : verticalMean a a z = a * z.re := by
  unfold verticalMean; ring

/-- A simple chord off both rays is a middle chord. -/
theorem middle_fine {c : Curve} (h : Fine c) : Middle c := by
  obtain ⟨⟨hs, hc⟩, hr⟩ := h
  refine ⟨hc, hs, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have hI := Ioo_subset_Icc_self ht
  have hm : c.run t ∈ c.trace := ⟨t, hI, rfl⟩
  rcases N5_2Fin.closure_half_cases' (hc.2.2 hm) with h1 | h1 | ⟨x, hx⟩
  · exact h1
  · exact absurd (hs hI (right_mem_Icc.2 zero_le_one) (h1.trans hc.2.1.symm)) ht.2.ne
  · have hx' : x ∈ c.realTrace := by show realPt x ∈ c.trace; rw [← hx]; exact hm
    rcases lt_trichotomy x 0 with h2 | h2 | h2
    · exact (Set.disjoint_left.1 (hr .left) hx' (by simpa [Side.ray, Side.sign] using h2)).elim
    · subst h2
      exact absurd (hs hI (left_mem_Icc.2 zero_le_one) (hx.trans hc.1.symm)) ht.1.ne'
    · exact (Set.disjoint_left.1 (hr .right) hx' (by simpa [Side.ray, Side.sign] using h2)).elim

/-- For equal walls `λ'` the frozen difference is constant on each side. -/
theorem diff_const {c : Curve} (h : Fine c) {z : ℂ} (hz : z ∈ points Vstrip)
    (hn : stripToH z ∉ c.finiteTrace) :
    fieldDifference k (lp k) (lp k) c z = if onLeft c z then -2 * lp k else -(-2 * lp k) := by
  have hi := sideIndex c (middle_fine h) z hz hn
  unfold fieldDifference
  by_cases hl : z ∈ stripSide c .left
  · rw [ite_eq_left hl, ite_eq_left (hi.2 hl)]
    simp [differenceOnSide, Side.sign, Side.select]
  · rw [ite_eq_right hl, ite_eq_right fun h => hl (hi.1 h)]
    obtain ⟨p, hp, w, hw, he⟩ := N5_3Fin.exists_pocket_at h.1 ⟨N4_5.pt_mem_half (toH_mem hz), hn⟩
    obtain rfl : w = stripToH z := OnePoint.coe_injective he
    obtain ⟨s, hs⟩ := cover h hp hw
    cases s with
    | left => exact (hl ⟨hz, hs⟩).elim
    | right =>
      rw [ite_eq_left (show z ∈ stripSide c .right from ⟨hz, hs⟩)]
      simp [differenceOnSide, Side.sign, Side.select]

theorem regular_ae {U : Window} {f g : ℂ → ℝ} (hf : LocallyIntegrableOn f (points U))
    (h : f =ᵐ[volume.restrict (points U)] g) : regular U f = regular U g := by
  have hg : LocallyIntegrableOn g (points U) := fun x hx => by
    obtain ⟨t, ht, hi⟩ := hf x hx
    refine ⟨t ∩ points U, inter_mem ht self_mem_nhdsWithin, ?_⟩
    exact (hi.mono_set inter_subset_left).congr_fun_ae (ae_mono (Measure.restrict_mono inter_subset_right le_rfl) h)
  refine N25_2.fld_ext fun φ => ?_
  rw [N25_2.regular_apply hf, N25_2.regular_apply hg]
  refine integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' U.isOpen.measurableSet).1 h] with z hz
  by_cases hzU : z ∈ points U
  · rw [hz hzU]
  · rw [TestFunction.zero_on_compl _ hzU]; simp

/-- **The coupling for `0 < k < 4`.** -/
theorem strip_coupling_flowing (hk : flowing k) :
    HasStripCoupling k (avoid k) (lp k) (-2 * lp k) false := by
  have ha : lp k ≤ lp k := le_rfl
  have hw := N5_2.ready_of_legal (wd_legal hk ha ha)
  have hww : wd k (lp k) (lp k) = .adjacent (avoid k) (avoid k) := by
    unfold wd; rw [weight_lp hk.1]
  obtain ⟨E, hEm, hEb, hEf, hΨ, hC⟩ := coupling hk ha ha
  have hEc : ∀ c, Measurable (E c) := fun c => hEm.comp (measurable_id.prodMk measurable_const)
  set ρ₁ := gffLaw Vstrip (verticalMean (lp k) (lp k)) with hρ₁
  set ρ₂ := gffLaw Vstrip (fun z => -verticalMean (lp k) (lp k) z) with hρ₂
  have : IsProbabilityMeasure ρ₁ := N9_5.prob_up _ _
  obtain ⟨hG, hg⟩ := N15_6.fieldGraph_graphPath hk.1 hw.1
  set G := graphPath k (wd k (lp k) (lp k))
  have hce := N17_2Rev.measurable_changeEnds
  set P₁ : Fld Vstrip → Curve := fun S => G (upF k S) with hP₁
  have hP₁m : Measurable P₁ := hG.comp (meas_up k)
  have hcen : Measurable fun x : Curve × Fld Vstrip => cen (E x.1) x.2 := by
    refine N25_2.measurable_fld_iff.2 fun φ => ?_
    simp only [cen_apply (hEc _) (hEb _)]
    refine ((N25_2.measurable_eval _).comp measurable_snd).sub (Measurable.comp (g := fun c : Curve =>
      ∫ z, E c (stripToH z) * φ z) ?_ measurable_fst)
    have h4 : Measurable fun x : Curve × ℂ => E x.1 (stripToH x.2) * φ x.2 :=
      (hEm.comp ((meas_toH.comp measurable_snd).prodMk measurable_fst)).mul
        (φ.continuous.measurable.comp measurable_snd)
    exact h4.stronglyMeasurable.integral_prod_right'.measurable
  set S₂ : Fld Vstrip → Fld Vstrip := fun S => cen (E (P₁ S)) S with hS₂
  have hS₂m : Measurable S₂ := hcen.comp (hP₁m.prodMk measurable_id)
  have hup : ρ₁.map (upF k) = (paired k (wd k (lp k) (lp k))).map Prod.snd :=
    (up_law hk.1 _ _).trans (N37_3.paired_snd hk.1 hw.1).symm
  have hPm : Measurable fun S => (P₁ S, upF k S) := hP₁m.prodMk (meas_up k)
  have hpair : ρ₁.map (fun S => (P₁ S, upF k S)) = paired k (wd k (lp k) (lp k)) := by
    have hm : Measurable fun h : HField => (G h, h) := hG.prodMk measurable_id
    have e1 : ρ₁.map (fun S => (P₁ S, upF k S)) = (ρ₁.map (upF k)).map fun h => (G h, h) :=
      (Measure.map_map hm (meas_up k)).symm
    rw [e1, hup]
    refine (Measure.map_map hm measurable_snd).trans ?_
    refine Eq.trans (Measure.map_congr ?_) Measure.map_id
    filter_upwards [hg] with p hp
    exact Prod.ext hp rfl
  have hP₁law : ρ₁.map P₁ = chordal k (wd k (lp k) (lp k)) := by
    rw [← N4_5ZT.paired_fst hk.1 hw.1, ← hpair]
    exact (Measure.map_map measurable_fst hPm).symm
  have hQm : Measurable fun S => (changeEnds (P₁ S), dnF k (S₂ S)) :=
    (hce.comp hP₁m).prodMk ((meas_dn k).comp hS₂m)
  have hpair₂ : ρ₁.map (fun S => (changeEnds (P₁ S), dnF k (S₂ S))) =
      paired k (wd k (lp k) (lp k)) := by
    refine Eq.trans ?_ hC
    rw [← hpair]
    refine Eq.trans ?_ (Measure.map_map hΨ hPm).symm
    congr 1; funext S
    exact Prod.ext rfl (dn_cen (hEc _) (hEb _) S)
  have hS₂law : ρ₁.map S₂ = ρ₂ := by
    obtain ⟨D, hD, hDe⟩ := dn_inj k
    have e0 : ∀ ρ : Measure (Fld Vstrip), (ρ.map (dnF k)).map D = ρ := fun ρ => by
      refine (Measure.map_map hD (meas_dn k)).trans (Eq.trans (Measure.map_congr
        (Eventually.of_forall hDe)) Measure.map_id)
    have e1 : (ρ₁.map S₂).map (dnF k) = ρ₂.map (dnF k) := by
      rw [dn_law hk.1, ← N37_3.paired_snd hk.1 hw.1, ← hpair₂]
      exact (Measure.map_map (meas_dn k) hS₂m).trans (Measure.map_map measurable_snd hQm).symm
    rw [← e0 (ρ₁.map S₂), e1, e0]
  -- the coupling
  have hv := cont_vert (lp k) (lp k)
  have hvl : LocallyIntegrableOn (verticalMean (lp k) (lp k)) (points Vstrip) :=
    hv.locallyIntegrable.locallyIntegrableOn _
  have hvl' : LocallyIntegrableOn (fun z => -verticalMean (lp k) (lp k) z) (points Vstrip) :=
    hv.neg.locallyIntegrable.locallyIntegrableOn _
  set Θ : Fld Vstrip → StripCoupling := fun S => (P₁ S, S, S₂ S) with hΘ
  have hΘm : Measurable Θ := hP₁m.prodMk (measurable_id.prodMk hS₂m)
  have hP : IsProbabilityMeasure (ρ₁.map Θ) := inferInstance
  have m1 : (fun z : ℂ => lp k * z.re) = verticalMean (lp k) (lp k) :=
    funext fun z => (vert_eq _ z).symm
  have m2 : (fun z : ℂ => -lp k * z.re) = fun z => -verticalMean (lp k) (lp k) z :=
    funext fun z => by rw [vert_eq]; ring
  have l1 : Measurable fun z : StripCoupling => z.2.1 := measurable_fst.comp measurable_snd
  have l2 : Measurable fun z : StripCoupling => z.2.2 := measurable_snd.comp measurable_snd
  refine ⟨ρ₁.map Θ, hP, ?_, ?_, ?_, ?_, ?_⟩
  · rw [m1]
    refine N22_1Fin.gff_map hvl (N25_2.gff_gffLaw N9_5.zbAdmissible_strip hvl) hP l1 ?_
    exact Measure.map_map l1 hΘm
  · rw [m2]
    refine N22_1Fin.gff_map hvl' (N25_2.gff_gffLaw N9_5.zbAdmissible_strip hvl') hP l2 ?_
    exact (Measure.map_map l2 hΘm).trans (hS₂law.trans Measure.map_id.symm)
  · have hm : Measurable fun z : StripCoupling => (z.1, upF k z.2.1) :=
      measurable_fst.prodMk ((meas_up k).comp l1)
    rw [← hww]
    exact ⟨hm.aemeasurable, (Measure.map_map hm hΘm).trans hpair⟩
  · have hm : Measurable fun z : StripCoupling => (changeEnds z.1, dnF k z.2.2) :=
      (hce.comp measurable_fst).prodMk ((meas_dn k).comp l2)
    rw [← hww]
    exact ⟨hm.aemeasurable, (Measure.map_map hm hΘm).trans hpair₂⟩
  · have hae : ∀ᵐ c ∂ρ₁.map P₁, regular Vstrip (fun z => E c (stripToH z)) =
        regular Vstrip (fun x => if onLeft c x then -2 * lp k else -(-2 * lp k)) := by
      rw [hP₁law]
      filter_upwards [hEf, ae_thin hk ha ha, ae_fine hk ha ha] with c h1 h2 h3
      refine regular_ae ((loc_E (hEc c) (hEb c)).locallyIntegrableOn _) ?_
      refine (ae_restrict_iff' Vstrip.isOpen.measurableSet).2 ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (strip_null h2.2)] with z hz hzV
      have hn : stripToH z ∉ c.finiteTrace := fun h => hz ⟨hzV, h⟩
      rw [h1 z hzV hn, diff_const h3 hzV hn]
    have h1 : ∀ᵐ z ∂ρ₁.map Θ, regular Vstrip (fun x => E z.1 (stripToH x)) =
        regular Vstrip (fun x => if onLeft z.1 x then -2 * lp k else -(-2 * lp k)) := by
      have e : (ρ₁.map Θ).map Prod.fst = ρ₁.map P₁ := Measure.map_map measurable_fst hΘm
      exact ae_of_ae_map measurable_fst.aemeasurable (e ▸ hae)
    have : StandardBorelSpace (Fld Vstrip) := LQGMetric.standardBorelSpace_distOn _
    have h2 : ∀ᵐ z ∂ρ₁.map Θ, z.2.2 = cen (E z.1) z.2.1 := by
      refine (ae_map_iff hΘm.aemeasurable (measurableSet_eq_fun l2
        (hcen.comp (measurable_fst.prodMk l1)))).2 ?_
      exact Eventually.of_forall fun S => rfl
    filter_upwards [h1, h2] with z h3 h4
    rw [← h3, h4]
    refine N25_2.fld_ext fun φ => ?_
    show z.2.1 φ - cen (E z.1) z.2.1 φ = _
    rw [cen_apply (hEc _) (hEb _),
      N25_2.regular_apply ((loc_E (hEc _) (hEb _)).locallyIntegrableOn _)]
    ring

/-- **Node 18.1, the coupling at the dual parameter.** -/
theorem strip_coupling_dual : ∀ K, narrow K →
    HasStripCoupling (dual K) (avoid (dual K)) (lp (dual K)) (-2 * lp (dual K)) false :=
  fun _ hK => strip_coupling_flowing (flowing_dual hK)

end IGBlueprint.Lib.N18_1Fin
