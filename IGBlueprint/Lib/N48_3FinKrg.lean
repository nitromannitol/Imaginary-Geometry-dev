import IGBlueprint.Lib.N48_3FinKrc

/-!
# Node 48.3, `KernStep`: the character formula

`kern_char`: given the piece, the characters of the field at tests in the exterior are Gaussian with the force mean of the critical pair.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N48_3Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_4Fin (Gf Lf Kf ext_eq mapOut ext_sub)
open IGBlueprint.Lib.N29_8Fin (ext_open Fi)

variable {P : Measure HField} [IsProbabilityMeasure P] {A : HField → Curve} {W : HField → ℝ} {n : HField → ℤ} {K : ℝ}

/-- The record of the piece. -/
abbrev Rc (A : HField → Curve) (W : HField → ℝ) (n : HField → ℤ) (g : HField) : Curve × ℝ × ℝ × ℝ × ℤ :=
  (A g, (A g).endImage .left, (A g).endImage .right, W g, n g)

/-- The half path of the piece has the force mean at the time one. -/
abbrev fm (K : ℝ) (A : HField → Curve) (W : HField → ℝ) (n : HField → ℤ) (g : HField) (z : ℂ) : ℝ :=
  (tl (A g)).forceMean K (criticalPair K) (bb K) 1 (W g) (n g * (K - 4)) z

/-- **The deterministic part.** -/
theorem chart_eval (hK : 0 < K) {c : Curve} (hc : (tl c).valid) {W : ℝ} {n : ℤ} (hW : W ∈ Icc (c.endImage .left) (c.endImage .right)) {V : Window}
    (hV : points V ⊆ (tl c).exterior 1) (φ : HTest) (hφ : tsupport φ ⊆ points V) (g : HField) :
    -pullAdd V (Gf (tl c) 1) (fun z => chi K * (tl c).argDeriv 1 z) (-c.hydroField K g) (rs φ hφ) = g φ ∧
    ∫ T, cis (-pullAdd V (Gf (tl c) 1) (fun z => chi K * (tl c).argDeriv 1 z) T (rs φ hφ))
      ∂(twoNewBanks K (c.endImage .left) (c.endImage .right) W n).law =
      charGaussian (∫ z, (tl c).forceMean K (criticalPair K) (bb K) 1 W (n * (K - 4)) z * φ z) (greenCov ((tl c).exterior 1) φ φ) := by
  obtain ⟨φ', h1, h2, h3, h4⟩ := chart_test (K := K) hc hV φ hφ
  have hβ : ContinuousOn (fun z => chi K * (tl c).argDeriv 1 z) (points V) := continuousOn_const.mul ((arg_cont hc 1).mono hV)
  have ht := tl_track c
  obtain ⟨d1, d2⟩ := data_congr' ht
  have dE := (N44_2Fin.data_congr ht).2.2.2.2.1
  have eI : ∫ z, chi K * (tl c).argDeriv 1 z * φ z = chi K * ∫ z, (tl c).argDeriv 1 z * φ z := by
    rw [← integral_const_mul]; congr 1; funext z; ring
  constructor
  · rw [h1 _ hβ]
    have e1 : c.hydroField K g = pullAdd hWin (Fi (tl c) 1) (fun z => -chi K * -(tl c).argDeriv 1 (Fi (tl c) 1 z)) g := by
      unfold Curve.hydroField coordField Curve.hydroChart Fi
      rw [d1, d2]
    have e2 : (-c.hydroField K g) φ' = -(c.hydroField K g φ') := rfl
    rw [e2, e1, h3, eI]; ring
  · have hb := N48_2Fin.valid_banks K (c.endImage .left) (c.endImage .right) W n
    set b := twoNewBanks K (c.endImage .left) (c.endImage .right) W n with hbd
    simp only [h1 _ hβ, neg_add, ← sub_eq_add_neg]
    rw [steps_char hb, h4, h2]
    congr 1
    have hE : (tl c).exterior 1 = QuantumZipper.H \ Kf (tl c) 1 := ext_eq hc 1
    have hGm : MapsTo (Gf (tl c) 1) (points V) H := fun z hz => (mapOut hc 1).1.2.mapsTo (hE ▸ hV hz)
    have hGc : ContinuousOn (Gf (tl c) 1) (points V) := ((mapOut hc 1).1.1.continuousOn).mono (hE ▸ hV)
    have hmc : ContinuousOn b.mean H := (N25_6Fin.mean_spec hb).1.continuousOn
    have i1 := N21_2Fin.integrable_mul_test (hmc.comp hGc hGm) (rs φ hφ)
    have i2 := N21_2Fin.integrable_mul_test hβ (rs φ hφ)
    rw [← integral_neg]
    refine (integral_sub i1.neg i2).symm.trans ?_
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    by_cases hz : z ∈ tsupport φ
    · have h5 := hV (hφ hz)
      have h6 := N29_4Fin.g_eq hc 1 h5
      rw [force_banks hc hK (by rw [dE, dE]; exact hW) n (by rw [h6]; exact hGm (hφ hz)), h6, dE, dE]
      show -(b.mean (Gf (tl c) 1 z) * φ z) - chi K * (tl c).argDeriv 1 z * φ z = (-b.mean _ - _) * _
      ring
    · show -(b.mean (Gf (tl c) 1 z) * φ z) - chi K * (tl c).argDeriv 1 z * φ z = _ * φ z
      rw [image_eq_zero_of_notMem_tsupport hz]; ring

omit [IsProbabilityMeasure P] in
/-- The marks are read from the piece, so they give no new events. -/
theorem sig_eq (h : ∃ F : Curve → ℝ × ℝ × ℝ × ℤ, Measurable F ∧ ∀ᵐ g ∂P, F (A g) = (Rc A W n g).2) : readSigma P (Rc A W n) = readSigma P A := by
  obtain ⟨F, hF, h1⟩ := h
  refine le_antisymm (fun B hB => ?_) fun B hB => ?_
  · obtain ⟨h2, C, hC, h3⟩ := N22_1Fin.mem_readSigma.1 hB
    refine N22_1Fin.mem_readSigma.2 ⟨h2, (fun c => (c, F c)) ⁻¹' C, (measurable_id.prodMk hF) hC, ?_⟩
    filter_upwards [h1, h3] with g a1 a2
    rw [a2, mem_preimage, a1]
  · obtain ⟨h2, C, hC, h3⟩ := N22_1Fin.mem_readSigma.1 hB
    exact N22_1Fin.mem_readSigma.2 ⟨h2, Prod.fst ⁻¹' C, measurable_fst hC, h3⟩

/-- **The characters of the field given the piece.** -/
theorem kern_cond (hK : 0 < K) (hA : Measurable A)
    (hG : Given P (Rc A W n) (fun g => -(A g).hydroField K g) fun t => (twoNewBanks K t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2).law)
    (hv : ∀ᵐ g ∂P, (tl (A g)).valid ∧ W g ∈ Icc ((A g).endImage .left) ((A g).endImage .right)) (φ : HTest) :
    ∀ᵐ g ∂P, tsupport φ ⊆ (tl (A g)).exterior 1 → P[fun g : HField => cis (g φ) | readSigma P (Rc A W n)] g =
      charGaussian (∫ z, fm K A W n g z * φ z) (greenCov ((tl (A g)).exterior 1) φ φ) := by
  set Z := Rc A W n with hZ
  have hle : readSigma P Z ≤ (inferInstance : MeasurableSpace HField) := N30_2Ker.readSigma_le Z
  have hAm : Measurable[readSigma P Z] A := N42_1Fin.measurable_readSigma_of measurable_fst hA (ae_of_all _ fun _ => rfl)
  -- the good event
  obtain ⟨N, hN1, hN2, hN3⟩ := exists_measurable_superset_of_null (ae_iff.1 hv)
  have hN : MeasurableSet[readSigma P Z] N := N42_1Fin.readSigma_null N hN2 hN3
  have hgood : ∀ g ∉ N, (tl (A g)).valid ∧ W g ∈ Icc ((A g).endImage .left) ((A g).endImage .right) := fun g hg => not_not.1 fun h => hg (hN1 h)
  have hNae : ∀ᵐ g ∂P, g ∉ N := measure_eq_zero_iff_ae_notMem.1 hN3
  -- small neighborhoods of the support
  let C : ℕ → Set ℂ := fun k => cthickening (1 / ((k : ℝ) + 1)) (tsupport φ)
  have hCc : ∀ k, IsCompact (C k) := fun k => φ.hasCompactSupport.isCompact.cthickening
  let V : ℕ → Window := fun k => win (thickening (1 / ((k : ℝ) + 1)) (tsupport φ) ∩ H)
  have hVp : ∀ k, points (V k) = thickening (1 / ((k : ℝ) + 1)) (tsupport φ) ∩ H := fun k =>
    points_win (isOpen_thickening.inter QuantumZipper.isOpen_H)
  have hφV : ∀ k, tsupport φ ⊆ points (V k) := fun k => by
    rw [hVp]; exact subset_inter (self_subset_thickening (by positivity) _) φ.tsupport_subset
  have hVC : ∀ k, points (V k) ⊆ C k := fun k => by rw [hVp]; exact inter_subset_left.trans (thickening_subset_cthickening _ _)
  have hVH : ∀ k, points (V k) ⊆ H := fun k => by rw [hVp]; exact inter_subset_right
  -- the condition on the event that the neighborhood survives
  let Ev : ℕ → Set HField := fun k => Nᶜ ∩ (Nᶜ ∩ {g | C k ⊆ (tl (A g)).exterior 1})
  have hηm : ∀ s ≤ (1 : ℝ≥0), Measurable[readSigma P Z] fun g => (tl (A g)).η s := fun s _ => (meas_tl s).comp hAm
  have hEv : ∀ k, MeasurableSet[readSigma P Z] (Ev k) := fun k =>
    @MeasurableSet.inter _ (readSigma P Z) _ _ (@MeasurableSet.compl _ _ (readSigma P Z) hN)
      (@surv_meas _ (readSigma P Z) _ _ _ (@MeasurableSet.compl _ _ (readSigma P Z) hN) (fun g hg => (hgood g hg).1) hηm _ (hCc k))
  have hcint : Integrable (fun g : HField => cis (g φ)) P := Integrable.of_bound (N48_2Fin.meas_cis_apply φ).aestronglyMeasurable 1
    (ae_of_all _ fun _ => (N27_1Fin.norm_cis_one _).le)
  obtain ⟨K', hK', eK⟩ := @N48_2Fin.given_up HField (Curve × ℝ × ℝ × ℝ × ℤ) _ _ P Z HField HField _ (readSigma P Z) _ _ hG id
    (measurable_id'' hle) (hG.1.mk Z) (N30_2Ker.measurable_mk_readSigma hG.1) (hG.1.ae_eq_mk.mono fun x hx => hx.symm)
    fun B hB => (N22_1Fin.mem_readSigma.1 hB).2
  have key : ∀ k, ∀ᵐ g ∂P, g ∈ Ev k → P[fun g : HField => cis (g φ) | readSigma P Z] g =
      charGaussian (∫ z, fm K A W n g z * φ z) (greenCov ((tl (A g)).exterior 1) φ φ) := fun k => by
    have hzs : ∀ {z}, z ∈ points (V k) → ∀ g ∈ Ev k, z ∈ (tl (A g)).exterior 1 := fun hz g hg => hg.2.2 (hVC k hz)
    let ψ : HField → ℂ → ℂ := fun g z => if g ∈ Ev k then Gf (tl (A g)) 1 z else z
    let β₀ : HField → ℂ → ℝ := fun g z => if g ∈ Ev k then (tl (A g)).argDeriv 1 z else 0
    let β : HField → ℂ → ℝ := fun g z => chi K * β₀ g z
    have hm1 : ∀ z ∈ points (V k), Measurable[readSigma P Z] (fun g => ψ g z) ∧ Measurable[readSigma P Z] (fun g => β₀ g z) := fun z hz =>
      @chart_meas _ (readSigma P Z) _ _ _ (@MeasurableSet.compl _ _ (readSigma P Z) hN) (fun g hg => (hgood g hg).1) hηm _ _ (hEv k)
        (fun g hg => hg.1) z (hzs hz)
    have e1 : ∀ g ∈ Ev k, ψ g = Gf (tl (A g)) 1 := fun g hg => funext fun z => ite_eq_left hg
    have e2 : ∀ g ∈ Ev k, β g = fun z => chi K * (tl (A g)).argDeriv 1 z := fun g hg => funext fun z => by
      show chi K * ite _ _ _ = _; rw [ite_eq_left hg]
    have e3 : ∀ g ∉ Ev k, ψ g = id := fun g hg => funext fun z => ite_eq_right hg
    have e4 : ∀ g ∉ Ev k, β g = fun _ => chi K * 0 := fun g hg => funext fun z => by
      show chi K * ite _ _ _ = _; rw [ite_eq_right hg]
    have hext : ∀ g ∈ Ev k, points (V k) ⊆ (tl (A g)).exterior 1 := fun g hg => (hVC k).trans hg.2.2
    have hmo : ∀ g ∈ Ev k, InteractingSLE.IsMapOut (Kf (tl (A g)) 1) (Gf (tl (A g)) 1) := fun g hg => mapOut (hgood g hg.1).1 1
    have hexe : ∀ g ∈ Ev k, points (V k) ⊆ QuantumZipper.H \ Kf (tl (A g)) 1 := fun g hg => by
      rw [← ext_eq (hgood g hg.1).1]; exact hext g hg
    have hfm : @Measurable _ _ (@Prod.instMeasurableSpace _ _ (readSigma P Z) _) _ fun p : HField × HField =>
        cis (-pullAdd (V k) (ψ p.1) (β p.1) p.2 (rs φ (hφV k))) := by
      have h1 := @N29_2.measurable_pullAdd_chartFamily HField (readSigma P Z) hWin (V k) ψ β (fun g => ?_) (fun g => ?_) (fun g => ?_)
        (fun z hz => (hm1 z hz).1) (fun g => ?_) (fun z hz => (hm1 z hz).2.const_mul _)
      · exact (meas_cis_neg (rs φ (hφV k))).comp (h1.comp (@measurable_swap _ _ (readSigma P Z) _))
      · by_cases hg : g ∈ Ev k
        · rw [e1 g hg]; exact (hmo g hg).1.1.mono (hexe g hg)
        · rw [e3 g hg]; exact differentiableOn_id
      · by_cases hg : g ∈ Ev k
        · rw [e1 g hg]; exact (hmo g hg).1.2.injOn.mono (hexe g hg)
        · rw [e3 g hg]; exact injOn_id _
      · by_cases hg : g ∈ Ev k
        · rw [e1 g hg]; exact fun z hz => (hmo g hg).1.2.mapsTo (hexe g hg hz)
        · rw [e3 g hg]; exact hVH k
      · by_cases hg : g ∈ Ev k
        · rw [e2 g hg]; exact continuousOn_const.mul ((arg_cont (hgood g hg.1).1 1).mono (hext g hg))
        · rw [e4 g hg]; exact continuousOn_const
    have i2 : Nonempty HField := ⟨0⟩
    have c1 := @N48_2Fin.cond_joint HField HField _ (readSigma P Z) P _ id HField _ _ K' _ hK' _ hfm fun _ => (N27_1Fin.norm_cis_one _).le
    rw [read_id] at c1
    have hint : Integrable (fun g => cis (-pullAdd (V k) (ψ g) (β g) (-(A g).hydroField K g) (rs φ (hφV k)))) P :=
      Integrable.of_bound (@Measurable.comp_aemeasurable _ _ _ _ _ _ (@Prod.instMeasurableSpace _ _ (readSigma P Z) _) _ _ hfm
        (@AEMeasurable.prodMk _ _ _ _ (readSigma P Z) _ _ _ _ hK'.1 hK'.2.1)).aestronglyMeasurable 1 (ae_of_all _ fun _ => (N27_1Fin.norm_cis_one _).le)
    have c2 := cond_local (P := P) (hEv k) hcint hint (ae_of_all _ fun g hg => by
      rw [e1 g hg, e2 g hg, (chart_eval hK (hgood g hg.1).1 (n := n g) (hgood g hg.1).2 (hext g hg) φ (hφV k) g).1])
    filter_upwards [c1, c2, eK] with g a1 a2 a3 hg
    rw [a2 hg]
    refine a1.trans ?_
    show ∫ T, cis (-pullAdd (V k) (ψ g) (β g) T (rs φ (hφV k))) ∂K' g = _
    rw [e1 g hg, e2 g hg, show K' g = _ from a3]
    exact (chart_eval hK (hgood g hg.1).1 (hgood g hg.1).2 (hext g hg) φ (hφV k) g).2
  filter_upwards [ae_all_iff.2 key, hNae] with g h1 h2 h3
  have hop := ext_open (hgood g h2).1 1
  obtain ⟨δ, hδ, h5⟩ := φ.hasCompactSupport.isCompact.exists_cthickening_subset_open hop h3
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  exact h1 k ⟨h2, h2, (cthickening_mono hk.le _).trans h5⟩

end IGBlueprint.Lib.N48_3Fin
