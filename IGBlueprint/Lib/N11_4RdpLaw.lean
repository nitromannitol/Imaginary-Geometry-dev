import IGBlueprint.Lib.N11_4Exterior
import IGBlueprint.Lib.N8_1FinSb
import IGBlueprint.Lib.N8_1FinLaw
import IGBlueprint.Lib.N14_1FinTrcKer
import IGBlueprint.Lib.N11_3RmuFree

/-!
# Node 11.4, `DepPart`: the laws of fronts as kernels, and the exterior law of the alternative chord

`law_kernel`: the law of a chord is a finite kernel in the chord. `rec0`: a front as a record. `front_cross`: what 11.3 says about the
crossing of a front of the alternative chord. `split_base`: a finite kernel whose first marginals are comparable to one measure `β` is
`exp M · β ⊗ E` with `E` a kernel of mass at most 1, and at least `c` where the marginal is at least `c · exp M · β`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Rdp

open IGBlueprint IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Ext IGBlueprint.Lib.N11_3Rmu

/-- **The law of a chord is a finite kernel in the chord.** -/
theorem law_kernel {k : ℝ} (hk : ordinary k) : ∃ e : Kernel ChordData Curve, IsFiniteKernel e ∧
    (∀ d, e d univ ≤ 1) ∧ ∀ d : ChordData, d.good → e d = d.law k := by
  have hs := N7_3Base.sampler_sampleStage
  have m0 : Measurable fun d : ChordData => (d.w, d.f) := comap_measurable _
  let K : Kernel ChordData Curve := ⟨fun d => N7_4.chordalCode k hk.1 d.w, (N7_4.measurable_chordalCode hk.1 hs).comp m0.fst⟩
  have : IsMarkovKernel K := ⟨fun d => N7_4.isProbabilityMeasure_chordalCode hk.1 hs d.w⟩
  let im : ChordData × Curve → Curve := fun q => N8_1Fin.imgB (N8_1Fin.bk q.1.f, q.2)
  have mim : Measurable im := N8_1Fin.measurable_imgB.comp
    ((N8_1Fin.measurable_bk.comp (m0.snd.comp measurable_fst)).prodMk measurable_snd)
  let e : Kernel ChordData Curve := (Kernel.id ×ₖ K).map im
  have ev : ∀ d, e d = (K d).map fun c => im (d, c) := fun d => by
    show (Kernel.id ×ₖ K).map im d = _
    rw [Kernel.map_apply _ mim, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
      Measure.map_map mim measurable_prodMk_left]
    rfl
  refine ⟨e, inferInstance, fun d => ?_, fun d hd => ?_⟩
  · have mi : Measurable fun c => im (d, c) := mim.comp measurable_prodMk_left
    rw [ev, Measure.map_apply mi MeasurableSet.univ]
    exact prob_le_one
  · have ek : K d = chordal k d.w := N7_4.chordalCode_eq hk hs hd.1
    rw [ev, ek]
    refine Measure.map_congr ?_
    filter_upwards [N11_3Fin.ae_trace_half hk hd.1] with c h
    show N8_1Fin.imgB (N8_1Fin.bk d.f, c) = _
    unfold N8_1Fin.imgB
    dsimp only
    rw [ite_eq_left h]
    exact N7_3Base.curve_map_congr_trace ((N8_1Fin.fill_bk hd.2.1.2).mono h)

section
variable {F : BoxData} {N : ℕ} {H k : ℝ}

/-- A front as a record. The auxiliary part plays no role. -/
def rec0 (F : BoxData) (u : Curve) : BoxRecord := (F.box.crossing u, ((F.box.toV u).rev, default))

theorem meas_rec0 (hF : F.valid N H) : Measurable (rec0 F) :=
  (N11_3Fin.meas_crossing hF.1).prodMk ((N11_3Fin.meas_rev.comp (N11_3Fin.meas_toV hF.1)).prodMk measurable_const)

theorem frontOf_rec0 (hF : F.valid N H) (z : Curve) : BoxData.frontOf (rec0 F (F.box.toW z)) = F.box.toW z := by
  unfold BoxData.frontOf rec0
  rw [N14_1.rev_rev_curve]
  show (F.box.toV (F.box.toW z)).join (F.box.crossing (F.box.toW z)) = _
  rw [N11_3Fin.crossing_toW hF.1, N11_3Fin.toV_toW hF.1, N11_3Fin.toV_join hF.1]

theorem rec0_adm (hF : F.valid N H) (z : Curve) :
    F.box.crossing (BoxData.frontOf (rec0 F (F.box.toW z))) = (rec0 F (F.box.toW z)).1 ∧
      F.box.toV (BoxData.frontOf (rec0 F (F.box.toW z))) = (rec0 F (F.box.toW z)).2.1.rev := by
  rw [frontOf_rec0 hF]
  exact ⟨rfl, (N14_1.rev_rev_curve _).symm⟩

theorem meas_toW' (hF : F.valid N H) : Measurable F.box.toW := N37_3.measurable_through (N11_3Fin.w_closed hF.1)

/-- The front law read as a law of records. -/
def recLaw (F : BoxData) (k : ℝ) (d : ChordData) : Measure BoxRecord := (frontLaw F k d).map (rec0 F)

theorem recLaw_adm (hF : F.valid N H) (d : ChordData) : ∀ᵐ x ∂recLaw F k d,
    BoxData.frontOf x = F.box.toW (BoxData.frontOf x) ∧ x = rec0 F (BoxData.frontOf x) ∧
    F.box.crossing (BoxData.frontOf x) = x.1 ∧ F.box.toV (BoxData.frontOf x) = x.2.1.rev := by
  have m := meas_rec0 hF
  have mW := meas_toW' hF
  have mT : MeasurableSet {x : BoxRecord | BoxData.frontOf x = F.box.toW (BoxData.frontOf x) ∧ x = rec0 F (BoxData.frontOf x) ∧
      F.box.crossing (BoxData.frontOf x) = x.1 ∧ F.box.toV (BoxData.frontOf x) = x.2.1.rev} := by
    have mf := N11_3Fin.meas_frontOf
    exact (measurableSet_eq_fun mf (mW.comp mf)).inter ((measurableSet_eq_fun measurable_id (m.comp mf)).inter
      ((measurableSet_eq_fun ((N11_3Fin.meas_crossing hF.1).comp mf) measurable_fst).inter
        (measurableSet_eq_fun ((N11_3Fin.meas_toV hF.1).comp mf) (N11_3Fin.meas_rev.comp (measurable_fst.comp measurable_snd)))))
  unfold recLaw frontLaw
  rw [Measure.map_map m mW]
  refine (ae_map_iff (m.comp mW).aemeasurable mT).2 (Eventually.of_forall fun z => ?_)
  have h1 := frontOf_rec0 hF z
  refine ⟨?_, ?_, rec0_adm hF z⟩
  · show BoxData.frontOf (rec0 F (F.box.toW z)) = F.box.toW (BoxData.frontOf (rec0 F (F.box.toW z)))
    rw [h1]
    show F.box.toW z = (F.box.toW z).through F.box.w
    have h2 := N11_3Fin.toV_join hF.1 (F.box.toW z)
    rw [N11_3Fin.toV_toW hF.1, N11_3Fin.crossing_toW hF.1, N11_3Fin.toV_join hF.1] at h2
    exact h2
  · show rec0 F (F.box.toW z) = rec0 F (BoxData.frontOf (rec0 F (F.box.toW z)))
    rw [h1]

theorem recLaw_front (hF : F.valid N H) (d : ChordData) : (recLaw F k d).map BoxData.frontOf = frontLaw F k d := by
  have m := meas_rec0 hF
  have mW := meas_toW' hF
  unfold recLaw frontLaw
  rw [Measure.map_map N11_3Fin.meas_frontOf m, Measure.map_map (N11_3Fin.meas_frontOf.comp m) mW]
  exact congrArg (Measure.map · _) (funext fun z => frontOf_rec0 hF z)

theorem recLaw_fst (hF : F.valid N H) (d : ChordData) : (recLaw F k d).map Prod.fst = (frontLaw F k d).map F.box.crossing := by
  unfold recLaw
  rw [Measure.map_map measurable_fst (meas_rec0 hF)]
  rfl

theorem meas_start (hF : F.valid N H) : MeasurableSet F.startEvent := (N11_3Fin.front_arcs hF).meas.preimage (meas_toW' hF)

/-- The records of a front are a finite kernel in the chord. -/
theorem rec_kernel (hk : ordinary k) (hF : F.valid N H) : ∃ e : Kernel ChordData BoxRecord, IsFiniteKernel e ∧
    ∀ d : ChordData, d.good → e d = recLaw F k d := by
  obtain ⟨e, he, -, h⟩ := law_kernel hk
  refine ⟨((e.restrict (meas_start hF)).map F.box.toW).map (rec0 F), inferInstance, fun d hd => ?_⟩
  rw [Kernel.map_apply _ (meas_rec0 hF), Kernel.map_apply _ (meas_toW' hF), Kernel.restrict_apply, h d hd]
  rfl

end

/-! ### The crossing of a front of the alternative chord -/

theorem joint_fst_apply {μ : Measure Curve} [IsFiniteMeasure μ] {K : Curve → Measure OutsideAux} (hK : Measurable K)
    (h1 : ∀ᵐ c ∂μ, K c univ ≤ 1) {S : Set Curve} (hS : MeasurableSet S) :
    joint μ K (Prod.fst ⁻¹' S) = ∫⁻ c in S, K c univ ∂μ := by
  let K' : Curve → Measure OutsideAux := fun c => if K c univ ≤ 1 then K c else 0
  have hm : Measurable K' := Measurable.ite (measurableSet_le ((Measure.measurable_coe MeasurableSet.univ).comp hK)
      measurable_const) hK measurable_const
  let κ : Kernel Curve OutsideAux := ⟨K', hm⟩
  have : IsFiniteKernel κ := by
    refine ⟨1, ENNReal.one_lt_top, fun c => ?_⟩
    show K' c univ ≤ 1
    by_cases h : K c univ ≤ 1
    · rw [show K' c = K c from ite_eq_left h]; exact h
    · rw [show K' c = 0 from ite_eq_right h]; simp
  have hae : ∀ᵐ c ∂μ, K' c = K c := h1.mono fun c hc => ite_eq_left hc
  have e : joint μ K = μ ⊗ₘ κ := by
    rw [Measure.compProd_eq_comp_prod]
    refine Measure.bind_congr_right ?_
    filter_upwards [hae] with c hc
    rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod]
    show (K c).map (Prod.mk c) = (K' c).map (Prod.mk c)
    rw [hc]
  rw [e, show (Prod.fst ⁻¹' S : Set (Curve × OutsideAux)) = S ×ˢ univ from (prod_univ).symm,
    Measure.compProd_apply_prod hS MeasurableSet.univ]
  exact lintegral_congr_ae (ae_restrict_of_ae (hae.mono fun c hc => congrArg (fun m : Measure OutsideAux => m univ) hc))

/-- **11.3 for the crossing of a front of the alternative chord.** -/
theorem front_cross {F : BoxData} {k : ℝ} {r : Side → ℝ} {N N' : ℕ} {B δ H H' p M : ℝ} (hF : F.valid N' H')
    (h : departuresWU F k r N B δ H p M) {A : Comparison 1} (hd : departureW F A r N B δ H) (hl : A.alt.d.launch = F.point) :
    (frontLaw F k A.alt.d).map F.box.crossing ≤ ENNReal.ofReal (Real.exp M) • F.base k ∧
      ((∀ c, F.openRouteU A r δ c) →
        ENNReal.ofReal (p * Real.exp (-M)) • F.base k ≤ (frontLaw F k A.alt.d).map F.box.crossing) := by
  obtain ⟨hfin, E, g, ok, hA, -⟩ := h
  have hd0 := departureW_trivialC hd hl
  obtain ⟨hE, mg, hm, hok, hg, hre, -⟩ := hA _ hd0
  have hE' : Measurable (E A.alt.d) := hE
  set ν := F.ambient k (trivialC A) E with hν
  have νf : ∀ S, MeasurableSet S → ν (Prod.fst ⁻¹' S) = ∫⁻ c in S, E A.alt.d c univ ∂F.base k := fun S hS =>
    joint_fst_apply hE' (hm.mono fun c hc => hc.1) hS
  have mc := N11_3Fin.meas_crossing hF.1
  have mf : Measurable BoxData.frontOf := measurable_frontOf
  have hb : ∀ᵐ x ∂ν, |g (trivialC A) x| ≤ M ∧ F.box.crossing (BoxData.frontOf x) = x.1 := by
    filter_upwards [hok] with x hx
    exact ⟨hg x hx.1, hx.2.2.1⟩
  have e0 : ∀ S, MeasurableSet S → (frontLaw F k A.alt.d).map F.box.crossing S =
      ∫⁻ x in Prod.fst ⁻¹' S, ENNReal.ofReal (Real.exp (g (trivialC A) x)) ∂ν := by
    intro S hS
    have e1 : frontLaw F k A.alt.d = (weight ν (Real.exp ∘ g (trivialC A))).map BoxData.frontOf := hre.symm
    rw [Measure.map_apply mc hS, e1, Measure.map_apply mf (mc hS), weight, withDensity_apply _ (mf (mc hS))]
    refine setLIntegral_congr ?_
    refine eventuallyEqSet_iff.2 ?_
    filter_upwards [hb] with x hx
    show F.box.crossing (BoxData.frontOf x) ∈ S ↔ x.1 ∈ S
    rw [hx.2]
  refine ⟨Measure.le_iff.2 fun S hS => ?_, fun ho => Measure.le_iff.2 fun S hS => ?_⟩
  · rw [e0 S hS, Measure.smul_apply, smul_eq_mul]
    calc _ ≤ ∫⁻ _ in Prod.fst ⁻¹' S, ENNReal.ofReal (Real.exp M) ∂ν := by
          refine lintegral_mono_ae (ae_restrict_of_ae ?_)
          filter_upwards [hb] with x hx
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (abs_le.1 hx.1).2)
      _ = ENNReal.ofReal (Real.exp M) * ν (Prod.fst ⁻¹' S) := setLIntegral_const _ _
      _ ≤ _ := by
        refine mul_le_mul_right ?_ _
        rw [νf S hS]
        calc _ ≤ ∫⁻ _ in S, 1 ∂F.base k := lintegral_mono_ae (ae_restrict_of_ae (hm.mono fun c hc => hc.1))
          _ = _ := by simp
  · rw [e0 S hS, Measure.smul_apply, smul_eq_mul, mul_comm p, ENNReal.ofReal_mul (Real.exp_nonneg _), mul_assoc]
    calc _ ≤ ENNReal.ofReal (Real.exp (-M)) * ν (Prod.fst ⁻¹' S) := by
          refine mul_le_mul_right ?_ _
          rw [νf S hS, ← setLIntegral_const]
          refine lintegral_mono_ae (ae_restrict_of_ae ?_)
          filter_upwards [hm] with c hc
          refine (ENNReal.ofReal_le_ofReal (hc.2 (ho c))).trans ?_
          rw [Measure.real, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hc.1)]
          exact le_rfl
      _ = ∫⁻ _ in Prod.fst ⁻¹' S, ENNReal.ofReal (Real.exp (-M)) ∂ν := (setLIntegral_const _ _).symm
      _ ≤ _ := by
          refine lintegral_mono_ae (ae_restrict_of_ae ?_)
          filter_upwards [hb] with x hx
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (abs_le.1 hx.1).1)

end IGBlueprint.Lib.N11_4Rdp
