import IGBlueprint.Lib.N48_2FinSid
import IGBlueprint.Lib.N37_3Given
import IGBlueprint.Lib.N30_2Ker

/-!
# Node 48.2: the conditional law of the field in a random chart

`given_chart`: let `K` be the conditional law of the plane field given the record `Z`, and let the charts `ψ` be read from the record on the
event `E`. If the law of the field in the chart, computed in each fibre, is `κ (S x)` with `S` read from the record, then it is the
conditional law of the field in the chart given `S`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real
open SupercriticalConformalCovariance (IsConformalBijection)
open LQGMetric (measurable_distOn_apply)

namespace IGBlueprint.Lib.N48_2Fin
open IGBlueprint IGBlueprint.Lib

variable {Ω X : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → X} {E : Set Ω}

omit [IsProbabilityMeasure P] in
/-- **A family of continuous functions which is read from the record**, with a default family off an event of the record. -/
theorem fam_read {T : Type} [TopologicalSpace T] [TopologicalSpace.PseudoMetrizableSpace T] [MeasurableSpace T] [BorelSpace T]
    (hZ : AEMeasurable Z P) (hE : Known P (readSigma P Z) E) {ψ : Ω → ℂ → T} (d : ℂ → T) {p : Ω → Prop} (hp : ∀ᵐ x ∂P, x ∈ E → p x)
    (hc : ∀ x, p x → ContinuousOn (ψ x) H) (hr : ∀ w ∈ H, Recovers (P.restrict E) Z fun x => ψ x w) (hEm : NullMeasurableSet E P) :
    ∃ E₀, MeasurableSet[readSigma P Z] E₀ ∧ (∀ᵐ x ∂P, x ∈ E₀ ↔ x ∈ E) ∧ (∀ x ∈ E₀, p x) ∧
      ∀ w ∈ H, Measurable[readSigma P Z] fun x => (open Classical in if x ∈ E₀ then ψ x w else d w) := by
  classical
  have hne : (H : Set ℂ).Nonempty := ⟨Complex.I, by show (0 : ℝ) < Complex.I.im; simp⟩
  have : Nonempty H := hne.to_subtype
  let Q : ℕ → H := TopologicalSpace.denseSeq H
  choose f hf hfe using fun n => (hr (Q n) (Q n).2).2
  obtain ⟨C, hC, hCE⟩ := hE
  have hall : ∀ᵐ x ∂P, x ∈ E → p x ∧ ∀ n, ψ x (Q n) = f n (hZ.mk Z x) := by
    have h1 : ∀ᵐ x ∂P, ∀ n, x ∈ E → f n (Z x) = ψ x (Q n) := ae_all_iff.2 fun n => (ae_restrict_iff'₀ hEm).1 (hfe n)
    filter_upwards [hp, h1, hZ.ae_eq_mk] with x a b c hx
    exact ⟨a hx, fun n => by rw [← c, b n hx]⟩
  obtain ⟨N, hN1, hN2, hN3⟩ := exists_measurable_superset_of_null (ae_iff.1 (hall.and hCE))
  have hN : MeasurableSet[readSigma P Z] N := N42_1Fin.readSigma_null N hN2 hN3
  have hgood : ∀ x ∈ C \ N, p x ∧ ∀ n, ψ x (Q n) = f n (hZ.mk Z x) := fun x hx => by
    have h1 := not_not.1 fun h => hx.2 (hN1 h)
    exact h1.1 (h1.2.2 hx.1)
  have hm : MeasurableSet[readSigma P Z] (C \ N) := hC.diff hN
  refine ⟨C \ N, hm, ?_, fun x hx => (hgood x hx).1, fun w hw => ?_⟩
  · filter_upwards [hCE, measure_eq_zero_iff_ae_notMem.1 hN3] with x a b
    exact ⟨fun h => a.2 h.1, fun h => ⟨a.1 h, b⟩⟩
  obtain ⟨u, hu1, hu2⟩ := mem_closure_iff_seq_limit.1 (TopologicalSpace.denseRange_denseSeq H (⟨w, hw⟩ : H))
  choose i hi using hu1
  have hlim : Tendsto (fun n => ((Q (i n) : H) : ℂ)) atTop (𝓝[H] w) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => (Q (i n)).2⟩
    have := (continuous_subtype_val.tendsto (⟨w, hw⟩ : H)).comp hu2
    refine this.congr fun n => ?_
    show ((u n : H) : ℂ) = _
    rw [← hi n]
  have hmk := N30_2Ker.measurable_mk_readSigma hZ
  let _ := readSigma P Z
  refine measurable_of_tendsto_metrizable (f := fun n x => if x ∈ C \ N then f (i n) (hZ.mk Z x) else d w) (fun n => ?_)
    (tendsto_pi_nhds.2 fun x => ?_)
  · exact Measurable.ite hm ((hf _).comp hmk) measurable_const
  · by_cases hx : x ∈ C \ N
    · simp only [ite_eq_left hx]
      obtain ⟨h1, h2⟩ := hgood x hx
      refine (((hc x h1) w hw).tendsto.comp hlim).congr fun n => ?_
      exact h2 (i n)
    · simp only [ite_eq_right hx]; exact tendsto_const_nhds

/-- The same as `N37_3K.given_of_setIntegral_exp` for maps which are measurable up to null sets. -/
theorem given_of_cis {S : Type} [MeasurableSpace S] {Q : Measure Ω} [IsFiniteMeasure Q] {Z : Ω → S} {F : Ω → HField} {κ : S → Measure HField}
    (hZ : AEMeasurable Z Q) (hF : AEMeasurable F Q) (hκ : Measurable κ) (hκp : ∀ s, IsProbabilityMeasure (κ s))
    (h : ∀ (φ : HTest) (A : Set S), MeasurableSet A → ∫ x in Z ⁻¹' A, cis (F x φ) ∂Q = ∫ x in Z ⁻¹' A, (∫ T, cis (T φ) ∂κ (Z x)) ∂Q) :
    Given Q Z F κ := by
  have e : ∀ r : ℝ, Complex.exp (Complex.I * (r : ℂ)) = cis r := fun r => by unfold cis; rw [mul_comm]
  refine RMk.given_congr (N37_3.given_of_setIntegral_exp hZ.measurable_mk hF.measurable_mk hκ hκp fun φ A hA => ?_) hZ.ae_eq_mk.symm hF.ae_eq_mk.symm
  simp only [e]
  have hs : hZ.mk Z ⁻¹' A =ᵐ[Q] Z ⁻¹' A := by
    filter_upwards [hZ.ae_eq_mk] with x hx
    show (hZ.mk Z x ∈ A) = (Z x ∈ A)
    rw [hx]
  rw [setIntegral_congr_set hs, setIntegral_congr_set hs]
  refine Eq.trans (integral_congr_ae (ae_restrict_of_ae ?_)) ((h φ A hA).trans (integral_congr_ae (ae_restrict_of_ae ?_)))
  · filter_upwards [hF.ae_eq_mk] with x hx; rw [hx]
  · filter_upwards [hZ.ae_eq_mk] with x hx; rw [hx]

/-- The field in the chart is a measurable function of the parameter and the field. -/
theorem pull_meas {Ω' : Type} [MeasurableSpace Ω'] {ψ : Ω' → ℂ → ℂ} {β : Ω' → ℂ → ℝ}
    (h : ∀ x, DifferentiableOn ℂ (ψ x) H ∧ InjOn (ψ x) H ∧ ContinuousOn (β x) H) (m1 : ∀ w ∈ H, Measurable fun x => ψ x w)
    (m2 : ∀ w ∈ H, Measurable fun x => β x w) : Measurable fun p : Ω' × PlaneField => pullAdd hWin (ψ p.1) (β p.1) p.2 :=
  (N29_2.measurable_pullAdd_chartFamily (U := ⊤) (V := hWin) ψ β (fun z => (h z).1)
    (fun z => (h z).2.1) (fun _ => mapsTo_univ _ _) m1 (fun z => (h z).2.2) m2).comp measurable_swap

omit [IsProbabilityMeasure P] in
/-- The conditional law for a finer record with the same events. -/
theorem given_up {C Y : Type} [MeasurableSpace C] [MeasurableSpace Y] {K : X → Measure C} {D : Ω → C} (hK : Given P Z D K)
    {r : Ω → Y} (hr : Measurable r) {q : Y → X} (hq : Measurable q) (hqr : ∀ᵐ x ∂P, q (r x) = Z x)
    (hs : ∀ A, MeasurableSet A → ∃ C', MeasurableSet C' ∧ ∀ᵐ x ∂P, r x ∈ A ↔ Z x ∈ C') :
    ∃ K' : Y → Measure C, Given P r D K' ∧ ∀ᵐ x ∂P, K' (r x) = K (Z x) := by
  obtain ⟨hZ, hD, hKm, hKp, hKf⟩ := hK
  have e : ∀ᵐ x ∂P, hKm.mk K (q (r x)) = K (Z x) := by
    filter_upwards [hqr, ae_of_ae_map hZ hKm.ae_eq_mk] with x h1 h2
    rw [h1]; exact h2.symm
  have hm : Measurable fun y => hKm.mk K (q y) := hKm.measurable_mk.comp hq
  refine ⟨fun y => hKm.mk K (q y), ⟨hr.aemeasurable, hD, hm.aemeasurable, ?_, fun A B hA hB => ?_⟩, e⟩
  · have hs : MeasurableSet {y | IsProbabilityMeasure (hKm.mk K (q y))} := by
      have h1 : {y | IsProbabilityMeasure (hKm.mk K (q y))} = (fun y => hKm.mk K (q y) univ) ⁻¹' {1} := by
        ext x; exact ⟨fun h => h.measure_univ, fun h => ⟨h⟩⟩
      rw [h1]
      exact ((Measure.measurable_coe MeasurableSet.univ).comp hm) (measurableSet_singleton _)
    refine (ae_map_iff hr.aemeasurable hs).2 ?_
    filter_upwards [e, ae_of_ae_map hZ hKp] with x h1 h2
    show IsProbabilityMeasure (hKm.mk K (q (r x)))
    rw [h1]; exact h2
  · obtain ⟨C', hC, h3⟩ := hs A hA
    have h4 : r ⁻¹' A =ᵐ[P] Z ⁻¹' C' := h3.mono fun x hx => propext hx
    have h5 : {x | r x ∈ A ∧ D x ∈ B} =ᵐ[P] {x | Z x ∈ C' ∧ D x ∈ B} := h3.mono fun x hx => propext (and_congr_left fun _ => hx)
    rw [measure_congr h5, hKf C' B hC hB, setLIntegral_congr h4]
    exact lintegral_congr_ae (ae_restrict_of_ae (e.mono fun x hx => by
      show K (Z x) B = hKm.mk K (q (r x)) B
      rw [hx]))

/-- The integrals of the characters of the field in a chart which is a function of the record. -/
theorem chart_core {Y : Type} [MeasurableSpace Y] {D : Ω → PlaneField} {r : Ω → Y} {K : Y → Measure PlaneField} (hK : Given P r D K)
    {ψ : Y → ℂ → ℂ} {β : Y → ℂ → ℝ} (h : ∀ x, DifferentiableOn ℂ (ψ x) H ∧ InjOn (ψ x) H ∧ ContinuousOn (β x) H)
    (m1 : ∀ w ∈ H, Measurable fun x => ψ x w) (m2 : ∀ w ∈ H, Measurable fun x => β x w) :
    AEMeasurable (fun x => pullAdd hWin (ψ (r x)) (β (r x)) (D x)) P ∧ ∀ A, MeasurableSet A → ∀ φ : HTest,
      ∫ x in r ⁻¹' A, cis (pullAdd hWin (ψ (r x)) (β (r x)) (D x) φ) ∂P =
        ∫ x in r ⁻¹' A, (∫ T, cis (pullAdd hWin (ψ (r x)) (β (r x)) T φ) ∂K (r x)) ∂P := by
  have mF := pull_meas h m1 m2
  have hF := mF.comp_aemeasurable (hK.1.prodMk hK.2.1)
  refine ⟨hF, fun A hA φ => ?_⟩
  have i2 : Nonempty PlaneField := ⟨0⟩
  have h1 := cond_joint hK ((meas_cis_apply φ).comp mF) fun _ => (N27_1Fin.norm_cis_one _).le
  have hint : Integrable (fun x => cis (pullAdd hWin (ψ (r x)) (β (r x)) (D x) φ)) P :=
    Integrable.of_bound ((meas_cis_apply φ).comp_aemeasurable hF).aestronglyMeasurable 1 (ae_of_all _ fun _ => (N27_1Fin.norm_cis_one _).le)
  have hn : NullMeasurableSet (r ⁻¹' A) P := hK.1.nullMeasurableSet_preimage hA
  obtain ⟨B, hB, hBe⟩ := hn.exists_measurable_superset_ae_eq.imp fun B h => h.2
  have hB' : MeasurableSet[readSigma P r] B := N22_1Fin.mem_readSigma.2 ⟨hB, A, hA, hBe.mono fun x hx => iff_of_eq hx⟩
  rw [← setIntegral_congr_set hBe, ← setIntegral_congr_set hBe, ← setIntegral_condExp (N30_2Ker.readSigma_le r) hint hB']
  exact integral_congr_ae (ae_restrict_of_ae h1)

/-- **The conditional law in a random chart.** -/
theorem given_chart {D : Ω → PlaneField} {K : X → Measure PlaneField} (hK : Given P Z D K) (hE : Known P (readSigma P Z) E)
    (hEm : NullMeasurableSet E P) {ψ : Ω → ℂ → ℂ} {β : Ω → ℂ → ℝ}
    (h1 : ∀ᵐ x ∂P, x ∈ E → DifferentiableOn ℂ (ψ x) H ∧ InjOn (ψ x) H ∧ ContinuousOn (β x) H)
    (r1 : ∀ w ∈ H, Recovers (P.restrict E) Z fun x => ψ x w) (r2 : ∀ w ∈ H, Recovers (P.restrict E) Z fun x => β x w)
    {S : Type} [MeasurableSpace S] {s : Ω → S} (hs : Recovers (P.restrict E) Z s) {κ : S → Measure HField} (hκ : Measurable κ)
    (hκp : ∀ s, IsProbabilityMeasure (κ s))
    (hch : ∀ᵐ x ∂P, x ∈ E → ∀ φ : HTest, ∫ T, cis (pullAdd hWin (ψ x) (β x) T φ) ∂K (Z x) = ∫ T, cis (T φ) ∂κ (s x)) :
    Given (P.restrict E) s (fun x => pullAdd hWin (ψ x) (β x) (D x)) κ := by
  classical
  have hZ := hK.1
  obtain ⟨E₀, m0, e0, p0, mψ⟩ := fam_read hZ hE (ψ := fun x w => (ψ x w, β x w)) (fun w => (w, (0 : ℝ)))
    (p := fun x => DifferentiableOn ℂ (ψ x) H ∧ InjOn (ψ x) H ∧ ContinuousOn (β x) H) h1
    (fun x hx => hx.1.continuousOn.prodMk hx.2.2) (fun w hw => by
      obtain ⟨a1, f, a2, a3⟩ := r1 w hw
      obtain ⟨-, g, b2, b3⟩ := r2 w hw
      exact ⟨a1, fun z => (f z, g z), a2.prodMk b2, by filter_upwards [a3, b3] with x a b; rw [a, b]⟩) hEm
  -- the charts for all points
  let ψ' : Ω → ℂ → ℂ := fun x w => (if x ∈ E₀ then (ψ x w, β x w) else (w, (0 : ℝ))).1
  let β' : Ω → ℂ → ℝ := fun x w => (if x ∈ E₀ then (ψ x w, β x w) else (w, (0 : ℝ))).2
  have eψ : ∀ x ∈ E₀, ψ' x = ψ x := fun x hx => funext fun w => by simp only [ψ', ite_eq_left hx]
  have eβ : ∀ x ∈ E₀, β' x = β x := fun x hx => funext fun w => by simp only [β', ite_eq_left hx]
  have eψ' : ∀ x ∉ E₀, ψ' x = id := fun x hx => funext fun w => by simp only [ψ', ite_eq_right hx, id]
  have eβ' : ∀ x ∉ E₀, β' x = fun _ => 0 := fun x hx => funext fun w => by simp only [β', ite_eq_right hx]
  have hle : readSigma P Z ≤ mΩ := N30_2Ker.readSigma_le Z
  have good : ∀ x, DifferentiableOn ℂ (ψ' x) H ∧ InjOn (ψ' x) H ∧ ContinuousOn (β' x) H := fun x => by
    by_cases hx : x ∈ E₀
    · rw [eψ x hx, eβ x hx]; exact p0 x hx
    · rw [eψ' x hx, eβ' x hx]; exact ⟨differentiableOn_id, injOn_id _, continuousOn_const⟩
  have m1 : ∀ w ∈ H, Measurable[readSigma P Z] fun x => ψ' x w := fun w hw => @Measurable.fst _ _ _ (readSigma P Z) _ _ _ (mψ w hw)
  have m2 : ∀ w ∈ H, Measurable[readSigma P Z] fun x => β' x w := fun w hw => @Measurable.snd _ _ _ (readSigma P Z) _ _ _ (mψ w hw)
  have hid : @Measurable Ω Ω mΩ (readSigma P Z) id := measurable_id'' hle
  obtain ⟨K', hK', eK⟩ := @given_up Ω X mΩ _ P Z PlaneField Ω _ (readSigma P Z) K D hK id hid (hZ.mk Z)
    (N30_2Ker.measurable_mk_readSigma hZ) (hZ.ae_eq_mk.mono fun x hx => hx.symm) fun A hA => (N22_1Fin.mem_readSigma.1 hA).2
  obtain ⟨hF', key⟩ := @chart_core Ω mΩ P _ Ω (readSigma P Z) D id K' hK' ψ' β' good m1 m2
  have eF : ∀ᵐ x ∂P, x ∈ E → pullAdd hWin (ψ' x) (β' x) (D x) = pullAdd hWin (ψ x) (β x) (D x) := by
    filter_upwards [e0] with x hx h
    rw [eψ x (hx.2 h), eβ x (hx.2 h)]
  have hF : AEMeasurable (fun x => pullAdd hWin (ψ x) (β x) (D x)) (P.restrict E) :=
    hF'.restrict.congr ((ae_restrict_iff'₀ hEm).2 eF)
  obtain ⟨-, g, hg, hge⟩ := hs
  have hge' := (ae_restrict_iff'₀ hEm).1 hge
  have hsm : AEMeasurable s (P.restrict E) := (hg.comp_aemeasurable hZ.restrict).congr hge
  refine given_of_cis hsm hF hκ hκp fun φ A hA => ?_
  -- the event of the record
  have hB : MeasurableSet[readSigma P Z] (E₀ ∩ hZ.mk Z ⁻¹' (g ⁻¹' A)) := m0.inter (N30_2Ker.measurable_mk_readSigma hZ (hg hA))
  have hset : ((s ⁻¹' A ∩ E : Set Ω)) =ᵐ[P] (E₀ ∩ hZ.mk Z ⁻¹' (g ⁻¹' A) : Set Ω) := by
    filter_upwards [e0, hge', hZ.ae_eq_mk] with x a b c
    refine propext ⟨fun h => ⟨a.2 h.2, ?_⟩, fun h => ⟨?_, a.1 h.1⟩⟩
    · show g (hZ.mk Z x) ∈ A
      rw [← c, b h.2]; exact h.1
    · show s x ∈ A
      rw [← b (a.1 h.1), c]; exact h.2
  have hsA : NullMeasurableSet (s ⁻¹' A) (P.restrict E) := hsm.nullMeasurableSet_preimage hA
  rw [Measure.restrict_restrict₀ hsA, Measure.restrict_congr_set hset]
  refine Eq.trans ?_ ((key _ hB φ).trans ?_)
  · refine integral_congr_ae ((ae_restrict_iff' (hle _ hB)).2 ?_)
    filter_upwards [eF, e0] with x a b h
    show _ = cis (pullAdd hWin (ψ' x) (β' x) (D x) φ)
    rw [a (b.1 h.1)]
  · refine integral_congr_ae ((ae_restrict_iff' (hle _ hB)).2 ?_)
    filter_upwards [hch, e0, eK] with x a b c h
    show ∫ T, cis (pullAdd hWin (ψ' x) (β' x) T φ) ∂K' x = _
    rw [eψ x h.1, eβ x h.1, show K' x = K (Z x) from c]
    exact a (b.1 h.1) φ

end IGBlueprint.Lib.N48_2Fin
