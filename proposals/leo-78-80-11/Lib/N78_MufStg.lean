import IGBlueprint.Lib.AeFactor

/-!
# Drawing again, fibre by fibre

`τ x = (a, b)` has the law `μ ⊗ₘ K`, and `x` is drawn again from `O x = (a, V (a, b))`. `fibre`: for almost every fixed `a`, the kernel `condDistrib id O P` at
`(a, ·)` is the law of `b` given `V (a, b)` under `K a`. `fibre_law`: so if on an event of `V` the law of a reading `W` given `V` is a kernel `Θ`, then `W` has the law `Θ`
under the new law. `meas_indep`: "the coordinates are independent" is a measurable event of the law of a sequence.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Muf

variable {X Y Z A B : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
  [MeasurableSpace A] [StandardBorelSpace A] [MeasurableSpace B] [StandardBorelSpace B] [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]

theorem pull_kernel (K : Kernel A B) [IsMarkovKernel K] {f : A × B → Z} (hf : Measurable f) : ∃ F : Kernel A Z, IsMarkovKernel F ∧
    ∀ a, F a = (K a).map fun b => f (a, b) := by
  refine ⟨(Kernel.id ×ₖ K).map f, Kernel.IsMarkovKernel.map _ hf, fun a => ?_⟩
  rw [Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, Measure.map_map hf measurable_prodMk_left]
  rfl

/-- **The new law on the fibres.** -/
theorem fibre {μ : Measure A} [IsProbabilityMeasure μ] {K : Kernel A B} [IsMarkovKernel K] {P : Measure X} [IsProbabilityMeasure P] {τ : X → A × B} {σ : A × B → X}
    (hτ : Measurable τ) (hσ : Measurable σ) (hs : ∀ x, σ (τ x) = x) (hP : P.map τ = μ ⊗ₘ K) {V : A × B → Y} (hV : AEMeasurable V (μ ⊗ₘ K)) :
    ∀ᵐ a ∂μ, AEMeasurable (fun b => V (a, b)) (K a) ∧ (K a).map (fun b => (V (a, b), σ (a, b))) =
      ((K a).map fun b => V (a, b)) ⊗ₘ (condDistrib id (fun x => ((τ x).1, V (τ x))) P).comap (Prod.mk a) measurable_prodMk_left := by
  set O : X → A × Y := fun x => ((τ x).1, V (τ x)) with hOd
  set Λ := condDistrib id O P with hΛ
  set V₀ := hV.mk V with hV₀
  have mV : Measurable V₀ := hV.measurable_mk
  have hVV : ∀ᵐ x ∂P, V (τ x) = V₀ (τ x) := ae_of_ae_map hτ.aemeasurable (by rw [hP]; exact hV.ae_eq_mk)
  have hO : AEMeasurable O P := ⟨fun x => ((τ x).1, V₀ (τ x)), (measurable_fst.comp hτ).prodMk (mV.comp hτ), hVV.mono fun x hx => Prod.ext rfl hx⟩
  obtain ⟨F, hF, eF⟩ := pull_kernel K (f := fun q => (V₀ q, σ q)) (mV.prodMk hσ)
  obtain ⟨E, hE, eE⟩ := pull_kernel K (f := V₀) mV
  have key : μ ⊗ₘ F = μ ⊗ₘ (E ⊗ₖ Λ) := by
    refine Measure.ext_of_lintegral _ fun G hG => ?_
    have mG1 : Measurable fun q : A × B => G (q.1, V₀ q, σ q) := hG.comp (measurable_fst.prodMk (mV.prodMk hσ))
    have mH : Measurable fun w : (A × Y) × X => G (w.1.1, w.1.2, w.2) := hG.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    have mI : Measurable fun w : A × Y => ∫⁻ x, G (w.1, w.2, x) ∂Λ w := mH.lintegral_kernel_prod_right'
    have h1 : ∫⁻ z, G z ∂(μ ⊗ₘ F) = ∫⁻ x, G ((τ x).1, V₀ (τ x), x) ∂P := by
      rw [Measure.lintegral_compProd hG]
      have e : ∀ a, ∫⁻ z, G (a, z) ∂F a = ∫⁻ b, G (a, V₀ (a, b), σ (a, b)) ∂K a := fun a => by
        rw [eF]
        exact lintegral_map (f := fun z => G (a, z)) (hG.comp measurable_prodMk_left) ((mV.prodMk hσ).comp measurable_prodMk_left)
      simp_rw [e]
      rw [← Measure.lintegral_compProd (f := fun q : A × B => G (q.1, V₀ q, σ q)) mG1, ← hP, lintegral_map mG1 hτ]
      simp_rw [hs]
    have h2 : ∫⁻ z, G z ∂(μ ⊗ₘ (E ⊗ₖ Λ)) = ∫⁻ x, ∫⁻ x', G ((τ x).1, V₀ (τ x), x') ∂Λ ((τ x).1, V₀ (τ x)) ∂P := by
      rw [Measure.lintegral_compProd hG]
      have e : ∀ a, ∫⁻ z, G (a, z) ∂(E ⊗ₖ Λ) a = ∫⁻ b, ∫⁻ x', G (a, V₀ (a, b), x') ∂Λ (a, V₀ (a, b)) ∂K a := fun a => by
        refine (Kernel.lintegral_compProd E Λ a (f := fun z => G (a, z)) (hG.comp measurable_prodMk_left)).trans ?_
        rw [eE]
        exact lintegral_map (f := fun y => ∫⁻ x', G (a, y, x') ∂Λ (a, y)) (mI.comp measurable_prodMk_left) (mV.comp measurable_prodMk_left)
      simp_rw [e]
      have m2 : Measurable fun q : A × B => ∫⁻ x', G (q.1, V₀ q, x') ∂Λ (q.1, V₀ q) := mI.comp (measurable_fst.prodMk mV)
      rw [← Measure.lintegral_compProd (f := fun q : A × B => ∫⁻ x', G (q.1, V₀ q, x') ∂Λ (q.1, V₀ q)) m2, ← hP, lintegral_map m2 hτ]
    have h3 : (P.map O) ⊗ₘ Λ = P.map fun x => (O x, id x) := compProd_map_condDistrib hO aemeasurable_id
    have h4 := lintegral_map' (μ := P) (f := fun w : (A × Y) × X => G (w.1.1, w.1.2, w.2)) mH.aemeasurable (hO.prodMk aemeasurable_id)
    rw [← h3, Measure.lintegral_compProd mH, lintegral_map' mI.aemeasurable hO] at h4
    rw [h1, h2]
    refine Eq.trans (lintegral_congr_ae (hVV.mono fun x hx => ?_)) (h4.symm.trans (lintegral_congr_ae (hVV.mono fun x hx => ?_)))
    · show G ((τ x).1, V₀ (τ x), x) = G ((τ x).1, V (τ x), x)
      rw [hx]
    · show ∫⁻ x', G ((τ x).1, V (τ x), x') ∂Λ ((τ x).1, V (τ x)) = _
      rw [hx]
  have := Kernel.ae_eq_of_compProd_eq key
  filter_upwards [this, Measure.ae_ae_of_ae_compProd hV.ae_eq_mk] with a h1 h2
  refine ⟨⟨fun b => V₀ (a, b), mV.comp measurable_prodMk_left, h2⟩, ?_⟩
  have e1 : (K a).map (fun b => (V (a, b), σ (a, b))) = F a := by
    rw [eF]; exact Measure.map_congr (h2.mono fun b hb => Prod.ext hb rfl)
  have e2 : (K a).map (fun b => V (a, b)) = E a := by rw [eE]; exact Measure.map_congr h2
  rw [e1, e2, h1, Kernel.compProd_apply_eq_compProd_sectR]
  rfl

theorem restrict_compProd {ν : Measure Y} [IsFiniteMeasure ν] {Λ : Kernel Y X} [IsMarkovKernel Λ] {E : Set Y} (hE : MeasurableSet E) :
    (ν ⊗ₘ Λ).restrict (Prod.fst ⁻¹' E) = (ν.restrict E) ⊗ₘ Λ := by
  ext s hs
  rw [Measure.restrict_apply hs, Measure.compProd_apply (hs.inter (measurable_fst hE)), Measure.compProd_apply hs, ← lintegral_indicator hE]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ E
  · rw [indicator_of_mem hy]
    congr 1
    ext x; exact ⟨fun h => h.1, fun h => ⟨h, hy⟩⟩
  · rw [indicator_of_notMem hy]
    have : Prod.mk y ⁻¹' (s ∩ Prod.fst ⁻¹' E) = (∅ : Set X) := by ext x; exact ⟨fun h => hy h.2, fun h => h.elim⟩
    rw [this, measure_empty]

/-- **The law of a reading under the new law**, on an event of what is kept. -/
theorem fibre_law {N : Measure B} [IsProbabilityMeasure N] {V : B → Y} (hV : AEMeasurable V N) {Λ : Kernel Y X} [IsMarkovKernel Λ] {σ : B → X} (hσ : Measurable σ)
    (hid : N.map (fun b => (V b, σ b)) = (N.map V) ⊗ₘ Λ) {E : Set Y} (hE : MeasurableSet E) {W : X → Z}
    (hW : AEMeasurable W ((N.restrict (V ⁻¹' E)).map σ)) {Θ : Kernel Y Z} [IsMarkovKernel Θ]
    (h : (N.restrict (V ⁻¹' E)).map (fun b => (V b, W (σ b))) = ((N.restrict (V ⁻¹' E)).map V) ⊗ₘ Θ) :
    ∀ᵐ b ∂N, V b ∈ E → AEMeasurable W (Λ (V b)) ∧ (Λ (V b)).map W = Θ (V b) := by
  set N' := N.restrict (V ⁻¹' E) with hN'
  have hV' : AEMeasurable V N' := hV.mono_measure Measure.restrict_le_self
  have hVσ : AEMeasurable (fun b => (V b, σ b)) N := hV.prodMk hσ.aemeasurable
  have hid' : N'.map (fun b => (V b, σ b)) = (N'.map V) ⊗ₘ Λ := by
    have a := congrArg (fun m : Measure (Y × X) => m.restrict (Prod.fst ⁻¹' E)) hid
    rw [Measure.restrict_map_of_aemeasurable hVσ (measurable_fst hE), restrict_compProd hE, Measure.restrict_map_of_aemeasurable hV hE] at a
    exact a
  set W₀ := hW.mk W with hW₀
  have mW : Measurable W₀ := hW.measurable_mk
  have h1 : ∀ᵐ y ∂N'.map V, ∀ᵐ x ∂Λ y, W x = W₀ x := by
    have a : ∀ᵐ x ∂((N'.map V) ⊗ₘ Λ).map Prod.snd, W x = W₀ x := by
      rw [← hid', AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (hV'.prodMk hσ.aemeasurable)]
      exact hW.ae_eq_mk
    exact Measure.ae_ae_of_ae_compProd (ae_of_ae_map measurable_snd.aemeasurable a)
  have h2 : (N'.map V) ⊗ₘ Λ.map W₀ = (N'.map V) ⊗ₘ Θ := by
    have : IsMarkovKernel (Λ.map W₀) := Kernel.IsMarkovKernel.map _ mW
    rw [← h]
    have e : (N'.map V) ⊗ₘ Λ.map W₀ = ((N'.map V) ⊗ₘ Λ).map (Prod.map id W₀) := by
      ext s hs
      rw [Measure.map_apply (measurable_id.prodMap mW) hs, Measure.compProd_apply hs, Measure.compProd_apply ((measurable_id.prodMap mW) hs)]
      refine lintegral_congr fun y => ?_
      rw [Kernel.map_apply' _ mW _ (measurable_prodMk_left hs)]
      rfl
    rw [e, ← hid', AEMeasurable.map_map_of_aemeasurable (measurable_id.prodMap mW).aemeasurable (hV'.prodMk hσ.aemeasurable)]
    exact Measure.map_congr ((ae_of_ae_map hσ.aemeasurable hW.ae_eq_mk).mono fun b hb => Prod.ext rfl hb.symm)
  have hm : IsMarkovKernel (Λ.map W₀) := Kernel.IsMarkovKernel.map _ mW
  have h3 := ae_of_ae_map hV' (Kernel.ae_eq_of_compProd_eq h2)
  have h4 := ae_of_ae_map hV' h1
  have hn : NullMeasurableSet (V ⁻¹' E) N := hV.nullMeasurableSet_preimage hE
  filter_upwards [(ae_restrict_iff'₀ hn).1 h3, (ae_restrict_iff'₀ hn).1 h4] with b a1 a2 hb
  refine ⟨⟨W₀, mW, a2 hb⟩, ?_⟩
  rw [Measure.map_congr (a2 hb), ← a1 hb, Kernel.map_apply _ mW]

/-! ### Independence is a measurable event -/

/-- Equality of two measurable laws is measurable. -/
theorem meas_law_eq {Ω V : Type} [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableSpace.CountablyGenerated V] {F G : Ω → Measure V} (hF : Measurable F)
    (hG : Measurable G) (h1 : ∀ ω, IsProbabilityMeasure (F ω)) : MeasurableSet {ω | F ω = G ω} := by
  have e : {ω | F ω = G ω} = ⋂ s : Finset ℕ, {ω | F ω (AeFactor.piGen V s) = G ω (AeFactor.piGen V s)} := by
    ext ω
    simp only [mem_iInter, mem_ofPred_eq]
    refine ⟨fun h s => by rw [h], fun h => ?_⟩
    have := h1 ω
    exact AeFactor.ext_piGen h
  rw [e]
  exact MeasurableSet.iInter fun s => measurableSet_eq_fun ((Measure.measurable_coe (AeFactor.measurableSet_piGen s)).comp hF)
    ((Measure.measurable_coe (AeFactor.measurableSet_piGen s)).comp hG)

/-- **Independence of the coordinates is a measurable event of the law.** -/
theorem meas_indep {Ω V : Type} [MeasurableSpace Ω] [MeasurableSpace V] [StandardBorelSpace V] {F : Ω → Measure (ℕ → V)} (hF : Measurable F)
    (h1 : ∀ ω, IsProbabilityMeasure (F ω)) : MeasurableSet {ω | iIndepFun (fun (n : ℕ) (z : ℕ → V) => z n) (F ω)} := by
  have hp : ∀ ω (n : ℕ), IsProbabilityMeasure ((F ω).map fun z => z n) := fun ω n => by
    have := h1 ω
    exact (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply n).aemeasurable).2 inferInstance
  have hm : Measurable fun ω => Measure.infinitePi fun n => (F ω).map fun z => z n := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure (S := squareCylinders fun _ : ℕ => {s : Set V | MeasurableSet s})
      generateFrom_squareCylinders.symm (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet) fun _ => MeasurableSet.univ) ?_
    rintro _ ⟨s, t, ht, rfl⟩
    have ht' : ∀ n, MeasurableSet (t n) := fun n => ht n (mem_univ n)
    have e : ∀ ω, (Measure.infinitePi fun n => (F ω).map fun z => z n) ((s : Set ℕ).pi t) = ∏ n ∈ s, F ω ((fun z : ℕ → V => z n) ⁻¹' t n) := fun ω => by
      rw [Measure.infinitePi_pi _ fun n _ => ht' n]
      exact Finset.prod_congr rfl fun n _ => Measure.map_apply (measurable_pi_apply n) (ht' n)
    simp_rw [e]
    exact Finset.measurable_prod _ fun n _ => (Measure.measurable_coe (measurable_pi_apply n (ht' n))).comp hF
  refine (meas_law_eq hF hm h1).congr (Set.ext fun ω => ?_)
  have := h1 ω
  exact ((iIndepFun_iff_map_fun_eq_infinitePi_map fun n => measurable_pi_apply n).trans (by
    rw [show (fun (z : ℕ → V) (n : ℕ) => z n) = id from rfl, Measure.map_id]; exact Iff.rfl)).symm

end IGBlueprint.Lib.N78_Muf
