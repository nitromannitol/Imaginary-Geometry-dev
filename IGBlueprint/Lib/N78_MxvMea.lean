import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.SetAlgebra
import IGBlueprint.Lib.N77_5Glue

/-!
# Node 78.1, `WorldStep`: measure theory

`kernel_of_sets`: set functions which are a.e. measurable in the parameter and measures for almost every parameter are given by one kernel.
`rect_lintegral`: two such families which agree on the rectangles have the same integrals.
**`fibre_sup`**: the integral of `f` is the integral of a function `Φ (V z)`, where `Φ v` is at most the supremum of `f` on the fibre of `v`, taken in a given
set of full measure. This is the disintegration along `V`; no analytic set is needed.
`outside_indep`: a record of countably many members of an independent family is independent of a member which it does not use.
`disint`, `lintegral_disint`: a conditional law with a property, as a kernel.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N78_Mxv
open IGBlueprint

/-- A measurable set of full measure on which an almost sure property holds. -/
theorem good_set {X : Type} [MeasurableSpace X] {μ : Measure X} {p : X → Prop} (h : ∀ᵐ x ∂μ, p x) :
    ∃ G, MeasurableSet G ∧ (∀ x ∈ G, p x) ∧ ∀ᵐ x ∂μ, x ∈ G := by
  refine ⟨(toMeasurable μ {x | ¬p x})ᶜ, (measurableSet_toMeasurable _ _).compl, fun x hx => not_not.1 fun h' => hx (subset_toMeasurable _ _ h'), ?_⟩
  refine measure_mono_null (t := toMeasurable μ {x | ¬p x}) (fun x hx => not_not.1 hx) ?_
  rw [measure_toMeasurable]; exact h

/-- **One kernel for a family of set functions.** -/
theorem kernel_of_sets {X T : Type} [MeasurableSpace X] [MeasurableSpace T] [MeasurableSpace.CountablyGenerated T] {μ : Measure X}
    {e : Set T → X → ℝ≥0∞} (hm : ∀ B, MeasurableSet B → AEMeasurable (e B) μ)
    (he : ∀ᵐ x ∂μ, ∃ L : Measure T, L univ ≤ 1 ∧ ∀ B, MeasurableSet B → e B x = L B) :
    ∃ κ : Kernel X T, IsFiniteKernel κ ∧ ∀ᵐ x ∂μ, ∀ B, MeasurableSet B → e B x = κ x B := by
  classical
  obtain ⟨𝒜, hc, hgen⟩ := MeasurableSpace.CountablyGenerated.isCountablyGenerated (α := T)
  set 𝒞 := generateSetAlgebra 𝒜 with h𝒞
  have cC : 𝒞.Countable := countable_generateSetAlgebra hc
  have gC : ‹MeasurableSpace T› = MeasurableSpace.generateFrom 𝒞 := by rw [h𝒞, generateFrom_generateSetAlgebra_eq]; exact hgen
  have pC : IsPiSystem 𝒞 := (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜)).isSetRing.isSetSemiring.isPiSystem
  have mC : ∀ B ∈ 𝒞, MeasurableSet B := fun B hB => by rw [gC]; exact MeasurableSpace.measurableSet_generateFrom hB
  have uC : univ ∈ 𝒞 := (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜)).univ_mem
  have : Countable 𝒞 := cC.to_subtype
  have h1 : ∀ᵐ x ∂μ, (∀ B : 𝒞, e B x = (hm B (mC B B.2)).mk _ x) ∧ ∃ L : Measure T, L univ ≤ 1 ∧ ∀ B, MeasurableSet B → e B x = L B :=
    (ae_all_iff.2 fun B : 𝒞 => (hm B (mC B B.2)).ae_eq_mk).and he
  obtain ⟨G, hGm, hG, hG0⟩ := good_set h1
  choose! L hL using fun x hx => (hG x hx).2
  let k : X → Measure T := fun x => if x ∈ G then L x else 0
  have kf : ∀ x, k x univ ≤ 1 := fun x => by
    by_cases hx : x ∈ G
    · simp only [k, ite_eq_left hx]; exact (hL x hx).1
    · simp only [k, ite_eq_right hx]; simp
  have kfin : ∀ x, IsFiniteMeasure (k x) := fun x => ⟨(kf x).trans_lt ENNReal.one_lt_top⟩
  have key : ∀ B ∈ 𝒞, Measurable fun x => k x B := fun B hB => by
    have h2 : (fun x => k x B) = G.indicator ((hm B (mC B hB)).mk _) := by
      funext x
      by_cases hx : x ∈ G
      · simp only [k, ite_eq_left hx, indicator_of_mem hx]
        rw [← (hL x hx).2 B (mC B hB)]; exact (hG x hx).1 ⟨B, hB⟩
      · simp only [k, ite_eq_right hx, indicator_of_notMem hx]; simp
    rw [h2]; exact (hm B (mC B hB)).measurable_mk.indicator hGm
  refine ⟨⟨k, Measurable.measure_of_isPiSystem gC pC key (key _ uC)⟩, ⟨1, ENNReal.one_lt_top, kf⟩, ?_⟩
  filter_upwards [hG0] with x hx B hB
  show e B x = k x B
  simp only [k, ite_eq_left hx]
  exact (hL x hx).2 B hB

/-- **Families which agree on rectangles have the same integrals.** -/
theorem rect_lintegral {X Y T : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace T] {μ : Measure X} [IsFiniteMeasure μ]
    {κ η : Kernel X T} [IsFiniteKernel κ] [IsFiniteKernel η] {O : X → Y} (hO : AEMeasurable O μ)
    (h : ∀ W B, MeasurableSet W → MeasurableSet B → ∫⁻ x in O ⁻¹' W, κ x B ∂μ = ∫⁻ x in O ⁻¹' W, η x B ∂μ) {F : Y × T → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, ∫⁻ t, F (O x, t) ∂κ x ∂μ = ∫⁻ x, ∫⁻ t, F (O x, t) ∂η x ∂μ := by
  have hO' := hO.measurable_mk
  set O' := hO.mk O with hOd
  have e0 : O =ᵐ[μ] O' := hO.ae_eq_mk
  have mT : Measurable fun z : X × T => (O' z.1, z.2) := (hO'.comp measurable_fst).prodMk measurable_snd
  have key : ∀ (θ : Kernel X T) [IsFiniteKernel θ], ∫⁻ x, ∫⁻ t, F (O x, t) ∂θ x ∂μ = ∫⁻ y, F y ∂(μ ⊗ₘ θ).map fun z => (O' z.1, z.2) := fun θ _ => by
    rw [lintegral_map hF mT, Measure.lintegral_compProd (f := fun z => F (O' z.1, z.2)) (hF.comp mT)]
    refine lintegral_congr_ae ?_
    filter_upwards [e0] with x hx
    rw [hx]
  have rect : ∀ (θ : Kernel X T) [IsFiniteKernel θ] (W : Set Y) (B : Set T), MeasurableSet W → MeasurableSet B →
      ((μ ⊗ₘ θ).map fun z => (O' z.1, z.2)) (W ×ˢ B) = ∫⁻ x in O ⁻¹' W, θ x B ∂μ := fun θ _ W B hW hB => by
    rw [Measure.map_apply mT (hW.prod hB)]
    have : (fun z : X × T => (O' z.1, z.2)) ⁻¹' W ×ˢ B = (O' ⁻¹' W) ×ˢ B := rfl
    rw [this, Measure.compProd_apply_prod (hO' hW) hB]
    refine setLIntegral_congr ?_
    filter_upwards [e0] with x hx
    refine propext ?_
    show O' x ∈ W ↔ O x ∈ W
    rw [hx]
  rw [key κ, key η]
  congr 1
  exact Measure.ext_prod fun {s t} hs ht => by rw [rect κ s t hs ht, rect η s t hs ht, h s t hs ht]

/-- **The supremum on a fibre is at least the mean on it.** -/
theorem fibre_sup {Z V : Type} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] [MeasurableSpace V] [StandardBorelSpace V] {μ : Measure Z}
    [IsFiniteMeasure μ] {v : Z → V} (hv : AEMeasurable v μ) {f : Z → ℝ≥0∞} (hf : AEMeasurable f μ) {Ω₀ : Set Z} (h0 : ∀ᵐ z ∂μ, z ∈ Ω₀) :
    ∃ Φ : V → ℝ≥0∞, Measurable Φ ∧ (∀ w, Φ w ≤ ⨆ (z) (_ : z ∈ Ω₀ ∧ v z = w), f z) ∧ ∫⁻ z, f z ∂μ = ∫⁻ z, Φ (v z) ∂μ := by
  classical
  have mv := hv.measurable_mk
  have mf := hf.measurable_mk
  have ev := hv.ae_eq_mk
  have ef := hf.ae_eq_mk
  set v' := hv.mk v with hv'
  set f' := hf.mk f with hf'
  set κ := condDistrib id v' μ with hκ
  have hj : μ.map (fun z => (v' z, id z)) = μ.map v' ⊗ₘ κ := (compProd_map_condDistrib mv.aemeasurable aemeasurable_id).symm
  have mT : Measurable fun z => (v' z, id z) := mv.prodMk measurable_id
  have h1 : ∀ᵐ y ∂μ.map v' ⊗ₘ κ, v' y.2 = y.1 ∧ y.2 ∈ Ω₀ ∧ v y.2 = v' y.2 ∧ f y.2 = f' y.2 := by
    rw [← hj]
    have a1 : ∀ᵐ z ∂μ, z ∈ Ω₀ ∧ v z = v' z ∧ f z = f' z := h0.and (ev.and ef)
    have a2 : (μ.map fun z => (v' z, id z)).map Prod.snd = μ := by
      rw [Measure.map_map measurable_snd mT]; exact Measure.map_id
    have a3 : ∀ᵐ y ∂μ.map fun z => (v' z, id z), y.2 ∈ Ω₀ ∧ v y.2 = v' y.2 ∧ f y.2 = f' y.2 :=
      ae_of_ae_map (f := Prod.snd) (p := fun z => z ∈ Ω₀ ∧ v z = v' z ∧ f z = f' z) measurable_snd.aemeasurable (by rw [a2]; exact a1)
    have a4 : ∀ᵐ y ∂μ.map fun z => (v' z, id z), v' y.2 = y.1 :=
      (ae_map_iff mT.aemeasurable (measurableSet_eq_fun (mv.comp measurable_snd) measurable_fst)).2 (ae_of_all _ fun z => rfl)
    exact a4.and a3
  have h2 := Measure.ae_ae_of_ae_compProd h1
  obtain ⟨G, hGm, hs', hG0⟩ := good_set h2
  have hN : Measurable fun w => ∫⁻ z, f' z ∂κ w := mf.lintegral_kernel
  refine ⟨G.indicator fun w => ∫⁻ z, f' z ∂κ w, hN.indicator hGm, fun w => ?_, ?_⟩
  · by_cases hw : w ∈ G
    · rw [indicator_of_mem hw]
      have h3 := hs' w hw
      calc ∫⁻ z, f' z ∂κ w ≤ ∫⁻ _, (⨆ (z) (_ : z ∈ Ω₀ ∧ v z = w), f z) ∂κ w := by
            refine lintegral_mono_ae ?_
            filter_upwards [h3] with z hz
            rw [← hz.2.2.2]
            exact le_iSup₂_of_le z ⟨hz.2.1, hz.2.2.1.trans hz.1⟩ le_rfl
        _ = _ := by simp
    · rw [indicator_of_notMem hw]; exact zero_le
  · calc ∫⁻ z, f z ∂μ = ∫⁻ z, f' z ∂μ := lintegral_congr_ae ef
      _ = ∫⁻ y, f' y.2 ∂μ.map fun z => (v' z, id z) := (lintegral_map (mf.comp measurable_snd) mT).symm
      _ = ∫⁻ w, ∫⁻ z, f' z ∂κ w ∂μ.map v' := by rw [hj, Measure.lintegral_compProd (f := fun y => f' y.2) (mf.comp measurable_snd)]
      _ = ∫⁻ w, G.indicator (fun w => ∫⁻ z, f' z ∂κ w) w ∂μ.map v' := lintegral_congr_ae (hG0.mono fun w hw => by dsimp only; rw [indicator_of_mem hw])
      _ = ∫⁻ z, G.indicator (fun w => ∫⁻ z, f' z ∂κ w) (v' z) ∂μ := lintegral_map (hN.indicator hGm) mv
      _ = _ := lintegral_congr_ae (ev.mono fun z hz => by dsimp only; rw [hz])

/-- **A record of other members of an independent family.** -/
theorem outside_indep {Ω D Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {M : Measure Ω} [IsProbabilityMeasure M] {f : D → Ω → Y}
    (hf : ∀ d, AEMeasurable (f d) M) (hi : ∀ (n : ℕ) (l : Fin n → D), Function.Injective l → iIndepFun (fun i => f (l i)) M) (d₀ : D)
    {O : Ω → ℕ → Y} (hO : ∀ i, (∃ d, d ≠ d₀ ∧ ∀ ω, O ω i = f d ω) ∨ ∃ y, ∀ ω, O ω i = y) :
    AEMeasurable O M ∧ IndepFun O (f d₀) M := by
  classical
  let g : D → Ω → Y := fun d => (hf d).mk _
  have mg : ∀ d, Measurable (g d) := fun d => (hf d).measurable_mk
  have eg : ∀ d, f d =ᵐ[M] g d := fun d => (hf d).ae_eq_mk
  have h1 : iIndepFun g M := by
    rw [iIndepFun_iff_finset]
    intro s
    have h2 := hi s.card (fun i => (s.equivFin.symm i : D)) (Subtype.val_injective.comp s.equivFin.symm.injective)
    have h3 := h2.precomp (g := s.equivFin) s.equivFin.injective
    refine h3.congr fun i => ?_
    show f (s.equivFin.symm (s.equivFin i) : D) =ᵐ[M] g i
    rw [Equiv.symm_apply_apply]; exact eg _
  have h2 : Indep (⨆ d ∈ ({d₀}ᶜ : Set D), MeasurableSpace.comap (g d) inferInstance) (⨆ d ∈ ({d₀} : Set D), MeasurableSpace.comap (g d) inferInstance) M :=
    indep_iSup_of_disjoint (fun d => (mg d).comap_le) h1 disjoint_compl_left
  have hch : ∀ i, ∃ o : Ω → Y, (fun ω => O ω i) =ᵐ[M] o ∧ Measurable[⨆ d ∈ ({d₀}ᶜ : Set D), MeasurableSpace.comap (g d) inferInstance] o := fun i => by
    rcases hO i with ⟨d, hd, h⟩ | ⟨y, h⟩
    · refine ⟨g d, (eg d).mono fun ω hω => (h ω).trans hω, ?_⟩
      exact (comap_measurable (g d)).mono (le_iSup₂_of_le d hd le_rfl) le_rfl
    · exact ⟨fun _ => y, ae_of_all _ h, measurable_const⟩
  choose o ho1 ho2 using hch
  have hle : (⨆ d ∈ ({d₀}ᶜ : Set D), MeasurableSpace.comap (g d) inferInstance) ≤ ‹MeasurableSpace Ω› := iSup₂_le fun d _ => (mg d).comap_le
  have mo : Measurable[⨆ d ∈ ({d₀}ᶜ : Set D), MeasurableSpace.comap (g d) inferInstance] fun ω i => o i ω :=
    @Measurable.of_eval Ω ℕ (fun _ => Y) (⨆ d ∈ ({d₀}ᶜ : Set D), MeasurableSpace.comap (g d) inferInstance) _ _ ho2
  have eo : O =ᵐ[M] fun ω i => o i ω := (ae_all_iff.2 ho1).mono fun ω h => funext h
  refine ⟨⟨_, mo.mono hle le_rfl, eo⟩, ?_⟩
  have h3 : IndepFun (fun ω i => o i ω) (g d₀) M := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right (indep_of_indep_of_le_left h2 mo.comap_le) (le_iSup₂_of_le d₀ rfl le_rfl)
  exact h3.congr eo.symm (eg d₀).symm

/-- The conditional law as one kernel. -/
theorem disint {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Ω → X} {G : Ω → Y} {R : X → Measure Y → Prop} (hC : Conditional P F G R) :
    ∃ κ : Kernel X Y, IsMarkovKernel κ ∧ (∀ᵐ q ∂P.map F, R q (κ q)) ∧ P.map (fun x => (F x, G x)) = P.map F ⊗ₘ κ := by
  obtain ⟨K, hK, hKR⟩ := hC
  obtain ⟨κ, hκ, hKκ, hj⟩ := N77_5Glue.exists_kernel_of_given P hK
  exact ⟨κ, hκ, by filter_upwards [hKR, hKκ] with q h1 h2; rwa [← h2], hj⟩

/-- The integral through the kernel; on almost every fibre the integrand is a.e. measurable. -/
theorem lintegral_disint {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Ω → X} {G : Ω → Y} (hF : Measurable F) (hG : Measurable G) {e : X × Y → Ω} (he : Measurable e) (e0 : ∀ x, e (F x, G x) = x)
    {κ : Kernel X Y} [IsMarkovKernel κ] (hj : P.map (fun x => (F x, G x)) = P.map F ⊗ₘ κ) {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) :
    (∀ᵐ q ∂P.map F, AEMeasurable (fun y => f (e (q, y))) (κ q)) ∧ ∫⁻ x, f x ∂P = ∫⁻ q, ∫⁻ y, f (e (q, y)) ∂κ q ∂P.map F := by
  have hT : Measurable fun x => (F x, G x) := hF.prodMk hG
  have hback : (P.map F ⊗ₘ κ).map e = P := by
    rw [← hj, Measure.map_map he hT]
    exact (Measure.map_congr (ae_of_all _ e0)).trans Measure.map_id
  have mg := hf.measurable_mk
  have h1 : ∀ᵐ z ∂P.map F ⊗ₘ κ, f (e z) = hf.mk f (e z) := ae_of_ae_map he.aemeasurable (by rw [hback]; exact hf.ae_eq_mk)
  have h2 := Measure.ae_ae_of_ae_compProd h1
  refine ⟨h2.mono fun q hq => ⟨_, mg.comp (he.comp measurable_prodMk_left), hq⟩, ?_⟩
  calc ∫⁻ x, f x ∂P = ∫⁻ x, hf.mk f x ∂P := lintegral_congr_ae hf.ae_eq_mk
    _ = ∫⁻ z, hf.mk f (e z) ∂P.map F ⊗ₘ κ := by
        have h3 := lintegral_map (μ := P.map F ⊗ₘ κ) mg he
        rwa [congrArg (fun m : Measure Ω => ∫⁻ x, hf.mk f x ∂m) hback] at h3
    _ = ∫⁻ q, ∫⁻ y, hf.mk f (e (q, y)) ∂κ q ∂P.map F := Measure.lintegral_compProd (f := fun z => hf.mk f (e z)) (mg.comp he)
    _ = _ := lintegral_congr_ae (h2.mono fun q hq => lintegral_congr_ae (hq.mono fun y hy => hy.symm))

/-- An almost sure property on almost every fibre. -/
theorem ae_disint {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Ω → X} {G : Ω → Y} (hF : Measurable F) (hG : Measurable G) {e : X × Y → Ω} (he : Measurable e) (e0 : ∀ x, e (F x, G x) = x)
    {κ : Kernel X Y} [IsMarkovKernel κ] (hj : P.map (fun x => (F x, G x)) = P.map F ⊗ₘ κ) {r : Ω → Prop} (h : ∀ᵐ x ∂P, r x) :
    ∀ᵐ q ∂P.map F, ∀ᵐ y ∂κ q, r (e (q, y)) := by
  have hT : Measurable fun x => (F x, G x) := hF.prodMk hG
  have hback : (P.map F ⊗ₘ κ).map e = P := by
    rw [← hj, Measure.map_map he hT]
    exact (Measure.map_congr (ae_of_all _ e0)).trans Measure.map_id
  exact Measure.ae_ae_of_ae_compProd (p := fun z => r (e z)) (ae_of_ae_map he.aemeasurable (by rw [hback]; exact h))

end IGBlueprint.Lib.N78_Mxv
