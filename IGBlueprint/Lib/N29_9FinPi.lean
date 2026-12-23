import IGBlueprint.Lib.N27_1FinUni
import IGBlueprint.Lib.N73_1FinMix
import IGBlueprint.Lib.N73_1FinTwo
import IGBlueprint.Lib.N24_2FinPath
import IGBlueprint.Lib.N29_8PlaneFib

/-!
# Node 29.9: the conditional law of finitely many members of an independent family

`piKer`: the product of a kernel over finitely many indices. `cond_pi`: let `X i` be independent with the law `H`, and
let `Q` be the conditional law of `X i` given a reading `G (X i)`. If a variable `B` carries the same information as all
readings together, then the conditional law of finitely many members given `B` is the product of the laws `Q`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_9Fin
open IGBlueprint IGBlueprint.Lib

variable {C E : Type} [MeasurableSpace C] [MeasurableSpace E] {N : ℕ}

theorem measurable_piLaw (Q : Kernel C E) [IsMarkovKernel Q] :
    Measurable fun v : Fin N → C => Measure.pi fun k => Q (v k) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure (generateFrom_pi).symm isPiSystem_pi ?_
  rintro _ ⟨s, hs, rfl⟩
  have hs' : ∀ i, MeasurableSet (s i) := fun i => hs i (mem_univ i)
  simp only [Measure.pi_pi]
  exact Finset.measurable_prod _ fun i _ => (Q.measurable_coe (hs' i)).comp (measurable_pi_apply i)

/-- The product of a kernel over finitely many indices. -/
def piKer (N : ℕ) (Q : Kernel C E) [IsMarkovKernel Q] : Kernel (Fin N → C) (Fin N → E) :=
  ⟨fun v => Measure.pi fun k => Q (v k), measurable_piLaw Q⟩

theorem piKer_apply (Q : Kernel C E) [IsMarkovKernel Q] (v : Fin N → C) :
    piKer N Q v = Measure.pi fun k => Q (v k) := rfl

instance (Q : Kernel C E) [IsMarkovKernel Q] : IsMarkovKernel (piKer N Q) :=
  ⟨fun v => by rw [piKer_apply]; infer_instance⟩

/-- **The product of a disintegration.** -/
theorem pi_disint {H : Measure E} [IsProbabilityMeasure H] {G : E → C} (hG : Measurable G) (Q : Kernel C E)
    [IsMarkovKernel Q] (hQ : H.map (fun g => (G g, g)) = H.map G ⊗ₘ Q) :
    (Measure.pi fun _ : Fin N => H).map (fun x => (fun k => G (x k), x)) =
      (Measure.pi fun _ : Fin N => H.map G) ⊗ₘ piKer N Q := by
  have hGp : IsProbabilityMeasure (H.map G) := (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).2 inferInstance
  have hT : Measurable fun x : Fin N → E => ((fun k => G (x k) : Fin N → C), x) :=
    (measurable_pi_iff.2 fun k => hG.comp (measurable_pi_apply k)).prodMk measurable_id
  -- in the coordinates of the pairs
  let e : (Fin N → C) × (Fin N → E) → (Fin N → C × E) := fun z k => (z.1 k, z.2 k)
  let e' : (Fin N → C × E) → (Fin N → C) × (Fin N → E) := fun z => (fun k => (z k).1, fun k => (z k).2)
  have he : Measurable e := measurable_pi_iff.2 fun k =>
    ((measurable_pi_apply k).comp measurable_fst).prodMk ((measurable_pi_apply k).comp measurable_snd)
  have he' : Measurable e' := (measurable_pi_iff.2 fun k => measurable_fst.comp (measurable_pi_apply k)).prodMk
    (measurable_pi_iff.2 fun k => measurable_snd.comp (measurable_pi_apply k))
  have key : ∀ {μ ν : Measure ((Fin N → C) × (Fin N → E))}, μ.map e = ν.map e → μ = ν := by
    intro μ ν h
    have h1 : ∀ μ : Measure ((Fin N → C) × (Fin N → E)), (μ.map e).map e' = μ := fun μ => by
      rw [Measure.map_map he' he]; exact Measure.map_id
    rw [← h1 μ, h, h1 ν]
  refine key ?_
  have hm : Measurable fun g : E => (G g, g) := hG.prodMk measurable_id
  have h1 : ((Measure.pi fun _ : Fin N => H).map (fun x => ((fun k => G (x k) : Fin N → C), x))).map e =
      Measure.pi fun _ : Fin N => H.map G ⊗ₘ Q := by
    rw [Measure.map_map he hT, ← hQ]
    have : IsProbabilityMeasure (H.map fun g : E => (G g, g)) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
    exact Measure.pi_map_pi (μ := fun _ : Fin N => H) (f := fun _ g => (G g, g)) fun _ => hm.aemeasurable
  rw [h1]
  refine Measure.pi_eq fun s hs => ?_
  have hb : MeasurableSet (pi univ s) := MeasurableSet.univ_pi hs
  rw [Measure.map_apply he hb, Measure.compProd_apply (he hb)]
  have h2 : ∀ v : Fin N → C, piKer N Q v (Prod.mk v ⁻¹' (e ⁻¹' pi univ s)) = ∏ k, Q (v k) (Prod.mk (v k) ⁻¹' s k) := by
    intro v
    have : Prod.mk v ⁻¹' (e ⁻¹' pi univ s) = pi univ fun k => Prod.mk (v k) ⁻¹' s k := by
      ext x; simp [e]
    rw [this, piKer_apply, Measure.pi_pi]
  simp only [h2]
  have h3 : ∀ k, Measurable fun c : C => Q c (Prod.mk c ⁻¹' s k) := fun k => Kernel.measurable_kernel_prodMk_left (hs k)
  have h4 := lintegral_prod_eq_prod_lintegral_of_indepFun (μ := Measure.pi fun _ : Fin N => H.map G) Finset.univ
    (fun k v => Q (v k) (Prod.mk (v k) ⁻¹' s k)) (iIndepFun_pi (μ := fun _ : Fin N => H.map G)
      (X := fun k c => Q c (Prod.mk c ⁻¹' s k)) fun k => (h3 k).aemeasurable) fun k => (h3 k).comp (measurable_pi_apply k)
  rw [h4]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Measure.compProd_apply (hs k)]
  conv_rhs => rw [← (measurePreserving_eval (fun _ : Fin N => H.map G) k).map_eq]
  exact (lintegral_map (h3 k) (measurable_pi_apply k)).symm

/-- Finitely many members of an independent family and all the other members. -/
theorem indep_rest {Ω ι : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : ι → Ω → E} (hX : ∀ i, Measurable (X i))
    (h : iIndepFun X P) (l : Fin N → ι) :
    IndepFun (fun ω (k : Fin N) => X (l k) ω) (fun ω (i : {i : ι // i ∉ range l}) => X i.1 ω) P := by
  have h1 := indep_iSup_of_disjoint (m := fun i => MeasurableSpace.comap (X i) inferInstance)
    (fun i => (hX i).comap_le) h (disjoint_compl_right (a := range l))
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right h1 ?_) ?_
  · refine measurable_iff_comap_le.1 (@Measurable.of_eval Ω {i : ι // i ∉ range l} (fun _ => E) (_) _ _ fun i =>
      measurable_iff_comap_le.2 ?_)
    exact le_iSup₂_of_le (f := fun i (_ : i ∈ (range l)ᶜ) => MeasurableSpace.comap (X i) inferInstance) i.1 i.2 le_rfl
  · refine measurable_iff_comap_le.1 (@Measurable.of_eval Ω (Fin N) (fun _ => E) (_) _ _ fun k =>
      measurable_iff_comap_le.2 ?_)
    exact le_iSup₂_of_le (f := fun i (_ : i ∈ range l) => MeasurableSpace.comap (X i) inferInstance) (l k)
      (mem_range_self k) le_rfl

/-- **The conditional law of finitely many members given the readings of all members.** The variable `B` carries the
same information as all readings `G (X i)`. -/
theorem cond_pi {Ω ι S : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [StandardBorelSpace C]
    [StandardBorelSpace E] [MeasurableSpace S] [StandardBorelSpace S] [Countable ι] [Nonempty C]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → E} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    {H : Measure E} [IsProbabilityMeasure H] (hlaw : ∀ i, P.map (X i) = H) {G : E → C} (hG : Measurable G)
    {Q : Kernel C E} [IsMarkovKernel Q] (hQ : H.map (fun g => (G g, g)) = H.map G ⊗ₘ Q)
    {l : Fin N → ι} (hl : Function.Injective l) {B : Ω → S} (hB : Measurable B)
    {K : Kernel S (Fin N → E)} [IsMarkovKernel K]
    (hK : P.map (fun ω => (B ω, fun k => X (l k) ω)) = P.map B ⊗ₘ K) {t : Fin N → S → C}
    (ht : ∀ k, ∀ᵐ ω ∂P, G (X (l k) ω) = t k (B ω)) {g : (ι → C) → S} (hg : Measurable g)
    (hBg : ∀ᵐ ω ∂P, B ω = g fun i => G (X i ω)) :
    ∀ᵐ b ∂P.map B, K b = Measure.pi fun k => Q (t k b) := by
  classical
  let D := {i : ι // i ∉ range l}
  let V : Ω → Fin N → C := fun ω k => G (X (l k) ω)
  let R : Ω → D → C := fun ω i => G (X i.1 ω)
  let L : Ω → Fin N → E := fun ω k => X (l k) ω
  have hL : Measurable L := measurable_pi_iff.2 fun k => hX _
  have hV : Measurable V := measurable_pi_iff.2 fun k => hG.comp (hX _)
  have hR : Measurable R := measurable_pi_iff.2 fun i => hG.comp (hX _)
  have hLR : IndepFun L R P := (indep_rest hX hind l).comp measurable_id
    (φ := id) (ψ := fun (y : D → E) i => G (y i)) (measurable_pi_iff.2 fun i => hG.comp (measurable_pi_apply i))
  have hLl : P.map L = Measure.pi fun _ : Fin N => H := by
    rw [(hind.precomp hl).map_fun_eq_pi_map fun k => (hX (l k)).aemeasurable]
    simp only [hlaw]
  -- the conditional law given all readings
  have g1 : Given P (fun ω => (V ω, R ω)) L fun z => piKer N Q z.1 := by
    refine ⟨(hV.prodMk hR).aemeasurable, hL.aemeasurable, ((piKer N Q).measurable.comp measurable_fst).aemeasurable,
      ae_of_all _ fun z => inferInstance, fun A B hA hB => ?_⟩
    have hGp : Measurable fun x : Fin N → E => ((fun k => G (x k) : Fin N → C), x) :=
      (measurable_pi_iff.2 fun k => hG.comp (measurable_pi_apply k)).prodMk measurable_id
    have hj : P.map (fun ω => (L ω, R ω)) = (Measure.pi fun _ : Fin N => H).prod (P.map R) := by
      rw [← hLl]; exact (indepFun_iff_map_prod_eq_prod_map_map hL.aemeasurable hR.aemeasurable).1 hLR
    have hRp : IsProbabilityMeasure (P.map R) := (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2 inferInstance
    let F : (Fin N → E) × (D → C) → (Fin N → C) × (D → C) := fun y => (fun k => G (y.1 k), y.2)
    have hF : Measurable F := (measurable_pi_iff.2 fun k => hG.comp
      ((measurable_pi_apply k).comp measurable_fst)).prodMk measurable_snd
    have hA' : MeasurableSet (F ⁻¹' A) := hF hA
    have hB' : MeasurableSet (Prod.fst ⁻¹' B : Set ((Fin N → E) × (D → C))) := measurable_fst hB
    have e1 : P {ω | (V ω, R ω) ∈ A ∧ L ω ∈ B} = (P.map fun ω => (L ω, R ω)) (F ⁻¹' A ∩ Prod.fst ⁻¹' B) := by
      rw [Measure.map_apply (hL.prodMk hR) (hA'.inter hB')]; rfl
    have hFi : Measurable ((F ⁻¹' A).indicator fun y => piKer N Q (F y).1 B) :=
      (((piKer N Q).measurable_coe hB).comp (measurable_fst.comp hF)).indicator hA'
    have e2 : ∫⁻ ω in (fun ω => (V ω, R ω)) ⁻¹' A, piKer N Q (V ω) B ∂P =
        ∫⁻ y, (F ⁻¹' A).indicator (fun y => piKer N Q (F y).1 B) y ∂(P.map fun ω => (L ω, R ω)) := by
      rw [lintegral_map hFi (hL.prodMk hR),
        ← lintegral_indicator ((hV.prodMk hR) hA)]
      rfl
    show P {ω | (V ω, R ω) ∈ A ∧ L ω ∈ B} = ∫⁻ ω in (fun ω => (V ω, R ω)) ⁻¹' A, piKer N Q (V ω) B ∂P
    rw [e1, e2, hj, Measure.prod_apply_symm (hA'.inter hB'), lintegral_prod_symm _
      hFi.aemeasurable]
    refine lintegral_congr fun r => ?_
    set Ar : Set (Fin N → C) := {v | (v, r) ∈ A} with hAr
    have hArm : MeasurableSet Ar := (measurable_id.prodMk measurable_const) hA
    have e3 : (Measure.pi fun _ : Fin N => H) ((fun x => (x, r)) ⁻¹' (F ⁻¹' A ∩ Prod.fst ⁻¹' B)) =
        ((Measure.pi fun _ : Fin N => H).map fun x => ((fun k => G (x k) : Fin N → C), x)) (Ar ×ˢ B) := by
      rw [Measure.map_apply hGp (hArm.prod hB)]; rfl
    rw [e3, pi_disint hG Q hQ, Measure.compProd_apply_prod hArm hB, ← lintegral_indicator hArm]
    have hpg : (Measure.pi fun _ : Fin N => H.map G) = (Measure.pi fun _ : Fin N => H).map fun x k => G (x k) := by
      have : IsProbabilityMeasure (H.map G) := (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).2 inferInstance
      exact (Measure.pi_map_pi (μ := fun _ : Fin N => H) (f := fun _ => G) fun _ => hG.aemeasurable).symm
    have hGm : Measurable fun (x : Fin N → E) k => G (x k) :=
      measurable_pi_iff.2 fun k => hG.comp (measurable_pi_apply k)
    rw [hpg]
    exact lintegral_map (f := Ar.indicator fun a => piKer N Q a B) (((piKer N Q).measurable_coe hB).indicator hArm) hGm
  -- the readings are functions of `B`
  have hrep : ∀ k, ∃ s : S → C, Measurable s ∧ (∀ᵐ b ∂P.map B, t k b = s b) ∧ ∀ᵐ ω ∂P, G (X (l k) ω) = s (B ω) :=
    fun k => AeFactor.ae_factor hB (hG.comp (hX (l k))) (ht k)
  choose s hs hts hsX using hrep
  -- `B` is a function of the readings
  let join : (Fin N → C) × (D → C) → ι → C := fun z i => if h : i ∈ range l then z.1 h.choose else z.2 ⟨i, h⟩
  have hjoin : Measurable join := measurable_pi_iff.2 fun i => by
    by_cases h : i ∈ range l
    · simp only [join, h, dite_true]; exact (measurable_pi_apply _).comp measurable_fst
    · simp only [join, h, dite_false]; exact (measurable_pi_apply _).comp measurable_snd
  have hj2 : ∀ ω, join (V ω, R ω) = fun i => G (X i ω) := fun ω => funext fun i => by
    by_cases h : i ∈ range l
    · simp only [join, h, dite_true, V]; rw [h.choose_spec]
    · simp only [join, h, dite_false, R]
  have g2 : Given P B L fun b => piKer N Q fun k => s k b := by
    refine N73_1Fin.given_push g1 (hg.comp hjoin) (hBg.mono fun ω h => ?_)
      ((piKer N Q).measurable.comp (measurable_pi_iff.2 hs)) (fun _ => inferInstance) ?_
    · show B ω = g (join (V ω, R ω)); rw [hj2, h]
    · filter_upwards [hBg, ae_all_iff.2 hsX] with ω h1 h2
      show piKer N Q (fun k => s k (g (join (V ω, R ω)))) = piKer N Q (V ω)
      rw [hj2, ← h1]
      exact congrArg _ (funext fun k => (h2 k).symm)
  have hBp : IsProbabilityMeasure (P.map B) := (Measure.isProbabilityMeasure_map_iff hB.aemeasurable).2 inferInstance
  have g3 : Given P B L K := N29_8Plane.given_of_disint (hB.prodMk hL) hK
  have h5 := N22_1Fin.ae_map_of_ae' (p := fun b => K b = piKer N Q fun k => s k b) hB (N24_2Fin.stdAe_std P)
    (N24_2Fin.stdAe_std _)
    (N27_1Fin.given_unique g3 g2 (N24_2Fin.stdAe_std _))
  filter_upwards [h5, ae_all_iff.2 hts] with b h6 h7
  rw [h6, piKer_apply]
  exact congrArg Measure.pi (funext fun k => by rw [h7 k])

end IGBlueprint.Lib.N29_9Fin
