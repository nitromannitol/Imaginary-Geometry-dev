import IGBlueprint.Lib.N78_MufRed
import IGBlueprint.Lib.N78_MufDrw

/-!
# One conditional law from countably many finer ones

`glue`: `M` is cut into countably many events `E n`. On `E n` the variable `C` is drawn by a kernel `Q n` from `W` and a finer variable `V n`, and the drawn law
has a property `Good (W ω)`. If the property goes over to means, then `C` has a conditional law given `W` alone, with the property.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Muf

/-- A conditional law depends on the joint law only. -/
theorem given_transfer {Ω Ω' X Y : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X] [MeasurableSpace Y] {M : Measure Ω} {N : Measure Ω'}
    {F : Ω → X} {G : Ω → Y} {F' : Ω' → X} {G' : Ω' → Y} {K : X → Measure Y} (h : Given M F G K) (hF' : AEMeasurable F' N) (hG' : AEMeasurable G' N)
    (e : N.map (fun ω => (F' ω, G' ω)) = M.map fun ω => (F ω, G ω)) : Given N F' G' K := by
  have hF := h.1
  have hG := h.2.1
  have e1 : N.map F' = M.map F := by
    have a : (N.map fun ω => (F' ω, G' ω)).map Prod.fst = N.map F' := AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hF'.prodMk hG')
    have b : (M.map fun ω => (F ω, G ω)).map Prod.fst = M.map F := AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hF.prodMk hG)
    rw [← a, ← b, e]
  refine ⟨hF', hG', e1 ▸ h.2.2.1, e1 ▸ h.2.2.2.1, fun A B hA hB => ?_⟩
  have hKB : AEMeasurable (fun a => K a B) (M.map F) := (Measure.measurable_coe hB).comp_aemeasurable h.2.2.1
  have a1 : ∫⁻ ω in F ⁻¹' A, K (F ω) B ∂M = ∫⁻ a in A, K a B ∂M.map F := by
    rw [Measure.restrict_map_of_aemeasurable hF hA, lintegral_map' _ hF.restrict]
    rw [← Measure.restrict_map_of_aemeasurable hF hA]; exact hKB.restrict
  have a2 : ∫⁻ ω in F' ⁻¹' A, K (F' ω) B ∂N = ∫⁻ a in A, K a B ∂M.map F := by
    rw [← e1, Measure.restrict_map_of_aemeasurable hF' hA, lintegral_map' _ hF'.restrict]
    rw [← Measure.restrict_map_of_aemeasurable hF' hA, e1]; exact hKB.restrict
  rw [a2, ← a1, ← h.2.2.2.2 A B hA hB]
  have b1 := Measure.map_apply_of_aemeasurable (hF'.prodMk hG') (hA.prod hB)
  have b2 := Measure.map_apply_of_aemeasurable (hF.prodMk hG) (hA.prod hB)
  rw [e, b2] at b1
  exact b1.symm

variable {Ω Z U B : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] [MeasurableSpace U] [StandardBorelSpace U]
  [Nonempty U] [MeasurableSpace B]

/-- One kernel: `v` finer than `w`. -/
theorem coarse {M : Measure Ω} [IsFiniteMeasure M] {W : Ω → Z} (hW : AEMeasurable W M) {C : Ω → B} (hC : AEMeasurable C M) {V : Ω → U}
    (hV : AEMeasurable V M) (Q : Kernel (Z × U) B) [IsMarkovKernel Q]
    (h : ∀ Φ : Z × B → ℝ≥0∞, Measurable Φ → ∫⁻ ω, Φ (W ω, C ω) ∂M = ∫⁻ ω, ∫⁻ b, Φ (W ω, b) ∂Q (W ω, V ω) ∂M) {Good : Z → Measure B → Prop}
    (hG : ∀ᵐ ω ∂M, Good (W ω) (Q (W ω, V ω)))
    (mean : ∀ᵐ w ∂M.map W, ∀ (L : Measure U) [IsProbabilityMeasure L] (K : Kernel U B) [IsMarkovKernel K], (∀ᵐ v ∂L, Good w (K v)) → Good w (L.bind K)) :
    ∃ K : Z → Measure B, Given M W C K ∧ ∀ᵐ w ∂M.map W, Good w (K w) := by
  set Λ := condDistrib V W M with hΛ
  have hWV : AEMeasurable (fun ω => (W ω, V ω)) M := hW.prodMk hV
  have hd : (M.map W) ⊗ₘ Λ = M.map fun ω => (W ω, V ω) := compProd_map_condDistrib hW hV
  set K : Kernel Z B := (Λ ⊗ₖ Q).snd with hK
  have hKe : ∀ w, K w = (Λ w).bind (Q.comap (Prod.mk w) measurable_prodMk_left) := fun w => by
    refine Measure.ext fun s hs => ?_
    rw [hK, Kernel.snd_apply' _ _ hs, Kernel.compProd_apply (measurable_snd hs), Measure.bind_apply hs (Kernel.measurable _).aemeasurable]
    rfl
  refine ⟨K, ⟨hW, hC, K.measurable.aemeasurable, ae_of_all _ fun w => inferInstance, fun S T hS hT => ?_⟩, ?_⟩
  · have hin : Measurable fun z : Z × U => (S ×ˢ (univ : Set U)).indicator (fun z => Q z T) z := (Q.measurable_coe hT).indicator (hS.prod MeasurableSet.univ)
    have h1 := h ((S ×ˢ T).indicator 1) (measurable_one.indicator (hS.prod hT))
    have h2 : ∫⁻ ω, (S ×ˢ T).indicator 1 (W ω, C ω) ∂M = M {ω | W ω ∈ S ∧ C ω ∈ T} := by
      have hn : NullMeasurableSet {ω | W ω ∈ S ∧ C ω ∈ T} M := (hW.nullMeasurableSet_preimage hS).inter (hC.nullMeasurableSet_preimage hT)
      rw [← lintegral_indicator_one₀ hn]
      rfl
    have h3 : ∀ ω, ∫⁻ b, (S ×ˢ T).indicator (1 : Z × B → ℝ≥0∞) (W ω, b) ∂Q (W ω, V ω) = (S ×ˢ (univ : Set U)).indicator (fun z => Q z T) (W ω, V ω) := fun ω => by
      by_cases hω : W ω ∈ S
      · rw [indicator_of_mem (show (W ω, V ω) ∈ S ×ˢ (univ : Set U) from ⟨hω, mem_univ _⟩), ← lintegral_indicator_one hT]
        refine lintegral_congr fun b => ?_
        by_cases hb : b ∈ T
        · rw [indicator_of_mem hb, indicator_of_mem (show (W ω, b) ∈ S ×ˢ T from ⟨hω, hb⟩)]; rfl
        · rw [indicator_of_notMem hb, indicator_of_notMem fun h => hb h.2]
      · rw [indicator_of_notMem fun h => hω h.1]
        exact (lintegral_congr fun b => indicator_of_notMem (fun h => hω h.1) _).trans lintegral_zero
    rw [h2] at h1
    rw [h1, lintegral_congr h3, ← lintegral_map' (f := fun z => (S ×ˢ (univ : Set U)).indicator (fun z => Q z T) z) hin.aemeasurable hWV, ← hd,
      Measure.lintegral_compProd hin, ← lintegral_indicator₀ (hW.nullMeasurableSet_preimage hS)]
    have h4 : ∀ w, ∫⁻ v, (S ×ˢ (univ : Set U)).indicator (fun z => Q z T) (w, v) ∂Λ w = S.indicator (fun w => K w T) w := fun w => by
      by_cases hw : w ∈ S
      · rw [indicator_of_mem hw, hK, Kernel.snd_apply' _ _ hT, Kernel.compProd_apply (measurable_snd hT)]
        exact lintegral_congr fun v => indicator_of_mem (show (w, v) ∈ S ×ˢ (univ : Set U) from ⟨hw, mem_univ _⟩) _
      · rw [indicator_of_notMem hw]
        exact (lintegral_congr fun v => indicator_of_notMem (fun h => hw h.1) _).trans lintegral_zero
    rw [lintegral_congr h4, lintegral_map' ((K.measurable_coe hT).indicator hS).aemeasurable hW]
    rfl
  · have a := E3.ae_map_code M (fun ω => (W ω, V ω)) hWV id measurable_id (fun z : Z × U => Good z.1 (Q z)) hG
    rw [← hd] at a
    filter_upwards [Measure.ae_ae_of_ae_compProd a, mean] with w h1 h2
    rw [hKe w]
    exact h2 _ _ h1

/-- **Gluing.** -/
theorem glue {M : Measure Ω} [IsFiniteMeasure M] {W : Ω → Z} (hW : AEMeasurable W M) {C : Ω → B} (hC : AEMeasurable C M) {E : ℕ → Set Ω}
    (hE : ∀ n, NullMeasurableSet (E n) M) (hd : Pairwise (Function.onFun Disjoint E)) (hc : M.restrict (⋃ n, E n) = M) {V : ℕ → Ω → U}
    (hV : ∀ n, AEMeasurable (V n) (M.restrict (E n))) (Q : ℕ → Kernel (Z × U) B) [∀ n, IsMarkovKernel (Q n)]
    (h : ∀ n, ∀ Φ : Z × B → ℝ≥0∞, Measurable Φ → ∫⁻ ω in E n, Φ (W ω, C ω) ∂M = ∫⁻ ω in E n, ∫⁻ b, Φ (W ω, b) ∂Q n (W ω, V n ω) ∂M)
    {Good : Z → Measure B → Prop} (hG : ∀ n, ∀ᵐ ω ∂M.restrict (E n), Good (W ω) (Q n (W ω, V n ω)))
    (mean : ∀ᵐ w ∂M.map W, ∀ (L : Measure (ℕ × U)) [IsProbabilityMeasure L] (K : Kernel (ℕ × U) B) [IsMarkovKernel K],
      (∀ᵐ v ∂L, Good w (K v)) → Good w (L.bind K)) :
    ∃ K : Z → Measure B, Given M W C K ∧ ∀ᵐ w ∂M.map W, Good w (K w) := by
  classical
  set N : Ω → ℕ := fun ω => if h : ∃ n, ω ∈ E n then h.choose else 0 with hN
  have hNe : ∀ n, ∀ ω ∈ E n, N ω = n := fun n ω hω => by
    have hex : ∃ n, ω ∈ E n := ⟨n, hω⟩
    have h1 : N ω = hex.choose := dite_eq_left hex
    rw [h1]
    by_contra hne
    exact disjoint_left.1 (hd hne) hex.choose_spec hω
  set V' : Ω → ℕ × U := fun ω => (N ω, V (N ω) ω) with hV'
  have hVe : ∀ n, ∀ ω ∈ E n, V' ω = (n, V n ω) := fun n ω hω => by
    show (N ω, V (N ω) ω) = _
    rw [hNe n ω hω]
  have hae : ∀ n, ∀ᵐ ω ∂M.restrict (E n), ω ∈ E n := fun n => ae_restrict_mem₀ (hE n)
  have hVm : AEMeasurable V' M := by
    rw [← hc]
    refine aemeasurable_iUnion_iff.2 fun n => ?_
    exact (aemeasurable_const.prodMk (hV n)).congr ((hae n).mono fun ω hω => (hVe n ω hω).symm)
  have hQm : Measurable fun z : Z × (ℕ × U) => Q z.2.1 (z.1, z.2.2) := by
    have h1 : Measurable fun y : (Z × U) × ℕ => Q y.2 y.1 := measurable_from_prod_countable_left fun n => (Q n).measurable
    exact h1.comp ((measurable_fst.prodMk measurable_snd.snd).prodMk measurable_snd.fst)
  let Q' : Kernel (Z × (ℕ × U)) B := ⟨fun z => Q z.2.1 (z.1, z.2.2), hQm⟩
  have : IsMarkovKernel Q' := ⟨fun z => inferInstanceAs (IsProbabilityMeasure (Q z.2.1 (z.1, z.2.2)))⟩
  have hsum : ∀ f : Ω → ℝ≥0∞, ∫⁻ ω, f ω ∂M = ∑' n, ∫⁻ ω in E n, f ω ∂M := fun f => by
    rw [← lintegral_iUnion₀ hE (fun i j hij => (hd hij).aedisjoint) f, hc]
  refine coarse hW hC hVm Q' (fun Φ hΦ => ?_) ?_ mean
  · rw [hsum, hsum]
    refine tsum_congr fun n => (h n Φ hΦ).trans (lintegral_congr_ae ((hae n).mono fun ω hω => ?_))
    show _ = ∫⁻ b, Φ (W ω, b) ∂Q (V' ω).1 (W ω, (V' ω).2)
    rw [hVe n ω hω]
  · rw [← hc]
    refine (ae_restrict_iUnion_iff _ _).2 fun n => ?_
    filter_upwards [hae n, hG n] with ω h1 h2
    show Good (W ω) (Q (V' ω).1 (W ω, (V' ω).2))
    rw [hVe n ω h1]
    exact h2

end IGBlueprint.Lib.N78_Muf
