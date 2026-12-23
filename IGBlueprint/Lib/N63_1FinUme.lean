import IGBlueprint.Lib.N63_1FinStp
import IGBlueprint.Lib.N50_2FinSwt
import IGBlueprint.Lib.N47_2FinWalSid

/-!
# Node 63.1: the law of the closing field

`diag_iff`: an event of a pair, for the conditional law. `ae_um_event`: for a restart, a property which holds for almost every field of each word of
a shape holds for the word and the field of the restart. The property is measurable for the completion of each finite measure (`UM`).
`ae_sw_um`: at the swallowing time of a point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N4_6 InteractingSLE IGBlueprint.Lib.N2_3KK
open IGBlueprint.Lib.N47_2Fin.Wal (UM)

section
variable {Ω : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The conditional law and the diagonal.** -/
theorem diag_iff (hle : m ≤ mΩ) {T : Set (Ω × Ω)} (hT : @MeasurableSet (Ω × Ω) (m.prod mΩ) T) :
    (∀ᵐ ω ∂P, (ω, ω) ∈ T) ↔ ∀ᵐ a ∂P, ∀ᵐ b ∂condExpKernel P m a, (a, b) ∈ T := by
  have hd : @Measurable Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag := @Measurable.prodMk Ω mΩ Ω Ω m mΩ id id (measurable_id'' hle) (@measurable_id Ω mΩ)
  have h1 : (∀ᵐ ω ∂P, (ω, ω) ∈ T) ↔ ∀ᵐ x ∂(P.trim hle ⊗ₘ condExpKernel P m), x ∈ T := by
    rw [compProd_trim_condExpKernel]
    exact (@ae_map_iff Ω (Ω × Ω) mΩ (m.prod mΩ) P Function.diag (@Measurable.aemeasurable Ω (Ω × Ω) mΩ (m.prod mΩ) _ P hd) (fun x => x ∈ T) hT).symm
  refine h1.trans ((@Measure.ae_compProd_iff Ω Ω m mΩ (P.trim hle) (condExpKernel P m) _ _ (fun x => x ∈ T) hT).trans ?_)
  have hA := @Kernel.measurable_kernel_prodMk_left Ω Ω m mΩ (condExpKernel P m) _ _ hT.compl
  have hA' : MeasurableSet[m] {a | (condExpKernel P m a) (Prod.mk a ⁻¹' Tᶜ) = 0}ᶜ := (hA (measurableSet_singleton 0)).compl
  show (P.trim hle) {a | (condExpKernel P m a) (Prod.mk a ⁻¹' Tᶜ) = 0}ᶜ = 0 ↔ P {a | (condExpKernel P m a) (Prod.mk a ⁻¹' Tᶜ) = 0}ᶜ = 0
  rw [trim_measurableSet_eq hle hA']

/-- **An event which depends on the word**, for one restart. -/
theorem ae_um_event {k : ℝ} {nL nR : ℕ} (R : Restart k nL nR m P) {V : Type} [MeasurableSpace V] {f : Word → V} (hf : Measurable f)
    {G : Set Word} (hG : MeasurableSet G) {E : Set (V × HField)} (hE : UM E)
    (h : ∀ u ∈ G, u.left.length = nL → u.right.length = nR → u.ordered ∧ ∀ᵐ x ∂paired k u, (f u, x.2) ∈ E) :
    ∀ᵐ ω ∂P, ω ∈ R.F → R.u ω ∈ G → (f (R.u ω), (R.Y ω).2) ∈ E := by
  have hmY : Measurable fun ω => (R.Y ω).2 := measurable_snd.comp R.mY
  have hmu : Measurable R.u := R.mu.mono R.le le_rfl
  have hφ : Measurable fun ω => (f (R.u ω), (R.Y ω).2) := (hf.comp hmu).prodMk hmY
  set μ := P.map fun ω => (f (R.u ω), (R.Y ω).2) with hμ
  have hfin : IsFiniteMeasure μ := Measure.isFiniteMeasure_map P _
  obtain ⟨B, hB, hBm, hBe⟩ := (hE μ hfin).compl.exists_measurable_superset_ae_eq
  have hd : μ (B \ Eᶜ) = 0 := (ae_le_set.1 hBe.le)
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null hd
  have hψ : @Measurable (Ω × Ω) (V × HField) (m.prod mΩ) _ fun x => (f (R.u x.1), (R.Y x.2).2) :=
    ((hf.comp R.mu).comp (@measurable_fst Ω Ω m mΩ)).prodMk (hmY.comp (@measurable_snd Ω Ω m mΩ))
  have hF : @MeasurableSet (Ω × Ω) (m.prod mΩ) {x | x.1 ∈ R.F} := @measurable_fst Ω Ω m mΩ _ R.mF
  have hGm : @MeasurableSet (Ω × Ω) (m.prod mΩ) {x | R.u x.1 ∈ G} := @measurable_fst Ω Ω m mΩ _ (R.mu hG)
  -- the exceptional set does not matter
  have h1 : ∀ᵐ a ∂P, ∀ᵐ b ∂condExpKernel P m a, (f (R.u a), (R.Y b).2) ∉ N := by
    refine (diag_iff R.le (T := {x : Ω × Ω | (f (R.u x.1), (R.Y x.2).2) ∉ N}) (hψ hNm).compl).1 ?_
    exact ae_of_ae_map hφ.aemeasurable (measure_eq_zero_iff_ae_notMem.1 hN0)
  have h2 : ∀ᵐ a ∂P, ∀ᵐ b ∂condExpKernel P m a, a ∈ R.F → R.u a ∈ G → (f (R.u a), (R.Y b).2) ∉ B := by
    filter_upwards [h1, R.law] with a ha1 ha2
    by_cases hc : a ∈ R.F ∧ R.u a ∈ G
    · obtain ⟨ho, h3⟩ := h _ hc.2 (R.lenL a) (R.lenR a)
      rw [← ha2 hc.1 ho] at h3
      filter_upwards [ha1, ae_of_ae_map R.mY.aemeasurable h3] with b b1 b2 _ _ hb
      exact b1 (hN ⟨hb, fun h => h b2⟩)
    · exact Eventually.of_forall fun _ h4 h5 => absurd ⟨h4, h5⟩ hc
  have h3 := (diag_iff R.le (T := {x : Ω × Ω | x.1 ∈ R.F → R.u x.1 ∈ G → (f (R.u x.1), (R.Y x.2).2) ∉ B}) (by
    have e : {x : Ω × Ω | x.1 ∈ R.F → R.u x.1 ∈ G → (f (R.u x.1), (R.Y x.2).2) ∉ B} =
        {x | x.1 ∈ R.F}ᶜ ∪ ({x | R.u x.1 ∈ G}ᶜ ∪ ((fun x => (f (R.u x.1), (R.Y x.2).2)) ⁻¹' B)ᶜ) := by
      ext x; simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage]; tauto
    rw [e]
    exact hF.compl.union (hGm.compl.union (hψ hBm).compl))).2 h2
  filter_upwards [h3] with ω hω a1 a2
  by_contra hn
  exact hω a1 a2 (hB hn)
end

/-- **At the swallowing time.** -/
theorem ae_sw_um {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) {y : ℂ} (hy : y ∈ H) {V : Type} [MeasurableSpace V] {f : Word → V}
    (hf : Measurable f) {G : Set Word} (hG : MeasurableSet G) {E : Set (V × HField)} (hE : UM E)
    (h : ∀ u ∈ G, u.left.length = w.left.length → u.right.length = w.right.length → u.ordered ∧ ∀ᵐ x ∂paired k u, (f u, x.2) ∈ E) :
    ∀ᵐ p ∂coupled k w, ∀ t : ℝ≥0, N50_2Fin.swE y p.1 = t → p.1.reword w t ∈ G → (f (p.1.reword w t), p.1.active k p.2 t) ∈ E := by
  obtain ⟨π, hπ, hC, hSB, hπ', ι, hι, m, R, hred⟩ := N50_2Fin.sw_hyp hk hw hy
  have h' := ae_all_iff.2 fun i => ae_um_event (R i) hf hG hE h
  refine ae_coupled_of_canon hk hw hC ?_
  have hlift : ∀ᵐ z ∂Exist.Param12.liftμ.{0} π, ∀ t : ℝ≥0, N50_2Fin.swE y (canonPair w (z.1.down, z.2)).1 = t →
      (canonPair w (z.1.down, z.2)).1.reword w t ∈ G →
        (f ((canonPair w (z.1.down, z.2)).1.reword w t), (canonPair w (z.1.down, z.2)).1.active k (canonPair w (z.1.down, z.2)).2 t) ∈ E := by
    filter_upwards [h', hred] with z hz hrz t ht hg
    obtain ⟨i, hiF, hiu, hiY, -⟩ := hrz t ht
    have h1 := hz i hiF (by rw [hiu]; exact hg)
    rw [hiu, hiY] at h1
    exact h1
  rw [Exist.Param12.liftμ, Exist.Param12.measurableEmbedding_liftUp.ae_map_iff] at hlift
  filter_upwards [hlift] with z hz t ht
  exact hz t ht

end IGBlueprint.Lib.N63_1Fin
