import IGBlueprint.Lib.N72_8FinFrhAc
import IGBlueprint.Lib.N62_8Fin
import IGBlueprint.Lib.N43_4FinSlt
import IGBlueprint.Lib.N28_2FinJoint

/-!
# Node 72.8, `FrameHold`: the change of space

62.8 asks for a field with exactly the law of its boundary data. `hold_ac`: a law which is only absolutely continuous is enough, on any space, for a finite measure.

Let `μ` be the exact law. With the density `f` of the law of the field, the measure `P / f(g)` has the same null sets as `P`, and its field has a law `≤ μ` (`exists_small`). The rest
of `μ` is added on a second space, with an independent stage. On the sum the field has the law `μ`, and the stage is held (`held_iff` of `N72_8FinFrhAc`); so 62.8 applies.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Frh

open IGBlueprint IGBlueprint.Lib

/-- **A smaller field law with the same null sets.** -/
theorem exists_small {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} [IsFiniteMeasure P] {g : Ω → X} (hg : Measurable g)
    {μ : Measure X} [IsFiniteMeasure μ] (h : P.map g ≪ μ) : ∃ P' : Measure Ω, P ≪ P' ∧ P' ≪ P ∧ P'.map g ≤ μ := by
  set f := (P.map g).rnDeriv μ with hf
  have mf : Measurable f := Measure.measurable_rnDeriv _ _
  have e : μ.withDensity f = P.map g := Measure.withDensity_rnDeriv_eq _ _ h
  have h1 : ∀ᵐ x ∂P, f (g x) < ∞ := ae_of_ae_map hg.aemeasurable (h.ae_le (Measure.rnDeriv_lt_top _ _))
  refine ⟨P.withDensity fun x => (f (g x))⁻¹, ?_, withDensity_absolutelyContinuous _ _, Measure.le_iff.2 fun A hA => ?_⟩
  · exact withDensity_absolutelyContinuous' (mf.comp hg).inv.aemeasurable (h1.mono fun x hx => ENNReal.inv_ne_zero.2 hx.ne)
  · rw [Measure.map_apply hg hA, withDensity_apply _ (hg hA), ← setLIntegral_map (f := fun y => (f y)⁻¹) hA mf.inv hg, ← e,
      show ∫⁻ y in A, (f y)⁻¹ ∂μ.withDensity f = ∫⁻ y in A, f⁻¹ y ∂μ.withDensity f from rfl, setLIntegral_withDensity_eq_setLIntegral_mul _ mf mf.inv hA]
    calc ∫⁻ a in A, (f * f⁻¹) a ∂μ ≤ ∫⁻ _ in A, 1 ∂μ := lintegral_mono fun a => ENNReal.mul_inv_le_one _
      _ = μ A := by rw [setLIntegral_const, one_mul]

variable {k : ℝ}

/-- The word without marks. -/
def nul : Word := ⟨[], []⟩

theorem nul_ready : nul.ready := by
  refine N42_1Fin.ready_iff.2 ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, fun s => ?_⟩
  have h : nul.cum s 0 = 0 := by
    cases s <;> exact Finset.sum_eq_zero fun i _ => (Fin.elim0 (show Fin 0 from i))
  rw [h]; norm_num

/-- The independent stage of the second space. -/
def aux (k : ℝ) (y : HField × HField) : HeldStage := ⟨nul, 0, y.2, sampleStage (k, nul, y.2)⟩

/-- The law of the word of the second space. -/
def at0 (ν : Measure HField) : Measure Bas := ν univ • Measure.dirac ((nul, 0) : Bas)

instance (ν : Measure HField) [IsFiniteMeasure ν] : IsFiniteMeasure (at0 ν) := ⟨by
  rw [at0, Measure.smul_apply, measure_univ (μ := Measure.dirac ((nul, 0) : Bas)), smul_eq_mul, mul_one]; exact measure_lt_top _ _⟩

theorem aux_hld (ν : Measure HField) [IsFiniteMeasure ν] : Hld k (ν.prod (nul.field k)) (aux k) (at0 ν) := by
  have hp : IsProbabilityMeasure (nul.field k) := N7_1F.isProb_word k nul
  let T : HField → Bas × (Stage × HField) := fun g => ((nul, 0), (sampleStage (k, nul, g), g))
  have hT : Measurable T := measurable_const.prodMk (meas_smp k nul)
  have h1 : (fun y => dat (aux k y)) = T ∘ Prod.snd := rfl
  refine ⟨h1 ▸ (hT.comp measurable_snd).aemeasurable, ae_of_all _ fun _ => nul_ready, ?_⟩
  rw [h1, ← Measure.map_map hT measurable_snd, Measure.map_snd_prod, Measure.map_smul _ hT.aemeasurable]
  refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
  rw [Measure.compProd_apply hN, at0, lintegral_smul_measure, lintegral_dirac' _ (Kernel.measurable_kernel_prodMk_left hN)] at h0
  rw [Measure.smul_apply, Measure.map_apply hT hN]
  have h2 : stg k (nul, 0) (Prod.mk (nul, 0) ⁻¹' N) = nul.field k (T ⁻¹' N) := Measure.map_apply (meas_smp k nul) (measurable_prodMk_left hN)
  rw [← h2]; exact h0

variable {Ω : Type} [MeasurableSpace Ω]

theorem emb_l {Ω' : Type} [MeasurableSpace Ω'] : MeasurableEmbedding (Sum.inl : Ω → Ω ⊕ Ω') :=
  ⟨Sum.inl_injective, measurable_inl, fun {_} h => measurableSet_inl_image.2 h⟩
theorem emb_r {Ω' : Type} [MeasurableSpace Ω'] : MeasurableEmbedding (Sum.inr : Ω' → Ω ⊕ Ω') :=
  ⟨Sum.inr_injective, measurable_inr, fun {_} h => measurableSet_inr_image.2 h⟩

/-- **Held stages on a sum of two spaces.** -/
theorem Hld.sum {Ω' : Type} [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'} {Y : Ω → HeldStage} {Z : Ω' → HeldStage} {β γ : Measure Bas}
    [IsFiniteMeasure β] [IsFiniteMeasure γ] (h : Hld k P Y β) (h' : Hld k Q Z γ) :
    Hld k (P.map Sum.inl + Q.map Sum.inr) (Sum.elim Y Z) (β + γ) := by
  have a1 : AEMeasurable (fun x => dat (Sum.elim Y Z x)) (P.map Sum.inl) := emb_l.aemeasurable_map_iff.2 h.meas
  have a2 : AEMeasurable (fun x => dat (Sum.elim Y Z x)) (Q.map Sum.inr) := emb_r.aemeasurable_map_iff.2 h'.meas
  refine ⟨a1.add_measure a2, ?_, ?_⟩
  · rw [ae_add_measure_iff]
    exact ⟨emb_l.ae_map_iff.2 h.ready, emb_r.ae_map_iff.2 h'.ready⟩
  · rw [AEMeasurable.map_add₀ a1 a2, Measure.compProd_add_left, AEMeasurable.map_map_of_aemeasurable a1 measurable_inl.aemeasurable,
      AEMeasurable.map_map_of_aemeasurable a2 measurable_inr.aemeasurable]
    exact Measure.AbsolutelyContinuous.add h.ac h'.ac

/-- The conclusion of 62.8 for the listed rays of the field `g`, with a list `θ` of angles, and the stage `A`. -/
def Cont (k : ℝ) (b : Steps) (z : ℕ → ℂ) {ι : Type} (θ : ι → ℝ) (g : HField) (A : HeldStage) : Prop :=
  let ray := fun (m : ι) (i : ℕ) => Passage.ray hWin (z i) (halfRay k (θ m) b (z i) g) k (θ m)
  ∀ (i j : ℕ) (m n : ι) (R : Receiver) (q : ℝ), -2 < q → R.meets (ray m i) A.w q → R.transports k (θ n) g A →
    ∀ t ∈ Ioo (0 : ℝ) 1, A.X.path.run t ∈ realPt '' R.base → ∀ v ∈ (ray n j).I, (ray n j).localArc v →
      R.F (A.X.path.run t) = pt ((ray n j).pos v) → R.continues A.X.path (ray n j) t v

/-- The listed rays of a field with the exact law. -/
theorem same_back (hk : flowing k) {b : Steps} (hb : b.valid) {z : ℕ → ℂ} (hz : denseList hWin z) {ι : Type} [Countable ι] (θ : ι → ℝ) {P : Measure Ω} {g : Ω → HField} (hg : Measurable g)
    (hl : P.map g = b.law) : SameField (.proper hWin b.mean) k P (fun i : ℕ × ι => z i.1) (fun i => θ i.2) g fun x i => halfRay k (θ i.2) b (z i.1) (g x) := by
  obtain ⟨-, h1, h2, h3, -⟩ := N43_4Fin.same_field (θ := 0) hk hb hz
  have hP : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).1 (by rw [hl]; exact h2)
  refine ⟨hk, h1, hP, ?_, fun i => ?_⟩
  · exact N28_2Fin.hasLawOn_comp (F := fun h : HField => h) (X := g) hg hl h3
  · have h4 := (N43_4Fin.same_field (θ := θ i.2) hk hb hz).2.2.2.2 i.1
    exact N28_2Fin.raySample_comp (b := .proper hWin b.mean) (h := fun h : HField => h) (γ := fun h => halfRay k (θ i.2) b (z i.1) h) (X := g) hg hl h4

/-- 62.8 on a space whose field has the exact law. -/
theorem hold_exact (hk : flowing k) {b : Steps} (hb : b.valid) {z : ℕ → ℂ} (hz : denseList hWin z) {ι : Type} [Countable ι] (θ : ι → ℝ) {P : Measure Ω} {g : Ω → HField} (hg : Measurable g)
    (hl : P.map g = b.law) {Y : Ω → HeldStage} (hY : heldLaw k P Y) : ∀ᵐ x ∂P, Cont k b z θ (g x) (Y x) := by
  have h4 := N62_8Fin.n62_8 (.proper hWin b.mean) k P (fun i : ℕ × ι => z i.1) (fun i => θ i.2) g (fun x i => halfRay k (θ i.2) b (z i.1) (g x)) Y
    (same_back hk hb hz θ hg hl) hY
  refine h4.mono fun x hx => ?_
  intro i j m n R q hq hm ht t ht1 hr v hv hl he
  exact (hx (i, m) (j, n) R q hq hm ht t ht1 hr).2 v hv hl he

/-- **62.8 for a field with an absolutely continuous law**, on any space. -/
theorem hold_ac (hk : flowing k) {b : Steps} (hb : b.valid) {z : ℕ → ℂ} (hz : denseList hWin z) {ι : Type} [Countable ι] (θ : ι → ℝ) {P : Measure Ω} [IsFiniteMeasure P] {g : Ω → HField}
    (hg : AEMeasurable g P) (hl : P.map g ≪ b.law) {Y : Ω → HeldStage} (hY : heldLaw k P Y) : ∀ᵐ x ∂P, Cont k b z θ (g x) (Y x) := by
  have hμ : IsProbabilityMeasure b.law := (N43_4Fin.same_field (θ := 0) hk hb hz).2.2.1
  have hw : IsProbabilityMeasure (nul.field k) := N7_1F.isProb_word k nul
  have m1 := hg.measurable_mk
  obtain ⟨P', a1, a2, a3⟩ := exists_small m1 (Measure.map_congr hg.ae_eq_mk ▸ hl)
  have hP' : IsFiniteMeasure P' := ⟨by
    have h1 := a3 univ
    rw [Measure.map_apply m1 MeasurableSet.univ, preimage_univ] at h1
    exact h1.trans_lt (measure_lt_top _ _)⟩
  have hP'g : IsFiniteMeasure (P'.map (hg.mk g)) := Measure.isFiniteMeasure_map _ _
  set ν := b.law - P'.map (hg.mk g) with hν
  have hν' : IsFiniteMeasure ν := inferInstance
  have hB : IsFiniteMeasure (P'.map fun x => bas (Y x)) := Measure.isFiniteMeasure_map _ _
  have hH := (Hld.of_held hk (held_ac hk a2 hY)).sum (aux_hld (k := k) ν)
  have hheld := hH.held hk
  have mG : Measurable (Sum.elim (hg.mk g) (Prod.fst : HField × HField → HField)) := m1.sumElim measurable_fst
  have hlaw : (P'.map Sum.inl + (ν.prod (nul.field k)).map Sum.inr).map (Sum.elim (hg.mk g) (Prod.fst : HField × HField → HField)) = b.law := by
    rw [Measure.map_add _ _ mG, Measure.map_map mG measurable_inl, Measure.map_map mG measurable_inr]
    show P'.map (hg.mk g) + (ν.prod (nul.field k)).map Prod.fst = b.law
    rw [Measure.map_fst_prod, measure_univ, one_smul, add_comm]
    exact Measure.sub_add_cancel_of_le a3
  have h2 := hold_exact hk hb hz θ mG hlaw hheld
  rw [ae_add_measure_iff] at h2
  have h3 := a1.ae_le (ae_of_ae_map measurable_inl.aemeasurable h2.1)
  filter_upwards [h3, hg.ae_eq_mk] with x b1 b2
  rw [b2]; exact b1

end IGBlueprint.Lib.N72_8Fin.Frh
