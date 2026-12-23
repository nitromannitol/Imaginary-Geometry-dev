import IGBlueprint.Lib.N79_1FedPsdMea
import IGBlueprint.Lib.N79_1FedCon

/-!
# `LateDoor` of node 79.1: one statement for each wall

`Wallwise.congr`: the wall and the sets may be changed on a null set. `wallwise_of_fibre`: the wall is read from the code of the past; for each past and each fixed value `k`
the statement holds for almost every restarted pair. Then it holds almost surely given the wall.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedPsd

variable {Ω X : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace X]

/-- An almost sure property holds almost surely given `K`. -/
theorem cond_ae {P : Measure Ω} [IsFiniteMeasure P] {K : Ω → X} (hK : AEMeasurable K P) {Q : Ω → Prop} (h : ∀ᵐ ω ∂P, Q ω) :
    ∀ᵐ k ∂P.map K, ∀ᵐ ω ∂condDistrib id K P k, Q ω := by
  refine Measure.ae_ae_of_ae_compProd (p := fun q : X × Ω => Q q.2) ?_
  rw [compProd_map_condDistrib hK aemeasurable_id]
  have h6 : (P.map fun ω => (K ω, id ω)).map Prod.snd = P := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (hK.prodMk aemeasurable_id)]; exact Measure.map_id
  exact ae_of_ae_map measurable_snd.aemeasurable (by rw [h6]; exact h)

/-- **Change on a null set.** -/
theorem Wallwise.congr {P : Measure Ω} [IsFiniteMeasure P] {K K' : Ω → X} {S T : X → Ω → Prop} (h : Wallwise P K S) (hK : K' =ᵐ[P] K)
    (hS : ∀ᵐ ω ∂P, ∀ k, S k ω → T k ω) : Wallwise P K' T := by
  have hm : AEMeasurable K' P := h.1.congr hK.symm
  have e1 : P.map K' = P.map K := Measure.map_congr hK
  have e2 : ∀ᵐ k ∂P.map K', condDistrib id K' P k = condDistrib id K P k := by
    refine condDistrib_ae_eq_of_measure_eq_compProd hm aemeasurable_id ?_
    rw [e1, compProd_map_condDistrib h.1 aemeasurable_id]
    exact Measure.map_congr (hK.mono fun ω hω => by show (K' ω, id ω) = (K ω, id ω); rw [hω])
  refine ⟨hm, ?_⟩
  have h2 := h.2
  rw [← e1] at h2
  filter_upwards [h2, e2, cond_ae hm hS] with k k1 k2 k3
  rw [k2] at k3 ⊢
  filter_upwards [k1, k3] with ω w1 w2 using w2 k w1

open IGBlueprint IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N21_2Fin IGBlueprint.Lib.N24_2Fin IGBlueprint.Lib.N25_6 IGBlueprint.Lib.N79_1Fed

variable {q b C : ℝ} {L : CircleWord → Measure DiskPair} {a : CircleWord}

/-- **From the fibres of the past to the wall.** -/
theorem wallwise_of_fibre (hL : DiskKernels q b C L) (ha : a.ordered) [IsProbabilityMeasure (L a)] {K₀ : Kernel CircleWord DiskPair}
    [IsMarkovKernel K₀] (hK : ∀ a : CircleWord, a.ordered → K₀ a = L a)
    (hg : ∀ᵐ x ∂L a, Gp q (b/Real.sqrt q) a x.1) (hc : ∀ a : CircleWord, a.ordered → ∀ᵐ x ∂L a, x.1 ∈ N21_3.Cset) (s : ℝ≥0)
    {W : DiskPair → X} {g : RadialCode → X} (hgm : Measurable g) (hW : ∀ᵐ y ∂L a, W y = g (cod s y.1)) (hX : MeasurableSet {z : X × X | z.1 = z.2})
    {S T : X → Cod → Prop} (hS : ∀ k (μ : Measure Cod) [IsFiniteMeasure μ], NullMeasurableSet {z | S k z} μ) (hST : ∀ᵐ z ∂(L a).map pc, ∀ k, S k z ↔ T k z)
    {Q : DiskPair → Prop} (hQ : ∀ᵐ y ∂L a, Q y)
    (h : ∀ r₀, Gp q (b/Real.sqrt q) a r₀ → ∀ k, ∀ᵐ x ∂L (r₀.atCut a s), ∀ y : DiskPair, Gp q (b/Real.sqrt q) a y.1 → Q y → cod s y.1 = cod s r₀ →
      Rm (a.strength q) (chi q) b s y = x → T k (pc y)) [IsFiniteMeasure ((L a).map pc)] : Wallwise ((L a).map pc) (fun z => W (pd z)) T := by
  set R := Rm (a.strength q) (chi q) b s with hR
  have hRm : Measurable R := measurable_Rm _ _ _ _
  set P := (L a).map pc with hP
  set F : Cod → RadialCode := fun z => cod s (pd z).1 with hF
  have hFm : Measurable F := (measurable_cod1 s).comp measurable_pd
  set G : Cod → Cod := fun z => pc (R (pd z)) with hG
  have hGm : Measurable G := measurable_pc.comp (hRm.comp measurable_pd)
  have hcs : ∀ᵐ y ∂L a, pd (pc y) = y := hg.mono fun y hy => pd_pc hy.cset
  have hPQ : ∀ᵐ z ∂P, Gp q (b/Real.sqrt q) a (pd z).1 ∧ Q (pd z) := ae_code (hg.mono fun x hx => hx.cset) (hg.and hQ)
  have hPp : ∀ᵐ z ∂P, pc (pd z) = z :=
    (ae_map_iff measurable_pc.aemeasurable (measurableSet_eq_fun (measurable_pc.comp measurable_pd) measurable_id)).2 (hcs.mono fun y hy => by
      show pc (pd (pc y)) = pc y; rw [hy])
  refine Wallwise.congr (K := fun z => g (F z)) (S := S) ?_ (ae_code (hg.mono fun x hx => hx.cset) hW) (hST.mono fun z hz k hk => (hz k).1 hk)
  refine Wallwise.of_fine hFm hgm hS ?_ hX
  set κ := condDistrib id F P with hκ
  -- the law of the restarted pair given the past
  set K' : Kernel RadialCode Cod := (K₀.comap (wd a s) (measurable_wd a s)).map pc with hK'
  have : IsMarkovKernel K' := Kernel.IsMarkovKernel.map _ measurable_pc
  have : IsMarkovKernel (κ.map G) := Kernel.IsMarkovKernel.map _ hGm
  have h2 : GivenL (L a) (fun x : DiskPair => cod s x.1) (fun x => pc (R x)) K' :=
    (givenL_disk hL ha hK hg s).output (T := fun x : RadialCode × DiskPair => pc x.2)
      (measurable_pc.comp measurable_snd) (ae_of_all _ fun x => (Kernel.map_apply _ measurable_pc _).symm)
  have e0 : P.map F = (L a).map fun x => cod s x.1 := by
    rw [hP, Measure.map_map hFm measurable_pc]
    exact Measure.map_congr (hcs.mono fun y hy => by show cod s (pd (pc y)).1 = _; rw [hy])
  have h3 : ∀ᵐ z ∂P.map F, (κ.map G) z = K' z := by
    refine Kernel.ae_eq_of_compProd_eq ?_
    rw [e0, ← h2.map_eq, ← e0, Measure.compProd_map hGm, compProd_map_condDistrib hFm.aemeasurable aemeasurable_id,
      Measure.map_map (by fun_prop) (hFm.prodMk measurable_id), hP, Measure.map_map (by fun_prop) measurable_pc]
    exact Measure.map_congr (hcs.mono fun y hy => by show (cod s (pd (pc y)).1, pc (R (pd (pc y)))) = _; rw [hy])
  have h4 : ∀ᵐ z ∂P.map F, ∀ᵐ ω ∂κ z, F ω = z := by
    refine Measure.ae_ae_of_ae_compProd (p := fun q : RadialCode × Cod => F q.2 = q.1) ?_
    rw [compProd_map_condDistrib hFm.aemeasurable aemeasurable_id]
    exact (ae_map_iff (hFm.prodMk measurable_id).aemeasurable (measurableSet_eq_fun (hFm.comp measurable_snd) measurable_fst)).2 (.of_forall fun ω => rfl)
  filter_upwards [h3, cond_ae hFm.aemeasurable (hPQ.and (hPp.and hST)), h4] with z e a1 a2
  obtain ⟨z₀, ⟨⟨b1, -⟩, -, -⟩, b2⟩ := (a1.and a2).exists
  have e1 : wd a s z = (pd z₀).1.atCut a s := by rw [← show cod s (pd z₀).1 = z from b2]; exact wd_cod b1.cset b1.life a s
  have ho : ((pd z₀).1.atCut a s).ordered := b1.atCut_ordered s
  have h5 := ae_code (hc _ ho) (h (pd z₀).1 b1 (g z))
  rw [Kernel.map_apply _ hGm, hK', Kernel.map_apply _ measurable_pc, Kernel.comap_apply, e1, hK _ ho] at e
  rw [← e] at h5
  filter_upwards [ae_of_ae_map hGm.aemeasurable h5, a1, a2] with ω c1 ⟨⟨c2, c3⟩, c4, c5⟩ c6
  have h7 := c1 (pd ω) c2 c3 ((show cod s (pd ω).1 = z from c6).trans (show cod s (pd z₀).1 = z from b2).symm)
    (pd_pc (Rm_cset _ _ _ _ _)).symm
  rw [c4] at h7
  exact (c5 _).2 h7

end IGBlueprint.Lib.N79_1FedPsd
