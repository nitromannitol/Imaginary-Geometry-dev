import IGBlueprint.Lib.N24_2FinRestB
import IGBlueprint.Lib.N25_6FiberEvents

/-!
# `follows_edge` of node 79.1: conditioning at a fixed time

`fibre_ae`: an event of the pair (radial path, field) holds almost surely, if for each past up to the time `s` it holds for almost every
restarted pair, sampled from the disk kernel at the word of the time `s`. Only the event itself has to be measurable; the statement in
the fibre need not be.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N21_2Fin IGBlueprint.Lib.N24_2Fin IGBlueprint.Lib.N25_6

variable {q b C : ℝ} {L : CircleWord → Measure DiskPair} {a : CircleWord}

/-- An almost sure property of pairs, read on the codes. -/
theorem ae_code {μ : Measure DiskPair} (hc : ∀ᵐ x ∂μ, x.1 ∈ N21_3.Cset) {Q : DiskPair → Prop} (h : ∀ᵐ x ∂μ, Q x) :
    ∀ᵐ c ∂μ.map pc, Q (pd c) := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have h1 : ∀ᵐ c ∂μ.map pc, pd c ∉ N := by
    refine (ae_map_iff measurable_pc.aemeasurable (measurable_pd hNm).compl).2 ?_
    filter_upwards [hc, (measure_eq_zero_iff_ae_notMem.1 hN0)] with x h2 h3
    show pd (pc x) ∉ N
    rwa [pd_pc h2]
  exact h1.mono fun c h2 => by_contra fun h3 => h2 (hN h3)

/-- **An event holds, if it holds in almost every fibre at the time `s`.** -/
theorem fibre_ae (hL : DiskKernels q b C L) (ha : a.ordered) [IsProbabilityMeasure (L a)] {K₀ : Kernel CircleWord DiskPair}
    [IsMarkovKernel K₀] (hK : ∀ a : CircleWord, a.ordered → K₀ a = L a)
    (hg : ∀ᵐ x ∂L a, Gp q (b/Real.sqrt q) a x.1) (hc : ∀ a : CircleWord, a.ordered → ∀ᵐ x ∂L a, x.1 ∈ N21_3.Cset) (s : ℝ≥0)
    {S : Set DiskPair} (hS : NullMeasurableSet S (L a))
    (h : ∀ r₀, Gp q (b/Real.sqrt q) a r₀ → ∀ᵐ x ∂L (r₀.atCut a s), ∀ y : DiskPair, Gp q (b/Real.sqrt q) a y.1 → cod s y.1 = cod s r₀ →
      Rm (a.strength q) (chi q) b s y = x → y ∈ S) : ∀ᵐ y ∂L a, y ∈ S := by
  have : Nonempty (RadialCode × DiskField) := ⟨pc (default, 0)⟩
  set R := Rm (a.strength q) (chi q) b s with hR
  have hRm : Measurable R := measurable_Rm _ _ _ _
  have hpR : Measurable fun y => pc (R y) := measurable_pc.comp hRm
  obtain ⟨κ, hκ, hG⟩ := exists_givenL_code (P := L a) (F := fun x : DiskPair => cod s x.1) (G := id) (measurable_cod1 s) measurable_id
    measurable_pc measurable_pd (hg.mono fun x hx => pd_pc hx.cset)
  have hgi : Given (L a) (fun x : DiskPair => cod s x.1) id κ := hG.given
  -- the restarted pair under the conditional law
  have h1 := hG.output (T := fun x : RadialCode × DiskPair => pc (R x.2)) (K' := κ.map fun y => pc (R y))
    (measurable_pc.comp (hRm.comp measurable_snd)) (ae_of_all _ fun x => (Kernel.map_apply _ hpR _).symm)
  have h2 := (givenL_disk hL ha hK hg s).output (T := fun x : RadialCode × DiskPair => pc x.2)
    (K' := (K₀.comap (wd a s) (measurable_wd a s)).map pc) (measurable_pc.comp measurable_snd)
    (ae_of_all _ fun x => (Kernel.map_apply _ measurable_pc _).symm)
  have : IsMarkovKernel (κ.map fun y => pc (R y)) := Kernel.IsMarkovKernel.map _ hpR
  have : IsMarkovKernel ((K₀.comap (wd a s) (measurable_wd a s)).map pc) := Kernel.IsMarkovKernel.map _ measurable_pc
  have h3 : ∀ᵐ z ∂(L a).map (fun x => cod s x.1), (κ.map fun y => pc (R y)) z = ((K₀.comap (wd a s) (measurable_wd a s)).map pc) z :=
    Kernel.ae_eq_of_compProd_eq (h1.map_eq.symm.trans h2.map_eq)
  -- a measurable part of the event
  obtain ⟨S', hS', hSm, hSe⟩ := hS.exists_measurable_subset_ae_eq
  have h4 : ∀ᵐ y ∂L a, y ∈ S → y ∈ S' := hSe.mono fun y hy hyS => hy.mpr hyS
  refine (ae_of_identity_given hgi hSm ?_).mono fun y hy => hS' hy
  filter_upwards [h3, given_full_ae hgi hg, given_full_ae hgi h4, given_concentrated_code hgi (code := id) measurable_id]
    with z e a1 a2 a3
  obtain ⟨y₀, b1, b2⟩ := (a1.and a3).exists
  have e1 : wd a s z = y₀.1.atCut a s := by
    rw [← show cod s y₀.1 = z from b2]; exact wd_cod b1.cset b1.life a s
  have ho : (y₀.1.atCut a s).ordered := b1.atCut_ordered s
  have h5 := ae_code (hc _ ho) (h y₀.1 b1)
  rw [Kernel.map_apply _ hpR, Kernel.map_apply _ measurable_pc, Kernel.comap_apply, e1, hK _ ho] at e
  rw [← e] at h5
  have h6 := ae_of_ae_map hpR.aemeasurable h5
  filter_upwards [h6, a1, a2, a3] with y c1 c2 c3 c4
  refine c3 (c1 y c2 ?_ ?_)
  · exact (show cod s y.1 = z from c4).trans (show cod s y₀.1 = z from b2).symm
  · exact (pd_pc (Rm_cset _ _ _ _ _)).symm

end IGBlueprint.Lib.N79_1Fed
