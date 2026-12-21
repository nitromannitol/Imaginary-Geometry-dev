import IGBlueprint.Lib.N28_2FixedLabelPositive
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N28_2

/-- If an original sample admits a positive success probability for
one of the given labels, countably many independent copies of each
label realize a witness almost surely. The copies may all have the
same prescribed physical seed. -/
theorem recruit_fixed_label_copies {X : Type*} [MeasurableSpace X]
    {Z : ℕ→Type*} [∀ i,MeasurableSpace (Z i)]
    (P : Measure X) [IsProbabilityMeasure P]
    (K : (i : ℕ)→Kernel X (Z i)) [∀ i,IsMarkovKernel (K i)]
    (D : (i : ℕ)→Set (X×Z i)) (hD : ∀ i,MeasurableSet (D i))
    (E : Set X) (hE : MeasurableSet E)
    (hPos : ∀ᵐ x∂P,x∈E→∃ i,0<K i x (Prod.mk x ⁻¹' D i)) :
    let L (i : ℕ) := arrayKernel (fun _ : ℕ=>K i)
    let Q := P ⊗ₘ dependentArrayKernel L
    ∀ᵐ w∂Q,w.1∈E→∃ i j,(w.1,w.2 i j)∈D i := by
  intro L Q
  let G : Set (X×((i : ℕ)→ℕ→Z i)) := {w | w.1∈E→∃ i j,(w.1,w.2 i j)∈D i}
  have hG : MeasurableSet G := by
    classical
    have he : G=(Prod.fst ⁻¹' E)ᶜ ∪ ⋃ i,⋃ j,{w | (w.1,w.2 i j)∈D i} := by
      ext w;simp [G,imp_iff_not_or]
    rw [he]
    exact (measurable_fst hE).compl.union (MeasurableSet.iUnion fun i=>MeasurableSet.iUnion fun j=>
      (measurable_fst.prodMk ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd))) (hD i))
  apply (Measure.ae_compProd_iff hG).2
  filter_upwards [hPos] with x hx
  by_cases hxE : x∈E
  · obtain ⟨i,hi⟩ := hx hxE
    let S := Prod.mk x ⁻¹' D i
    have hSm : MeasurableSet S := measurable_prodMk_left (hD i)
    let ν := K i x
    let μ := Measure.infinitePi (fun _ : ℕ=>ν)
    have hHit : ∀ᵐ f∂μ,∃ j,f j∈S := by
      let B : Set (ℕ→Z i) := {f | ¬∃ j,f j∈S}
      have hle (n : ℕ) : μ B≤(ν Sᶜ)^n := by
        calc
          μ B≤μ ((↑(Finset.range n):Set ℕ).pi (fun _=>Sᶜ)) := by
            apply measure_mono
            intro f hf j hj
            exact fun h=>hf ⟨j,h⟩
          _=(ν Sᶜ)^n := by rw [Measure.infinitePi_pi _ (fun _ _=>hSm.compl)];simp
      have hlt : ν Sᶜ<1 := by
        rw [prob_compl_eq_one_sub hSm]
        exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hi.ne'
      have hzero : μ B=0 := le_antisymm
        (le_of_tendsto_of_tendsto tendsto_const_nhds (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt)
          (Eventually.of_forall hle)) bot_le
      exact ae_iff.2 hzero
    have hmap : ((dependentArrayKernel L) x).map (fun f=>f i)=μ := Measure.infinitePi_map_eval i
    have h := ae_of_ae_map (measurable_pi_apply i).aemeasurable (hmap.symm ▸ hHit)
    filter_upwards [h] with f hf
    intro _
    obtain ⟨j,hj⟩ := hf
    exact ⟨i,j,hj⟩
  · exact ae_of_all _ fun _ h=>False.elim (hxE h)

end IGBlueprint.Lib.N28_2
