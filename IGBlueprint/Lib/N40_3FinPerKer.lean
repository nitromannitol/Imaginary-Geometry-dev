import IGBlueprint.Lib.N40_3FinPerStp
import IGBlueprint.Lib.N24_2FinKer
import IGBlueprint.Lib.N21_2FinBase
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous

/-!
# Node 40.3: the conditional law of the pair given the state

`fib_ac`: let `Φ` be a random triple (state, disk pair) which avoids all sets that are null at every good state. Then given
the state the conditional law of the pair is absolutely continuous with respect to the law of the pair at this state. So a
statement for almost every pair at a fixed state holds in almost every fibre of the run, also without measurability.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor IGBlueprint.Lib.N40_2Rep
open IGBlueprint.Lib.N21_2Fin (radC radC_of_mem GivenL)
open IGBlueprint.Lib.N24_2Fin (pc pd measurable_pc measurable_pd pd_pc)

variable {p : Seed} {S : List (ℝ × ℤ)} {j : ℕ} {θ K : ℝ}

/-- The law of the pair as a kernel. -/
theorem exists_dker (hp : p.sector K) : ∃ K₀ : Kernel CircleWord DiskPair, IsMarkovKernel K₀ ∧
    ∀ a : CircleWord, a.ordered → K₀ a = dlaw p a :=
  N21_2Fin.exists_fibre (RepDisk.diskKernels_diskK (b := p.b) (C := p.C) hp.2.2.1.1).1

variable {Ω : Type} [MeasurableSpace Ω] {J : Measure Ω} [IsProbabilityMeasure J] {Φ : Ω → St × DiskPair}

theorem fib_ac (hp : p.sector K) (hs : N40_2Rep.Stage p S j θ) (hΦ : Measurable Φ)
    (h : ∀ M, Nul3 p S j M → ∀ᵐ x ∂J, Φ x ∉ M) {κ : Kernel St Ω} [IsMarkovKernel κ]
    (hκ : GivenL J (fun x => (Φ x).1) id κ) :
    ∀ᵐ x ∂J, ∀ N : Set DiskPair, (∀ᵐ d ∂dlaw p (Φ x).1.2.2.2.2, d ∉ N) →
      ∀ᵐ x' ∂κ (Φ x).1, (Φ x').2.1 ∈ N21_3.Cset → (Φ x').2 ∉ N := by
  obtain ⟨K₀, hK₀, hKe⟩ := exists_dker hp
  have hw : Measurable fun y : St => y.2.2.2.2 := measurable_snd.snd.snd.snd
  -- the two kernels into the codes
  have hc : Measurable fun x => pc (Φ x).2 := measurable_pc.comp hΦ.snd
  set η₀ : Kernel St DiskPair := K₀.comap _ hw with hη₀
  set η : Kernel St (N21_1Pair.RadialCode × DiskField) := η₀.map pc with hη
  have hηM : IsMarkovKernel η := Kernel.IsMarkovKernel.map _ measurable_pc
  set κ' : Kernel St (N21_1Pair.RadialCode × DiskField) := κ.map fun x => pc (Φ x).2 with hκ'
  have hκM : IsMarkovKernel κ' := Kernel.IsMarkovKernel.map _ hc
  set m := J.map fun x => (Φ x).1 with hm
  have hpm : IsProbabilityMeasure m := ⟨by rw [hm, Measure.map_apply hΦ.fst .univ, preimage_univ]; exact measure_univ⟩
  have hjoint : m ⊗ₘ κ' = J.map fun x => ((Φ x).1, pc (Φ x).2) := by
    have h1 := hκ.output (K' := κ') (T := fun x => pc (Φ x.2).2) (hc.comp measurable_snd)
      (ae_of_all _ fun ω => by rw [hκ', Kernel.map_apply _ hc])
    exact h1.map_eq.symm
  have hηa : ∀ y N, MeasurableSet N → η y N = K₀ y.2.2.2.2 (pc ⁻¹' N) := fun y N hN => by
    rw [hη, Kernel.map_apply' _ measurable_pc _ hN]; rfl
  have hac : m ⊗ₘ κ' ≪ m ⊗ₘ η := by
    refine Measure.AbsolutelyContinuous.mk fun M hM h0 => ?_
    have h1 : ∀ᵐ y ∂m, η y (Prod.mk y ⁻¹' M) = 0 := by
      rw [Measure.compProd_apply hM] at h0
      exact (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hM)).1 h0
    set M' : Set (St × DiskPair) := {z | (z.1, pc z.2) ∈ M ∧ η z.1 (Prod.mk z.1 ⁻¹' M) = 0} with hM'
    have hN : Nul3 p S j M' := by
      refine ⟨((measurable_fst.prodMk (measurable_pc.comp measurable_snd)) hM).inter
        (((Kernel.measurable_kernel_prodMk_left hM).comp measurable_fst) (measurableSet_singleton 0)), fun y ⟨e, hy⟩ => ?_⟩
      by_cases h2 : η y (Prod.mk y ⁻¹' M) = 0
      · have h3 := h2
        rw [hηa _ _ (measurable_prodMk_left hM), hKe _ hy.ord] at h3
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with x hx hx'
        exact hx hx'.1
      · exact ae_of_all _ fun x hx => h2 hx.2
    rw [hjoint, Measure.map_apply (hΦ.fst.prodMk hc) hM]
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h M' hN, ae_of_ae_map hΦ.fst.aemeasurable h1] with x h2 h3 h4
    exact h2 ⟨h4, h3⟩
  have h1 := ae_of_ae_map hΦ.fst.aemeasurable hac.kernel_of_compProd
  -- the state is ordered, and the paths at the state are continuous
  have h2 := h ({y : St | y.2.2.2.2.ordered}ᶜ ×ˢ univ) ⟨(hw N21_1Parts.measurableSet_ordered).compl.prod .univ,
    fun y ⟨e, hy⟩ => ae_of_all _ fun x hx => hx.1 hy.ord⟩
  have mC : MeasurableSet {d : DiskPair | d.1 ∉ N21_3.Cset} := (measurable_fst N21_3.measurableSet_Cset).compl
  have h3 := h ({y : St | K₀ y.2.2.2.2 {d : DiskPair | d.1 ∉ N21_3.Cset} ≠ 0} ×ˢ univ)
    ⟨(((Kernel.measurable_coe K₀ mC).comp hw) (measurableSet_singleton 0)).compl.prod .univ, fun y ⟨e, hy⟩ =>
      ae_of_all _ fun x hx => hx.1 (by
        rw [hKe _ hy.ord]
        refine measure_eq_zero_iff_ae_notMem.2 ?_
        filter_upwards [ae_dlaw_fst hp.2.2.1.1 hy.ord (hs.ae_from hp hy.shp hy.ord)] with d hd h4
        exact h4 hd.reg.cont)⟩
  filter_upwards [h1, h2, h3] with x a1 a2 a3 N hN
  have ho : (Φ x).1.2.2.2.2.ordered := not_not.1 fun h4 => a2 ⟨h4, mem_univ _⟩
  have hC : K₀ (Φ x).1.2.2.2.2 {d : DiskPair | d.1 ∉ N21_3.Cset} = 0 := not_not.1 fun h4 => a3 ⟨h4, mem_univ _⟩
  set y := (Φ x).1
  set N' := toMeasurable (dlaw p y.2.2.2.2) N with hN'
  have mN' : MeasurableSet N' := measurableSet_toMeasurable _ _
  have h4 : η y (pd ⁻¹' N') = 0 := by
    rw [hηa _ _ (measurable_pd mN')]
    refine measure_mono_null (t := N' ∪ {d : DiskPair | d.1 ∉ N21_3.Cset}) (fun d hd => ?_) ?_
    · by_cases h5 : d.1 ∈ N21_3.Cset
      · left
        have h6 : pd (pc d) ∈ N' := hd
        rwa [pd_pc h5] at h6
      · exact Or.inr h5
    · refine measure_union_null ?_ hC
      rw [hKe _ ho, hN', measure_toMeasurable]
      exact measure_eq_zero_iff_ae_notMem.2 hN
  have h5 := a1 h4
  rw [hκ', Kernel.map_apply' _ hc _ (measurable_pd mN')] at h5
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h5] with x' h6 h7 h8
  refine h6 ?_
  show pd (pc (Φ x').2) ∈ N'
  rw [pd_pc h7]
  exact subset_toMeasurable _ _ h8

end IGBlueprint.Lib.N40_3Fin
