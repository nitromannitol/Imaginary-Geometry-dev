import IGBlueprint.Lib.N12_1FinTT
import IGBlueprint.Lib.N9_4FinJnt
import IGBlueprint.StripFactor

/-!
# Node 12.1: a law followed by a kernel

`TT.comp`: if related inputs give laws with a common trivial tail, then the joint laws of input and
output have a common trivial tail. `TT.prod`: products. `joint_apply`, `joint_prob`: the joint law.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N12_1Fin

open IGBlueprint

variable {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [MeasurableSpace W]

/-- Two observations side by side. -/
def two (s : ℕ → X → Z) (s' : ℕ → Y → W) (n : ℕ) (z : X × Y) : Z × W := (s n z.1, s' n z.2)

variable {s : ℕ → X → Z} {s' : ℕ → Y → W}

theorem Flt.two (h : Flt s) (h' : Flt s') : Flt (two s s') where
  meas n := ((h.meas n).comp measurable_fst).prodMk ((h'.meas n).comp measurable_snd)
  fac n m hnm := by
    obtain ⟨g, hg, h1⟩ := h.fac n m hnm
    obtain ⟨g', hg', h2⟩ := h'.fac n m hnm
    exact ⟨fun z => (g z.1, g' z.2), (hg.comp measurable_fst).prodMk (hg'.comp measurable_snd),
      fun z => Prod.ext (h1 _) (h2 _)⟩

theorem rel_two (h : Flt s) (h' : Flt s') {z w : X × Y} :
    Rel (two s s') z w ↔ Rel s z.1 w.1 ∧ Rel s' z.2 w.2 := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨⟨n, congrArg Prod.fst hn⟩, ⟨n, congrArg Prod.snd hn⟩⟩
  · rintro ⟨⟨n, hn⟩, ⟨m, hm⟩⟩
    exact ⟨max n m, Prod.ext (h.eq_of_le (le_max_left _ _) hn) (h'.eq_of_le (le_max_right _ _) hm)⟩

/-- Fibres of a tail set. -/
theorem Tl.fibre {B : Set (X × Y)} (hB : Tl (N12_1Fin.two s s') B) (x : X) : Tl s' (Prod.mk x ⁻¹' B) := fun n => by
  obtain ⟨D, hD, rfl⟩ := hB n
  exact ⟨Prod.mk (s n x) ⁻¹' D, measurable_prodMk_left hD, rfl⟩

theorem Tl.fibre_eq {B : Set (X × Y)} (hB : Tl (N12_1Fin.two s s') B) {x x' : X} (h : Rel s x x') :
    Prod.mk x ⁻¹' B = Prod.mk x' ⁻¹' B := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨D, hD, rfl⟩ := hB n
  ext y
  simp only [mem_preimage, N12_1Fin.two, hn]

theorem joint_eq [Nonempty Y] {μ : Measure X} [IsProbabilityMeasure μ] {K : X → Measure Y}
    (hK : AEMeasurable K μ) (hp : ∀ᵐ x ∂μ, IsProbabilityMeasure (K x)) :
    ∃ κ : Kernel X Y, IsMarkovKernel κ ∧ (∀ᵐ x ∂μ, K x = κ x) ∧ joint μ K = μ ⊗ₘ κ := by
  obtain ⟨κ, hκ, he⟩ := N9_4Fin.exists_markov hK hp
  refine ⟨κ, hκ, he, ?_⟩
  have h1 : joint μ K = μ.bind fun x => (κ x).map (Prod.mk x) := by
    unfold joint Measure.bind
    congr 1
    refine Measure.map_congr ?_
    filter_upwards [he] with x hx
    rw [hx]
  have h2 : (fun x => (κ x).map (Prod.mk x)) = ⇑(Kernel.id ×ₖ κ) := by
    ext1 x
    rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod]
  rw [h1, h2, Measure.compProd_eq_comp_prod]

theorem joint_apply [Nonempty Y] {μ : Measure X} [IsProbabilityMeasure μ] {K : X → Measure Y}
    (hK : AEMeasurable K μ) (hp : ∀ᵐ x ∂μ, IsProbabilityMeasure (K x)) {B : Set (X × Y)}
    (hB : MeasurableSet B) :
    AEMeasurable (fun x => K x (Prod.mk x ⁻¹' B)) μ ∧ joint μ K B = ∫⁻ x, K x (Prod.mk x ⁻¹' B) ∂μ := by
  obtain ⟨κ, hκ, he, h1⟩ := joint_eq hK hp
  have h2 : (fun x => K x (Prod.mk x ⁻¹' B)) =ᵐ[μ] fun x => κ x (Prod.mk x ⁻¹' B) :=
    he.mono fun x hx => by simp only [hx]
  refine ⟨⟨_, Kernel.measurable_kernel_prodMk_left hB, h2⟩, ?_⟩
  rw [h1, Measure.compProd_apply hB, lintegral_congr_ae h2]

theorem joint_prob [Nonempty Y] {μ : Measure X} [IsProbabilityMeasure μ] {K : X → Measure Y}
    (hK : AEMeasurable K μ) (hp : ∀ᵐ x ∂μ, IsProbabilityMeasure (K x)) :
    IsProbabilityMeasure (joint μ K) := by
  obtain ⟨κ, hκ, -, h1⟩ := joint_eq hK hp
  rw [h1]; infer_instance

theorem joint_ae [Nonempty Y] {μ : Measure X} [IsProbabilityMeasure μ] {K : X → Measure Y}
    (hK : AEMeasurable K μ) (hp : ∀ᵐ x ∂μ, IsProbabilityMeasure (K x)) {p : X × Y → Prop}
    (hm : ∃ G : Set (X × Y), MeasurableSet G ∧ (∀ z ∈ G, p z) ∧ ∀ᵐ x ∂μ, ∀ᵐ y ∂K x, (x, y) ∈ G) :
    ∀ᵐ z ∂joint μ K, p z := by
  obtain ⟨G, hG, h1, h2⟩ := hm
  have h3 : joint μ K Gᶜ = 0 := by
    obtain ⟨h4, h5⟩ := joint_apply hK hp hG.compl
    rw [h5, lintegral_eq_zero_iff' h4]
    filter_upwards [h2] with x hx using hx
  exact (measure_eq_zero_iff_ae_notMem.1 h3).mono fun z hz => h1 z (not_not.1 hz)

theorem joint_ae_fst [Nonempty Y] {μ : Measure X} [IsProbabilityMeasure μ] {K : X → Measure Y}
    (hK : AEMeasurable K μ) (hp : ∀ᵐ x ∂μ, IsProbabilityMeasure (K x)) {p : X → Prop}
    (h : ∀ᵐ x ∂μ, p x) : ∀ᵐ z ∂joint μ K, p z.1 := by
  obtain ⟨S, h1, h2, h3⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  refine joint_ae hK hp ⟨Prod.fst ⁻¹' Sᶜ, measurable_fst h2.compl, fun z hz => ?_, ?_⟩
  · by_contra hn; exact hz (h1 hn)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with x hx
    exact Eventually.of_forall fun y => hx

variable [StandardBorelSpace X] [StandardBorelSpace Z]

/-- **A law followed by a kernel.** -/
theorem TT.comp [Nonempty Y] (h : Flt s) (h' : Flt s') {μ ν : Measure X} (ht : TT s μ ν)
    {κ κ' : X → Measure Y} (hκ : AEMeasurable κ μ) (hκ' : AEMeasurable κ' ν) {S : Set X}
    (hS : ∀ᵐ x ∂(μ + ν), x ∈ S) (hi : ∀ x ∈ S, ∀ y ∈ S, Rel s x y → TT s' (κ x) (κ' y)) :
    TT (N12_1Fin.two s s') (joint μ κ) (joint ν κ') := by
  have p1 := ht.1
  have p2 := ht.2.1
  rw [ae_add_measure_iff] at hS
  have q1 : ∀ᵐ x ∂μ, IsProbabilityMeasure (κ x) := hS.1.mono fun x hx => (hi x hx x hx (Rel.refl x)).1
  have q2 : ∀ᵐ x ∂ν, IsProbabilityMeasure (κ' x) := hS.2.mono fun x hx => (hi x hx x hx (Rel.refl x)).2.1
  refine ⟨joint_prob hκ q1, joint_prob hκ' q2, fun B hB => ?_⟩
  have hBm := hB.measurable (h.two h')
  obtain ⟨a1, a2⟩ := joint_apply hκ q1 hBm
  obtain ⟨b1, b2⟩ := joint_apply hκ' q2 hBm
  -- the set of inputs with full fibres
  set A : Set X := {x | κ x (Prod.mk x ⁻¹' B) = 1} with hA
  have hAA : ∀ x ∈ S, ∀ y ∈ S, Rel s x y → (x ∈ A ↔ y ∈ A) := by
    intro x hx y hy hr
    have h1 := (hi x hx y hy hr).2.2 _ (hB.fibre x)
    have h2 := (hi y hy y hy (Rel.refl y)).2.2 _ (hB.fibre y)
    show κ x _ = 1 ↔ κ y _ = 1
    rw [h1.1, h2.1, hB.fibre_eq hr]
  have hm1 : NullMeasurableSet A μ := a1.nullMeasurableSet_preimage (measurableSet_singleton 1)
  have hm2 : NullMeasurableSet A ν := by
    refine (b1.nullMeasurableSet_preimage (measurableSet_singleton 1)).congr ?_
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [hS.2] with x hx
    show κ' x _ = 1 ↔ κ x _ = 1
    rw [((hi x hx x hx (Rel.refl x)).2.2 _ (hB.fibre x)).1]
  have hm : NullMeasurableSet A (μ + ν) := by
    have h1 : AEMeasurable (A.indicator fun _ => (1 : ℝ≥0∞)) (μ + ν) :=
      ((aemeasurable_indicator_const_iff 1).2 hm1).add_measure ((aemeasurable_indicator_const_iff 1).2 hm2)
    exact (aemeasurable_indicator_const_iff 1).1 h1
  have key := ht.apply h hm (ae_add_measure_iff.2 hS) hAA
  have e1 : joint μ κ B = μ A := by
    rw [a2, ← lintegral_indicator_one₀ hm1]
    refine lintegral_congr_ae ?_
    filter_upwards [hS.1] with x hx
    obtain ⟨h1, h2⟩ := (hi x hx x hx (Rel.refl x)).2.2 _ (hB.fibre x)
    by_cases hxA : x ∈ A
    · rw [indicator_of_mem hxA]; exact hxA
    · rw [indicator_of_notMem hxA]; exact h2.resolve_right hxA
  have e2 : joint ν κ' B = ν A := by
    rw [b2, ← lintegral_indicator_one₀ hm2]
    refine lintegral_congr_ae ?_
    filter_upwards [hS.2] with x hx
    obtain ⟨h1, h2⟩ := (hi x hx x hx (Rel.refl x)).2.2 _ (hB.fibre x)
    rw [← h1]
    by_cases hxA : x ∈ A
    · rw [indicator_of_mem hxA]; exact hxA
    · rw [indicator_of_notMem hxA]; exact h2.resolve_right hxA
  rw [e1, e2]
  exact key

theorem joint_const [Nonempty Y] {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν] :
    joint μ (fun _ => ν) = μ.prod ν := by
  ext B hB
  rw [(joint_apply aemeasurable_const (Eventually.of_forall fun _ => inferInstance) hB).2, Measure.prod_apply hB]

theorem TT.prod [Nonempty Y] (h : Flt s) (h' : Flt s') {μ ν : Measure X} (ht : TT s μ ν) {μ' ν' : Measure Y}
    (ht' : TT s' μ' ν') : TT (N12_1Fin.two s s') (μ.prod μ') (ν.prod ν') := by
  have := ht.1; have := ht.2.1; have := ht'.1; have := ht'.2.1
  rw [← joint_const, ← joint_const]
  exact ht.comp h h' aemeasurable_const aemeasurable_const (Eventually.of_forall fun _ => mem_univ _)
    fun _ _ _ _ _ => ht'

end IGBlueprint.Lib.N12_1Fin
