import IGBlueprint.S21Radial
import IGBlueprint.Lib.N35_3TurnRadial
import IGBlueprint.Lib.N35_3TurnKernel

/-!
# Node 36.3: the disk kernel at the cut

At a stopping time the rest of the path and the recharted field have the disk kernel of the word
at the cut. Turned so that the driver is at zero, this kernel does not see the marks of weight
zero: it is the kernel of the word with the force mark only. A conditional law which does not
depend on the record gives independence.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N36_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N35_3

/-- A conditional law whose image does not depend on the record gives independence. -/
theorem map_prod_of_given {Ω A B Y : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace Y] {P : Measure Ω} [IsFiniteMeasure P] {H : Ω → A}
    {G : Ω → B} {κ : A → Measure B} (h : Given P H G κ) (Ξ : A × B → Y) (hΞ : Measurable Ξ)
    (ν : Measure Y) [IsFiniteMeasure ν]
    (hκ : ∀ᵐ x ∂P, (κ (H x)).map (fun b => Ξ (H x, b)) = ν) :
    P.map (fun x => (H x, Ξ (H x, G x))) = (P.map H).prod ν := by
  obtain ⟨hH, hG, hκm, hκp, hrect⟩ := h
  have hpair : AEMeasurable (fun x => (H x, G x)) P := hH.prodMk hG
  have hm : AEMeasurable (fun x => (H x, Ξ (H x, G x))) P :=
    hH.prodMk (hΞ.comp_aemeasurable hpair)
  refine (Measure.prod_eq fun S T hS hT => ?_).symm
  rw [Measure.map_apply_of_aemeasurable hm (hS.prod hT)]
  -- the joint law of the record and the rest is the composition with the kernel
  set J := P.map (fun x => (H x, G x)) with hJ
  set E : Set (A × B) := (S ×ˢ univ) ∩ Ξ ⁻¹' T with hE
  have hEm : MeasurableSet E := (hS.prod MeasurableSet.univ).inter (hΞ hT)
  have e1 : (fun x => (H x, Ξ (H x, G x))) ⁻¹' S ×ˢ T = (fun x => (H x, G x)) ⁻¹' E := by
    ext x
    simp [hE]
  rw [e1, ← Measure.map_apply_of_aemeasurable hpair hEm, ← hJ]
  set m := hκm.mk κ with hm'
  have hmm : Measurable m := hκm.measurable_mk
  set k : Kernel A B := ⟨fun a => if m a univ ≤ 1 then m a else 0,
    Measurable.ite (measurableSet_le ((Measure.measurable_coe MeasurableSet.univ).comp hmm)
      measurable_const) hmm measurable_const⟩ with hk
  have : IsFiniteKernel k := by
    refine ⟨1, ENNReal.one_lt_top, fun a => ?_⟩
    show (if m a univ ≤ 1 then m a else 0) univ ≤ 1
    split_ifs with h1
    · exact h1
    · simp
  have hk' : ∀ᵐ a ∂P.map H, k a = κ a := by
    filter_upwards [hκm.ae_eq_mk, hκp] with a h1 h2
    have h3 : m a = κ a := h1.symm
    have h4 : m a univ ≤ 1 := by
      rw [h3]
      exact (measure_univ (μ := κ a)).le
    exact (if_pos h4).trans h3
  have hJk : J = (P.map H) ⊗ₘ k := by
    have : IsFiniteMeasure J := by rw [hJ]; infer_instance
    refine Measure.ext_prod fun {S' B'} hS' hB' => ?_
    rw [Measure.compProd_apply_prod hS' hB', hJ, Measure.map_apply_of_aemeasurable hpair (hS'.prod hB')]
    have h1 : ∫⁻ a in S', k a B' ∂(P.map H) = ∫⁻ a in S', κ a B' ∂(P.map H) :=
      lintegral_congr_ae (ae_restrict_of_ae (hk'.mono fun a ha => congrArg (fun m : Measure B => m B') ha))
    have h2 : AEMeasurable (fun a => κ a B') (P.map H) :=
      (Measure.measurable_coe hB').comp_aemeasurable hκm
    have h3 : (P.map H).restrict S' = (P.restrict (H ⁻¹' S')).map H :=
      Measure.restrict_map_of_aemeasurable hH hS'
    have h4 : AEMeasurable (fun a => κ a B') ((P.restrict (H ⁻¹' S')).map H) := h3 ▸ h2.restrict
    rw [h1, h3, lintegral_map' h4 hH.restrict]
    exact hrect S' B' hS' hB'
  rw [hJk, Measure.compProd_apply hEm]
  have hf : Measurable fun a => k a (Prod.mk a ⁻¹' E) := Kernel.measurable_kernel_prodMk_left hEm
  have h1 : ∫⁻ a, k a (Prod.mk a ⁻¹' E) ∂(P.map H) = ∫⁻ a, S.indicator (fun _ => ν T) a ∂(P.map H) := by
    rw [lintegral_map' hf.aemeasurable hH,
      lintegral_map' (measurable_const.indicator hS).aemeasurable hH]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_of_ae_map hH hk', hκ] with x ha hν
    by_cases hS' : H x ∈ S
    · rw [indicator_of_mem hS', ha]
      have e2 : Prod.mk (H x) ⁻¹' E = (fun b => Ξ (H x, b)) ⁻¹' T := by
        ext b
        simp [hE, hS']
      rw [e2, ← hν, Measure.map_apply (show Measurable fun b => Ξ (H x, b) from
        hΞ.comp measurable_prodMk_left) hT]
    · have e2 : Prod.mk (H x) ⁻¹' E = ∅ := by
        ext b
        simp [hE, hS']
      rw [e2, indicator_of_notMem hS', measure_empty]
  rw [h1, lintegral_indicator_const hS, mul_comm]

/-- The word with the force mark only, at gap `d`, driver at zero. -/
def forceWord (K d : ℝ) : CircleWord := ⟨0, [(d, K - 6, 0)]⟩

theorem forceWord_gap (K d : ℝ) (i : (forceWord K d).Idx) : (forceWord K d).gap i = d := by
  have : i = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 i.2)
  subst this
  show d + 2 * π * (((0 : ℤ)) : ℝ) - 0 = d
  simp

theorem forceWord_legal {K d : ℝ} (hK : 4 < K) (hd : d ∈ Icc (0 : ℝ) (2 * π)) :
    (forceWord K d).legal := by
  have hρ (i : (forceWord K d).Idx) : (forceWord K d).ρ i = K - 6 := by
    have : i = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 i.2)
    subst this
    rfl
  have hs (P : (forceWord K d).Idx → Prop) [DecidablePred P] :
      -2 < ∑ i, if P i then (forceWord K d).ρ i else 0 := by
    have : ∀ i : (forceWord K d).Idx, (-2 : ℝ) < if P i then (forceWord K d).ρ i else 0 := by
      intro i
      split_ifs
      · rw [hρ]; linarith
      · norm_num
    set j0 : (forceWord K d).Idx := ⟨0, Nat.one_pos⟩ with hj0
    rw [Finset.sum_eq_single j0 (fun i _ hi => absurd (Fin.ext (Nat.lt_one_iff.1 i.2)) hi)
      (fun h => absurd (Finset.mem_univ j0) h)]
    exact this j0
  refine ⟨⟨fun i j _ => le_of_eq (by rw [forceWord_gap, forceWord_gap]),
    fun i => by rw [forceWord_gap]; exact hd⟩, fun x _ => ⟨hs _, hs _⟩⟩

/-- A word whose only mark of nonzero weight is `j` splits from the word of that mark. -/
theorem splits_force {K d : ℝ} {a : CircleWord} (j : a.Idx) (hgap : a.gap j = d)
    (hρ : ∀ i, a.ρ i = if i = j then K - 6 else 0) :
    Splits (forceWord K d) a (-a.w) (fun _ => j) := by
  refine ⟨?_, monotone_const, fun i => ?_, fun i => ?_⟩
  · show (0 : ℝ) = a.w + -a.w
    ring
  · exact (forceWord_gap K d i).trans hgap.symm
  · change a.ρ i = ∑ _i : Fin 1, if j = i then K - 6 else 0
    rw [Fin.sum_univ_one, hρ]
    simp only [eq_comm]

/-- The constant between the two harmonic means. -/
def forceShift (q K d C C' : ℝ) (w : ℝ) : ℝ :=
  (C - (K - 6) * d / 2 / Real.sqrt q) - (C' - (w + (K - 6) * (d + w) / 2) / Real.sqrt q)

theorem harmonic_force {q K d C C' : ℝ} {a : CircleWord} (j : a.Idx) (hgap : a.gap j = d)
    (ht : a.turns j = 0) (hρ : ∀ i, a.ρ i = if i = j then K - 6 else 0) (z : ℂ) :
    (forceWord K d).harmonic q C z =
      a.harmonic q C' (cis (-(-a.w)) * z) + forceShift q K d C C' a.w := by
  have hv : a.v j = d + a.w := by
    have h1 : a.gap j = a.v j - a.w := by
      unfold CircleWord.gap CircleWord.offset
      rw [ht]
      simp
    rw [hgap] at h1
    linarith
  have hsum (f : a.Idx → ℝ) : ∑ i, a.ρ i * f i = (K - 6) * f j := by
    rw [Finset.sum_eq_single j]
    · rw [hρ, if_pos rfl]
    · intro i _ hi
      rw [hρ, if_neg hi, zero_mul]
    · exact fun h => absurd (Finset.mem_univ j) h
  have hsum' (f : a.Idx → ℝ) : ∑ i, a.ρ i / Real.sqrt q * f i = (K - 6) / Real.sqrt q * f j := by
    rw [Finset.sum_eq_single j]
    · rw [hρ, if_pos rfl]
    · intro i _ hi
      rw [hρ, if_neg hi, zero_div, zero_mul]
    · exact fun h => absurd (Finset.mem_univ j) h
  have hf1 : ∑ i, (forceWord K d).ρ i * (forceWord K d).v i = (K - 6) * d := by
    change ∑ _i : Fin 1, (K - 6) * d = _
    rw [Fin.sum_univ_one]
  have hf2 : ∑ i, (forceWord K d).ρ i / Real.sqrt q * (1 - z * cis (-(forceWord K d).v i)).arg =
      (K - 6) / Real.sqrt q * (1 - z * cis (-d)).arg := by
    change ∑ _i : Fin 1, (K - 6) / Real.sqrt q * (1 - z * cis (-d)).arg = _
    rw [Fin.sum_univ_one]
  have e1 : cis (-(-a.w)) * z * cis (-a.w) = z := by
    rw [neg_neg, mul_right_comm]
    unfold cis
    rw [← Complex.exp_add]
    simp
  have e2 : cis (-(-a.w)) * z * cis (-(d + a.w)) = z * cis (-d) := by
    rw [neg_neg, mul_right_comm, mul_comm z]
    congr 1
    unfold cis
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have e3 : (forceWord K d).w = 0 := rfl
  unfold CircleWord.harmonic forceShift
  rw [hf1, hf2, hsum (fun i => a.v i), hsum' (fun i => (1 - cis (-(-a.w)) * z * cis (-a.v i)).arg),
    hv, e1, e2, e3, neg_zero]
  have e4 : cis 0 = 1 := by simp [cis]
  rw [e4, mul_one]
  ring

/-- The disk kernel of the force word is the turned kernel of any word with that force mark. -/
theorem kernel_force {K d C C' : ℝ} (hK : 4 < K) (hd : d ∈ Icc (0 : ℝ) (2 * π)) {a : CircleWord}
    (ha : a.legal) (j : a.Idx) (hgap : a.gap j = d) (ht : a.turns j = 0)
    (hρ : ∀ i, a.ρ i = if i = j then K - 6 else 0) :
    diskK K 0 C (forceWord K d) = (diskK K 0 C' a).map fun x =>
      (turnRadial (forceWord K d) a (-a.w) (fun _ => j) x.1,
        rotField (-a.w) (forceShift K K d C C' a.w) x.2) := by
  have hK0 : 0 < K := by linarith
  have hs := splits_force j hgap hρ
  exact kernel_turn35 hK0 (forceWord_legal hK hd) ha hs (harmonic_force j hgap ht hρ)
    (radial_turn35 hK0 ha.1 hs)

end IGBlueprint.Lib.N36_3
