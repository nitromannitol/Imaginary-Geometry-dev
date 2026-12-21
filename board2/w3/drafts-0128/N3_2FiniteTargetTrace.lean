import InteractingSLE.Spec.ZhanGT4.A2Part1Girsanov
import InteractingSLE.Spec.Supplement.LPProbReflect

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE QuantumZipper

universe u

/-- The genuine finite-target one-force word has no earlier force collision
and has an injective interior generating trace before its lifetime. -/
theorem finite_target_left_trace {Ω : Type u} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {k ρ x : ℝ} (hk : 0 < k) (hk4 : k < 4) (hρ : 0 ≤ ρ) (hx : x < 0)
    {W B : ℝ≥0 → Ω → ℝ} {VL : Fin 2 → ℝ≥0 → Ω → ℝ}
    {VR : Fin 0 → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hE : IsIntegratedSLEEvolution k ![0,x] (Fin.elim0 : Fin 0 → ℝ)
      ![ρ,k-6-ρ] Fin.elim0 P 𝓕 W VL VR B ζ) :
    ∀ᵐ ω ∂P, 0 < ζ ω ∧
      (∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < ζ ω → ∀ i, VL i t ω < W t ω) ∧
      ∃ η : ℝ≥0 → ℂ,
        (∀ s : ℝ≥0, (s : ℝ≥0∞) < ζ ω → IsGeneratingTrace (W · ω) s η) ∧
        InjOn η {t | (t : ℝ≥0∞) < ζ ω} ∧
        ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < ζ ω → η t ∈ H := by
  have horder : IsOrderedForceWord (![0,x] : Fin 2 → ℝ) (Fin.elim0 : Fin 0 → ℝ) := by
    refine ⟨?_, ?_, fun i => i.elim0, fun i => i.elim0⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i
      fin_cases i <;> simp [hx.le]
  have hadm : Sec4.HasAdmissiblePartialSums k (![ρ,0] : Fin 2 → ℝ)
      (Fin.elim0 : Fin 0 → ℝ) ![0,x] Fin.elim0 := by
    refine ⟨fun z hz _ => ?_, fun z hz ⟨i,_⟩ => i.elim0⟩
    rw [Finset.sum_filter, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    split_ifs <;> linarith
  have hlast : (![0,x] : Fin 2 → ℝ) (Fin.last 1) < 0 := by simpa using hx
  have hsame : ∀ i : Fin 2, i ≠ Fin.last 1 →
      (![ρ,0] : Fin 2 → ℝ) i = (![ρ,k-6-ρ] : Fin 2 → ℝ) i := by
    intro i hi
    fin_cases i <;> first | rfl | exact absurd rfl hi
  have hsum : ∑ i, (![ρ,k-6-ρ] : Fin 2 → ℝ) i ≤ -2 := by
    rw [Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  have hpre : ∀ m : Fin 2, m ≠ Fin.last 1 →
      -2 < ∑ i ∈ Finset.Iic m, (![ρ,k-6-ρ] : Fin 2 → ℝ) i := by
    intro m hm
    fin_cases m
    · have e : Finset.Iic (0 : Fin 2) = {0} := by decide
      simp only [Fin.zero_eta, e, Finset.sum_singleton, Matrix.cons_val_zero]
      linarith
    · exact absurd rfl hm
  filter_upwards [ZhanGT4.A2P1.ae_noncollision_simpleTrace hk hk4.le horder hlast hsame
    hadm hsum hpre (fun i => i.elim0) hE] with ω h
  exact ⟨h.1,fun t ht htζ => (h.2.1 t ht htζ).1,
    (fun t => LP.traceAt t (W · ω)),h.2.2⟩

/-- The reflected finite-target word has the same actual trace properties. -/
theorem finite_target_right_trace {Ω : Type u} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {k ρ x : ℝ} (hk : 0 < k) (hk4 : k < 4) (hρ : 0 ≤ ρ) (hx : 0 < x)
    {W B : ℝ≥0 → Ω → ℝ} {VL : Fin 0 → ℝ≥0 → Ω → ℝ}
    {VR : Fin 2 → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hE : IsIntegratedSLEEvolution k (Fin.elim0 : Fin 0 → ℝ) ![0,x]
      Fin.elim0 ![ρ,k-6-ρ] P 𝓕 W VL VR B ζ) :
    ∀ᵐ ω ∂P, 0 < ζ ω ∧
      (∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < ζ ω → ∀ i, W t ω < VR i t ω) ∧
      ∃ η : ℝ≥0 → ℂ,
        (∀ s : ℝ≥0, (s : ℝ≥0∞) < ζ ω → IsGeneratingTrace (W · ω) s η) ∧
        InjOn η {t | (t : ℝ≥0∞) < ζ ω} ∧
        ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < ζ ω → η t ∈ H := by
  have hL : (-(![0,x] : Fin 2 → ℝ)) = ![0,-x] := by
    ext i; fin_cases i <;> simp
  have hR : -(Fin.elim0 : Fin 0 → ℝ) = Fin.elim0 := by ext i; exact i.elim0
  have h := hE.reflect
  rw [hL,hR] at h
  filter_upwards [finite_target_left_trace hk hk4 hρ (neg_lt_zero.mpr hx) h] with ω hω
  obtain ⟨hζ,hsep,η,hgen,hinj,hH⟩ := hω
  refine ⟨hζ,fun t ht htζ i => ?_,LP.reflectC ∘ η,?_,?_,?_⟩
  · have hi := hsep t ht htζ i
    simp only [Pi.neg_apply] at hi
    linarith
  · intro s hs
    have hg := LP.isGeneratingTrace_reflect (hgen s hs)
    have e : (-(fun t => (-W) t ω)) = (W · ω) := by ext t; simp
    rw [e] at hg
    exact hg
  · intro t ht s hs he
    apply hinj ht hs
    exact LP.reflectHomeo.injective he
  · intro t ht htζ
    exact LP.reflectC_mem_H_iff.mpr (hH t ht htζ)

end IGBlueprint.Lib.N3_2
