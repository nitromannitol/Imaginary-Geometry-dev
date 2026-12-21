import IGBlueprint.Lib.N28_2DependentArray
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N28_2

/-- Uniform mass on the real unit interval, used only to realize
conditional success indicators. -/
def bankCoin : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure bankCoin where
  measure_univ := by rw [bankCoin,Measure.restrict_apply_univ,Real.volume_Icc]; norm_num

theorem bankCoin_lt {p : ℝ≥0∞} (hp : p≤1) : bankCoin (Iio p.toReal)=p := by
  have hn : p≠∞ := ne_top_of_le_ne_top one_ne_top hp
  have h0 := ENNReal.toReal_nonneg (a:=p)
  have h1 : p.toReal≤1 := by simpa using ENNReal.toReal_mono one_ne_top hp
  rw [bankCoin,Measure.restrict_apply measurableSet_Iio]
  have he : Iio p.toReal ∩ Icc 0 1=Ico 0 p.toReal := by
    ext t
    simp only [mem_inter_iff,mem_Iio,mem_Icc,mem_Ico]
    constructor
    · intro h; exact ⟨h.2.1,h.1⟩
    · intro h; exact ⟨h.2,h.1,h.2.le.trans h1⟩
  rw [he,Real.volume_Ico,sub_zero,ENNReal.ofReal_toReal hn]

/-- A probability measure on Bool is determined by its success mass. -/
theorem bool_probability_eq {P Q : Measure Bool} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : P {true}=Q {true}) : P=Q := by
  have hc : P {false}=Q {false} := by
    have he : ({true}:Set Bool)ᶜ={false} := by ext b; cases b <;> simp
    rw [←he,measure_compl (MeasurableSet.singleton true) (measure_ne_top _ _),
      measure_compl (MeasurableSet.singleton true) (measure_ne_top _ _),measure_univ,measure_univ,h]
  ext S hS
  by_cases ht : true∈S <;> by_cases hf : false∈S
  · have he : S=univ := by ext b;cases b <;>simp [ht,hf]
    rw [he,measure_univ,measure_univ]
  · have he : S={true} := by ext b;cases b <;>simp [ht,hf]
    rwa [he]
  · have he : S={false} := by ext b;cases b <;>simp [ht,hf]
    rwa [he]
  · have he : S=∅ := by ext b;cases b <;>simp [ht,hf]
    rw [he,measure_empty,measure_empty]

/-- Given a fixed field and record, the independent recruited labels
have exactly the indicator sequence of independent uniform coins
thresholded by their individual conditional success probabilities. -/
theorem bank_indicator_law {X : Type*} [MeasurableSpace X]
    {Z : ℕ→Type*} [∀ n,MeasurableSpace (Z n)]
    (K : (n : ℕ)→Kernel X (Z n)) [∀ n,IsMarkovKernel (K n)]
    (D : (n : ℕ)→Set (Z n)) (hD : ∀ n,MeasurableSet (D n)) (x : X) :
    (Measure.infinitePi (fun n=>K n x)).map (fun z n=>decide (z n∈D n))=
      (Measure.infinitePi (fun _ : ℕ=>bankCoin)).map
        (fun u n=>decide (u n<(K n x (D n)).toReal)) := by
  classical
  have hm (n : ℕ) : Measurable (fun z : Z n=>decide (z∈D n)) := by
    apply measurable_to_bool
    simpa using hD n
  have hcm (n : ℕ) : Measurable (fun u : ℝ=>decide (u<(K n x (D n)).toReal)) := by
    apply measurable_to_bool
    simpa using (measurableSet_Iio : MeasurableSet (Iio (K n x (D n)).toReal))
  rw [Measure.infinitePi_map_pi hm,Measure.infinitePi_map_pi hcm]
  congr 1
  funext n
  haveI : IsProbabilityMeasure ((K n x).map (fun z : Z n=>decide (z∈D n))) :=
    (Measure.isProbabilityMeasure_map_iff (hm n).aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure (bankCoin.map (fun u=>decide (u<(K n x (D n)).toReal))) :=
    (Measure.isProbabilityMeasure_map_iff (hcm n).aemeasurable).2 inferInstance
  apply bool_probability_eq
  rw [Measure.map_apply (hm n) (MeasurableSet.singleton true),Measure.map_apply (hcm n) (MeasurableSet.singleton true)]
  have hpre : (fun z : Z n=>decide (z∈D n)) ⁻¹' {true}=D n := by ext z;simp
  have hpre' : (fun u : ℝ=>decide (u<(K n x (D n)).toReal)) ⁻¹' {true}=Iio (K n x (D n)).toReal := by ext u;simp
  rw [hpre,hpre',bankCoin_lt (measure_le_one)]

end IGBlueprint.Lib.N28_2
