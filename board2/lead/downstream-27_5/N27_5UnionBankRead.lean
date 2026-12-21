import IGBlueprint.Lib.N27_5GateFlankTransfer
import IGBlueprint.Lib.N27_5RegularOpeningRead
import IGBlueprint.Lib.N25_5BankHarmonic

/-! The actual union and individual mean fields have their literal
harmonic representatives on the surviving domain. The 25.5
odd-reflection statement, phrased in hvalue on the field difference,
is therefore exactly the difference of these two same-record
representatives. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped N25Bank Classical

namespace IGBlueprint.Lib.N27_5UnionBankRead
open N27_5GroundedBank

/-- The frozen hvalue of the field difference is the difference of
the actual two harmonic representatives on their common survivor. -/
theorem hvalue_sub_eq {U A B : Window} {M M₀ : Fld U} {m m₀ : ℂ→ℝ}
    (hBA : B≤A) (hBU : B≤U)
    (hm : Harmonic (points B) m) (hm₀ : Harmonic (points A) m₀)
    (hM : Represents M (points B) m) (hM₀ : Represents M₀ (points A) m₀) :
    EqOn (hvalue (M-M₀)) (m-m₀) (points B) := by
  have hmSub : Harmonic (points B) (m-m₀) := fun z hz=>(hm z hz).sub (hm₀ z (hBA hz))
  have hRep : Represents (M-M₀) (points B) (m-m₀) := by
    intro φ hφ
    let ψ : Test B := ⟨φ,φ.contDiff,φ.hasCompactSupport,hφ⟩
    have hi : Integrable (fun z=>m z*φ z) :=
      N4_6FieldCompose.integrable_mul_test (N22_1.continuousOn_of_harmonic hm) ψ
    have hi₀ : Integrable (fun z=>m₀ z*φ z) :=
      N4_6FieldCompose.integrable_mul_test ((N22_1.continuousOn_of_harmonic hm₀).mono hBA) ψ
    change M φ-M₀ φ=∫ z,(m z-m₀ z)*φ z
    rw [hM φ hφ,hM₀ φ (hφ.trans hBA)]
    simp_rw [sub_mul]
    exact (integral_sub hi hi₀).symm
  exact fun z hz=>N26_2.hvalue_eq B.isOpen hBU hmSub hRep hz

/-- The genuine odd correction from 25.5 supplies the zero full
boundary approach of the common-and-individual mean difference
on every protected bank point in the selected earlier collar. -/
theorem union_individual_bank_limit {U A B : Window} {M M₀ : Fld U} {m m₀ : ℂ→ℝ}
    (hBA : B≤A) (hBU : B≤U)
    (hm : Harmonic (points B) m) (hm₀ : Harmonic (points A) m₀)
    (hM : Represents M (points B) m) (hM₀ : Represents M₀ (points A) m₀)
    {f : ℂ→ℂ} {r : ℝ} (hMap : MapsTo f (halfDisk r) (points B))
    (hOdd : OddAcrossHyp[r,hvalue (M-M₀)∘f]) {x : ℝ} (hx : x∈Ioo (-r) r) :
    Tendsto (fun z=>m (f z)-m₀ (f z)) (𝓝[H] (x:ℂ)) (𝓝 0) := by
  have hEq := hvalue_sub_eq hBA hBU hm hm₀ hM hM₀
  have hxB : (x:ℂ)∈ball (0:ℂ) r := by
    rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_lt]
    exact hx
  refine (oddAcross_base_limit hOdd hx).congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hxB)] with z hzH hzB
  exact hEq (hMap ⟨hzH,hzB⟩)

/-- The fixed earlier bank collar and the actual unforced opening
may use different disk coordinates. On the same physical field
their correction is still zero after composition with the actual
transition. -/
theorem transport_zero_bank {m m₀ : ℂ→ℝ} {f g T : ℂ→ℂ} {r x y : ℝ}
    (hx : (x:ℂ)∈ball (0:ℂ) r) (hEq : EqOn (f∘T) g (halfDisk r))
    (hT : Tendsto T (𝓝[H] (x:ℂ)) (𝓝[H] (y:ℂ)))
    (hZero : Tendsto (fun z=>m (f z)-m₀ (f z)) (𝓝[H] (y:ℂ)) (𝓝 0)) :
    Tendsto (fun z=>m (g z)-m₀ (g z)) (𝓝[H] (x:ℂ)) (𝓝 0) := by
  refine (hZero.comp hT).congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hx)] with z hzH hzB
  have he := hEq ⟨hzH,hzB⟩
  change f (T z)=g z at he
  simp [he]

end IGBlueprint.Lib.N27_5UnionBankRead

#print axioms IGBlueprint.Lib.N27_5UnionBankRead.hvalue_sub_eq
#print axioms IGBlueprint.Lib.N27_5UnionBankRead.union_individual_bank_limit
#print axioms IGBlueprint.Lib.N27_5UnionBankRead.transport_zero_bank
