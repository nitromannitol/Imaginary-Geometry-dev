import IGBlueprint.Lib.N21_3KRead
import IGBlueprint.Lib.N20_2ColD

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open TopologicalSpace (NonemptyCompacts)

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N21_3
attribute [local instance] N21_3.ncSigma N21_3.ncBorel

/-- The relative absolute argument read is jointly Borel in the
record-dependent physical chart, inverse derivative lift, and
the two actual hull readings. Its unit-circle value is obtained
from the same fixed radial sequence as the actual marked-image
construction. Only eventual evaluations in the common analytic
collar matter at the boundary. -/
theorem exists_variable_boundary_read {X : Type*} [MeasurableSpace X]
    (f : X×ℂ→ℂ) (a : X×ℂ→ℝ) (hf : Measurable f) (ha : Measurable a)
    (F I Q L : NonemptyCompacts ℂ×ℂ→ℂ)
    (hF : Measurable F) (hI : Measurable I) (hQ : Measurable Q) (hL : Measurable L) :
    ∃ B : X×((NonemptyCompacts ℂ×NonemptyCompacts ℂ)×ℂ)→ℝ,Measurable B ∧
      ∀ x K K' q b,
        let w := N20_2.rseq q
        let y := fun n=>f (x,(F (K,w n))⁻¹)
        let v := fun n=>I (K',(y n)⁻¹)
        Tendsto (fun n=>2*(Q (K',v n)-Q (K,w n)).im-
          (L (K',v n)-L (K,w n)).im+a (x,y n)) atTop (𝓝 b) →
        B (x,(K,K'),q)=b := by
  let Z := X×((NonemptyCompacts ℂ×NonemptyCompacts ℂ)×ℂ)
  let A (z : Z) := (z.2.1.1,z.2.2)
  let Y (z : Z) := f (z.1,(F (A z))⁻¹)
  let V (z : Z) := I (z.2.1.2,(Y z)⁻¹)
  let D (z : Z) := (z.2.1.2,V z)
  have hA : Measurable A := measurable_snd.fst.fst.prodMk measurable_snd.snd
  have hY : Measurable Y := hf.comp (measurable_fst.prodMk (hF.comp hA).inv)
  have hV : Measurable V := hI.comp (measurable_snd.fst.snd.prodMk hY.inv)
  have hD : Measurable D := measurable_snd.fst.snd.prodMk hV
  let R (z : Z) := 2*(Q (D z)-Q (A z)).im-(L (D z)-L (A z)).im+a (z.1,Y z)
  have hR : Measurable R :=
    (((Complex.continuous_im.measurable.comp ((hQ.comp hD).sub (hQ.comp hA))).const_mul 2).sub
      (Complex.continuous_im.measurable.comp ((hL.comp hD).sub (hL.comp hA)))).add
      (ha.comp (measurable_fst.prodMk hY))
  have hr (n : ℕ) : Measurable (fun z : Z=>R (z.1,z.2.1,N20_2.rseq z.2.2 n)) :=
    hR.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk
      ((continuous_const.mul continuous_id).measurable.comp measurable_snd.snd)))
  obtain ⟨B,hB,hBe⟩ := exists_measurable_seq_limit
    (fun n=>Complex.continuous_ofReal.measurable.comp (hr n))
  refine ⟨fun z=>(B z).re,Complex.continuous_re.measurable.comp hB,?_⟩
  intro x K K' q b w y v hlim
  have h := hBe (x,(K,K'),q) (b:ℂ)
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim)
  rw [h,Complex.ofReal_re]

end IGBlueprint.Lib.N28_2
