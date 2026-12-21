import IGBlueprint.Lib.N3_2Arc
import IGBlueprint.Lib.N17_2Rev

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N3_2
open IGBlueprint N7_1C

/-- The countably many terminal hits furnished by the stopped
conditional law suffice to identify the reversed simple chord.
Compactness closes the dense target range, and the two swapped
endpoints force the entire source range to be traversed. -/
theorem reversal_of_dense_terminal_hits {a b : RawCurve}
    (ha : Function.Injective a) (hb : Function.Injective b)
    (h0 : a 0=b 1) (h1 : a 1=b 0)
    {D : Set unitInterval} (hD : Dense D)
    (hHit : ∀ t∈D,b t∈range a) :
    (Curve.ofRaw a).rev=Curve.ofRaw b := by
  have hAc : IsClosed (range a) := (isCompact_range a.continuous).isClosed
  have hsub : range b⊆range a := by
    rintro _ ⟨x,rfl⟩
    exact (closure_minimal hHit (hAc.preimage b.continuous)) (hD x)
  obtain ⟨f,hf,hRange⟩ := subarc_range hb ha hsub
  have hf0 : f 0=1 := ha ((hf 0).trans h1.symm)
  have hf1 : f 1=0 := ha ((hf 1).trans h0.symm)
  have hU : uIcc (0:unitInterval) 1=univ := by
    rw [uIcc_of_le (show (0:unitInterval)≤1 from Subtype.coe_le_coe.1 (by norm_num))]
    exact eq_univ_of_forall fun x=>⟨Subtype.coe_le_coe.1 x.2.1,Subtype.coe_le_coe.1 x.2.2⟩
  rw [hf0,hf1,uIcc_comm,hU,image_univ] at hRange
  rw [N17_2Rev.rev_ofRaw]
  have hi : Function.Involutive unitInterval.symm := unitInterval.symm_symm
  have hr : Function.Injective (N17_2Rev.revRaw a) :=
    ha.comp hi.injective
  have hrr : range (N17_2Rev.revRaw a)=range a := by
    change range (a∘unitInterval.symm)=range a
    rw [range_comp,hi.surjective.range_eq,image_univ]
  apply ofRaw_eq_of_range hr hb
  · rw [hrr,←hRange]
  · simpa only [N17_2Rev.revRaw_apply,unitInterval.symm_zero] using h1
  · simpa only [N17_2Rev.revRaw_apply,unitInterval.symm_one] using h0

end IGBlueprint.Lib.N3_2
