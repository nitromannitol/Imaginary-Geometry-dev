import IGBlueprint.CommonGate
import IGBlueprint.Lib.N4_3

/-! A field with two simultaneous carried bank readings identifies
both actual scalar limits. The reversal difference is κλ, strictly
positive, so two opposite directed descriptions of one arc cannot
belong to the same locally read distribution. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Real

namespace IGBlueprint.Lib.N27_5BankComparison

/-- Exact limit uniqueness for the same countable bank-test sequence. -/
theorem equal_bank_read {U : Window} {h g : Fld U} (he : h=g) (φ : ℕ→Test U) {a b : ℝ}
    (ha : Tendsto (fun n=>h (φ n)) atTop (𝓝 a)) (hb : Tendsto (fun n=>g (φ n)) atTop (𝓝 b)) : a=b := by
  subst g
  exact tendsto_nhds_unique ha hb

/-- Both common-side physical readings agree, even if the two
prescriptions were initially obtained from different coupled laws. -/
theorem both_bank_reads {U : Window} {h g : Fld U} (he : h=g) (φ : Side→ℕ→Test U) {v w : Side→ℝ}
    (hv : ∀ e,Tendsto (fun n=>h (φ e n)) atTop (𝓝 (v e)))
    (hw : ∀ e,Tendsto (fun n=>g (φ e n)) atTop (𝓝 (w e))) : v=w := by
  funext e
  exact equal_bank_read he (φ e) (hv e) (hw e)

/-- The bank jump obstruction uses the genuine signed period. -/
theorem gap_reversal {k : ℝ} (hk : 0<k) : 4*lam k-period k=k*lam k := by
  have hL := N4_3.lam_pos hk
  have hP := (div_eq_iff hL.ne').1 (N4_3.period_div_lam hk)
  linear_combination -hP

/-- In the common half-disk chart the two side differences on a
reversed traversal cannot both vanish. This is the exact algebraic
part of IG.tex 11534–11545, after transport of the true secant lift. -/
theorem no_reversed_bank_difference {k c : ℝ} (hk : flowing k)
    (hleft : c-2*lam k=0) (hright : c+2*lam k-period k=0) : False := by
  have h := gap_reversal hk.1
  have hp := mul_pos hk.1 (N4_3.lam_pos hk.1)
  linarith

/-- A shared directed interval in an equal local field has matched
height; a reversed interval with the calculated carried bank values
is impossible. The antecedents are literal simultaneous readings of
an original field, so no extra law is introduced. -/
theorem compare_carried_banks {U : Window} {h g : Fld U} (he : h=g) (φ : Side→ℕ→Test U)
    {k c : ℝ} (hk : flowing k) {a b : Side→ℝ} {forward : Bool}
    (ha : ∀ e,Tendsto (fun n=>h (φ e n)) atTop (𝓝 (a e)))
    (hb : ∀ e,Tendsto (fun n=>g (φ e n)) atTop (𝓝 (b e)))
    (hdiff : if forward then a .left-b .left=c ∧ a .right-b .right=c
      else a .left-b .left=c-2*lam k ∧ a .right-b .right=c+2*lam k-period k) :
    forward=true ∧ c=0 := by
  have hEq := both_bank_reads he φ ha hb
  cases forward
  · simp only [Bool.false_eq_true,if_false] at hdiff
    rw [hEq,sub_self,sub_self] at hdiff
    exact (no_reversed_bank_difference hk hdiff.1.symm hdiff.2.symm).elim
  · simp only [if_true] at hdiff
    rw [hEq,sub_self,sub_self] at hdiff
    exact ⟨rfl,hdiff.1.symm⟩

/-- The signed rule alone rules out a crossing at a contact with
congruent ordinary residues. The strict bounds have width less than
a whole period on either possible signed crossing side. -/
theorem equal_residue_no_cross {k : ℝ} (hk : flowing k) {a b : Passage} {s t : ℝ}
    (h0 : a.raises b k 0) (hr : a.rule b k s t) : ∀ e,¬a.crossesAt b s t e := by
  have hχ : 0<chi k := by
    change 0<2/Real.sqrt k-Real.sqrt k/2
    have hp := Real.sqrt_pos.2 hk.1
    apply sub_pos.2
    apply (lt_div_iff₀ hp).2
    nlinarith [Real.sq_sqrt hk.1.le,hk.2]
  have hP : 0<period k := by unfold period;positivity
  rintro e hc
  obtain ⟨d,hs,hd⟩ := hr.2.2 e hc
  obtain ⟨i,hi⟩ := (hr.2.1 e d hs).2.1
  obtain ⟨j,hj⟩ := h0
  have he : d=((i-j:ℤ):ℝ)*period k := by push_cast;linarith
  have habs : |d|<period k := by
    cases e <;> simp [Side.sign] at hd
    all_goals unfold period;rw [abs_lt];constructor <;> linarith [hd.1,hd.2,Real.pi_pos.mul_pos hχ]
  have hins : |((i-j:ℤ):ℝ)|<1 := by
    rw [he,abs_mul,abs_of_pos hP] at habs
    apply lt_of_mul_lt_mul_right (show |((i-j:ℤ):ℝ)|*period k<1*period k by simpa using habs) hP.le
  have hzero : i-j=0 := by
    rw [abs_lt] at hins
    have h1 : -1<i-j := by exact_mod_cast hins.1
    have h2 : i-j<1 := by exact_mod_cast hins.2
    omega
  rw [hzero,Int.cast_zero,zero_mul] at he
  rw [he,mul_zero] at hd
  exact (lt_irrefl _ hd.2)

end IGBlueprint.Lib.N27_5BankComparison

#print axioms IGBlueprint.Lib.N27_5BankComparison.equal_bank_read
#print axioms IGBlueprint.Lib.N27_5BankComparison.both_bank_reads
#print axioms IGBlueprint.Lib.N27_5BankComparison.gap_reversal
#print axioms IGBlueprint.Lib.N27_5BankComparison.no_reversed_bank_difference
#print axioms IGBlueprint.Lib.N27_5BankComparison.compare_carried_banks
#print axioms IGBlueprint.Lib.N27_5BankComparison.equal_residue_no_cross
