import IGBlueprint.Lib.N14_1
import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.N4_1Corr
import InteractingSLE.Impl.ForceBoundaryData

/-! The actual field law after the zero-position angle increments used by
`SwitchState.turn`, retaining the original marks. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N42_1TurnField

open IGBlueprint.Lib.N14_1

/-- The side-labelled zero marks of an angle change do not alter the set of
physical marked vertices. -/
theorem turn_marks (w : Word) (a b : ℝ) : (w.more a b).marks = w.marks := by
  have hL : range (w.more a b).xL = insert 0 (range w.xL) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      cases i using Fin.cases with
      | zero => exact Or.inl rfl
      | succ j => exact Or.inr ⟨j,rfl⟩
    · rintro (rfl|⟨j,rfl⟩)
      · exact ⟨⟨0,Nat.zero_lt_succ _⟩,rfl⟩
      · exact ⟨j.succ,rfl⟩
  have hR : range (w.more a b).xR = insert 0 (range w.xR) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      cases i using Fin.cases with
      | zero => exact Or.inl rfl
      | succ j => exact Or.inr ⟨j,rfl⟩
    · rintro (rfl|⟨j,rfl⟩)
      · exact ⟨⟨0,Nat.zero_lt_succ _⟩,rfl⟩
      · exact ⟨j.succ,rfl⟩
  unfold Word.marks InteractingSLE.forceJumpSet
  rw [hL,hR]
  ext x
  simp only [mem_insert_iff,mem_union]
  tauto

/-- The exact angle increments shift the harmonic mean on the half plane. -/
theorem turn_mean {k : ℝ} (hk : 0 < k) (w : Word) (a : ℝ) :
    EqOn ((w.more (-(a/lam k)) (a/lam k)).mean k)
      (fun z => w.mean k z+a) H := by
  have hl : lam k ≠ 0 := (div_pos Real.pi_pos (Real.sqrt_pos.2 hk)).ne'
  have he (x : ℝ) : (w.more (-(a/lam k)) (a/lam k)).heights k x = w.heights k x+a := by
    rw [heights_more]
    have hla : lam k * (a/lam k) = a := by rw [mul_comm,div_mul_cancel₀ _ hl]
    split_ifs
    · rw [mul_neg,sub_neg_eq_add,hla]
    · rw [hla]
  obtain ⟨hh,⟨C,hC⟩,hlim⟩ := N4_1.mean_spec' k w
  have hu : InteractingSLE.IsBoundedHarmonicExtension
      ((w.more (-(a/lam k)) (a/lam k)).heights k)
      (w.more (-(a/lam k)) (a/lam k)).marks (fun z => w.mean k z+a) := by
    refine ⟨fun z hz => (hh z hz).add (InnerProductSpace.harmonicAt_const a),
      ⟨C+|a|,fun z hz => (abs_add_le _ _).trans (add_le_add (hC z hz) le_rfl)⟩,?_⟩
    intro x hx
    rw [he]
    exact (hlim x (by rwa [turn_marks] at hx)).add_const a
  let v := w.more (-(a/lam k)) (a/lam k)
  have hv : v.marks.Finite := ((finite_range _).union (finite_range _)).insert 0
  exact InteractingSLE.Impl.eqOn_of_isBoundedHarmonicExtension hv hu (N4_1.mean_spec' k v)

/-- The exact shift of the field changes the word by the two angle
increments at the marked origin. -/
theorem field_turn {k : ℝ} (hk : 0 < k) (w : Word) (θ φ : ℝ) :
    (w.more (-((φ-θ)*chi k/lam k)) ((φ-θ)*chi k/lam k)).field k =
      (w.field k).map (fun h => shift h ((φ-θ)*chi k)) := by
  let a := (φ-θ)*chi k
  let v := w.more (-(a/lam k)) (a/lam k)
  have hm := N4_1.locInt_mean' k w
  have ha : LocallyIntegrableOn (fun _ : ℂ => a) (points hWin) := locallyIntegrableOn_const _
  have hG := N25_2.gff_gffLaw N4_1.hWin_adm' hm
  have hG' : GFF (w.field k) (fun h => shift h a) (v.mean k) := by
    refine ⟨hG.1,N25_2.measurable_add_fld _,?_⟩
    have hproc : (fun (test : HTest) (h : HField) => shift h a test - ∫ z, v.mean k z * test z) =
        (fun test h => h test - ∫ z, w.mean k z * test z) := by
      funext test h
      have he : ∫ z, v.mean k z * test z = ∫ z, (w.mean k z+a)*test z := by
        congr 1
        funext z
        by_cases hz : z ∈ H
        · rw [turn_mean hk w a hz]
        · have h0 : test z = 0 := image_eq_zero_of_notMem_tsupport fun hp => hz (test.tsupport_subset hp)
          rw [h0,mul_zero,mul_zero]
      have hi := N4_1.integrable_mul_test_locW hm test
      have hi' : Integrable (fun z : ℂ => a * test z) :=
        (test.continuous.integrable_of_hasCompactSupport test.hasCompactSupport).const_mul a
      have hsum : ∫ z, (w.mean k z+a)*test z = (∫ z, w.mean k z*test z)+(∫ z, a*test z) := by
        simp only [add_mul]
        exact integral_add hi hi'
      rw [he,hsum]
      change h test + regular hWin (fun _ => a) test - ((∫ z, w.mean k z*test z)+(∫ z, a*test z)) = _
      rw [N25_2.regular_apply ha]
      ring
    rw [hproc]
    exact hG.2.2
  exact (N4_1.map_eq_gffLaw' (N4_1.locInt_mean' k v) hG').symm

end IGBlueprint.Lib.N42_1TurnField

#print axioms IGBlueprint.Lib.N42_1TurnField.turn_marks
#print axioms IGBlueprint.Lib.N42_1TurnField.turn_mean
#print axioms IGBlueprint.Lib.N42_1TurnField.field_turn
