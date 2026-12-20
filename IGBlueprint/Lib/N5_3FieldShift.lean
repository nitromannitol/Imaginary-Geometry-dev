import IGBlueprint.Lib.N4_1Mk
import InteractingSLE.Impl.ForceBoundaryData
import IGBlueprint.Lib.N7_1Heights

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology

namespace IGBlueprint.Lib.N5_3
open IGBlueprint

/-- Subtracting a constant from a continuous harmonic mean shifts its field
law; the centered zero-boundary field is identical. -/
private theorem continuous_gffLaw_sub_const {m : ℂ → ℝ} (hm : ContinuousOn m (points hWin))
    (c : ℝ) : gffLaw hWin (fun z => m z-c) =
      (gffLaw hWin m).map (fun T => shift T (-c)) := by
  have hml : LocallyIntegrableOn m (points hWin) :=
    hm.locallyIntegrableOn N1_1.isOpen_H.measurableSet
  have hc : LocallyIntegrableOn (fun _ : ℂ => -c) (points hWin) := locallyIntegrableOn_const _
  have hmc : LocallyIntegrableOn (fun z => m z-c) (points hWin) := by
    have e : (fun z => m z-c) = m + fun _ => -c := by funext z; simp [sub_eq_add_neg]
    rw [e]
    exact hml.add hc
  have hreg : regular hWin (fun z => m z-c) = regular hWin m + regular hWin (fun _ => -c) :=
    N25_2.fld_ext fun φ => by
      rw [N25_2.regular_apply hmc, ContinuousLinearMap.add_apply, N25_2.regular_apply hml,
        N25_2.regular_apply hc, ←integral_add]
      · congr 1; funext z; ring
      · exact N25_2.integrable_mul_test hm φ
      · exact N25_2.integrable_mul_test continuousOn_const φ
  obtain ⟨hprob,_,hZ⟩ := (N25_2.gff_iff hml).1 (N25_2.gff_gffLaw N4_1.hWin_adm' hml)
  have he : (fun T : HField => shift T (-c)-regular hWin (fun z => m z-c)) =
      fun T => T-regular hWin m := by
    funext T
    rw [hreg]
    unfold shift
    abel
  have hG : GFF (gffLaw hWin m) (fun T => shift T (-c)) (fun z => m z-c) := by
    apply (N25_2.gff_iff hmc).2
    refine ⟨hprob,N25_2.measurable_add_fld _,?_⟩
    rw [he]
    exact hZ
  exact (N4_1.map_eq_gffLaw' hmc hG).symm

/-- The field law of a word whose heights differ by a constant is the actual
translated field law, even if the two words have different passive marks. -/
theorem field_shift_of_diffBy {k d : ℝ} {w v : Word} (h : DiffBy k d w v) :
    v.field k = (w.field k).map (fun T => shift T (-d)) := by
  let S := w.marks ∪ v.marks
  have hfin : S.Finite := (N7_1H.finite_marks w).union (N7_1H.finite_marks v)
  have hw := N4_1.mean_spec' k w
  have hv := N4_1.mean_spec' k v
  have h₁ : InteractingSLE.IsBoundedHarmonicExtension (v.heights k) S
      (fun z => w.mean k z-d) := by
    obtain ⟨hh,⟨C,hC⟩,hl⟩ := hw
    refine ⟨fun z hz => (hh z hz).sub (InnerProductSpace.harmonicAt_const _),
      ⟨C+|d|,fun z hz => (abs_sub _ _).trans (add_le_add (hC z hz) le_rfl)⟩,?_⟩
    intro x hx
    have hx' : x ∉ w.marks := fun hm => hx (Or.inl hm)
    have he := (hl x hx').sub_const d
    rwa [h x hx,add_sub_cancel_right] at he
  have h₂ : InteractingSLE.IsBoundedHarmonicExtension (v.heights k) S (v.mean k) :=
    ⟨hv.1,hv.2.1,fun x hx => hv.2.2 x (fun hm => hx (Or.inr hm))⟩
  have he := InteractingSLE.Impl.eqOn_of_isBoundedHarmonicExtension hfin h₁ h₂
  unfold Word.field
  rw [←continuous_gffLaw_sub_const hw.1.continuousOn d]
  have e : ∀ φ : HTest, ∫ x, v.mean k x * φ x =
      ∫ x, (fun z => w.mean k z-d) x * φ x := fun φ => by
    congr 1
    funext x
    by_cases hx : x ∈ points hWin
    · rw [he hx]
    · have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hx (φ.tsupport_subset hm)
      rw [hz,mul_zero,mul_zero]
  unfold gffLaw GFF
  simp_rw [e]

end IGBlueprint.Lib.N5_3
