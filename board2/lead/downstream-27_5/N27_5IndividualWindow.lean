import IGBlueprint.Lib.N22_1Clip
import IGBlueprint.Lib.N22_1AbsoluteRead
import IGBlueprint.Lib.N21_3Char

/-! The physical individual survivor is a Borel function of its
actual marked cut, using the rational-sample argument for the
complement reader. This uses the complete trace including its seed. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N27_5IndividualWindow
open N22_1 N20_0

def readSet (z : ℂ) (r : ℝ×PlaneRay) : Set ℂ :=
  (fun w=>w+z) '' insert 0 (range fun q : ℚ=>r.2.η q)

def read (U : Window) (z : ℂ) (r : ℝ×PlaneRay) : Window :=
  win (points U\closure (readSet z r))

theorem points_read (U : Window) (z : ℂ) (r : ℝ×PlaneRay) :
    points (read U z r)=points U\closure (readSet z r) :=
  (U.isOpen.sdiff isClosed_closure).interior_eq

theorem measurable_read (U : Window) (z : ℂ) : Measurable (read U z) := by
  refine measurable_generateFrom ?_
  rintro _ ⟨O,hO,rfl⟩
  have he : read U z ⁻¹' {V : Window | (O\points V).Nonempty}=
      {r | (O\points U).Nonempty ∨ z∈O ∨ ∃ q : ℚ,r.2.η q+z∈O} := by
    ext r
    simp only [mem_preimage,mem_setOf_eq,points_read]
    have hsplit : O\(points U\closure (readSet z r))=
        (O\points U)∪(O∩closure (readSet z r)) := by ext w; simp;tauto
    rw [hsplit,union_nonempty,inter_comm O,closure_inter_open_nonempty_iff hO,inter_comm]
    have hhit : (O∩readSet z r).Nonempty ↔ z∈O ∨ ∃ q : ℚ,r.2.η q+z∈O := by
      constructor
      · rintro ⟨w,hwO,y,hy,rfl⟩
        rcases hy with rfl|⟨q,rfl⟩
        · left
          simpa using hwO
        · exact Or.inr ⟨q,hwO⟩
      · rintro (hz|⟨q,hq⟩)
        · exact ⟨z,hz,0,mem_insert _ _,by simp⟩
        · exact ⟨_,hq,_,mem_insert_of_mem _ ⟨q,rfl⟩,rfl⟩
    rw [hhit]
  rw [he]
  have hm (q : ℚ) : Measurable (fun r : ℝ×PlaneRay=>r.2.η q+z) :=
    ((measurable_pi_apply (q:ℝ)).comp (measurable_planeη.comp measurable_snd)).add_const z
  exact (MeasurableSet.const ((O\points U).Nonempty)).union
    ((MeasurableSet.const (z∈O)).union (measurableSet_setOfPred.2
      (Measurable.exists fun q : ℚ=>measurableSet_setOfPred.1 (hm q hO.measurableSet))))

/-- A single actual stopped absolute ray has the closed trace
recovered from its rational samples, including its true seed. -/
theorem points_read_absolute (U : Window) (z : ℂ) {e : PlaneRay} (t : ℝ)
    (hc : Continuous e.η) (hK : IsClosed (e.trace t)) :
    points (read U z (t,e.absolute t))=points U\(fun w=>w+z) '' e.trace t := by
  let F (w : ℂ) := w+z
  let S := readSet z (t,e.absolute t)
  have hS : S=F '' insert 0 (range fun q : ℚ=>e.η (min t q)) := rfl
  have hsub : insert 0 (range fun q : ℚ=>e.η (min t q))⊆e.trace t := by
    rintro w (rfl|⟨q,rfl⟩)
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ ⟨_,min_le_left _ _,rfl⟩
  have hrev : e.trace t⊆closure (insert 0 (range fun q : ℚ=>e.η (min t q))) := by
    rintro w (rfl|⟨s,hs,rfl⟩)
    · exact subset_closure (mem_insert _ _)
    · have hDense : range (fun s : ℝ=>e.η (min t s))⊆
          closure (range fun q : ℚ=>e.η (min t q)) := by
        rw [←image_univ,←Rat.denseRange_cast.closure_range]
        refine (image_closure_subset_closure_image (hc.comp (continuous_const.min continuous_id))).trans
          (closure_mono ?_)
        rintro _ ⟨_,⟨q,rfl⟩,rfl⟩
        exact ⟨q,rfl⟩
      exact (closure_mono (subset_insert _ _)) (hDense ⟨s,by rw [min_eq_right hs]⟩)
  have hF : Continuous F := continuous_id.add continuous_const
  have hClosed : IsClosed (F '' e.trace t) := (Homeomorph.addRight z).isClosedMap _ hK
  have hEq : closure S=F '' e.trace t := by
    rw [hS]
    refine le_antisymm (closure_minimal (image_mono hsub) hClosed) ?_
    exact (image_mono hrev).trans (image_closure_subset_closure_image hF)
  rw [points_read]
  change points U\closure S=_
  rw [hEq]

/-- A Borel function of an actual record is recorded for its completed
observation algebra, even when a prior record has only an AE version. -/
theorem recorded_comp {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] {P : Measure Ω} {R : Ω→X} (hR : AEMeasurable R P)
    {F : X→Y} (hF : Measurable F) : Recorded P (readSigma P R) (F∘R) := by
  refine ⟨hF.comp_aemeasurable hR,?_⟩
  intro B hB
  let R' := hR.mk R
  have hRead : Measurable[readSigma P R] R' := by
    intro S hS
    refine MeasurableSpace.measurableSet_generateFrom
      ⟨hR.measurable_mk hS,R ⁻¹' S,⟨S,hS,rfl⟩,?_⟩
    filter_upwards [hR.ae_eq_mk] with x hx
    simp only [mem_preimage,hx]
  refine ⟨(F∘R') ⁻¹' B,(hF.comp hRead) hB,?_⟩
  filter_upwards [hR.ae_eq_mk] with x hx
  simp [R',hx]

theorem recorded_read {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Window} {z : ℂ} {R : Ω→ℝ×PlaneRay} (hR : AEMeasurable R P) :
    Recorded P (readSigma P R) (read U z∘R) :=
  recorded_comp hR (measurable_read U z)

end IGBlueprint.Lib.N27_5IndividualWindow

#print axioms IGBlueprint.Lib.N27_5IndividualWindow.measurable_read
#print axioms IGBlueprint.Lib.N27_5IndividualWindow.points_read_absolute
#print axioms IGBlueprint.Lib.N27_5IndividualWindow.recorded_comp
#print axioms IGBlueprint.Lib.N27_5IndividualWindow.recorded_read
