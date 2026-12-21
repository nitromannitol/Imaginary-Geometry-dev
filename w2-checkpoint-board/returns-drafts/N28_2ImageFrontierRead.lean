import IGBlueprint.Lib.N28_2VariableExitCut
import QuantumZipper.Proofs.Complex.BasicsUnivalent

set_option autoImplicit false
noncomputable section

open Set Topology MeasureTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N21_2 N20_0

/-- The image of a relatively compact interior frontier is the
frontier of the image window. Its entire boundary is determined
by images of a fixed countable dense sequence of boundary points,
so a varying actual chart has a Borel boundary read. -/
theorem exists_image_frontier_read {X : Type*} [MeasurableSpace X]
    {V C : Window} (hVC : insideCompactly V C)
    (hV : (frontier (points V)).Nonempty)
    (f : X→ℂ→ℂ) (hf : ∀ z∈points C,Measurable fun x=>f x z) :
    ∃ Z : ℕ→X→ℂ,(∀ n,Measurable (Z n)) ∧
      ∀ x,DifferentiableOn ℂ (f x) (points C) → InjOn (f x) (points C) →
        closure (range (fun n=>Z n x))=frontier (points (win (f x '' points V))) := by
  letI : Nonempty (frontier (points V)) := hV.to_subtype
  let d := denseSeq (frontier (points V))
  let Z := fun n x=>f x (d n)
  have hSub : frontier (points V)⊆points C := frontier_subset_closure.trans hVC.2
  have hVsub : points V⊆points C := subset_closure.trans hVC.2
  refine ⟨Z,fun n=>hf _ (hSub (d n).2),?_⟩
  intro x hd hi
  let F := f x
  have hFC : ContinuousOn F (closure (points V)) := hd.continuousOn.mono hVC.2
  have hOpen : IsOpen (F '' points V) :=
    QuantumZipper.CA.isOpen_image_of_injOn C.isOpen hd hi V.isOpen hVsub
  have hCl : closure (F '' points V)=F '' closure (points V) := by
    apply Subset.antisymm
    · exact closure_minimal (image_mono subset_closure) (hVC.1.image_of_continuousOn hFC).isClosed
    · rintro _ ⟨z,hz,rfl⟩
      have h := (hFC z hz).mono subset_closure
      exact h.mem_closure_image hz
  have hFr : frontier (points (win (F '' points V)))=F '' frontier (points V) := by
    change frontier (interior (F '' points V))=_
    rw [hOpen.interior_eq,frontier,hOpen.interior_eq,hCl,frontier,V.isOpen.interior_eq]
    ext y
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,hout⟩
      exact ⟨z,⟨hz,fun h=>hout ⟨z,h,rfl⟩⟩,rfl⟩
    · rintro ⟨z,⟨hz,hout⟩,rfl⟩
      refine ⟨⟨z,hz,rfl⟩,?_⟩
      rintro ⟨w,hw,he⟩
      exact hout ((hi (hVsub hw) (hVC.2 hz) he) ▸ hw)
  have hCompact : IsCompact (frontier (points V)) :=
    hVC.1.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hFf : ContinuousOn F (frontier (points V)) := hd.continuousOn.mono hSub
  rw [hFr]
  apply Subset.antisymm
  · exact closure_minimal (by rintro _ ⟨n,rfl⟩;exact ⟨d n,(d n).2,rfl⟩)
      (hCompact.image_of_continuousOn hFf).isClosed
  · let F₀ := fun z : frontier (points V)=>F z
    have hF₀ : Continuous F₀ := continuousOn_iff_continuous_restrict.1 hFf
    have h := hF₀.range_subset_closure_image_dense (denseRange_denseSeq (frontier (points V)))
    rintro _ ⟨z,hz,rfl⟩
    have hz' := h (show F z∈range F₀ from ⟨⟨z,hz⟩,rfl⟩)
    simpa only [←range_comp,F₀,Function.comp_apply,Z] using hz'

/-- A fixed physical compact-exit code can be clipped to the
record-dependent image of a normalized compact trial window,
before applying the deterministic marked change of coordinates. -/
theorem exists_record_trial_clip {X : Type*} [MeasurableSpace X]
    {V C : Window} (hVC : insideCompactly V C)
    (hV : (frontier (points V)).Nonempty)
    (f : X→ℂ→ℂ) (hf : ∀ z∈points C,Measurable fun x=>f x z) :
    ∃ R : X×PlaneCode→PlaneCode,Measurable R ∧
      ∀ x,DifferentiableOn ℂ (f x) (points C) → InjOn (f x) (points C) →
        ∀ O : Window,let W := win (f x '' points V)
        0∈points W → W≤O →
        ∀ e : PlaneRay,e∈planeCont → e.stoppedAt O → Tendsto e.η atBot (𝓝 0) →
          R (x,encodePlane e)=encodePlane (e.exitRay W) := by
  obtain ⟨Z,hZ,hRead⟩ := exists_image_frontier_read hVC hV f hf
  obtain ⟨R,hR,hEq⟩ := exists_variable_exit_cut
    (fun y : X×PlaneCode=>decodePlane y.2) (measurable_decodePlane.comp measurable_snd)
    (fun y=>decodePlane_cont y.2) (fun n y=>Z n y.1) (fun n=>(hZ n).comp measurable_fst)
  refine ⟨R,hR,?_⟩
  intro x hd hi O W hW0 hWO e he hStop h₀
  have h := hEq (x,encodePlane e) W O hW0 hWO (hRead x hd hi)
  simpa only [decodePlane_encode he] using h (by simpa only [decodePlane_encode he] using hStop)
    (by simpa only [decodePlane_encode he] using h₀)


end IGBlueprint.Lib.N28_2
