import IGBlueprint.Lib.N22_1StopPull
import IGBlueprint.Lib.N22_1AbsoluteRead
import IGBlueprint.Lib.N21_1DiskJointStop
import IGBlueprint.Lib.N21_3Char

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_3 N21_1Pair

/-- The deterministic observation cut truncated at the first exit
is an absolute RecordStop on a law of stopped rays. -/
theorem exit_clock_recordStop {P : Measure PlaneRay} {V : Window}
    (hP : ∀ᵐ e∂P,e∈planeCont ∧ e.stoppedAt V) (t : ℝ) :
    RecordStop P PlaneRay.absolute (fun e=>min t (e.exitTime V)) := by
  refine ⟨aemeasurable_const.min (aemeasurable_exitTime measurable_id (hP.mono fun _ h=>h.1) V),?_⟩
  intro s
  by_cases hts : t ≤ s
  · exact ⟨univ,MeasurableSet.univ,ae_of_all _ fun e=>by simp [hts]⟩
  · refine ⟨(fun e : PlaneRay=>e.absolute s) ⁻¹' hitPast V,
      MeasurableSpace.measurableSet_comap.2 ⟨_,measurableSet_hitPast V,rfl⟩,?_⟩
    filter_upwards [hP] with e he
    change min t (e.exitTime V) ≤ s ↔ e.absolute s∈hitPast V
    rw [min_le_iff,hitPast_absolute_iff he.1 he.2.1 he.2.2.1]
    simp [hts]

/-- Read the truncated capacity from the deterministic stopped history
itself. The version is Borel on all ray codes. -/
def exitClockRead (V : Window) (t : ℝ) (e : PlaneRay) : ℝ :=
  if e∈hitPast V then (planeContinuous e).exitTime V else t

theorem measurable_exitClockRead (V : Window) (t : ℝ) : Measurable (exitClockRead V t) :=
  Measurable.ite (measurableSet_hitPast V) (measurable_exitTime_version V) measurable_const

theorem exitClockRead_absolute {e : PlaneRay} {V : Window} (hc : e∈planeCont)
    (he : e.stoppedAt V) (t : ℝ) :
    exitClockRead V t (e.absolute t)=min t (e.exitTime V) := by
  have hc' : e.absolute t∈planeCont :=
    ⟨⟨hc.1.1.comp (continuous_const.min continuous_id),hc.1.2.comp (continuous_const.min continuous_id)⟩,
      hc.2.comp (continuous_const.min continuous_id)⟩
  unfold exitClockRead
  rw [hitPast_absolute_iff hc he.1 he.2.1]
  by_cases h : e.exitTime V ≤ t
  · rw [if_pos h,min_eq_right h,show planeContinuous (e.absolute t)=e.absolute t from if_pos hc']
    exact exitTime_absolute_of_first h he.1 he.2.1
  · rw [if_neg h,min_eq_left (le_of_not_ge h)]

theorem absolute_min_exit {e : PlaneRay} {V : Window} (he : e.stoppedAt V) (t : ℝ) :
    e.absolute (min t (e.exitTime V))=e.absolute t := by
  have he' : e.absolute (e.exitTime V)=e := he.2.2
  rw [min_comm,←absolute_absolute,he']
  
/-- The two marked records (deterministic cut on a stopped ray, or cut
at the minimum of capacity and the actual exit) generate the same
completed history field. -/
theorem exit_clock_readSigma {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {R : Ω→PlaneRay} {V : Window}
    (hP : ∀ᵐ x∂P,R x∈planeCont ∧ (R x).stoppedAt V) (t : ℝ) :
    readSigma P (fun x=>(min t ((R x).exitTime V),(R x).absolute (min t ((R x).exitTime V)))) =
      readSigma P (fun x=>(R x).absolute t) := by
  let A (x : Ω) := (R x).absolute t
  let B (e : PlaneRay) := (exitClockRead V t e,e)
  have hB : Measurable B := (measurable_exitClockRead V t).prodMk measurable_id
  have he : (fun x=>(min t ((R x).exitTime V),(R x).absolute (min t ((R x).exitTime V))))=ᵐ[P] B∘A := by
    filter_upwards [hP] with x hx
    exact Prod.ext (exitClockRead_absolute hx.1 hx.2 t).symm (absolute_min_exit hx.2 t)
  rw [disk_readSigma_congr he]
  refine le_antisymm (readSigma_mono _ (observed_comp_le hB)) ?_
  change readSigma P (Prod.snd ∘ (B∘A)) ≤ readSigma P (B∘A)
  exact readSigma_mono _ (observed_comp_le measurable_snd)

/-- The absolute history filtration of a stopped law, with the
completed sigma fields used by the frozen conditional prescription. -/
def absoluteExitFiltration {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (R : Ω→PlaneRay) (hP : ∀ᵐ x∂P,R x∈planeCont) : Filtration ℝ mΩ where
  seq t := readSigma P (fun x=>(R x).absolute t)
  mono' := by
    intro s t hst
    let f (e : PlaneRay) := (planeContinuous e).absolute s
    have hf : Measurable f := measurable_absolute_cont measurable_planeContinuous planeContinuous_cont measurable_const
    have he : (fun x=>(R x).absolute s)=ᵐ[P] f∘fun x=>(R x).absolute t := by
      filter_upwards [hP] with x hx
      have hC : (R x).absolute t∈planeCont :=
        ⟨⟨hx.1.1.comp (continuous_const.min continuous_id),hx.1.2.comp (continuous_const.min continuous_id)⟩,
          hx.2.comp (continuous_const.min continuous_id)⟩
      change (R x).absolute s=(planeContinuous ((R x).absolute t)).absolute s
      rw [show planeContinuous ((R x).absolute t)=(R x).absolute t from if_pos hC,
        absolute_absolute,min_eq_right hst]
    change readSigma P (fun x=>(R x).absolute s) ≤ readSigma P (fun x=>(R x).absolute t)
    rw [disk_readSigma_congr he]
    exact readSigma_mono _ (observed_comp_le hf)
  le' t := readSigma_le P _

end IGBlueprint.Lib.N22_1
