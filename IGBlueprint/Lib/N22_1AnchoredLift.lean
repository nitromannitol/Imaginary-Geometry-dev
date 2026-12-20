import IGBlueprint.Lib.N22_1PastLift
import IGBlueprint.Lib.N22_1LiftGeometry

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3

/-- The absolute driver lift whose integer index at the anchor is fixed. -/
def anchoredRay (a : ℝ) (i : ℤ) (e : PlaneRay) : PlaneRay := liftRay e (i-e.index a)

theorem noLift_circle (e : PlaneRay) (s : ℝ) :
    (fun u=>(cis ((e.noLift s).U u),(e.noLift s).X u,(e.noLift s).η u))=e.past s := by
  funext u
  have h := index_spec e s
  have he : (e.noLift s).U u=e.U (min s u)+2*π*(-e.index s:ℤ) := by
    change fracTurn (e.U s)+(e.U (min u s)-e.U s)=_
    rw [min_comm u s]
    unfold fullTurn at h
    push_cast
    linarith
  change (cis ((e.noLift s).U u),e.X (min s u),e.η (min s u))=(cis (e.U (min u s)),e.X (min u s),e.η (min u s))
  rw [he,N21_2.cis_add,N21_2.cis_int,mul_one,min_comm u s]

theorem noLift_cont {e : PlaneRay} (he : e∈planeCont) (s : ℝ) : e.noLift s∈planeCont := by
  refine ⟨⟨?_,he.1.2.comp (continuous_const.min continuous_id)⟩,he.2.comp (continuous_const.min continuous_id)⟩
  exact continuous_const.add ((he.1.1.comp (continuous_id.min continuous_const)).sub continuous_const)

theorem noLift_norm (e : PlaneRay) (s : ℝ) : (e.noLift s).U s=fracTurn ((e.noLift s).U s) := by
  simp only [PlaneRay.noLift,min_self,sub_self,add_zero]
  change fracTurn (e.U s)=(cis (fracTurn (e.U s))).arg
  rw [N21_3.cis_fracTurn']
  rfl

theorem anchoredRay_absolute {e : PlaneRay} {a s : ℝ} (ha : a ≤ s) (i : ℤ) :
    (anchoredRay a i e).absolute s=anchoredRay a i (e.noLift s) := by
  have hi : (e.noLift s).index a=e.index a-e.index s := by
    have h := liftRay_index (e.noLift s) (e.index s) a
    have he := liftRay_noLift e 0 s
    have h0 : liftRay e 0=e := by cases e; simp [liftRay]
    rw [h0,add_zero] at he
    rw [←he] at h
    have h' : (e.absolute s).index a=e.index a := by
      unfold PlaneRay.index
      simp [PlaneRay.absolute,min_eq_right ha]
    rw [h'] at h
    omega
  unfold anchoredRay
  rw [hi,liftRay_noLift]
  congr 1
  omega

/-- For a later time, the absolute retained history with a fixed anchor
index is reconstructed measurably from the quotient retained history. -/
theorem exists_anchored_history_read (a s : ℝ) (ha : a ≤ s) (i : ℤ) :
    ∃ D : PlanePast→PlaneRay,Measurable D ∧ ∀ e∈planeCont,
      D (e.past s)=(anchoredRay a i e).absolute s := by
  obtain ⟨D,hD,h⟩ := exists_past_lift
  let E (z : PlanePast) := planeContinuous (D (s,z))
  have hE : Measurable E := measurable_planeContinuous.comp (hD.comp (measurable_const.prodMk measurable_id))
  have hC (z : PlanePast) : E z∈planeCont := planeContinuous_cont _
  have hI : Measurable (fun z=>i-(E z).index a) := by
    simp_rw [turnIndex_eq]
    exact measurable_const.sub (measurable_turnIndex.comp (measurable_planeEval hE hC measurable_const).1)
  refine ⟨fun z=>anchoredRay a i (E z),measurable_liftRay hE hC hI,?_⟩
  intro e he
  have heq := h s (e.noLift s) (noLift_cont he s) (noLift_norm e s)
  rw [noLift_circle] at heq
  have hE' : E (e.past s)=e.noLift s := by simp [E,heq,planeContinuous,noLift_cont he s]
  change anchoredRay a i (E (e.past s))=(anchoredRay a i e).absolute s
  rw [hE',anchoredRay_absolute ha]

theorem aemeasurable_anchoredRay {P : Measure PlaneRay} (hP : ∀ᵐ e∂P,e∈planeCont)
    (a : ℝ) (i : ℤ) : AEMeasurable (anchoredRay a i) P := by
  have hc : ∀ e : PlaneRay,planeContinuous e∈planeCont := planeContinuous_cont
  have hj : Measurable (fun e : PlaneRay=>i-(planeContinuous e).index a) := by
    simp_rw [turnIndex_eq]
    exact measurable_const.sub (measurable_turnIndex.comp (measurable_planeEval measurable_planeContinuous hc measurable_const).1)
  refine (measurable_liftRay measurable_planeContinuous hc hj).aemeasurable.congr ?_
  filter_upwards [hP] with e he
  simp [planeContinuous,he,anchoredRay]

/-- Fixing the index at an earlier deterministic cut turns every absolute
stopping rule truncated at that cut into a quotient stopping rule. -/
theorem anchored_recordStop {P : Measure PlaneRay} (hP : ∀ᵐ e∂P,e∈planeCont)
    (a : ℝ) (i : ℤ) {τ : PlaneRay→ℝ}
    (hτ : RecordStop (P.map (anchoredRay a i)) PlaneRay.absolute τ) :
    RecordStop P PlaneRay.past (fun e=>max a (τ (anchoredRay a i e))) := by
  have hR := aemeasurable_anchoredRay hP a i
  refine ⟨aemeasurable_const.max (hτ.1.comp_aemeasurable hR),?_⟩
  intro s
  by_cases ha : a ≤ s
  · obtain ⟨D,hD,hDe⟩ := exists_anchored_history_read a s ha i
    obtain ⟨B,hB,hBe⟩ := hτ.2 s
    obtain ⟨C,hC,rfl⟩ := MeasurableSpace.measurableSet_comap.1 hB
    refine ⟨(fun e=>e.past s) ⁻¹' (D ⁻¹' C),MeasurableSpace.measurableSet_comap.2 ⟨_,hD hC,rfl⟩,?_⟩
    filter_upwards [hP,ae_of_ae_map hR hBe] with e he hE
    change max a (τ (anchoredRay a i e)) ≤ s ↔ D (e.past s)∈C
    rw [hDe e he,max_le_iff,and_iff_right ha]
    exact hE
  · refine ⟨∅,@MeasurableSet.empty PlaneRay (observed (fun e=>e.past s)),ae_of_all _ fun e=>?_⟩
    simp [max_le_iff,ha]

end IGBlueprint.Lib.N22_1
