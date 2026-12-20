import IGBlueprint.Lib.N22_1AnchoredLift
import IGBlueprint.Lib.N21_2CutRestart

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_2

abbrev MarkedHistory := ℝ×PlaneRay

theorem liftRay_past (e : PlaneRay) (i : ℤ) (t : ℝ) : (liftRay e i).past t=e.past t := by
  funext s
  change (cis (e.U (min s t)+(i:ℝ)*fullTurn),e.X (min s t),e.η (min s t))=_
  rw [show (i:ℝ)*fullTurn=2*Real.pi*i by unfold fullTurn;ring,N21_2.cis_add,N21_2.cis_int,mul_one]
  rfl

theorem liftRay_record (p : Seed) (e : PlaneRay) (i : ℤ) (t : ℝ) :
    (liftRay e i).record p.ρ t=e.record p.ρ t := by
  unfold PlaneRay.record PlaneRay.initial PlaneRay.v PlaneRay.w
  rw [liftRay_past,liftRay_frac]
  rfl

theorem absolute_record (e : PlaneRay) (ρ t : ℝ) : (e.absolute t).record ρ t=e.record ρ t := by
  unfold PlaneRay.record PlaneRay.initial PlaneRay.v PlaneRay.w PlaneRay.past
  simp [PlaneRay.absolute,Function.comp_apply,min_assoc,min_left_comm,min_comm]

theorem absolute_index (e : PlaneRay) (t : ℝ) : (e.absolute t).index t=e.index t := by
  unfold PlaneRay.index
  simp [PlaneRay.absolute]

/-- A single Borel decoder handles arbitrary later times and both the
absolute stopped ray and the bank integer at that time. -/
theorem exists_marked_record_read (p : Seed) (a : ℝ) (i : ℤ) :
    ∃ R : CutRec→MarkedHistory,Measurable R ∧ ∀ e∈planeCont,∀ t≥a,
      R (e.record p.ρ t)=(t,(anchoredRay a i e).absolute t) := by
  obtain ⟨D,hD,h⟩ := exists_past_lift
  let E (z : CutRec) := planeContinuous (D (z.1,z.2.1))
  have hE : Measurable E := measurable_planeContinuous.comp (hD.comp (measurable_fst.prodMk measurable_snd.fst))
  have hC (z : CutRec) : E z∈planeCont := planeContinuous_cont _
  have hI : Measurable (fun z=>i-(E z).index a) := by
    simp_rw [turnIndex_eq]
    exact measurable_const.sub (measurable_turnIndex.comp (measurable_planeEval hE hC measurable_const).1)
  refine ⟨fun z=>(z.1,anchoredRay a i (E z)),measurable_fst.prodMk (measurable_liftRay hE hC hI),?_⟩
  intro e he t ht
  have heq := h t (e.noLift t) (noLift_cont he t) (noLift_norm e t)
  rw [noLift_circle] at heq
  have hE' : E (e.record p.ρ t)=e.noLift t := by simp [E,PlaneRay.record,heq,planeContinuous,noLift_cont he t]
  change (t,anchoredRay a i (E (e.record p.ρ t)))=_
  rw [hE',anchoredRay_absolute ht]

def quotientHistory (p : Seed) (H : MarkedHistory) : CutRec := (planeContinuous H.2).record p.ρ H.1

theorem measurable_quotientHistory (p : Seed) : Measurable (quotientHistory p) :=
  measurable_record_of_cont (measurable_planeContinuous.comp measurable_snd) (fun z=>planeContinuous_cont z.2) measurable_fst p.ρ

def historyIndex (H : MarkedHistory) : ℤ := (planeContinuous H.2).index H.1

theorem measurable_historyIndex : Measurable historyIndex := by
  unfold historyIndex
  simp_rw [turnIndex_eq]
  exact measurable_turnIndex.comp (measurable_planeEval (measurable_planeContinuous.comp measurable_snd) (fun z=>planeContinuous_cont z.2) measurable_fst).1

theorem marked_read_inverse (p : Seed) {e : PlaneRay} (he : e∈planeCont) (a : ℝ) (i : ℤ) (t : ℝ) :
    quotientHistory p (t,(anchoredRay a i e).absolute t)=e.record p.ρ t ∧
      historyIndex (t,(anchoredRay a i e).absolute t)=e.index t+i-e.index a := by
  have hc := liftRay_cont he (i-e.index a)
  have hc' : (anchoredRay a i e).absolute t∈planeCont := ⟨⟨hc.1.1.comp (continuous_const.min continuous_id),hc.1.2.comp (continuous_const.min continuous_id)⟩,hc.2.comp (continuous_const.min continuous_id)⟩
  unfold quotientHistory historyIndex
  simp only [planeContinuous,hc',if_pos,Prod.fst,Prod.snd]
  rw [absolute_record,absolute_index,anchoredRay,liftRay_record,liftRay_index]
  constructor
  · rfl
  · omega

end IGBlueprint.Lib.N22_1
