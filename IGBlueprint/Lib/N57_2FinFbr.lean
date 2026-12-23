import IGBlueprint.Lib.N57_2FinPth
import IGBlueprint.Lib.N57_2FinPrd
import IGBlueprint.Lib.N63_7FinInv
import IGBlueprint.Lib.N43_4FinFib

/-!
# Node 57.2, `RayStep`: the past held fixed, and the outward chart

`fibre_ae`: a property which holds for almost every later field, with the past held fixed, holds almost surely. `out_chart`: the outward chart of a
cut is a chart in the sense of `loc_ray`. `same_chart`: two fields with the same past have the same outward chart. `out_field`: the outward later field.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_2Fin (RR JR FineR fineRStep cr tl ix lvl ul gq markovR timeStep)
open IGBlueprint.Lib.N49_1Fin (Cu FF ff tot ld qs)
open IGBlueprint.Lib.N36_2Fin (J)
open IGBlueprint.Lib.N63_7Fin (Fo fo ta Fo_pt fo_conf ta_cont ta_arg fo_deriv Fo_cont field_out fo_centre)

/-- **The past is held fixed.** -/
theorem fibre_ae {P : Measure HField} [IsFiniteMeasure P] {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {F : HField → X} {G : HField → HField}
    {ν : Measure HField} (hG : Given P F G fun _ => ν) {p E : HField → Prop} (hp : NullMeasurableSet {g | p g} P) (hE : ∀ᵐ g ∂P, E g)
    (hfix : ∀ g₀, E g₀ → ∀ᵐ U ∂ν, ∀ g, E g → F g = F g₀ → G g = U → p g) : ∀ᵐ g ∂P, p g := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hQ : Given P F id (condDistrib id F P) :=
    (N21_2Fin.givenL_of_map_eq hG.1 aemeasurable_id (compProd_map_condDistrib hG.1 aemeasurable_id).symm).given
  refine N43_4Fin.ae_back hQ hp ?_
  have h1 : ∀ᵐ s ∂P.map F, ∀ᵐ h ∂(condDistrib id F P) s, hG.1.mk _ h = s := by
    have hS : MeasurableSet {q : X × HField | hG.1.mk _ q.2 = q.1} := measurableSet_eq_fun (hG.1.measurable_mk.comp measurable_snd) measurable_fst
    exact N5_2Fin.ae_kernel_of_ae hQ hS (hG.1.ae_eq_mk.mono fun h hh => hh.symm)
  have h2 := N43_1Fin.given_all hQ hG.1.ae_eq_mk
  have h3 := N43_1Fin.given_all hQ hE
  have h4 := N43_1Fin.given_all hQ hG.2.1.ae_eq_mk
  have h5 := N43_1Fin.given_all hQ (N43_4Fin.law_back hQ hG.2.1.measurable_mk hG.2.1.ae_eq_mk hG)
  filter_upwards [h1, h2, h3, h4, h5, hQ.2.2.2.1] with s g1 g2 g3 g4 g5 g6
  have e : ∀ᵐ h ∂(condDistrib id F P) s, F h = s := by
    filter_upwards [g1, g2] with h a1 a2 using a2.trans a1
  obtain ⟨g₀, c1, c5, c6⟩ := (g3.and (e.and g5)).exists
  rw [c5] at c6
  have h7 := hfix g₀ c1
  rw [← c6] at h7
  filter_upwards [ae_of_ae_map hG.2.1.measurable_mk.aemeasurable h7, g3, e, g4] with g a1 b1 a3 a4
  exact a1 g b1 (a3.trans c5.symm) a4

/-! ### The outward chart -/

theorem Fo_coord {c : OneCut} (hc : Cu c) {z : ℂ} (hz : z ∈ H) : localCoord (Fo c) z = fo c z := by
  show value (Fo c (pt z)) = _
  rw [Fo_pt hc hz]; rfl

/-- **The outward chart.** -/
theorem out_chart {c : OneCut} (hc : Cu c) : IsUniformization (Fo c) half (Fo c '' half) ∧ Fo c '' half ⊆ half ∧ Lift H (localCoord (Fo c)) (ta c) ∧
    Fo c (pt (-(c.v)⁻¹)) = pt (-(c.u)⁻¹) := by
  have hf := fo_conf hc
  have hH := N1_2.isRegion_half
  have hcont : ContinuousOn (Fo c) half := (Fo_cont hc).mono subset_closure
  have hev : ∀ z ∈ H, localCoord (Fo c) =ᶠ[𝓝 z] fo c := fun z hz => eventually_of_mem (Cu.isOpen_H.mem_nhds hz) fun w hw => Fo_coord hc hw
  have hinj : InjOn (Fo c) half := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ e
    rw [Fo_pt hc hz, Fo_pt hc hw] at e
    exact congrArg pt (hf.inj hz hw (OnePoint.coe_injective e))
  have himg : Fo c '' half = pt '' (fo c '' H) := by
    rw [image_image]
    show Fo c '' (pt '' H) = _
    rw [image_image]; exact image_congr fun z hz => Fo_pt hc hz
  refine ⟨⟨hH, ⟨?_, hH.2.image _ hcont⟩, hinj.bijOn_image, hcont, ?_⟩, ?_, ⟨ta_cont hc, fun z hz => ?_⟩, ?_⟩
  · rw [himg]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (SmallGammaGeodesics.CC.isOpen_image_conf Cu.isOpen_H hf.hol hf.inj)
  · rintro z ⟨w, hw, e⟩ -
    obtain rfl : w = z := OnePoint.coe_injective e
    exact (fo_deriv hc hw).differentiableAt.congr_of_eventuallyEq (hev w hw)
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [Fo_pt hc hz]; exact ⟨_, hf.maps hz, rfl⟩
  · rw [(hev z hz).deriv_eq]; exact ta_arg hc hz
  · rw [Fo_pt hc (neg_inv_mem hc.v_mem), fo_centre hc]

/-- **The outward later field.** -/
theorem out_field {K : ℝ} (hK : 0 < K) {c : OneCut} (hc : Cu c) (g : HField) :
    centeredOut (dual K) (c.field K g) = coordField hWin (localCoord (Fo c)) (ta c) (chi (dual K)) (centeredOut (dual K) g) := by
  rw [field_out hc hK g]
  exact N42_1Fin.pullAdd_congr (fun z hz => (Fo_coord hc hz).symm) (fun _ _ => rfl) _

variable {K : ℝ} {s : Side} {v : ℂ} {n : ℕ} {g g₂ : HField}

/-- **Two fields with the same past have the same outward chart.** -/
theorem same_chart (h : Pth K s v g) (h₂ : Pth K s v g₂) (e : Fp K s v n g = Fp K s v n g₂) :
    Fo (cr K s v g (tl K s v n g)) = Fo (cr K s v g₂ (tl K s v n g₂)) ∧ ta (cr K s v g (tl K s v n g)) = ta (cr K s v g₂ (tl K s v n g₂)) := by
  obtain ⟨eT, eW, eV⟩ := past_eq h h₂ e
  set c := cr K s v g (tl K s v n g) with hc
  set c₂ := cr K s v g₂ (tl K s v n g₂) with hc₂
  have e1 : c.W = c₂.W := by
    show (RR K s v g).W (tl K s v n g) = (RR K s v g₂).W (tl K s v n g₂); rw [eW _ le_rfl, eT]
  have e2 : c.V = c₂.V := by
    show (RR K s v g).V (ix s) (tl K s v n g) = (RR K s v g₂).V (ix s) (tl K s v n g₂); rw [eV _ le_rfl, eT]
  have e3 : c.v = c₂.v := by unfold OneCut.v OneCut.gap; rw [e1, e2]
  have e0 : c.t = c₂.t := eT
  have ei : c.r.inv c.t = c₂.r.inv c₂.t := by
    rw [← e0]; exact N23_1.radialInv_eq_of_prefix fun u hu => eW u hu
  have eF : c.F = c₂.F := by unfold OneCut.F; rw [e2, e3]
  have eα : c.α = c₂.α := by funext z; unfold OneCut.α; rw [e2, e3]
  have ef : c.f = c₂.f := by
    show diskToHalf v ∘ atInfinity (c.r.inv c.t) ∘ c.F = diskToHalf v ∘ atInfinity (c₂.r.inv c₂.t) ∘ c₂.F; rw [ei, eF]
  have eFF : FF c = FF c₂ := by funext z; unfold FF; rw [e2, e3]
  have eff : ff c = ff c₂ := by
    funext z
    show N33_1Fin.dh v (c.r.inv c.t (FF c z)) = N33_1Fin.dh v (c₂.r.inv c₂.t (FF c₂ z)); rw [ei, eFF]
  have el : ld c = ld c₂ := by unfold ld; rw [ei, e0]
  have et : tot c = tot c₂ := by
    funext z
    unfold tot; rw [ei, eFF, el, eα]
  exact ⟨by unfold Fo; rw [ef], by funext z; unfold ta; rw [et, eff]⟩

end IGBlueprint.Lib.N57_2Fin
