import IGBlueprint.Lib.N77_1FinPairCnd
import IGBlueprint.Lib.N40_3FinWall

/-!
# Node 77.1, step (B) for one parameter

`pairStep`: each canonical law has the two conditional laws of `OrderedResampling'`. The second direction uses the angles `d/σ` and
`r/σ`: the ray of angle `r/σ` has the curve of the ray of angle `0`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Function MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N77_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N40_3Fin (exists_wall of_plaw)
open IGBlueprint.Lib.N29_7Fin (Fine)
open IGBlueprint.Lib.N40_2Rep (planeVersion_spec)

variable {s : Seed} {p : PairParameters}

/-- **Two origin rays.** The curves are ordered, and the second one has the conditional law of `pairComponents'` over the first one. -/
theorem curves_cond (hs : s.good) (hk : s.q < 4) (hq : s.q = p.q) {α β : ℝ} (hd : β - α ∈ Ioo 0 (s.r/s.σ))
    (hw : coneWord s ((β-α)*s.σ) = p.word) :
    Conditional (wpField s.r) (fun h => curveAt s α h.rep) (fun h => curveAt s β h.rep) (pairComponents' p) ∧
    AEMeasurable (fun h : WPField s.r => curveAt s α h.rep) (wpField s.r) ∧
    ∀ᵐ h ∂wpField s.r, curveAt s α h.rep ∈ properCurves := by
  choose S hS using fun α => exists_wall hs hk α
  have := isProb_plaw hs
  have hγ : Measurable fun h : PlaneField => (![S α h,S β h] : Fin 2 → Ray) := measurable_pi_iff.2 fun i => by
    fin_cases i
    · exact (hS α).1.meas
    · exact (hS β).1.meas
  have hg : conicPair s (plaw s) ![α,β] id fun h => ![S α h,S β h] :=
    ⟨fits_conic hs,inferInstance,⟨aemeasurable_id,Measure.map_id⟩,fun i => by
      fin_cases i
      · exact (hS α).1.sample
      · exact (hS β).1.sample,indep_graph measurable_id hγ⟩
  obtain ⟨e,j,Sm⟩ := N29_8Fin.exists_smp hs hk hg
  have h1 := pair_cond (p := p) hs hk hq (N24_2Fin.stdAe_std _) hg hd hw Sm
  have hr := N21_2.seed_r_pos hs
  have hrep : AEMeasurable (ModField.rep : WPField s.r → PlaneField) (wpField s.r) := (N21_2.measurable_rep hr).aemeasurable
  have hpl : plaw s = (wpField s.r).map ModField.rep := N28_3.plane_background_law hs
  have two : ∀ᵐ h ∂wpField s.r, (e h.rep 0).path = curveAt s α h.rep ∧ (e h.rep 1).path = curveAt s β h.rep ∧ Fine (e h.rep 0) := by
    filter_upwards [of_plaw hs Sm.nice,of_plaw hs Sm.seq,(hS α).2,(hS β).2] with h a2 a3 a4 a5
    have s0 : (originRay s α h.rep).sequence = ((e h.rep 0).addIndex (j h.rep 0)).sequence := a4 ▸ a3 0
    have s1 : (originRay s β h.rep).sequence = ((e h.rep 1).addIndex (j h.rep 1)).sequence := a5 ▸ a3 1
    refine ⟨?_,?_,(a2 0).2⟩
    · unfold curveAt; rw [s0]; exact (curve_eq (a2 0).2 α _).symm
    · unfold curveAt; rw [s1]; exact (curve_eq (a2 1).2 β _).symm
  obtain ⟨K,hK,hKp⟩ := h1
  have e0 := two.mono fun h hh => hh.1
  have e1 := two.mono fun h hh => hh.2.1
  have g1 : Given (wpField s.r) (fun h => curveAt s α h.rep) (fun h => curveAt s β h.rep) K := by
    rw [hpl] at hK
    exact RMk.given_congr (N73_1Fin.given_pull hrep hK) e0 e1
  refine ⟨⟨K,g1,?_⟩,g1.1,two.mono fun h hh => ?_⟩
  · have h3 : (plaw s).map (fun h => (e h 0).path) = (wpField s.r).map fun h => curveAt s α h.rep := by
      have h4 := hK.1
      rw [hpl] at h4 ⊢
      rw [AEMeasurable.map_map_of_aemeasurable h4 hrep]
      exact Measure.map_congr e0
    rwa [h3] at hKp
  · rw [←hh.1]; exact proper_of_lift (lifts_ray hh.2.2 s 0)

theorem stdAe_field {r : ℝ} (hr : 0 < r) (P : Measure (WPField r)) : N22_1Fin.StdAe P :=
  ⟨PlaneField,inferInstance,inferInstance,fun x => x.rep,reduceField r,N21_2.measurable_rep hr,N21_2.measurable_reduce r,
    ae_of_all _ fun h => N21_2.reduce_rep hr h⟩

/-- The ray of angle `r/σ` has the curve of the ray of angle `0`. -/
theorem curve_period (hs : s.good) (hk : s.q < 4) : ∀ᵐ h ∂wpField s.r, curveAt s (s.r/s.σ) h.rep = curveAt s 0 h.rep := by
  have hr := N21_2.seed_r_pos hs
  have hσ := N29_2.seed_sigma_pos hs hk
  filter_upwards [curveAt_eq hs hk (s.r/s.σ),curveAt_eq hs hk 0] with h h1 h2
  rw [h1,h2,div_mul_cancel₀ _ hσ.ne',zero_mul]
  have e1 : h.raise s.r = h.raise 0 := Quot.sound ⟨-1,by
    show shift h.rep 0 = shift (shift h.rep s.r) _
    rw [N25_2Pin.shift_shift]; congr 1; push_cast; ring⟩
  rw [e1]

theorem cond_map {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} {F : Ω → X} {G : Ω → Y}
    {R : X → Measure Y → Prop} (h : Conditional P F G R) : Conditional (P.map fun x => (F x,G x)) Prod.fst Prod.snd R := by
  obtain ⟨K,hK,hR⟩ := h
  have hT : AEMeasurable (fun x => (F x,G x)) P := hK.1.prodMk hK.2.1
  have hm : (P.map fun x => (F x,G x)).map Prod.fst = P.map F := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hT]; rfl
  refine ⟨K,⟨measurable_fst.aemeasurable,measurable_snd.aemeasurable,by rw [hm]; exact hK.2.2.1,by rw [hm]; exact hK.2.2.2.1,
    fun A B hA hB => ?_⟩,by rw [hm]; exact hR⟩
  have h1 := hK.2.2.2.2 A B hA hB
  have h2 : AEMeasurable (fun x : X => K x B) ((P.map fun x => (F x,G x)).map Prod.fst) := by
    rw [hm]; exact (Measure.measurable_coe hB).comp_aemeasurable hK.2.2.1
  have h3 : AEMeasurable (fun z : X × Y => K z.1 B) (P.map fun x => (F x,G x)) := h2.comp_aemeasurable measurable_fst.aemeasurable
  rw [show {z : X × Y | z.1 ∈ A ∧ z.2 ∈ B} = A ×ˢ B from rfl,Measure.map_apply_of_aemeasurable hT (hA.prod hB)]
  refine h1.trans ?_
  have h4 : NullMeasurableSet (F ⁻¹' A) P := hK.1.nullMeasurable hA
  rw [←lintegral_indicator₀ h4,←lintegral_indicator (measurable_fst hA),lintegral_map' (h3.indicator (measurable_fst hA)) hT]
  rfl

theorem cond_swap {X : Type} [MeasurableSpace X] {P : Measure (X × X)} {R : X → Measure X → Prop} (h : Conditional (P.map Prod.swap) Prod.fst Prod.snd R) :
    Conditional P Prod.snd Prod.fst R := by
  obtain ⟨K,hK,hR⟩ := h
  have hm : (P.map Prod.swap).map Prod.fst = P.map Prod.snd := Measure.map_map measurable_fst measurable_swap
  refine ⟨K,N73_1Fin.given_pull (f := Prod.swap) measurable_swap.aemeasurable hK,?_⟩
  rwa [hm] at hR

/-- **Step (B) for one parameter.** -/
theorem pairStep : PairStep := by
  intro p hp β
  obtain ⟨hq,hρ⟩ := good_nums hp
  have hl : 0 < lam p.q := N14_1.lam_pos' hp.1.1
  set s := p.seed β with hsd
  have hs : s.good := ⟨hq,hρ⟩
  have hk : s.q < 4 := hp.1.2
  have hσ := N29_2.seed_sigma_pos hs hk
  have hr : s.r = p.r := by
    show (p.left+p.right+2+2)*lam p.q = p.r
    unfold PairParameters.left PairParameters.right
    field_simp; ring
  have hd1 : (p.d/s.σ - 0)*s.σ = p.d := by rw [sub_zero,div_mul_cancel₀ _ hσ.ne']
  have hd2 : (s.r/s.σ - p.d/s.σ)*s.σ = p.r-p.d := by rw [←sub_div,div_mul_cancel₀ _ hσ.ne',hr]
  have c1 := curves_cond (p := p) hs hk rfl (α := 0) (β := p.d/s.σ)
    ⟨by rw [sub_zero]; exact div_pos hp.2.1 hσ,by rw [sub_zero,hr]; exact div_lt_div_of_pos_right hp.2.2 hσ⟩ (by
      rw [hd1]; unfold coneWord; rw [hr]; rfl)
  have c2 := curves_cond (p := p.swap) hs hk rfl (α := p.d/s.σ) (β := s.r/s.σ)
    ⟨by rw [←sub_div,hr]; exact div_pos (sub_pos.2 hp.2.2) hσ,by
      have := div_pos hp.2.1 hσ; linarith⟩ (by
      rw [hd2]; unfold coneWord; rw [hr]; rfl)
  have hT : AEMeasurable (fun h : WPField s.r => (curveAt s 0 h.rep,curveAt s (p.d/s.σ) h.rep)) (wpField s.r) := c1.2.1.prodMk c2.2.1
  have hprob : IsProbabilityMeasure (wpField s.r) := (N22_1Fin.isWPField_wpField (N21_2.seed_r_pos hs)).1
  rw [canonical_eq]
  refine ⟨(Measure.isProbabilityMeasure_map_iff hT).2 hprob,?_,cond_map c1.1,?_⟩
  · refine N26_1Fin.ae_push (stdAe_field (N21_2.seed_r_pos hs) _) hT (q := fun x : DirectedPair => x.1 ∈ properCurves ∧ x.2 ∈ properCurves) (c1.2.2.and c2.2.2)
  · refine cond_swap ?_
    rw [AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable hT]
    refine cond_map (F := fun h : WPField s.r => curveAt s (p.d/s.σ) h.rep) (G := fun h : WPField s.r => curveAt s 0 h.rep) ?_
    obtain ⟨K,hK,hR⟩ := c2.1
    exact ⟨K,RMk.given_congr hK (EventuallyEq.refl _ _) (curve_period hs hk),hR⟩

end IGBlueprint.Lib.N77_1Fin
