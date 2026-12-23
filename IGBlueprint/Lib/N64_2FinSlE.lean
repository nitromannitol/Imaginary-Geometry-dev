import IGBlueprint.Lib.N64_2FinBan

/-!
# Node 64.2: the frame as a slit of length zero, and the good conditional law

`d₀`: the candidate without a slit. `Typ.stq`: the walks of a typical field satisfy `Stq` for the identity. `good_law`: the conditional law
of the outward field given the two walks is good in the sense of 47.2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N64_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N47_2Fin.Pie IGBlueprint.Lib.N47_2FinLaw

variable {K : ℝ} {v w : Word} {e : Sph} {g : HField}

/-- The candidate without a slit. -/
def d₀ : Candidate := ⟨pole, 0, []⟩

theorem pole_ne : (pole : Sph) ≠ pt 0 := fun e => OnePoint.coe_ne_infty _ e.symm

theorem root_d₀ : root d₀ = 0 := by
  unfold root; rw [ite_eq_left (show d₀.e = pole from rfl)]; rfl

theorem place_d₀ (u : ℂ) : d₀.place u = roundOut u := by
  rw [place_eq u pole_frontier pole_ne, root_d₀]
  funext p
  show roundOut u (translate ((0 : ℝ) : ℂ) p) = _
  congr 1
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z => show pt (z + ((0:ℝ) : ℂ)) = pt z; simp

theorem loc_id : localCoord id = id := rfl

theorem far_id : Far (localCoord id) (fun _ => 0) where
  hol := by rw [loc_id]; exact differentiableOn_id
  inj := injOn_id _
  up := fun _ hz => hz
  lift := ⟨continuousOn_const, fun z _ => by
    rw [loc_id, deriv_id]; exact ⟨one_ne_zero, by simp [cis]⟩⟩
  near := ⟨0, fun z _ => by rw [loc_id]; simp⟩
  top := tendsto_const_nhds

theorem slit_d₀ (g : HField) : slitField d₀ K (TargetFrame.mk K w e g).h = outF K e g := by
  rw [outF_eq (w := w)]
  unfold slitField
  exact (N47_2FinTip.pull_zero _).trans (by rw [ite_eq_left (show d₀.e = pole from rfl)])

theorem outF_coord (g : HField) :
    outF K e g = coordField hWin id (fun _ => 0) (chi (dual K)) (slitField d₀ K (TargetFrame.mk K w e g).h) := by
  rw [slit_d₀]
  refine (N47_2FinTip.pull_zero _).symm.trans (N4_6FieldRead.pullAdd_congr_on _ (fun z _ => ?_) (fun z _ => ?_))
  · show z + ((0:ℝ) : ℂ) = z; simp
  · show (0:ℝ) = -chi (dual K) * 0; simp

/-- **The walks of a typical field.** -/
theorem Typ.stq (h : Typ K w e g) (hf : ¬ (wordAt K w e).filling K) :
    Stq d₀ Complex.I id (Curve.const (pt 0)) (TargetFrame.mk K w e g).walks ((crd K w e g).map exchange) (fun _ => 0) where
  u := I_mem
  e := pole_frontier
  e0 := pole_ne
  geo := N42_1Fin.geo_id
  hol := far_id.hol
  np := fun z _ => OnePoint.coe_ne_infty z
  ent := h.into hf
  off := fun s x hx _ h1 => by
    rw [DefectA06.trace_const] at h1
    exact hx (N7_3Fin.realPt_inj (h1.trans N7_3Fin.realPt_zero.symm))
  ord := h.ord
  y0 := h.back.1
  y1 := h.back.2
  far := far_id

theorem Typ.out_eq (hK : 4 < K) (h : Typ K w e g) : out K (base K (wordAt K w e)) (outF K e g) = (crd K w e g).map exchange := by
  unfold out
  rw [base_inner hK, in_out (w := w), h.inn]

/-- The data on the line are those of the word. -/
theorem base_inh (hK : 4 < K) : ∃ E : Finset ℝ, ∀ t : ℝ, t ≠ 0 → t ∉ E → ∀ y, id (realPt t) = realPt y → realPt y ∉ (Curve.const (pt 0)).trace →
    (tipB K (base K v)).value t = (v.outerSteps K).value (y + root d₀) :=
  ⟨(v.outerSteps K).changes, fun t h0 ht y hy _ => by
    rw [← N7_3Fin.realPt_inj hy, root_d₀, add_zero]; exact base_value hK h0 ht⟩

/-! ### The conditional law -/

theorem two_ae (hK : narrow K) (hw : w.branching K) (he : e ∈ frontier half) (h0 : e ≠ pt 0) :
    AEMeasurable (two K w e) (w.field K) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hv := word_legal' hK.1 hw he h0
  obtain ⟨m1, m2⟩ := out_law (e := e) hK0 hw.1.1 he h0
  have h1 := aem_wks hK.1 (tipSteps_valid _ _) (base_permits hK.1 hv)
  rw [base_law hK.1, base_wks hK.1, ← m2] at h1
  exact h1.comp_measurable m1

/-- **The conditional law of the outward field given the walks is good.** -/
theorem good_law (hK : narrow K) (hw : w.branching K) (he : e ∈ frontier half) (h0 : e ≠ pt 0) {V : HField → Curve × Curve} (hV : Measurable V)
    (hVe : two K w e =ᵐ[w.field K] V) [StandardBorelSpace HField] [IsProbabilityMeasure (w.field K)] :
    ∀ᵐ g ∂w.field K, GoodAt K (base K (wordAt K w e)) (V g).1 (V g).2 ((condDistrib id V (w.field K) (V g)).map (outF K e)) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hv := word_legal' hK.1 hw he h0
  obtain ⟨m1, m2⟩ := out_law (e := e) hK0 hw.1.1 he h0
  set P := w.field K with hP
  have e0 : (tipB K (base K (wordAt K w e))).law = P.map (outF K e) := (base_law hK.1).trans m2.symm
  have hwk := aem_wks hK.1 (tipSteps_valid _ _) (base_permits hK.1 hv)
  have hF := fixStep K _ hK.1 (base_permits hK.1 hv) (condDistrib (outF K e) V P) inferInstance (by
    rw [e0] at hwk ⊢
    have e3 : AEMeasurable (fun h => (wks K (tipB K (base K (wordAt K w e))) h, h)) (P.map (outF K e)) := hwk.prodMk aemeasurable_id
    rw [AEMeasurable.map_map_of_aemeasurable e3 m1.aemeasurable, AEMeasurable.map_map_of_aemeasurable hwk m1.aemeasurable]
    have e1 : wks K (tipB K (base K (wordAt K w e))) ∘ outF K e =ᵐ[P] V := by rw [base_wks hK.1]; exact hVe
    rw [Measure.map_congr e1]; refine Eq.trans ?_ (compProd_map_condDistrib hV.aemeasurable m1.aemeasurable).symm
    exact Measure.map_congr (e1.mono fun g hg => Prod.ext hg rfl))
  rw [e0, base_wks hK.1] at hF
  have e2 := ae_of_ae_map hV.aemeasurable (condDistrib_comp (μ := P) hV.aemeasurable aemeasurable_id m1)
  filter_upwards [ae_of_ae_map m1.aemeasurable hF, hVe, e2] with g a1 a2 a3
  have a2' : wks K (outB K w e) (outF K e g) = V g := a2
  rw [a2'] at a1
  simp only [Function.comp_id] at a3
  rw [Kernel.map_apply _ m1] at a3
  rw [← a3]; exact a1

end IGBlueprint.Lib.N64_2Fin
