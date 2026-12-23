import IGBlueprint.Lib.N37_4FinBnkOrbD
import IGBlueprint.Lib.N29_7FinFil
import IGBlueprint.Lib.N22_1FinRsQ

/-!
# Node 37.4, `OrbitStep`: the disc field given the stopped ray

`exists_fib`: a conditional law of the plane field given the ray stopped at the time `s`. For almost every stopped ray, each set of full measure
for the disc field with the word of the ray contains a disc field which has the class of the recharted plane field and gives the inward path.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N40_2Rep (Choice dlaw fieldLaw dlaw_coupling redD measurable_redD exists_restart record_word)
open IGBlueprint.Lib.N22_1Fin (lift)
open IGBlueprint.Lib.N29_1 (ExteriorRecord)

/-- The law of the representative of the plane field modulo `r`. -/
def orbP (p : Seed) : Measure PlaneField := (wpField p.r).map ModField.rep

theorem orbP_reduce {p : Seed} (hp : p.good) : (orbP p).map (reduceField p.r) = wpField p.r := by
  have hr := N21_2.seed_r_pos hp
  unfold orbP
  rw [Measure.map_map (N21_2.measurable_reduce _) (N21_2.measurable_rep hr)]
  have : (reduceField p.r ∘ fun x : WPField p.r => x.rep) = id := funext fun x => N21_2.reduce_rep hr x
  exact (congrArg (fun f => (wpField p.r).map f) this).trans Measure.map_id

/-- The lift of the ray of the field, normalized and stopped at the time `s`. -/
def orbA {p : Seed} (F : WPField p.r → PlaneRay) (s : ℝ) (h : PlaneField) : PlaneRay := (lift 0 s (F (reduceField p.r h))).absolute s

variable {p : Seed} {F : WPField p.r → PlaneRay} {G : CircleWord → DiskField → Radial}

theorem exists_fib (hp : p.good) (hk : p.q < 4) (hF : PlaneVersion p F) (hG : Choice p G) (s : ℝ) :
    ∃ ν : Kernel PlaneRay PlaneField, IsMarkovKernel ν ∧ AEMeasurable (orbA F s) (orbP p) ∧
      (orbP p).map (fun h => (orbA F s h, h)) = (orbP p).map (orbA F s) ⊗ₘ ν ∧
      ∀ᵐ x ∂(orbP p).map (orbA F s), (∀ᵐ h ∂ν x, orbA F s h = x) ∧
        ∀ Q : Set DiskField, MeasurableSet Q → (∀ᵐ b ∂fieldLaw p (x.record p.ρ s).2.2, b ∈ Q) → ∀ᵐ h ∂ν x, ∃ b ∈ Q,
          redD p b = (F (reduceField p.r h)).rechart p s (reduceField p.r h) ∧
            (F (reduceField p.r h)).inward s = G (x.record p.ρ s).2.2 b := by
  classical
  have hr := N21_2.seed_r_pos hp
  have := N24_5.Closed.isProb_entrance hp
  have hprob : IsProbabilityMeasure (orbP p) := by
    have := (N22_1Fin.isWPField_wpField hr).1
    exact (Measure.isProbabilityMeasure_map_iff (N21_2.measurable_rep hr).aemeasurable).2 inferInstance
  let E : PlaneField → PlanePair p := fun h => (F (reduceField p.r h), reduceField p.r h)
  have hE : Measurable E := (hF.1.comp (N21_2.measurable_reduce _)).prodMk (N21_2.measurable_reduce _)
  have hEl : (orbP p).map E = entrance p := by
    rw [← N28_4Fin.graph_entrance hp hF, ← orbP_reduce hp, Measure.map_map (show Measurable fun y => (F y, y) from hF.1.prodMk measurable_id) (N21_2.measurable_reduce _)]
    rfl
  obtain ⟨L, hL, hLm, hLp, hLd⟩ := exists_restart hp s
  -- the reading in a standard space
  let T₂ : Radial × ModField punctured p.r → Cod × Fld punctured := fun x => (codR x.1, x.2.rep)
  have hT₂ : Measurable T₂ := (measurable_codR.comp measurable_fst).prodMk
    ((N29_1.measurable_rep_window N40_2Rep.punctured_ne hr).comp measurable_snd)
  have : Nonempty (Fld punctured) := ⟨0⟩
  obtain ⟨κ, hκ, hκK, hlaw⟩ := N1_1.map_pair_eq_compProd (N29_2.given_comp_output hL hT₂)
  let rc : PlanePair p → ExteriorRecord := fun x => x.1.record p.ρ s
  have hrc : Measurable rc := (measurable_rayRec _ _).comp measurable_fst
  let D₀ : PlanePair p → Cod × Fld punctured := fun x => T₂ (x.1.inward s, x.1.rechart p s x.2)
  have hD₀ : AEMeasurable D₀ (entrance p) := hT₂.comp_aemeasurable hL.2.1
  have hD : AEMeasurable (D₀ ∘ E) (orbP p) := (hEl ▸ hD₀).comp_aemeasurable hE.aemeasurable
  have hlaw' : (orbP p).map (fun h => (rc (E h), D₀ (E h))) = (orbP p).map (rc ∘ E) ⊗ₘ κ := by
    rw [← Measure.map_map hrc hE, hEl, ← hlaw, ← hEl,
      AEMeasurable.map_map_of_aemeasurable (hEl.symm ▸ hrc.aemeasurable.prodMk hD₀) hE.aemeasurable]
    rfl
  have hgen : ∀ᵐ h ∂orbP p, (E h).1.generated ∧ (E h).1 ∈ N22_1Fin.Good := by
    have h1 : ∀ᵐ x ∂entrance p, x.1.generated ∧ x.1 ∈ N22_1Fin.Good := by
      filter_upwards [N40_2Rep.ae_generated hp, N29_7Fin.ae_ray_entrance hp hk] with x h1 h2 using ⟨h1, h2.1.full.st.1⟩
    rw [← hEl] at h1
    exact ae_of_ae_map hE.aemeasurable h1
  have hP : ∀ᵐ a ∂(orbP p).map (fun h => (E h).1), a ∈ N22_1Fin.Good :=
    (ae_map_iff (measurable_fst.comp hE).aemeasurable N22_1Fin.measurableSet_good).2 (hgen.mono fun h hh => hh.2)
  have : IsProbabilityMeasure ((orbP p).map fun h => (E h).1) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_fst.comp hE).aemeasurable).2 inferInstance
  obtain ⟨g, hg, hgr⟩ := N22_1Fin.read_lift hP (σ := fun _ => s) aemeasurable_const s 0
  let φ : ExteriorRecord → PlaneRay := fun z => g (z.1, z.2.1)
  have hφ : Measurable φ := hg.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hA1 : ∀ᵐ h ∂orbP p, orbA F s h = φ (rc (E h)) := by
    filter_upwards [ae_of_ae_map (measurable_fst.comp hE).aemeasurable hgr] with h hh
    rw [min_self] at hh; exact hh
  have ha : AEMeasurable (orbA F s) (orbP p) := ⟨_, hφ.comp (hrc.comp hE), hA1⟩
  have hA2 : ∀ h, (orbA F s h).record p.ρ s = rc (E h) := fun h => lift_record _
  have hag : ∀ᵐ h ∂orbP p, orbA F s h ∈ N22_1Fin.Good := hgen.mono fun h hh => N22_1Fin.good_absolute (N22_1Fin.good_lift hh.2 _ _) _
  obtain ⟨ν, hν, hνl⟩ := N31_1Fin.exists_ray_ker ha hag
  refine ⟨ν, hν, ha, hνl, ?_⟩
  have hK : ∀ᵐ h ∂orbP p, κ (rc (E h)) = ((dlaw p (rc (E h)).2.2).map fun x => (x.1, redD p x.2)).map T₂ ∧ (rc (E h)).2.2.legal := by
    have h1 : ∀ᵐ x ∂entrance p, κ (rc x) = ((dlaw p (rc x).2.2).map fun x => (x.1, redD p x.2)).map T₂ ∧ (rc x).2.2.legal := by
      filter_upwards [ae_of_ae_map hrc.aemeasurable hκK, hLd, N40_2Rep.ae_generated hp] with x h1 h2 h3
      refine ⟨?_, (record_word hp h3 s).2⟩
      rw [h1]
      show ((L (x.1.record p.ρ s)).map _).map _ = _
      rw [h2]
    rw [← hEl] at h1
    exact ae_of_ae_map hE.aemeasurable h1
  filter_upwards [N31_1Fin.ker_diag ha hνl hag, N31_1Fin.ker_map ha hνl hD (κ := κ.comap _ (measurable_rayRec p.ρ s))
    (fib_law (hrc.comp hE).aemeasurable ha hD hlaw' hφ (measurable_rayRec p.ρ s) hA1 (ae_of_all _ hA2)),
    N31_1Fin.ae_ker ha hνl (hgen.and hK)] with x a1 ⟨a2, a3⟩ a4
  refine ⟨a1, fun Q hQ hfull => ?_⟩
  obtain ⟨h₀, ⟨-, b1, b2⟩, b3⟩ := (a4.and a1).exists
  have b4 : x.record p.ρ s = rc (E h₀) := by rw [← b3]; exact hA2 h₀
  rw [Kernel.comap_apply, b4, b1] at a3
  rw [← b4] at a3 b2
  set wd := (x.record p.ρ s).2.2 with hwd
  have hdl := dlaw_coupling (p := p) hp.1 b2.1
  have := N40_2Rep.isProb_dlaw (p := p) hp.1 b2.1
  have hT : Measurable fun y : DiskPair => (y.1, redD p y.2) := measurable_fst.prodMk ((measurable_redD p).comp measurable_snd)
  let red : DiskField → Fld punctured := fun b => (redD p b).rep
  have hrep := N29_1.measurable_rep_window N40_2Rep.punctured_ne hr
  have hred : Measurable red := hrep.comp (measurable_redD p)
  let c₁ : DiskPair → Cod × DiskField := fun y => (codR y.1, y.2)
  have hc₁ : Measurable c₁ := (measurable_codR.comp measurable_fst).prodMk measurable_snd
  have hc₂ : Measurable fun y : Cod × DiskField => (y.1, red y.2) := measurable_fst.prodMk (hred.comp measurable_snd)
  have : IsProbabilityMeasure ((dlaw p wd).map c₁) := (Measure.isProbabilityMeasure_map_iff hc₁.aemeasurable).2 inferInstance
  have hmap : (((dlaw p wd).map c₁).map fun y => (y.1, red y.2)) = (ν x).map (D₀ ∘ E) := by
    rw [a3, Measure.map_map hc₂ hc₁, Measure.map_map hT₂ hT]; rfl
  have hGv : Given (ν x) (fun _ => ()) (fun h => ((D₀ (E h)).1, (D₀ (E h)).2))
      (fun _ : Unit => ((dlaw p wd).map c₁).map fun y => (y.1, red y.2)) := by
    refine ⟨aemeasurable_const, a2, aemeasurable_const, ae_of_all _ fun _ => (Measure.isProbabilityMeasure_map_iff hc₂.aemeasurable).2 inferInstance,
      fun A B hA hB => ?_⟩
    rw [hmap, lintegral_const, Measure.map_apply_of_aemeasurable a2 hB]
    by_cases h : () ∈ A
    · have e1 : (fun _ : PlaneField => ()) ⁻¹' A = univ := eq_univ_of_forall fun _ => h
      rw [e1, Measure.restrict_univ, measure_univ, mul_one]
      congr 1; ext z; exact and_iff_right h
    · have e1 : (fun _ : PlaneField => ()) ⁻¹' A = ∅ := eq_empty_of_forall_notMem fun _ => h
      have e2 : {ω : PlaneField | () ∈ A ∧ ((D₀ (E ω)).1, (D₀ (E ω)).2) ∈ B} = ∅ := eq_empty_of_forall_notMem fun _ hh => h hh.1
      rw [e1, Measure.restrict_empty, e2]; simp
  have hGm : Measurable (G wd) := (hG.ver wd b2).1
  let S : Set (Unit × (Cod × DiskField)) := {y | y.2.1 = codR (G wd y.2.2) ∧ y.2.2 ∈ Q}
  have hS : MeasurableSet S := (measurableSet_eq_fun measurable_snd.fst (measurable_codR.comp (hGm.comp measurable_snd.snd))).inter
    (measurable_snd.snd hQ)
  have hd : MeasurableSet {y : DiskField × Fld punctured | red y.1 = y.2} := measurableSet_eq_fun (hred.comp measurable_fst) measurable_snd
  have h5 := N40_2Rep.ae_exists_lift hred hd hGv (L := fun _ => (dlaw p wd).map c₁) aemeasurable_const (ae_of_all _ fun _ => inferInstance) hS
    (ae_of_all _ fun _ => by
      refine (ae_map_iff hc₁.aemeasurable (measurable_prodMk_left hS)).2 ?_
      have h6 : ∀ᵐ y ∂dlaw p wd, G wd y.2 = y.1 := (hG.ver wd b2).2
      have h7 : ∀ᵐ y ∂dlaw p wd, y.2 ∈ Q := by
        rw [← hdl.2] at hfull
        exact ae_of_ae_map measurable_snd.aemeasurable hfull
      filter_upwards [h6, h7] with y h8 h9
      exact ⟨by show codR y.1 = codR (G wd y.2); rw [h8], h9⟩)
  filter_upwards [h5, a4] with h ⟨b, c1, c2, c3⟩ ⟨⟨c4, c6⟩, _⟩
  refine ⟨b, c3, ?_, codR_inj ?_ c2⟩
  · have c5 : (redD p b).rep = ((E h).1.rechart p s (E h).2).rep := c1
    rw [← (N25_2Pin.rep_spec N40_2Rep.punctured_ne hr (redD p b)).1, c5]
    exact (N25_2Pin.rep_spec N40_2Rep.punctured_ne hr _).1
  · refine ⟨N21_2Fin.cont_inward c4 s, fun i => ?_⟩
    have h1 : Continuous fun t : ℝ≥0 => (E h).1.X (s + t) := c6.2.2.comp (continuous_const.add NNReal.continuous_coe)
    by_cases hi : i = 0
    · subst hi; exact (N21_2Fin.cont_inward c4 s).sub h1
    · have : ((E h).1.inward s).V i = fun _ => 0 := funext fun t => ite_eq_right hi
      rw [this]; exact continuous_const

end IGBlueprint.Lib.N37_4Fin
