import IGBlueprint.Lib.N72_8FinLstInv
import IGBlueprint.Lib.N72_8FinLstRot

/-!
# Node 72.8, `CarryStep`: the pair after the collision is independent of the record

`Fus`: the records whose word is fused; this set is measurable. `tp`: the pair after the collision, turned to the driver `0`. `cut_law`: given `Fus` the record and the turned pair are
independent, and the turned pair has the law `one p 0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Wca

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit hK0 T Rec used72 markedLaw markedWord)
open IGBlueprint.Lib.N72_4Fin (one fut rcd CC ccode measurable_ccode)
open IGBlueprint.Lib.N35_2Fin (Cls)
open IGBlueprint.Lib.N36_2Fin.Rad (rot)
open Lst (nrm meas_nrm nrm_turn cst rot_zero one_turn)

variable {p : ConeProfile}

/-- The codes of the fused words. -/
def FusC : Set CC := {c | ∀ i : ℕ, i < c.2.1 → (c.2.2 i).1 + 2 * π * ((c.2.2 i).2.2 : ℝ) - c.1 = 0}

theorem meas_fusC : MeasurableSet FusC := by
  unfold FusC; simp only [ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  have h1 : Measurable fun c : CC => c.2.2 i := (measurable_pi_apply i).comp measurable_snd.snd
  have h2 : Measurable fun c : CC => (c.2.2 i).1 + 2 * π * ((c.2.2 i).2.2 : ℝ) - c.1 :=
    (h1.fst.add ((measurable_of_countable ((↑) : ℤ → ℝ)).comp h1.snd.snd |>.const_mul _)).sub measurable_fst
  have e : {c : CC | i < c.2.1 → (c.2.2 i).1 + 2 * π * ((c.2.2 i).2.2 : ℝ) - c.1 = 0} =
      {c : CC | i < c.2.1}ᶜ ∪ {c : CC | (c.2.2 i).1 + 2 * π * ((c.2.2 i).2.2 : ℝ) - c.1 = 0} := by ext c; exact imp_iff_not_or
  have h3 : MeasurableSet {c : CC | ¬ i < c.2.1 ∨ (c.2.2 i).1 + 2 * π * ((c.2.2 i).2.2 : ℝ) - c.1 = 0} :=
    (measurable_snd.fst (measurableSet_Ioi (a := i))).compl.union (h2 (measurableSet_singleton 0))
  rw [e]; exact h3

/-- **The records with a fused word.** -/
def Fus : Set Rec := {z | ccode z.2.2 ∈ FusC}

theorem meas_fus : MeasurableSet Fus := (measurable_ccode.comp measurable_snd.snd) meas_fusC

theorem fus_iff (z : Rec) : z ∈ Fus ↔ ∀ i, z.2.2.gap i = 0 := by
  have e : ∀ i : z.2.2.Idx, z.2.2.data.getD i.val (0, 0, 0) = z.2.2.data.get i := fun i => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2]; rfl
  constructor
  · intro h i
    have h1 := h i.val i.2
    change (z.2.2.data.getD i.val (0, 0, 0)).1 + 2 * π * ((z.2.2.data.getD i.val (0, 0, 0)).2.2 : ℝ) - z.2.2.w = 0 at h1
    rw [e i] at h1; exact h1
  · intro h i hi
    have h1 := h ⟨i, hi⟩
    show (z.2.2.data.getD i (0, 0, 0)).1 + 2 * π * ((z.2.2.data.getD i (0, 0, 0)).2.2 : ℝ) - z.2.2.w = 0
    rw [e ⟨i, hi⟩]; exact h1

theorem one_nrm (hp : Fit p) (w : ℝ) : (one p w).map (nrm p) = one p 0 := by
  have h3 : ∀ᵐ u ∂one p 0, u.1.W 0 = 0 := N72_4Fin.one_ae_path hp (A := fun r => r.W 0 = 0)
    (N56_1Fin.ae_W_zero (q := p.K) (ρ := p.c) (μ := -p.b / Real.sqrt p.K) (w := 0) (x := 0) (hK0 hp) (N72_3Fin.low hp) ⟨le_rfl, by positivity⟩)
  have m1 : Measurable fun x : DiskPair => (N40_2Rep.turnA 1 w x.1, rot (-w) (-(cst p * w)) x.2) :=
    ((N40_2Rep.measurable_turnA 1 w).comp measurable_fst).prodMk ((N36_2Fin.Rad.meas_rot _ _).comp measurable_snd)
  rw [one_turn hp w, Measure.map_map (meas_nrm p) m1]
  have e : (nrm p ∘ fun x : DiskPair => (N40_2Rep.turnA 1 w x.1, rot (-w) (-(cst p * w)) x.2)) = nrm p := funext fun u => nrm_turn p w u
  rw [e]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [h3] with u a
  show nrm p u = u
  unfold nrm; rw [a, neg_zero, N40_2Rep.turnA_zero, mul_zero, rot_zero]

/-- **The record and the turned pair after the collision.** -/
theorem cut_law (hp : Fit p) : ∃ (ρ : DiskPair → Rec) (u : DiskPair → DiskPair), Measurable ρ ∧ AEMeasurable u (markedLaw p) ∧ ρ =ᵐ[markedLaw p] rcd p ∧
    (∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → ρ x ∈ Fus) ∧
    (∀ᵐ x ∂markedLaw p, (u x).1.W = (fun t => (fut p x).1.W t + -(fut p x).1.W 0) ∧ (u x).2 = rot ((fut p x).1.W 0) (cst p * (fut p x).1.W 0) (fut p x).2) ∧
    (markedLaw p (ρ ⁻¹' Fus) ≠ 0 → IndepFun ρ u (ProbabilityTheory.cond (markedLaw p) (ρ ⁻¹' Fus)) ∧
      (ProbabilityTheory.cond (markedLaw p) (ρ ⁻¹' Fus)).map u = one p 0) := by
  have := N72_4Fin.prob_marked hp
  obtain ⟨ε, hε, -, hgood⟩ := N72_4Fin.ae_goodW hp
  have h1 := N72_3Fin.pairStep p hp _ hgood
  have hl : -2 < (markedWord p).total := by rw [N72_3Fin.total_marked]; exact N72_3Fin.low hp
  obtain ⟨F, hF, hFf, hFr⟩ := N35_2Fin.exists_retr (a := markedWord p) (hK0 hp) (-p.b / Real.sqrt p.K) hl
  have hG := N72_4Fin.given_fut used72 hp
  set ρ := hG.1.mk (rcd p) with hρ
  have mρ : Measurable ρ := hG.1.measurable_mk
  have eρ : rcd p =ᵐ[markedLaw p] ρ := hG.1.ae_eq_mk
  have mf : Measurable fun u : DiskPair => (F u.1, u.2) := (hF.comp measurable_fst).prodMk measurable_snd
  have mN : Measurable fun u : DiskPair => nrm p (F u.1, u.2) := (meas_nrm p).comp mf
  set u : DiskPair → DiskPair := fun x => nrm p (F (fut p x).1, (fut p x).2) with hu
  have mu : AEMeasurable u (markedLaw p) := mN.comp_aemeasurable hG.2.1
  -- the law for a fused word
  have key : ∀ d : CircleWord, Cls (markedWord p) ε d → (∀ i, d.gap i = 0) → (diskK p.K (-p.b) p.C d).map (fun u : DiskPair => nrm p (F u.1, u.2)) = one p 0 := fun d hd h0 => by
    have h4 := N35_2Fin.kernel_retr (C := p.C) (b := -p.b) (hK0 hp) hl hd h0 hF hFf
    rw [N72_4Fin.const_eq, N72_3Fin.total_marked] at h4
    have h5 := one_nrm hp d.w
    have e6 : one p d.w = (diskK p.K (-p.b) p.C d).map fun x => (F x.1, x.2) := h4
    rw [e6, Measure.map_map (meas_nrm p) mf] at h5
    exact h5
  have h2 : ∀ᵐ x ∂markedLaw p, ρ x ∈ Fus → (diskK p.K (-p.b) p.C (rcd p x).2.2).map (fun u : DiskPair => nrm p (F u.1, u.2)) = one p 0 := by
    filter_upwards [h1, eρ] with x hg e hx
    rw [← e] at hx
    exact key _ (hg.cut _) ((fus_iff _).1 hx)
  have h3 : ∀ A : Set Rec, ∀ B : Set DiskPair, MeasurableSet A → MeasurableSet B →
      markedLaw p (ρ ⁻¹' Fus ∩ (ρ ⁻¹' A ∩ u ⁻¹' B)) = markedLaw p (ρ ⁻¹' Fus ∩ ρ ⁻¹' A) * one p 0 B := fun A B mA mB => by
    have a1 := hG.2.2.2.2 (Fus ∩ A) _ (meas_fus.inter mA) (mN mB)
    have a2 : NullMeasurableSet (rcd p ⁻¹' (Fus ∩ A)) (markedLaw p) := hG.1.nullMeasurableSet_preimage (meas_fus.inter mA)
    have a3 : ∫⁻ x in rcd p ⁻¹' (Fus ∩ A), diskK p.K (-p.b) p.C (rcd p x).2.2 ((fun u : DiskPair => nrm p (F u.1, u.2)) ⁻¹' B) ∂markedLaw p =
        ∫⁻ _ in rcd p ⁻¹' (Fus ∩ A), one p 0 B ∂markedLaw p := by
      refine lintegral_congr_ae ((ae_restrict_iff'₀ a2).2 ?_)
      filter_upwards [h2, eρ] with x hx e hA
      rw [← hx (e ▸ hA.1), Measure.map_apply mN mB]
    rw [a3, lintegral_const, Measure.restrict_apply_univ, mul_comm] at a1
    have a4 : markedLaw p (ρ ⁻¹' Fus ∩ (ρ ⁻¹' A ∩ u ⁻¹' B)) = markedLaw p {x | rcd p x ∈ Fus ∩ A ∧ fut p x ∈ (fun u : DiskPair => nrm p (F u.1, u.2)) ⁻¹' B} := by
      refine measure_congr ?_
      filter_upwards [eρ] with x e
      refine propext ?_
      show (ρ x ∈ Fus ∧ ρ x ∈ A ∧ u x ∈ B) ↔ ((rcd p x ∈ Fus ∧ rcd p x ∈ A) ∧ u x ∈ B)
      rw [e, and_assoc]
    have a5 : markedLaw p (ρ ⁻¹' Fus ∩ ρ ⁻¹' A) = markedLaw p (rcd p ⁻¹' (Fus ∩ A)) := by
      refine measure_congr ?_
      filter_upwards [eρ] with x e
      refine propext ?_
      show (ρ x ∈ Fus ∧ ρ x ∈ A) ↔ (rcd p x ∈ Fus ∧ rcd p x ∈ A)
      rw [e]
    rw [a4, a5, a1, mul_comm]
  refine ⟨ρ, u, mρ, mu, eρ.symm, ?_, ?_, fun h0 => ?_⟩
  · filter_upwards [h1, eρ] with x hg e hf
    rw [← e, fus_iff]
    exact (N72_7Fin.Fmk.at_fut hε hg hf).1.gap
  · filter_upwards [h1] with x hg
    obtain ⟨a1, -, -⟩ := hFr _ (N72_4Fin.good_cset hg (T p x.1))
    have a2 : (F (fut p x).1).W = (fut p x).1.W := a1
    refine ⟨funext fun t => ?_, ?_⟩
    · show (F (fut p x).1).W t + -(F (fut p x).1).W 0 = _
      rw [a2]
    · show rot ((F (fut p x).1).W 0) (cst p * (F (fut p x).1).W 0) (fut p x).2 = _
      rw [a2]
  · have mB : MeasurableSet (ρ ⁻¹' Fus) := mρ meas_fus
    have hu1 : ∀ B, MeasurableSet B → ProbabilityTheory.cond (markedLaw p) (ρ ⁻¹' Fus) (u ⁻¹' B) = one p 0 B := fun B hB => by
      have := h3 univ B MeasurableSet.univ hB
      rw [preimage_univ, univ_inter, inter_univ] at this
      rw [cond_apply mB, this, ← mul_assoc, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), one_mul]
    refine ⟨?_, ?_⟩
    · rw [indepFun_iff_measure_inter_preimage_eq_mul]
      intro A B mA mB'
      rw [hu1 B mB', cond_apply mB, cond_apply mB, h3 A B mA mB', mul_assoc]
    · refine Measure.ext fun B hB => ?_
      rw [Measure.map_apply_of_aemeasurable (mu.mono_ac cond_absolutelyContinuous) hB, hu1 B hB]

end IGBlueprint.Lib.N72_8Fin.Wca
