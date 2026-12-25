import IGBlueprint.Lib.N9_4Base
import MoT.S11M2F
import MoT.S11M2G
import MoT.S11S4
import MoT.S11M1
import MoT.S11M2E
import MoT.S11S2

/-!
# 11.M2, part H: equal lengths on the forced slit
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper (revMap revMapBdry zeroMinus zeroPlus)
open scoped NNReal ENNReal Real Classical

namespace MoT.S11M2

open Anc Sk11

variable {γ w : ℝ}

/-- The event for the reverse flow, from `S11M1.equal_lengths`. -/
theorem evt_rev {Ω : Type} {U : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {G : HField} {ω : Ω} (hU : ContinuousOn (Anc7.line U ω) (Icc 0 T))
    (h0 : U 0 ω = 0) (hT : 0 < T)
    (h : ∀ t : ℝ, 0 < t → t < T → -1 < zeroMinus (Anc7.line U ω) t ∧ zeroMinus (Anc7.line U ω) t < 0 ∧ 0 < zeroPlus (Anc7.line U ω) t ∧
      qLenOn γ offTwo (chg γ hWin (S07A.FRev (Anc7.line U ω) 0 T) (fieldK γ w G)) (Icc (zeroMinus (Anc7.line U ω) t) 0) =
        qLenOn γ offTwo (chg γ hWin (S07A.FRev (Anc7.line U ω) 0 T) (fieldK γ w G)) (Icc 0 (zeroPlus (Anc7.line U ω) t))) :
    Continuous (fun v : ℝ≥0 => S07A.revDrive (Anc7.line U ω) 0 T v) ∧
      Evt γ w ((fun v : ℝ≥0 => S07A.revDrive (Anc7.line U ω) 0 T v, T), G) := by
  have hT0 : (0 : ℝ) ≤ T := T.2
  obtain ⟨hc, hv, -⟩ := S07A.reverse_is_inverse hU le_rfl hT0 le_rfl
  have hc' : Continuous (fun v : ℝ≥0 => S07A.revDrive (Anc7.line U ω) 0 T v) := hc.comp NNReal.continuous_coe
  refine ⟨hc', ?_⟩
  set p : Data := ((fun v : ℝ≥0 => S07A.revDrive (Anc7.line U ω) 0 T v, T), G) with hp
  have l0 : Anc7.line U ω 0 = 0 := by simpa [Anc7.line] using h0
  have hVV : EqOn (VV p) (Anc7.line U ω) (Icc 0 T) := fun s hs => by
    rw [VV_eq p hs]
    show S07A.revDrive (Anc7.line U ω) 0 T ((T - s.toNNReal : ℝ≥0) : ℝ) - S07A.revDrive (Anc7.line U ω) 0 T (T : ℝ) = _
    rw [NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.2 hs.2), Real.coe_toNNReal _ hs.1,
      hv _ ⟨by linarith [hs.2], by linarith [hs.1]⟩, hv _ ⟨hT0, by simp⟩, sub_self, l0, sub_sub_cancel]
    ring
  have hF : revMap (VV p) T = S07A.FRev (Anc7.line U ω) 0 T := funext fun z => by
    rw [S07A.FRev, sub_zero]
    refine QuantumZipper.ReverseFlow.revMap_congr_drive z fun s hs => ?_
    simp only [zero_add, l0, sub_zero]
    exact hVV hs
  intro t ht1 ht2
  have ht1' : (0 : ℝ) < t := by exact_mod_cast ht1
  have hE : EqOn (VV p) (Anc7.line U ω) (Icc 0 t) := hVV.mono (Icc_subset_Icc_right (le_of_lt ht2))
  obtain ⟨-, h1, h2, h3⟩ := h t ht1' ht2
  rw [← hF, ← QuantumZipper.F2.zeroMinus_congr_drive hE, ← QuantumZipper.F2.zeroPlus_congr_drive hE] at h3
  rw [← QuantumZipper.F2.zeroMinus_congr_drive hE] at h1
  rw [← QuantumZipper.F2.zeroPlus_congr_drive hE] at h2
  exact ev_of_zero (VV_cont hc') ht1'.le h1 h2 h3

/-- The event for the forward chord. -/
theorem evt_fwd (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → Stage} {G : Ω → HField} {σ : Test hWin} (hS : SlitSample γ w P S G σ) :
    ∀ᵐ ω ∂P, Continuous (S ω).W ∧ (S ω).W 0 = 0 ∧ Evt γ w (stoppedDrive (S ω), G ω) := by
  have hγ2 : 0 < γ ^ 2 := by have := hγ.1; positivity
  obtain ⟨hsm, Ω', mΩ', P', 𝓕, B, U, V, T, G', hD, h0, hT, hGm, hG, hi, hL⟩ := MoT.S11S1.slit_field_law_aux hγ hw
  have := hG.prob
  have := hS.field.prob
  have hM := MoT.S11M1.equal_lengths hγ hw hD h0 (hT.mono fun ω h => h.2.2) (S11S4.free_semi hG) hGm hi
  have hX : ∀ᵐ ω ∂P', Continuous (fun v : ℝ≥0 => S07A.revDrive (Anc7.line U ω) 0 (T ω) v) ∧
      Evt γ w ((fun v : ℝ≥0 => S07A.revDrive (Anc7.line U ω) 0 (T ω) v, T ω), G' ω) := by
    filter_upwards [hM, h0, hT, hD.marked] with ω h1 h2 h3 h4
    exact evt_rev h4.contU h2.1 h3.1 h1
  have hgen := Lib.N9_4.ae_gen hγ2 (Lib.N3_2.ordered_adj (w - 2) 0)
  have hgen' : ∀ᵐ ω ∂P, Continuous (S ω).W ∧ (S ω).W 0 = 0 := by
    rw [← hS.chord.2] at hgen
    exact (ae_of_ae_map hS.chord.1 hgen).mono fun ω h => h.2
  have hsm' : AEMeasurable stoppedDrive (P.map S) := by rw [hS.chord.2]; exact hsm
  have hY : HasLawOn P (fun ω => (stoppedDrive (S ω), G ω))
      (((stageLaw (γ ^ 2) (.adjacent (w - 2) 0)).map stoppedDrive).prod (gaussField hWin (S03F1.pinKer S03F1.kerH S03F1.semi))) := by
    have m1 : AEMeasurable (fun ω => stoppedDrive (S ω)) P := hsm'.comp_aemeasurable hS.chord.1
    refine ⟨m1.prodMk hS.field.meas, ?_⟩
    have hI : IndepFun (fun ω => stoppedDrive (S ω)) G P :=
      hS.indep.comp₀ (φ := stoppedDrive) (ψ := id) hS.chord.1 hS.field.meas hsm' aemeasurable_id
    rw [(indepFun_iff_map_prod_eq_prod_map_map m1 hS.field.meas).1 hI, hS.field.map_eq, ← hS.chord.2,
      AEMeasurable.map_map_of_aemeasurable hsm' hS.chord.1]
    rfl
  have hE := transfer hL hY (hX.mono fun ω h => h.1)
    (hgen'.mono fun ω h => h.1.comp (continuous_id.min continuous_const)) (hX.mono fun ω h => h.2)
  filter_upwards [hgen', hE] with ω h1 h2 using ⟨h1.1, h1.2, h2⟩

/-- **11.M2.** -/
theorem equal_slit' : ∀ {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → Stage} {G : Ω → HField} {σ : Test hWin} (hS : SlitSample γ w P S G σ),
    ∀ᵐ ω ∂P, ∀ x ∈ Icc (-1 : ℝ) 0, ∀ x' : ℝ, 0 ≤ x' → bdry (slitMap (S ω)) x = bdry (slitMap (S ω)) x' →
      qLenOn γ offTwo (fieldS γ w σ (S ω) (G ω)) (Icc x 0) = qLenOn γ offTwo (fieldS γ w σ (S ω) (G ω)) (Icc 0 x') := by
  intro γ w hγ hw Ω _ P S G σ hS
  have hSG : ∀ᵐ ω ∂P, ∃ y, SlitGeom (S ω) y := by
    have := MoT.S11S2.slit_geometry hγ hw
    rw [← hS.chord.2] at this
    exact ae_of_ae_map hS.chord.1 this
  filter_upwards [hSG, MoT.S11S4.slit_len hγ hw hS, evt_fwd hγ hw hS] with ω ⟨y, hy⟩ hL ⟨hW, hW0, hE⟩ x hx x' hx' e
  set a := S ω
  set p : Data := (stoppedDrive a, G ω) with hp
  have hVc : Continuous (VV p) := VV_cont (hW.comp (continuous_id.min continuous_const))
  have hV0 : VV p 0 = 0 := by
    rw [VV_eq p ⟨le_rfl, NNReal.coe_nonneg _⟩]; simp
  have hB : Back a (VV p) := fun s hs => by
    rw [VV_eq p hs, QuantumZipper.B2.vrev_of_mem hs]
    show a.W (min (lastVisit a - s.toNNReal) (lastVisit a)) - a.W (min (lastVisit a) (lastVisit a)) =
      a.W ((lastVisit a : ℝ) - s).toNNReal - a.W (lastVisit a : ℝ).toNNReal
    rw [min_eq_left tsub_le_self, min_self, Real.toNNReal_coe, NNReal.sub_def, Real.coe_toNNReal _ hs.1]
  have eH : HH γ w p = shift (fieldS γ w σ a (G ω)) (pinC γ w σ a (G ω)) := by
    have e1 : HH γ w p = chg γ hWin (slitMap a) (fieldK γ w (G ω)) := (S03S2.chg_congr' γ (slit_rev hW hW0 hB) _).symm
    refine DFunLike.ext _ _ fun φ => ?_
    rw [e1, fieldS, S03F1.shift_eval, S03F1.shift_eval]; ring
  set ν := qLenOn γ offTwo (fieldS γ w σ a (G ω)) with hν
  have hr : ∀ B, MeasurableSet B → qLenOn γ offTwo (HH γ w p) B = ENNReal.ofReal (Real.exp (γ / 2 * pinC γ w σ a (G ω))) * ν B :=
    fun B hB => by rw [eH]; exact rule_const S11S4.open_offTwo hL.ruleH hL.limH.1 _ hB
  have hat : ∀ x, ν {x} = 0 := hL.diffH.1
  have key := all_pairs hW hW0 hVc hV0 hB hy (ν := qLenOn γ offTwo (HH γ w p))
    (fun x => by rw [hr _ (measurableSet_singleton x), hat, mul_zero])
    (fun b c => by rw [hr _ measurableSet_Icc]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hL.finH b c)) hE hx hx' e
  rw [hr _ measurableSet_Icc, hr _ measurableSet_Icc] at key
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top).1 key

end MoT.S11M2
