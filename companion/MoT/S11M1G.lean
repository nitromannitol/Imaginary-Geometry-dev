import MoT.S11M1C
import MoT.S11M1E
import MoT.S11M1F
import MoT.S07C
import MoT.Sk11Def
import MoT.Anc_7_1Def
import MoT.SRO3B

/-!
# 11.M1, part G: one fixed time

`at_time`: the statement at all times below a fixed `s`, on the event `s < T`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open InteractingSLE
open QuantumZipper (zeroMinus zeroPlus)
open scoped NNReal ENNReal Real

namespace MoT.S11M1

variable {γ w r : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
  {B U V : ℝ≥0 → Ω → ℝ} {T : Ω → ℝ≥0} {G : Ω → HField}

/-- The field at the fixed time `s`, given the driver through `s` (Lemma 7.1 with the terminal mean at the gap `Z_T`). -/
theorem field_at (hγ : 0 < γ) (hD : Anc7.Driver γ r P 𝓕 B U V T) (hG : S03F1.IsFree hWin S03F1.kerH P G) (hGm : Measurable G)
    (hi : Indep (⨆ t, 𝓕 t) (MeasurableSpace.comap G inferInstance) P) {Z : ℝ≥0 → Ω → ℝ} (hZ : ∀ t, Measurable[𝓕 t] (Z t))
    (hZc : ∀ ω, Continuous (Z · ω)) (hZe : ∀ᵐ ω ∂P, ∀ t, Z t ω = V (min t (T ω)) ω - U (min t (T ω)) ω) (s : ℝ≥0) :
    Anc6.FreeGivenOn (𝓕 s) P {ω | s ≤ T ω} hWin S03F1.kerH (fun ω => mn γ r (Z s ω))
      (fun ω => chg γ hWin (S07A.FRev (Anc7.line U ω) s (T ω)) (G ω + regular hWin (mn γ r (Z (T ω) ω)))) := by
  have hp : IsStronglyProgressive 𝓕 Z := StronglyAdapted.isStronglyProgressive_of_continuous (fun t => (hZ t).stronglyMeasurable) hZc
  have hZT : Measurable[hD.stop.measurableSpace] fun ω => Z (T ω) ω := by
    have h := measurable_stoppedValue hp hD.stop
    exact h
  have hle : hD.stop.measurableSpace ≤ ⨆ t, 𝓕 t := hD.stop.measurableSpace_le'
  have h1 := free_random_mean (𝒟 := hD.stop.measurableSpace) (M := fun ω => mn γ r (Z (T ω) ω)) hD.stop.measurableSpace_le hG hGm
    (indep_of_indep_of_le_right hi.symm hle) (fun ω => S05M6.locInt_mean .half γ r 0 _)
    fun φ => @measurable_mean Ω hD.stop.measurableSpace γ r _ hZT φ
  have h2 : Anc6.FreeGiven hD.stop.measurableSpace P hWin S03F1.kerH
      (fun ω => Anc6.Frame.half.mean γ r 0 ((V (T ω) ω - U (T ω) ω : ℝ) : ℂ)) fun ω => G ω + regular hWin (mn γ r (Z (T ω) ω)) := by
    refine S07C.fgo_congr h1 (ae_of_all _ fun _ _ => rfl) ?_
    filter_upwards [hZe] with ω h _
    rw [h (T ω), min_self]
  have h3 := S07C.chord_force hγ hD.brown hD.filt hD.adaptedU hD.adaptedV hD.stop hD.marked hD.drive h2
    (σ := fun _ => s) (isStoppingTime_const 𝓕 s)
  rw [IsStoppingTime.measurableSpace_const] at h3
  refine S07C.fgo_congr h3 (ae_of_all _ fun _ _ => rfl) ?_
  filter_upwards [hZe] with ω h hω
  rw [h s, min_eq_left hω]

/-- **All times below a fixed `s`.** -/
theorem at_time (hγ : γ ∈ Ioo 0 2) (hD : Anc7.Driver γ r P 𝓕 B U V T) (h0 : ∀ᵐ ω ∂P, U 0 ω = 0 ∧ V 0 ω = -1)
    (hT : ∀ᵐ ω ∂P, ∀ t < T ω, V t ω < U t ω) (hG : S03F1.IsFree hWin S03F1.kerH P G) (hGm : Measurable G)
    (hi : Indep (⨆ t, 𝓕 t) (MeasurableSpace.comap G inferInstance) P) {s : ℝ≥0} (hs : 0 < s) :
    ∀ᵐ ω ∂P, s < T ω → ∀ t : ℝ, 0 < t → t < s →
      -1 < zeroMinus (Anc7.line U ω) t ∧ zeroMinus (Anc7.line U ω) t < 0 ∧ 0 < zeroPlus (Anc7.line U ω) t ∧
      qLenOn γ Sk11.offTwo (chg γ hWin (S07A.FRev (Anc7.line U ω) 0 (T ω)) (Anc.fieldK γ w (G ω)))
          (Icc (zeroMinus (Anc7.line U ω) t) 0) =
        qLenOn γ Sk11.offTwo (chg γ hWin (S07A.FRev (Anc7.line U ω) 0 (T ω)) (Anc.fieldK γ w (G ω)))
          (Icc 0 (zeroPlus (Anc7.line U ω) t)) := by
  have hγ0 : 0 < γ := hγ.1
  -- the gap, continuous for every sample
  obtain ⟨Z, hZ, hZc, hZe⟩ := S07C.good_stop hD.filt (V := fun t ω => V t ω - U t ω) (fun t => (hD.adaptedV t).sub (hD.adaptedU t)) hD.stop
    (hD.marked.mono fun ω h => h.contV.sub h.contU)
  have hF := field_at hγ0 hD hG hGm hi hZ hZc hZe s
  set E : Set Ω := {ω | s ≤ T ω} with hE
  have hEm : MeasurableSet E := 𝓕.le s _ hF.event
  let h' := hF.meas.mk
  have hm' : Measurable h' := hF.meas.measurable_mk
  have he' : ∀ᵐ ω ∂P, ω ∈ E → chg γ hWin (S07A.FRev (Anc7.line U ω) s (T ω)) (G ω + regular hWin (mn γ r (Z (T ω) ω))) = h' ω :=
    (ae_restrict_iff' hEm).1 hF.meas.ae_eq_mk
  have hF' : Anc6.FreeGivenOn (𝓕 s) P E hWin S03F1.kerH (fun ω => mn γ r (Z s ω)) h' :=
    S07C.fgo_congr hF he' (ae_of_all _ fun _ _ => rfl)
  obtain ⟨ρ, -, hρ⟩ := SRO3.exists_unit_test
  obtain ⟨hp1, hp2⟩ := pinLaw_free hρ
  -- for each lower bound of the gap
  have key : ∀ n : ℕ, ∃ X : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous (X · ω)) ∧ (∀ ω, X 0 ω = 0) ∧
      (∀ᵐ ω ∂P, ∀ t ≤ s, X t ω = B t ω + ∫ x in (0 : ℝ)..t, -(r / γ) * (min (Z x.toNNReal ω) (-(1 / ((n : ℝ) + 1))))⁻¹) ∧
      ∀ᵐ ω ∂P, ω ∈ E → SlitGood γ (fun t => γ * X t.toNNReal ω) s
        (S10.slitField γ (fun t => γ * X t.toNNReal ω) s (pinned ρ (mn γ r (Z s ω)) (h' ω))) := fun n => by
    obtain ⟨Q, X, q1, q2, q3, q4, q5, q6⟩ := exists_bm hD.brown hD.filt hZ hZc (-(r / γ)) (δ := 1 / ((n : ℝ) + 1)) (by positivity) s
    refine ⟨X, q4, q5, q6, ?_⟩
    have hcs := measurable_cut q4 q3.2.1 s
    have hcm : Measurable (cut q4 s) := hcs.mono (𝓕.le s) le_rfl
    have l1 := pinned_law hF' hm' (fun ω => S05M6.locInt_mean .half γ r 0 _)
      (fun φ => @measurable_mean Ω (𝓕 s) γ r _ (hZ s) φ) hρ hcs
    have l2 := good_ae hγ hs q3 q4 hp2
    have hac : (P.restrict E).map (cut q4 s) ≪ Q.map (cut q4 s) :=
      ((Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans q2).map hcm
    have l3 : ∀ᵐ p ∂(P.restrict E).map fun ω => (cut q4 s ω, pinned ρ (mn γ r (Z s ω)) (h' ω)), Fine γ s p.1 p.2 := by
      rw [l1]; exact (hac.prod Measure.AbsolutelyContinuous.rfl).ae_le l2
    have hpm : Measurable fun ω => pinned ρ (mn γ r (Z s ω)) (h' ω) :=
      measurable_pinned ρ hm' (fun ω => S05M6.locInt_mean .half γ r 0 _) fun φ => measurable_mean ((hZ s).mono (𝓕.le s) le_rfl) φ
    have l4 := (ae_restrict_iff' hEm).1 (ae_of_ae_map (hcm.prodMk hpm).aemeasurable l3)
    filter_upwards [l4] with ω h hω
    refine h hω _ fun t ht => ?_
    show γ * X t.toNNReal ω = γ * X (min t.toNNReal s) ω
    rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 ht.2)]
  choose X x1 x2 x3 x4 using key
  filter_upwards [ae_all_iff.2 x3, ae_all_iff.2 x4, he', hZe, h0, hT, hD.marked, hD.drive, hD.brown.eval_zero_ae_eq_zero] with
    ω y3 y4 ye yZ y0 yT ym yd yB hsT t ht hts
  have hsE : ω ∈ E := hsT.le
  have hsT' : (s : ℝ) < T ω := NNReal.coe_lt_coe.2 hsT
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 hs
  have hnn : ∀ x ∈ Icc (0 : ℝ) s, x.toNNReal ≤ s := fun x hx => Real.toNNReal_le_iff_le_coe.2 hx.2
  have hneg : ∀ x ∈ Icc (0 : ℝ) s, Anc7.line V ω x < Anc7.line U ω x := fun x hx => yT _ ((hnn x hx).trans_lt hsT)
  have hZx : ∀ x ∈ Icc (0 : ℝ) s, Z x.toNNReal ω = Anc7.line V ω x - Anc7.line U ω x := fun x hx => by
    rw [yZ, min_eq_left ((hnn x hx).trans hsT.le)]; rfl
  -- the gap is bounded away from zero
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ x ∈ Icc (0 : ℝ) s, Z x.toNNReal ω ≤ -(1 / ((n : ℝ) + 1)) := by
    obtain ⟨x₀, hx₀, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := s)).exists_isMaxOn ⟨0, le_rfl, hs'.le⟩
      ((hZc ω).comp continuous_real_toNNReal).continuousOn
    have h1 : Z x₀.toNNReal ω < 0 := by rw [hZx x₀ hx₀]; exact sub_neg.2 (hneg x₀ hx₀)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.2 h1)
    exact ⟨n, fun x hx => (hmax hx).trans (by simp only [Function.comp]; linarith)⟩
  have hWe : EqOn (fun t : ℝ => γ * X n t.toNNReal ω) (Anc7.line U ω) (Icc 0 s) := fun x hx => by
    have a1 := y3 n x.toNNReal (hnn x hx)
    have a2 := yd x.toNNReal ((hnn x hx).trans hsT.le)
    rw [Real.coe_toNNReal x hx.1] at a1 a2
    have a3 : ∫ y in (0 : ℝ)..x, -(r / γ) * (min (Z y.toNNReal ω) (-(1 / ((n : ℝ) + 1))))⁻¹ =
        -(r / γ) * ∫ y in (0 : ℝ)..x, (Anc7.line V ω y - Anc7.line U ω y)⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le hx.1] at hy
      have hy' : y ∈ Icc (0 : ℝ) s := ⟨hy.1, hy.2.trans hx.2⟩
      show -(r / γ) * (min (Z y.toNNReal ω) (-(1 / ((n : ℝ) + 1))))⁻¹ = _
      rw [min_eq_left (hn y hy'), hZx y hy']
    show γ * X n x.toNNReal ω = U x.toNNReal ω
    rw [a1, a2, a3, y0.1]
    field_simp
    ring
  have hg := y4 n hsE
  rw [← ye hsE] at hg
  refine one_sample ym.contU hs' hsT' (continuous_const.mul ((x1 n ω).comp continuous_real_toNNReal)) (by simp [x2 n ω])
    (by simp [Anc7.line, y0.1]) hWe ym.contV hneg (fun x hx => ?_) hg ht hts
  have h1 := ym.eq x ⟨hx.1, hx.2.trans hsT'.le⟩
  have h2 : Anc7.line V ω 0 = -1 := by simp [Anc7.line, y0.2]
  rw [h2] at h1; exact h1

end MoT.S11M1
