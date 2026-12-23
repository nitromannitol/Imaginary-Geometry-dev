import IGBlueprint.Lib.N65_3FinClk
import IGBlueprint.Lib.N43_4FinPrC

/-!
# Node 72.8, `WallRay`: two paths with one curve

`trk_map`: the image of a stopped path under a continuous map is a stopped path, and its curve is the image of the curve. `germ_of_crv`: two paths which are constant on no interval and
have the same curve run along each other at each time before the end.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_8Fin.Wry

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N30_1PrefixParts (prefixParam prefixRaw)
open IGBlueprint.Lib.N43_1Fin (Trk)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N28_2Fin (LocArc)

local notation "I" => unitInterval

variable {β α : ℝ → ℂ} {z w : ℂ} {T S : ℝ}

/-- **The image of a stopped path.** -/
theorem trk_map (x : Trk β z T) {F : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D) (hF : ContinuousOn F D) (hK : insert z (β '' Iic T) ⊆ D) :
    ∃ y : Trk (fun t => F (β t)) (F z) T, y.crv = x.crv.map (atInfinity F) := by
  have hzD : z ∈ D := hK (mem_insert _ _)
  have hβD : ∀ t ≤ T, β t ∈ D := fun t ht => hK (Or.inr ⟨t, ht, rfl⟩)
  refine ⟨⟨hF.comp x.cont hβD, (hF.continuousAt (hD.mem_nhds hzD)).tendsto.comp x.bot⟩, ?_⟩
  obtain ⟨k1, -⟩ := N43_4Fin.trk_compact x
  have hc : ContinuousOn (atInfinity F) (pt '' insert z (β '' Iic T)) := by
    rintro _ ⟨u, hu, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt (fun u : ℂ => pt (F u)) u := OnePoint.continuous_coe.continuousAt.comp (hF.continuousAt (hD.mem_nhds (hK hu)))
    exact (OnePoint.isOpenEmbedding_coe (X := ℂ)).continuousAt_iff.1 h1
  have hm : ∀ u, x.raw u ∈ pt '' insert z (β '' Iic T) := fun u => by
    have h2 : x.raw u ∈ range x.raw := mem_range_self u
    rwa [show range x.raw = _ from N30_1PrefixParts.range_prefixRaw x.cont x.bot] at h2
  show _ = (Curve.ofRaw x.raw).map _
  rw [N17_2Chart.map_ofRaw (k1.image OnePoint.continuous_coe) hm hc]
  refine congrArg Curve.ofRaw (ContinuousMap.ext fun u => ?_)
  show pt (prefixParam _ (F z) T u) = atInfinity F (pt (prefixParam β z T u))
  show pt _ = pt _
  unfold prefixParam
  split_ifs <;> rfl

/-- The path is constant on no interval. -/
def Moves (β : ℝ → ℂ) (T : ℝ) : Prop := ∀ a b : ℝ, a < b → b ≤ T → ∃ c ∈ Icc a b, β c ≠ β a

theorem moves_of_arc (h : ∀ t ≤ T, LocArc β t) : Moves β T := fun a b hab hb => by
  obtain ⟨d, hd, -, hi⟩ := h a (hab.le.trans hb)
  have h1 : 0 < min d (b - a) := lt_min hd (by linarith)
  refine ⟨a + min d (b - a), ⟨by linarith, by linarith [min_le_right d (b - a)]⟩, fun e => ?_⟩
  have := hi ⟨by linarith, by linarith [min_le_left d (b - a)]⟩ ⟨by linarith, by linarith⟩ e
  linarith

theorem Moves.map (h : Moves β T) {F : ℂ → ℂ} {D : Set ℂ} (hF : InjOn F D) (hD : ∀ t ≤ T, β t ∈ D) : Moves (fun t => F (β t)) T := fun a b hab hb => by
  obtain ⟨c, hc, hn⟩ := h a b hab hb
  exact ⟨c, hc, fun e => hn (hF (hD c (hc.2.trans hb)) (hD a (hab.le.trans hb)) e)⟩

/-- The clock of a path which is constant on no interval is strictly monotone. (From the proof of `N65_3Fin.prefix_ride`.) -/
theorem exists_clk (hβ : Trk β z T) (hi : Moves β T) : ∃ χ, N43_4Fin.Clock hβ.crv (fun x => pt (prefixParam β z T x)) χ ∧ StrictMonoOn χ I := by
  have hP : ∀ x, 0 < x → prefixParam β z T x = β (T + Real.log x) := fun x hx => by unfold prefixParam; rw [ite_eq_right (not_le.2 hx)]
  obtain ⟨χ, hχ⟩ := N47_3Fin.trk_clk hβ
  refine ⟨χ, hχ, fun x hx y hy hxy => (hχ.mono hxy.le).lt_of_ne fun e => ?_⟩
  obtain ⟨v, hv1, hv2⟩ := exists_between hxy
  have hv0 : 0 < v := hx.1.trans_lt hv1
  have hy0 : 0 < y := hv0.trans hv2
  have hcon : ∀ w ∈ Icc v y, pt (prefixParam β z T w) = hβ.crv.run (χ x) := fun w hw => by
    have h1 : χ w = χ x := le_antisymm (e ▸ hχ.mono hw.2) (hχ.mono (hv1.le.trans hw.1))
    rw [← hχ.run w ⟨hv0.le.trans hw.1, hw.2.trans hy.2⟩, h1]
  obtain ⟨c, hc, hn⟩ := hi (T + Real.log v) (T + Real.log y) (by linarith [Real.log_lt_log hv0 hv2]) (by linarith [Real.log_nonpos hy.1 hy.2])
  have e1 : prefixParam β z T (Real.exp (c - T)) = β c := by rw [hP _ (Real.exp_pos _), Real.log_exp]; congr 1; ring
  have hm : Real.exp (c - T) ∈ Icc v y := ⟨(Real.log_le_iff_le_exp hv0).1 (by linarith [hc.1]), (Real.le_log_iff_exp_le hy0).1 (by linarith [hc.2])⟩
  refine hn (OnePoint.coe_injective ?_)
  show pt (β c) = pt (β (T + Real.log v))
  rw [← e1, ← hP v hv0, hcon _ hm, hcon v ⟨le_rfl, hv2.le⟩]

/-- **Two paths with the same curve** run along each other at each time before the end. -/
theorem germ_of_crv (x : Trk α z S) (y : Trk β w T) (e : x.crv = y.crv) (hx : Moves α S) (hy : Moves β T) {s : ℝ} (hs : s < S) :
    ∃ t < T, Germ α β s t := by
  obtain ⟨χ, h1, m1⟩ := exists_clk x hx
  obtain ⟨ψ, h2, m2⟩ := exists_clk y hy
  obtain ⟨κ, k1, k2, k3, k4, k5⟩ := N65_3Fin.inv_clock zero_le_one h2.cont.continuousOn m2
  rw [h2.zero, h2.one] at k1 k2 k5
  rw [h2.zero] at k3
  rw [h2.one] at k4
  -- the times of the first path go to the times of the second one
  have ex : ∀ r < S, Real.exp (r - S) ∈ Ioo (0 : ℝ) 1 := fun r hr => ⟨Real.exp_pos _, by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)⟩
  have hχ : ∀ r < S, χ (Real.exp (r - S)) ∈ Ioo (0 : ℝ) 1 := fun r hr => by
    have h3 := ex r hr
    have h4 := Ioo_subset_Icc_self h3
    exact ⟨by rw [← h1.zero]; exact m1 ⟨le_rfl, zero_le_one⟩ h4 h3.1, by rw [← h1.one]; exact m1 h4 ⟨zero_le_one, le_rfl⟩ h3.2⟩
  have hκ : ∀ r < S, κ (χ (Real.exp (r - S))) ∈ Ioo (0 : ℝ) 1 := fun r hr => by
    have h3 := hχ r hr
    have h4 := Ioo_subset_Icc_self h3
    exact ⟨by rw [← k3]; exact k2 ⟨le_rfl, zero_le_one⟩ h4 h3.1, by rw [← k4]; exact k2 h4 ⟨zero_le_one, le_rfl⟩ h3.2⟩
  set σ : ℝ → ℝ := fun r => T + Real.log (κ (χ (Real.exp (r - S)))) with hσ
  have hsub : Icc (s - (S - s) / 2) (s + (S - s) / 2) ⊆ Iio S := fun r hr => by show r < S; linarith [hr.2]
  refine ⟨σ s, by have := Real.log_neg (hκ s hs).1 (hκ s hs).2; show T + _ < T; linarith, (S - s) / 2, by linarith, σ, rfl, ?_, fun a ha b hb hab => ?_, fun r hr => ?_⟩
  · refine continuousOn_const.add (ContinuousOn.log (k1.comp (h1.cont.comp (by fun_prop)).continuousOn fun r hr => Ioo_subset_Icc_self (hχ r (hsub hr)))
      fun r hr => (hκ r (hsub hr)).1.ne')
  · have h3 : χ (Real.exp (a - S)) < χ (Real.exp (b - S)) := m1 (Ioo_subset_Icc_self (ex a (hsub ha))) (Ioo_subset_Icc_self (ex b (hsub hb))) (Real.exp_lt_exp.2 (by linarith))
    have := Real.log_lt_log (hκ a (hsub ha)).1 (k2 (Ioo_subset_Icc_self (hχ a (hsub ha))) (Ioo_subset_Icc_self (hχ b (hsub hb))) h3)
    show T + _ < T + _; linarith
  · have hr' := hsub hr
    have e1 : pt (α r) = x.crv.run (χ (Real.exp (r - S))) := by
      rw [h1.run _ (Ioo_subset_Icc_self (ex r hr'))]
      unfold prefixParam
      rw [ite_eq_right (not_le.2 (ex r hr').1), Real.log_exp, add_sub_cancel]
    have e2 : pt (β (σ r)) = y.crv.run (ψ (κ (χ (Real.exp (r - S))))) := by
      rw [h2.run _ (Ioo_subset_Icc_self (hκ r hr'))]
      unfold prefixParam
      rw [ite_eq_right (not_le.2 (hκ r hr').1)]
    rw [(k5 _ (Ioo_subset_Icc_self (hχ r hr'))).2] at e2
    exact OnePoint.coe_injective (e2.trans ((congrArg (fun c : Curve => c.run (χ (Real.exp (r - S)))) e).symm.trans e1.symm))

end IGBlueprint.Lib.N72_8Fin.Wry
