import IGBlueprint.Lib.N56_6FinDefs
import IGBlueprint.Lib.N38_6Fin
import IGBlueprint.Lib.N56_1FinGap
import IGBlueprint.Lib.N56_1FinMir
import IGBlueprint.Lib.N61_2FinBas
import IGBlueprint.Lib.N76_9FinGir

/-!
# Node 56.6: turns, reflection, drift, and the passage to the cuts of the ray

`invStep`, `diskStep`, `turnStep`, `driftStep`, `lawStep`. A visited point needs finitely many times, so the change of the drift on finite
intervals (Cameron–Martin, `N76_9Fin.cm_drift`) is enough for an almost surely empty level.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace IGBlueprint.Lib.N56_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N38_6Fin (Vis cis_mul)
open IGBlueprint.Lib.N23_1Fin (AllGen)

/-! ### Turns -/

/-- A turn carries the levels. -/
theorem lv_turn {W : Angle} {c : ℝ} (hA : AllGen W) (hB : AllGen fun t => c + W t) (j : ℕ) (z : ℂ) :
    z ∈ Lv W j ↔ cis c * z ∈ Lv (fun t => c + W t) j := by
  have htip : ∀ t, radialTip (fun t => c + W t) t = cis c * radialTip W t := fun t =>
    N20_1.radialTip_rotate hA.cont (hA.gen0 _) c (hB.gen0 _)
  have hc := N56_1Fin.cis_ne c
  refine and_congr ?_ (and_congr ?_ (exists_congr fun t => and_congr Iff.rfl (forall_congr' fun i => ?_)))
  · rw [circle, mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, norm_mul, norm_cis, one_mul]
  · rw [cis_mul]; exact (mul_right_injective₀ hc).ne_iff.symm
  · rw [htip]; exact (mul_right_injective₀ hc).eq_iff.symm

/-- **`InvStep` holds.** -/
theorem invStep : InvStep := by
  intro k ρ W c hA hB h j h1 h2 U hU hne
  let e : ℂ ≃ᵢ ℂ := IsometryEquiv.mk' (fun z => cis c * z) (fun z => cis (-c) * z) (fun z => by
    rw [← mul_assoc, ← cis_mul, add_neg_cancel, N56_1Fin.cis_zero', one_mul])
    (Isometry.of_dist_eq fun x y => by rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, norm_cis, one_mul])
  have h3 : e '' (Lv W j ∩ e ⁻¹' U) = Lv (fun t => c + W t) j ∩ U := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hU⟩, rfl⟩; exact ⟨(lv_turn hA hB j x).1 hx, hU⟩
    · rintro ⟨hy, hyU⟩
      obtain ⟨x, rfl⟩ := e.surjective y
      exact ⟨x, ⟨(lv_turn hA hB j x).2 hy, hyU⟩, rfl⟩
  have h4 := h j h1 h2 (e ⁻¹' U) (hU.preimage e.continuous) (by
    rw [← h3] at hne; exact hne.of_image)
  rw [← h3, e.isometry.dimH_image]
  exact h4

theorem empty_turn (m : ℕ) : Inv fun W => Lv W m = ∅ := fun W c hA hB h =>
  eq_empty_iff_forall_notMem.2 fun z hz => by
    have hc := N56_1Fin.cis_ne c
    have h1 := (lv_turn hA hB m ((cis c)⁻¹ * z)).2 (by rwa [mul_inv_cancel_left₀ hc])
    rw [h] at h1; exact h1

/-! ### The disk -/

/-- **`DiskStep` holds.** -/
theorem diskStep : DiskStep := by
  intro q ρ μ M hq hρ hm w v hv
  have hreg := N38_6Fin.wp_reg μ hq hρ
  have := (N38_6Fin.wp_law' μ hq hρ).1
  have h1 : ∀ᵐ a ∂wpLaw q ρ μ, ∃ m, M = m + 1 ∧ N38_6Fin.MulP a m := by
    filter_upwards [hreg, hm] with a ha hma using N38_6Fin.planeCount a ha.1 ha.2.1 ha.2.2 M hma
  obtain ⟨a, m, rfl, -⟩ := h1.exists
  have h2 : ∀ᵐ a ∂wpLaw q ρ μ, N38_6Fin.MulP a m := h1.mono fun a ⟨m', he, h⟩ => by
    rwa [Nat.succ_injective he]
  have h3 := N38_6Fin.gapStep q ρ μ m hq hρ (N38_6Fin.inwardStep q ρ μ m hq hρ h2)
  filter_upwards [N38_6Fin.startStep q ρ (-μ) m hq hρ h3 w v hv, N23_1Fin.ae_allGen (w := w) (μ := -μ) hq hρ hv,
    (n20_1 q ρ (-μ) hq hρ).1 w v hv] with r h4 hA h5
  exact N38_6Fin.diskCount r hA h5.1 m (N38_6Fin.backStep r.W hA m h4)

/-! ### Reflection -/

theorem lv_neg {W : Angle} (hA : AllGen W) {m : ℕ} (h : Lv W m = ∅) : Lv (fun t => -W t) m = ∅ :=
  eq_empty_iff_forall_notMem.2 fun z hz => by
    have hA' : AllGen fun t => -W t := N66_2Fin.allGen_neg hA
    have ht : ∀ t, radialTip (fun t => -W t) t = conj (radialTip W t) := fun t => N20_2.radialTip_neg (hA.gen0 t) (hA'.gen0 t)
    have h1 : conj z ∈ Lv W m := by
      obtain ⟨h1, h2, t, h3, h4⟩ := hz
      refine ⟨N56_1Fin.conj_circle.2 h1, fun h => h2 ?_, t, h3, fun i => ?_⟩
      · show z = cis (-W 0)
        rw [N20_2.cis_neg_eq_conj, ← h, Complex.conj_conj]
      · rw [← h4 i, ht, Complex.conj_conj]
    rw [h] at h1; exact h1

/-- **`TurnStep` holds.** -/
theorem turnStep : TurnStep := by
  intro q ρ μ w x m hq hρ hx h
  have h1 : ∀ w', ∀ᵐ r ∂OneRadial q ρ μ w' x, Lv r.W m = ∅ := fun w' =>
    N56_1Fin.ae_turn (p := fun r => Lv r.W m = ∅) hq hρ hx (fun c r h1 h2 h3 => empty_turn m r.W c h1 h2 h3) h w'
  refine ⟨h1, fun w' => ?_⟩
  have hx' : 2 * π - x ∈ Icc 0 (2 * π) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h2 : ∀ᵐ r ∂OneRadial q ρ (- -μ) (-w') (2 * π - (2 * π - x)), Lv (fun t => - -r.W t) m = ∅ := by
    rw [neg_neg, sub_sub_cancel]; simpa only [neg_neg] using h1 (-w')
  have h3 := N56_7Fin.ae_reflect (p := fun W => Lv (fun t => -W t) m = ∅) hq hρ hx' (μ := -μ) (w := w') (by
    filter_upwards [h2, N23_1Fin.ae_allGen (w := -w') (μ := - -μ) hq hρ (by rwa [sub_sub_cancel])] with r a1 a2
    simp only [neg_neg] at a1
    exact lv_neg a2 a1)
  simpa only [neg_neg] using h3

/-! ### The drift -/

open IGBlueprint.Lib.OneLaw IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneStrong QuantumZipper.RS IGBlueprint.Lib.N76_9Fin in
/-- A property of the path passes to the equation with drifted noise. -/
theorem ae_drf {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {q ρ μ w x b : ℝ} {z : ℝ≥0} [IsProbabilityMeasure P]
    (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous (B · ω)) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π))
    {p : Radial → Prop} (h : ∀ᵐ r ∂OneRadial q ρ μ w x, p r) (hB0 : ∀ ω, B 0 ω = 0) : ∀ᵐ ω ∂P, p (radProc q ρ μ w x (drf b z B) ω) := by
  have hm1 := measurable_toCPath hBm hBc
  have hm2 := measurable_toCPath (measurable_drf (b := b) (z := z) hBm) (continuous_drf hBc)
  have hac : P.map (toCPath (drf b z B) (continuous_drf hBc)) ≪ P.map (toCPath B hBc) := by
    rw [← cm_drift hB hBm hBc]
    exact (withDensity_absolutelyContinuous _ _).map hm1
  obtain ⟨S, hS, hSp, hS0⟩ := N56_1Fin.exists_full h
  rw [show OneRadial q ρ μ w x = _ from OneUnique.radial_eq_map hρ hx hB hBm hBc hB0,
    Measure.map_apply (measurable_radProc hBm hBc hρ) hS.compl] at hS0
  have hT : MeasurableSet {f | radProc q ρ μ w x canonBM f ∈ S} := measurable_radProc measurable_canonBM continuous_canonBM hρ hS
  have h1 : ∀ᵐ f ∂P.map (toCPath B hBc), f ∈ {f | radProc q ρ μ w x canonBM f ∈ S} := by
    refine (ae_map_iff hm1.aemeasurable hT).2 ?_
    exact (measure_eq_zero_iff_ae_notMem.1 hS0).mono fun ω h => not_not.1 h
  exact (ae_of_ae_map hm2.aemeasurable (hac.ae_le h1)).mono fun ω h => hSp _ h

open IGBlueprint.Lib.OneLaw IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneStrong QuantumZipper.RS IGBlueprint.Lib.N76_9Fin in
/-- **The drift of the equation is a drift of the noise.** -/
theorem drf_eq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {q ρ μ μ' w x b : ℝ} {z : ℝ≥0}
    [IsProbabilityMeasure P] (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous (B · ω)) (hρ : -2 < ρ)
    (hx : x ∈ Icc 0 (2 * π)) (hb : q * μ' = Real.sqrt q * b + q * μ) :
    ∀ᵐ ω ∂P, ∀ u ≤ z, (radProc q ρ μ' w x B ω).W u = (radProc q ρ μ w x (drf b z B) ω).W u := by
  filter_upwards [ae_good_drf (q := q) (μ := μ) (b := b) (z := z) hB hBm hBc hρ hx, ae_fin_eq (q := q) (μ := μ') hB hBm hBc hρ hx] with ω h1 h2
  have h3 := goodGap_gapPath hBc hρ h2.1 h2.2
  have h5 : (radProc q ρ μ' w x B ω).past z = (radProc q ρ μ w x (drf b z B) ω).past z := by
    unfold radProc
    rw [ite_eq_left h1.1, ite_eq_left h2.1]
    refine past_build_congr fun u hu => ?_
    refine gap_uniq (a := (ρ+2)/2) (by linarith) h3.1 h1.2.1 (h3.2.2.1 u) (h1.2.2.2.1 u) fun s hs => ?_
    have h4 : drf b z B s ω = B s ω + b * s := by unfold drf; rw [min_eq_left (hs.trans hu)]
    rw [h3.2.2.2 s, h1.2.2.2.2 s]
    beta_reduce
    rw [h4, hb]
    ring
  intro u hu
  have h6 := congrFun (congrArg (fun p => p.1) h5) u
  simpa [Radial.past, min_eq_right hu] using h6

/-- **`DriftStep` holds.** -/
theorem driftStep : DriftStep := by
  intro q ρ μ μ' w x m hq hρ hx h
  obtain ⟨P, hP, hB, hP0⟩ := RadTransfer.exists_wiener
  have := hP
  have hBm := RadTransfer.measurable_canonBM0
  have hBc := RadTransfer.continuous_canonBM0
  have hq' := Real.mul_self_sqrt hq.le
  refine RadTransfer.ae_radial_of_ae (p := fun r => Lv r.W m = ∅) hq hρ hx hB hP0 ?_
  have h1 : ∀ᵐ f ∂P, ∀ N : ℕ, _ := ae_all_iff.2 fun N : ℕ =>
    (ae_drf (b := Real.sqrt q * (μ' - μ)) (z := N) hB hBm hBc hρ hx h RadTransfer.canonBM0_zero).and
      (drf_eq (q := q) (μ := μ) (μ' := μ') (w := w) (b := Real.sqrt q * (μ' - μ)) (z := N) hB hBm hBc hρ hx (by linear_combination (μ - μ') * hq'))
  filter_upwards [h1] with f h1
  refine eq_empty_iff_forall_notMem.2 fun z ⟨h2, h3, t, h4, h5⟩ => ?_
  obtain ⟨N, hN⟩ := exists_nat_ge (Finset.univ.sup t)
  obtain ⟨h6, h7⟩ := h1 N
  have h8 : ∀ i, t i ≤ N := fun i => (Finset.le_sup (Finset.mem_univ i)).trans hN
  refine eq_empty_iff_forall_notMem.1 h6 z ⟨h2, ?_, t, h4, fun i => ?_⟩
  · rw [← h7 0 bot_le]; exact h3
  · rw [← N61_2Fin.tip_congr fun u hu => h7 u (hu.trans (h8 i))]; exact h5 i

/-! ### From all starts to the cuts of the ray -/

/-- An empty level is a measurable property. -/
theorem exists_empty_set (m : ℕ) : ∃ S : Set Angle, MeasurableSet S ∧ ∀ W, AllGen W → (W ∈ S ↔ Lv W (m + 1) = ∅) := by
  let e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have he : ∀ n, 0 < e n := fun n => by positivity
  let c : ℕ → Angle → ℂ → ℝ := fun n W z => |‖z‖ - 1| + max 0 (e n - ‖z - cis (W 0)‖)
  have hW0 : Measurable fun p : Angle × ℂ => cis (p.1 0) :=
    N38_6Fin.continuous_cis'.measurable.comp ((measurable_pi_apply 0).comp measurable_fst)
  have h2 : ∀ n, ∃ S : Set Angle, MeasurableSet S ∧ ∀ W, AllGen W → (W ∈ S ↔ ∃ z, c n W z ≤ 0 ∧ Vis W (m + 1) z) :=
    fun n => N38_6Fin.exists_vis_set m (c n) (by
      show Measurable fun p : Angle × ℂ => |‖p.2‖ - 1| + max 0 (e n - ‖p.2 - cis (p.1 0)‖)
      exact ((measurable_snd.norm.sub_const 1).abs).add
        (measurable_const.max (measurable_const.sub (measurable_snd.sub hW0).norm))) (fun W z => by positivity) (fun W => by
      show Continuous fun z : ℂ => |‖z‖ - 1| + max 0 (e n - ‖z - cis (W 0)‖)
      fun_prop)
  choose S hS hSm using h2
  refine ⟨(⋃ n, S n)ᶜ, (MeasurableSet.iUnion hS).compl, fun W hA => ?_⟩
  rw [mem_compl_iff, ← not_nonempty_iff_eq_empty, not_iff_not, mem_iUnion]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨z, h3, h4⟩ := (hSm n W hA).1 hn
    have a1 := abs_nonneg (‖z‖ - 1)
    have a2 := le_max_left (0 : ℝ) (e n - ‖z - cis (W 0)‖)
    have a3 := le_max_right (0 : ℝ) (e n - ‖z - cis (W 0)‖)
    have h3 : |‖z‖ - 1| + max 0 (e n - ‖z - cis (W 0)‖) ≤ 0 := h3
    refine ⟨z, mem_sphere_zero_iff_norm.2 (sub_eq_zero.1 (abs_eq_zero.1 (by linarith))), fun h => ?_, h4⟩
    have a4 : (0 : ℝ) < ‖z - cis (W 0)‖ := by linarith [he n]
    rw [h, sub_self, norm_zero] at a4
    exact lt_irrefl _ a4
  · rintro ⟨z, h3, h4, h5⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.2 (sub_ne_zero.2 h4))
    have h6 : e n < ‖z - cis (W 0)‖ := hn
    refine ⟨n, (hSm n W hA).2 ⟨z, ?_, h5⟩⟩
    show |‖z‖ - 1| + max 0 (e n - ‖z - cis (W 0)‖) ≤ 0
    rw [mem_sphere_zero_iff_norm.1 h3, sub_self, abs_zero, max_eq_left (by linarith), add_zero]

open IGBlueprint.Lib.N73_1Fin (fut wp_given stP st stP_past fut_radial) in
/-- **`LawStep` holds.** -/
theorem lawStep : LawStep := by
  intro q ρ μ m hq hρ hm h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hpi := Real.pi_pos
  obtain ⟨S, hS, hSm⟩ := exists_empty_set m
  have hBm : MeasurableSet {r : Radial | r.W ∉ S} := N20_1R.measurable_W hS.compl
  refine ae_all_iff.2 fun s : ℚ => ?_
  have hgen := N73_1Fin.wp_gen (μ := μ) hq hρ
  have h1 := (wp_given (μ := μ) hq hρ s).2.2.2.2 univ _ MeasurableSet.univ hBm
  have h2 : wpLaw q ρ μ {a | a.past s ∈ univ ∧ a.inward s ∈ {r : Radial | r.W ∉ S}} = 0 := by
    rw [h1, preimage_univ, Measure.restrict_univ, lintegral_eq_zero_of_ae_eq_zero]
    filter_upwards [hgen] with a hg
    have hX : a.X s ∈ Icc 0 (2 * π) := N73_1Fin.mem_Icc_of_generated hg.1 s
    show fut q ρ μ (stP s (a.past s)) _ = 0
    rw [stP_past a le_rfl, fut_radial hq hρ hX]
    set v : ℝ := -(st s a).1.arg with hv
    have hx' : 2 * π - a.X s ∈ Icc 0 (2 * π) := ⟨by linarith [hX.2], by linarith [hX.1]⟩
    have e : v - a.X s + 2 * π - v = 2 * π - a.X s := by ring
    have h6 := N28_1Fin.radial_reciprocal_map (q := q) (μ := -μ) (w := v) (v := v - a.X s) hρ (by rw [e]; exact hx')
    rw [e] at h6
    have h7 : OneRadial q ρ (-μ) v (2 * π - a.X s) {r | r.W ∉ S} = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [h v _ hx', N23_1Fin.ae_allGen (w := v) (μ := -μ) hq hρ hx'] with r a1 a2
      exact not_not.2 ((hSm _ a2).2 a1)
    rw [← h6, Measure.map_apply (N20_1R.measurable_Sh _) hBm] at h7
    exact h7
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2, hgen] with a a1 a2
  exact (hSm _ (N28_1Fin.inward_allGen a2.1 s)).1 (not_not.1 fun h => a1 ⟨mem_univ _, h⟩)

end IGBlueprint.Lib.N56_6Fin
