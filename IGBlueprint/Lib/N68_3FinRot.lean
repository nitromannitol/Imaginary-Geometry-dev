import IGBlueprint.Lib.N67_2FinEnc
import IGBlueprint.Lib.N61_2FinTrn

/-!
# Node 68.3: the lifted path while some point of the circle is close to the region of the target

`Lib/N67_2FinLog.lean` and `N67_2FinEnc.lean` treat the closing `1`. The same holds for each point `cis γ` of the circle: turn the path by `-γ`. The lifted path does not
change. `sheet`: the points of the circle visited so far have their lifts between `γ` and `γ + 2π`. `enclosed'`: a closed region has a lift in the fill.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N68_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.RadSew (shiftW continuous_shiftW mem_closure_D_cis radialInv_eq_limit)
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N59_2Fin (wc)
open IGBlueprint.Lib.N57_2Fin (lc liftC)
open IGBlueprint.Lib.N67_2Fin (Reach prj cover_prj two_arg)
open IGBlueprint.Lib.N61_2Fin (tip_rot)

variable {W : Angle} {t : ℝ≥0}

theorem cis_mul (a b : ℝ) : cis a * cis b = cis (a + b) := (N61_2Fin.cis_add a b).symm
theorem cis_back (c : ℝ) (z : ℂ) : cis c * (cis (-c) * z) = z := by rw [← mul_assoc, cis_mul, add_neg_cancel]; simp [cis]
theorem cis_back' (c : ℝ) (z : ℂ) : cis (-c) * (cis c * z) = z := by rw [← mul_assoc, cis_mul, neg_add_cancel]; simp [cis]

theorem closure_turn {z : ℂ} (hz : z ∈ closure D) (c : ℝ) : cis c * z ∈ closure D := by
  rw [show closure D = closedBall (0 : ℂ) 1 from closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at hz ⊢
  rwa [norm_mul, N41_1Fin.norm_cis, one_mul]

/-- The inverse map turns with the driver, also on the circle. -/
theorem inv_turn (hW : Continuous W) (hg : diskGenerated W t) (c : ℝ) {v : ℂ} (hv : v ∈ closure D) :
    radialInv (fun s => c + W s) t v = cis c * radialInv W t (cis (-c) * v) := by
  have key : ∀ q ∈ D, radialInv (fun s => c + W s) t q = cis c * radialInv W t (cis (-c) * q) := fun q hq => by
    rw [← N20_1.radialInv_rotate hW (N20_1.mem_D_rotate (-c) hq) c, cis_back]
  by_cases hvD : v ∈ D
  · exact key v hvD
  · refine radialInv_eq_limit (W := fun s => c + W s) (continuous_const.add hW) hv hvD ?_
    have h1 : Tendsto (fun q => cis c * radialInv W t (cis (-c) * q)) (𝓝[D] v) (𝓝 (cis c * radialInv W t (cis (-c) * v))) := by
      refine Tendsto.const_mul _ ((hg.1 _ (closure_turn hv _)).tendsto.comp ?_)
      exact tendsto_nhdsWithin_iff.2 ⟨((continuous_const.mul continuous_id).tendsto v).mono_left nhdsWithin_le_nhds,
        eventually_of_mem self_mem_nhdsWithin fun q hq => subset_closure (N20_1.mem_D_rotate _ hq)⟩
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq using (key q hq).symm

theorem gen_turn (hW : Continuous W) (hg : ∀ s ≤ t, diskGenerated W s) (c : ℝ) : diskGenerated (fun s => c + W s) t := by
  have hWn : Continuous fun s => c + W s := continuous_const.add hW
  have hWc : ContinuousOn (fun s : ℝ => c + W s.toNNReal) (Icc 0 t) := (hWn.comp continuous_real_toNNReal).continuousOn
  refine ⟨?_, radialInv_differentiableOn hWc, RadGen.bijOn_radialInv hWc, RadGen.invOn_radial hWc, RadGen.deriv_radialMap_zero hWc, ?_⟩
  · refine ContinuousOn.congr (f := fun v => cis c * radialInv W t (cis (-c) * v)) ?_ fun v hv => inv_turn hW (hg t le_rfl) c hv
    exact continuousOn_const.mul ((hg t le_rfl).1.comp (continuous_const.mul continuous_id).continuousOn fun v hv => closure_turn hv _)
  · have hne : cis c ≠ 0 := norm_pos_iff.1 (by rw [N41_1Fin.norm_cis]; exact zero_lt_one)
    have h0 : (0 : ℂ) ∈ radialDomain W t := RadGen.zero_mem_radialDomain (hW.comp continuous_real_toNNReal).continuousOn
    have h2 := (hg t le_rfl).2.2.2.2.2
    have h3 : (0 : ℂ) ∈ D \ radialTip W '' Icc 0 t := by rw [h2] at h0; exact connectedComponentIn_subset _ _ h0
    have h4 : (fun z => cis c * z) '' (D \ radialTip W '' Icc 0 t) = D \ radialTip (fun s => c + W s) '' Icc 0 t := by
      ext z
      constructor
      · rintro ⟨q, ⟨hq, hn⟩, rfl⟩
        refine ⟨N20_1.mem_D_rotate c hq, ?_⟩
        rintro ⟨s, hs, he⟩
        rw [tip_rot hW (hg s hs.2)] at he
        exact hn ⟨s, hs, mul_left_cancel₀ hne he⟩
      · rintro ⟨hz, hn⟩
        refine ⟨cis (-c) * z, ⟨N20_1.mem_D_rotate _ hz, ?_⟩, cis_back c z⟩
        rintro ⟨s, hs, he⟩
        exact hn ⟨s, hs, by rw [tip_rot hW (hg s hs.2), he, cis_back]⟩
    show radialDomain (fun s => c + W s) t = _
    rw [N20_1.radialDomain_rotate, h2, ← h4]
    have h5 := (Homeomorph.mulLeft₀ (cis c) hne).image_connectedComponentIn h3
    have e : ∀ S : Set ℂ, Homeomorph.mulLeft₀ (cis c) hne '' S = (fun z => cis c * z) '' S := fun S => rfl
    rw [e, e] at h5
    rw [h5]
    congr 1
    show cis c * 0 = 0
    rw [mul_zero]

theorem allGen_turn (hA : AllGen W) (c : ℝ) : AllGen fun s => c + W s where
  cont := continuous_const.add hA.cont
  gen s t := gen_turn (W := shiftW W s) (continuous_shiftW hA.cont s) (t := t) (fun r _ => hA.gen s r) c
  tip s := (continuous_const.mul (hA.tip s)).congr fun t => (tip_rot (W := shiftW W s) (continuous_shiftW hA.cont s) (hA.gen s t) c).symm

/-- The turned path. -/
def rot (c : ℝ) (r : Radial) : Radial := ⟨fun s => c + r.W s, r.V, r.life⟩

variable {u : ℂ} {r : Radial} {s : ℝ≥0} {ε γ : ℝ}

theorem rot_tip (hA : AllGen r.W) (c : ℝ) (t : ℝ≥0) : (rot c r).tip t = cis c * r.tip t := tip_rot hA.cont (hA.gen0 t) c

theorem rot_whole (hw : Whole r) (hA : AllGen r.W) (c : ℝ) : Whole (rot c r) where
  life := hw.life
  valid := ⟨((continuous_const.mul hw.tip_cont).congr fun t => (rot_tip hA c t).symm).continuousOn, fun t _ => (allGen_turn hA c).gen0 t⟩
  lim := by
    have h1 := hw.lim.const_mul (cis c)
    rw [mul_zero] at h1
    exact h1.congr fun t => (rot_tip hA c t).symm
  cont := continuous_const.add hA.cont

theorem rot_trace (hA : AllGen r.W) (c : ℝ) (s : ℝ≥0) {z : ℂ} : z ∈ (rot c r).trace s ↔ cis (-c) * z ∈ r.trace s := by
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, by rw [rot_tip hA, cis_back']⟩
  · rintro ⟨t, ht, e⟩; exact ⟨t, ht, by rw [rot_tip hA, e, cis_back]⟩

theorem rot_dom (c : ℝ) (s : ℝ≥0) {z : ℂ} : z ∈ (rot c r).dom s ↔ cis (-c) * z ∈ r.dom s := by
  show z ∈ radialDomain (fun s => c + r.W s) s ↔ _
  rw [N20_1.radialDomain_rotate]
  constructor
  · rintro ⟨y, hy, rfl⟩; rw [cis_back']; exact hy
  · exact fun h => ⟨_, h, cis_back c z⟩

/-- **The lift does not change.** -/
theorem rot_lc (hA : AllGen r.W) (c : ℝ) (t : ℝ≥0) : lc (rot c r) t = lc r t := by
  unfold lc
  rw [show N23_1.radialCoverTip (rot c r).W t = _ from N57_2Fin.coverTip_turn hA (allGen_turn hA c) (c := c) (fun _ => rfl) t]
  show _ - ((c + r.W 0 : ℝ) : ℂ) = _
  push_cast; ring

theorem rot_lift (hA : AllGen r.W) (c : ℝ) : liftC (rot c r) = liftC r := by
  unfold liftC N57_2Fin.liftF
  simp only [rot_lc hA c]

/-- The region of the target is close to the point `cis γ` of the circle. -/
structure Near (r : Radial) (s : ℝ≥0) (γ ε : ℝ) : Prop where
  pos : 0 < ε
  off : Disjoint (ball (cis γ) ε) (r.trace s)
  meet : (ball (cis γ) ε ∩ r.dom s).Nonempty

theorem ball_turn {z : ℂ} : cis γ * z ∈ ball (cis γ) ε ↔ z ∈ ball (1 : ℂ) ε := by
  rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, show cis γ * z - cis γ = cis γ * (z - 1) by ring, norm_mul, N41_1Fin.norm_cis, one_mul]

theorem Near.reach (hA : AllGen r.W) (h : Near r s γ ε) : Reach (rot (-γ) r) s ε where
  pos := h.pos
  off := disjoint_left.2 fun z hz h1 => by
    rw [rot_trace hA, neg_neg] at h1
    exact disjoint_left.1 h.off (ball_turn.2 hz) h1
  meet := by
    obtain ⟨p, hp, hp'⟩ := h.meet
    refine ⟨cis (-γ) * p, ?_, ?_⟩
    · rw [← ball_turn (γ := γ), cis_back]; exact hp
    · rw [rot_dom, neg_neg, cis_back]; exact hp'

/-- The point whose opening is at the angle `φ`. -/
theorem half_point {φ : ℝ} (h : φ ∈ Ioo 0 (2 * π)) : cis (φ / 2) ∈ H ∧ 2 * (cis (φ / 2)).arg = φ := by
  have h1 : 0 < φ / 2 := by linarith [h.1]
  have h2 : φ / 2 < π := by linarith [h.2]
  refine ⟨?_, ?_⟩
  · show 0 < (cis (φ / 2)).im
    unfold cis; rw [Complex.exp_ofReal_mul_I_im]; exact Real.sin_pos_of_pos_of_lt_pi h1 h2
  · unfold cis; rw [Complex.arg_exp_mul_I, (toIocMod_eq_self _).2 ⟨by linarith, by linarith⟩]; ring

/-- **The visited points of the circle have their lifts between `γ` and `γ + 2π`.** -/
theorem sheet (hw : Whole r) (hA : AllGen r.W) (h0 : r.W 0 = 2 * u.arg) (hγ : γ ∈ Ioo (2 * u.arg - 2 * π) (2 * u.arg)) (hN : Near r s γ ε) {t : ℝ≥0} (ht : t ≤ s)
    {θ : ℝ} (hθ : θ ∈ Ioo γ (γ + 2 * π)) (e : r.tip t = cis θ) : lc r t = ((θ - 2 * u.arg : ℝ) : ℂ) := by
  obtain ⟨h1, h2⟩ := half_point (φ := 2 * u.arg - γ) ⟨by linarith [hγ.2], by linarith [hγ.1]⟩
  have h3 := N67_2Fin.real_lap (rot_whole hw hA (-γ)) (allGen_turn hA (-γ)) h1 (by rw [h2]; show -γ + r.W 0 = _; rw [h0]; ring) (hN.reach hA) ht
    (θ := θ - γ) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ (by rw [rot_tip hA, e, cis_mul]; congr 1; ring)
  rw [rot_lc hA, h2] at h3
  rw [h3]; congr 1; ring

/-- **A closed region has a lift in the fill.** -/
theorem enclosed' (hw : Whole r) (hA : AllGen r.W) (h0 : r.W 0 = 2 * u.arg) (hγ : γ ∈ Ioo (2 * u.arg - 2 * π) (2 * u.arg)) (hN : Near r s γ ε) {w₀ : ℂ}
    (hw₀ : w₀ ∈ D \ r.trace s) (hd : w₀ ∉ r.dom s) (hfr : frontier (connectedComponentIn (D \ r.trace s) w₀) ⊆ r.trace s) :
    ∃ x, x ≠ pt 0 ∧ coverDisk u x = pt w₀ ∧ x ∈ coverFill (liftC r).trace := by
  obtain ⟨h1, h2⟩ := half_point (φ := 2 * u.arg - γ) ⟨by linarith [hγ.2], by linarith [hγ.1]⟩
  set v := cis ((2 * u.arg - γ) / 2) with hv
  have hne : cis (-γ) ≠ 0 := norm_pos_iff.1 (by rw [N41_1Fin.norm_cis]; exact zero_lt_one)
  set M := Homeomorph.mulLeft₀ (cis (-γ)) hne with hM
  have hMa : ∀ z, M z = cis (-γ) * z := fun _ => rfl
  have hset : M '' (D \ r.trace s) = D \ (rot (-γ) r).trace s := by
    ext z
    constructor
    · rintro ⟨q, ⟨q1, q2⟩, rfl⟩
      exact ⟨N20_1.mem_D_rotate _ q1, fun h => q2 (by rwa [rot_trace hA, hMa, neg_neg, cis_back] at h)⟩
    · rintro ⟨q1, q2⟩
      refine ⟨cis γ * z, ⟨N20_1.mem_D_rotate _ q1, fun h => q2 (by rwa [rot_trace hA, neg_neg])⟩, cis_back' γ z⟩
  have hcomp : connectedComponentIn (D \ (rot (-γ) r).trace s) (M w₀) = M '' connectedComponentIn (D \ r.trace s) w₀ := by
    rw [← hset]; exact (M.image_connectedComponentIn hw₀).symm
  obtain ⟨x, x1, x2, x3⟩ := N67_2Fin.enclosed (rot_whole hw hA (-γ)) (allGen_turn hA (-γ)) h1
    (by rw [h2]; show -γ + r.W 0 = _; rw [h0]; ring) (hN.reach hA) (w₀ := M w₀) (by rw [← hset]; exact mem_image_of_mem _ hw₀)
    (fun h => hd (by rwa [rot_dom, hMa, neg_neg, cis_back] at h)) (by
      rw [hcomp, ← M.image_frontier]
      rintro _ ⟨z, hz, rfl⟩
      rw [rot_trace hA, hMa, neg_neg, cis_back]; exact hfr hz)
  refine ⟨x, x1, ?_, by rwa [rot_lift hA] at x3⟩
  rw [cover_prj _ x1] at x2 ⊢
  have h3 : prj v x = cis (-γ) * w₀ := OnePoint.coe_injective x2
  refine congrArg pt ?_
  have h4 : prj u x = cis γ * prj v x := by
    unfold prj; rw [h2, ← mul_assoc, cis_mul]; congr 2; ring
  rw [h4, h3, cis_back]

end IGBlueprint.Lib.N68_3Fin
