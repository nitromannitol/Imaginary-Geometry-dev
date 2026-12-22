import IGBlueprint.Lib.N51_3FinSep
import IGBlueprint.Lib.N51_2FinSet

/-!
# Node 51.2: the trap

A stretch of a branch inside a disc which joins two boundary points on the two sides of the target keeps the branch in the disc
(`trap_curve`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N51_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N51_1Fin.Tre (Fwd)
open IGBlueprint.Lib.N36_2Fin (Past)
open IGBlueprint.Lib.N16_1Fin (Mob)

local notation "I" => unitInterval

theorem outer_conn {R : ℝ} (hR : 0 < R) : IsPreconnected {z : ℂ | 0 < z.im ∧ R < ‖z‖} := by
  have h1 : Convex ℝ {ξ : ℂ | Real.log R < ξ.re ∧ 0 < ξ.im ∧ ξ.im < Real.pi} :=
    (convex_halfSpace_re_gt _).inter ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _))
  have e : {z : ℂ | 0 < z.im ∧ R < ‖z‖} = Complex.exp '' {ξ : ℂ | Real.log R < ξ.re ∧ 0 < ξ.im ∧ ξ.im < Real.pi} := by
    ext z
    constructor
    · rintro ⟨hz, hz'⟩
      have hz0 : z ≠ 0 := by rintro rfl; simp at hz
      refine ⟨Complex.log z, ⟨?_, ?_, ?_⟩, Complex.exp_log hz0⟩
      · rw [Complex.log_re]; exact Real.log_lt_log hR hz'
      · rw [Complex.log_im]
        exact lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hz.le) fun h => hz.ne' (Complex.arg_eq_zero_iff.1 h.symm).2
      · rw [Complex.log_im]
        exact lt_of_le_of_ne (Complex.arg_le_pi z) fun h => hz.ne' (Complex.arg_eq_pi_iff.1 h).2
    · rintro ⟨ξ, ⟨h1, h2, h3⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [Complex.exp_im]; exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi h2 h3)
      · rw [Complex.norm_exp, ← Real.log_lt_iff_lt_exp hR]; exact h1
  rw [e]
  exact h1.isPreconnected.image _ Complex.continuous_exp.continuousOn

theorem trap {B W : Set ℂ} (hB : IsCompact B) (hpre : IsPreconnected B) (hsub : ∀ z ∈ B, 0 ≤ z.im) {R : ℝ} (hBR : ∀ z ∈ B, ‖z‖ ≤ R)
    {y x y' : ℝ} (hy : y < x) (hy' : x < y') (hyB : (y : ℂ) ∈ B) (hyB' : (y' : ℂ) ∈ B) (hxB : (x : ℂ) ∉ B)
    (hW : IsPreconnected W) (hWB : ∀ z ∈ W, 0 < z.im ∧ z ∉ B) (hxW : (x : ℂ) ∈ closure W) {q : ℂ} (hq : q ∈ W) (hqR : R < ‖q‖) : False := by
  have hR : 0 < R := by
    have h1 := hBR _ hyB
    have h2 := hBR _ hyB'
    rw [Complex.norm_real, Real.norm_eq_abs] at h1 h2
    rcases (abs_nonneg y).eq_or_lt with h | h
    · refine lt_of_lt_of_le (abs_pos.2 ?_) h2
      have := abs_eq_zero.1 h.symm
      linarith
    · linarith
  set O : Set ℂ := {z : ℂ | 0 < z.im ∧ R < ‖z‖} with hO
  set f : ℂ → ℂ := fun z => z - x with hf
  have hfc : Continuous f := by fun_prop
  have hW2 : IsPreconnected (W ∪ O) := hW.union q hq ⟨(hWB q hq).1, hqR⟩ (outer_conn hR)
  refine N51_3Fin.no_cross (B := f '' B) (W := f '' (W ∪ O)) (p := y' - x) (n := y - x) (hB.image hfc) (hpre.image _ hfc.continuousOn) ?_
    (by linarith) ⟨y', hyB', by simp [hf]⟩ (by linarith) ⟨y, hyB, by simp [hf]⟩ (hW2.image _ hfc.continuousOn) ?_ ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨by simpa [hf] using hsub z hz, fun h => hxB ?_⟩
    rwa [← sub_eq_zero.1 h]
  · rintro _ ⟨z, hz, rfl⟩
    have h1 : 0 < z.im ∧ z ∉ B := by
      rcases hz with hz | hz
      · exact hWB z hz
      · exact ⟨hz.1, fun h => absurd (hBR z h) (not_le.2 hz.2)⟩
    refine ⟨by simpa [hf] using h1.1, ?_⟩
    rintro ⟨z', hz', h⟩
    exact h1.2 (by rwa [← sub_left_injective h])
  · have h1 := map_mem_closure hfc hxW (mapsTo_image f (W ∪ O) |>.mono_left subset_union_left)
    simpa [hf] using h1
  · intro M
    set m : ℝ := max R 0 + |x| + |M| + 1 with hm
    have hm0 : 0 < m := by positivity
    refine ⟨f (m * Complex.I), ⟨_, Or.inr ⟨by simpa using hm0, ?_⟩, rfl⟩, ?_⟩
    · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm0]
      have := le_max_left R 0
      have := abs_nonneg x
      have := abs_nonneg M
      linarith
    · have h1 : |(f (m * Complex.I)).im| ≤ ‖f (m * Complex.I)‖ := Complex.abs_im_le_norm _
      have h2 : (f (m * Complex.I)).im = m := by simp [hf]
      rw [h2, abs_of_pos hm0] at h1
      have := le_max_right R 0
      have := abs_nonneg x
      have := le_abs_self M
      linarith

/-- **The trap for a branch.** -/
theorem trap_curve {T : Curve} {v : Sph} (hF : Fwd T v) (hT : T.trace ⊆ closure half) {χ : SphereMap} (hχ : Mob χ) {R x y y' s₀ s₁ m t : ℝ}
    (hv : χ v = realPt x) (hy : y < x) (hy' : x < y') (h0 : s₀ ∈ Icc 0 m) (h1 : s₁ ∈ Icc 0 m) (hm : m ∈ Ico (0 : ℝ) 1) (ht : t ∈ Icc m 1)
    (e0 : χ (T.run s₀) = realPt y) (e1 : χ (T.run s₁) = realPt y') (hR : ∀ s ∈ uIcc s₀ s₁, χ (T.run s) ∈ pt '' ball 0 R)
    (hx : ∀ s ∈ uIcc s₀ s₁, T.run s ≠ v) : χ (T.run t) ∈ pt '' ball 0 R := by
  by_contra hn
  obtain ⟨W, hW, hWp, hvW, hWt⟩ := hF m hm
  have hsm : ∀ s ∈ uIcc s₀ s₁, s ∈ Icc 0 m := fun s hs => ⟨(le_min h0.1 h1.1).trans hs.1, hs.2.trans (max_le h0.2 h1.2)⟩
  have hrc : Continuous T.run := N17_2Window.continuous_run T
  have hne : ∀ s ∈ uIcc s₀ s₁, χ (T.run s) ≠ pole := fun s hs h => by
    obtain ⟨z, -, h2⟩ := hR s hs
    exact OnePoint.coe_ne_infty _ (h2.trans h)
  have hval : ∀ q : Sph, q ≠ pole → pt (value q) = q := fun q h => N4_5.pt_value' h
  set b : ℝ → ℂ := fun s => value (χ (T.run s)) with hb
  have hbc : ContinuousOn b (uIcc s₀ s₁) := fun s hs =>
    ((show ContinuousAt value ((χ ∘ T.run) s) from N4_5.continuousAt_value (hne s hs)).comp
      (hχ.cont.comp hrc).continuousAt).continuousWithinAt
  have hbB : IsCompact (b '' uIcc s₀ s₁) := isCompact_uIcc.image_of_continuousOn hbc
  have hbR : ∀ z ∈ b '' uIcc s₀ s₁, ‖z‖ < R := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨z, hz, h2⟩ := hR s hs
    show ‖value (χ (T.run s))‖ < R
    rw [← h2]
    exact mem_ball_zero_iff.1 hz
  obtain ⟨z₀, hz₀, hmax⟩ := hbB.exists_isMaxOn ⟨_, s₀, left_mem_uIcc, rfl⟩ continuous_norm.continuousOn
  set R' := ‖z₀‖ with hR'
  have hR'R : R' < R := hbR _ hz₀
  have hWv : ∀ w ∈ W, χ w = pt (value (χ w)) ∧ value (χ w) ∈ H := fun w hw => by
    have h2 := hχ.half.mapsTo (hW hw).1
    have h3 := (N16_1Fin.pt_value_half h2).symm
    exact ⟨h3, N6_6.mem_of_pt_mem_half (h3 ▸ h2)⟩
  have hvc : ContinuousOn (fun w => value (χ w)) W := fun w hw =>
    ((N4_5.continuousAt_value (by rw [(hWv w hw).1]; exact OnePoint.coe_ne_infty _)).comp hχ.cont.continuousAt).continuousWithinAt
  -- a point of the region outside the disc
  obtain ⟨q, hq, hqR⟩ : ∃ q ∈ W, R' < ‖value (χ q)‖ := by
    have ho : IsOpen (χ ⁻¹' (pt '' closedBall 0 R')ᶜ) :=
      (((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.isOpen_compl).preimage hχ.cont
    have h2 : T.run t ∈ χ ⁻¹' (pt '' closedBall 0 R')ᶜ := by
      rintro ⟨z, hz, h3⟩
      exact hn ⟨z, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).trans_lt hR'R), h3⟩
    obtain ⟨q, h3, h4⟩ := mem_closure_iff.1 (hWt t ht) _ ho h2
    refine ⟨q, h4, not_le.1 fun h5 => h3 ⟨_, mem_closedBall_zero_iff.2 h5, (hWv q h4).1.symm⟩⟩
  refine trap (B := b '' uIcc s₀ s₁) (W := (fun w => value (χ w)) '' W) (R := R') hbB (isPreconnected_uIcc.image _ hbc) ?_
    (fun z hz => hmax hz) hy hy' ⟨s₀, left_mem_uIcc, by simp only [hb]; rw [e0]; rfl⟩ ⟨s₁, right_mem_uIcc, by simp only [hb]; rw [e1]; rfl⟩ ?_
    (hWp.image _ hvc) ?_ ?_ (mem_image_of_mem _ hq) hqR
  · rintro _ ⟨s, hs, rfl⟩
    refine N6_3Fin.closure_half_coe ?_
    show pt (value (χ (T.run s))) ∈ _
    rw [hval _ (hne s hs)]
    exact hχ.closed (hT ⟨s, ⟨(hsm s hs).1, (hsm s hs).2.trans hm.2.le⟩, rfl⟩)
  · rintro ⟨s, hs, h2⟩
    refine hx s hs (hχ.bij.1 ?_)
    rw [hv, ← hval _ (hne s hs)]
    exact congrArg pt h2
  · rintro _ ⟨w, hw, rfl⟩
    refine ⟨(hWv w hw).2, ?_⟩
    rintro ⟨s, hs, h2⟩
    have h3 : χ (T.run s) = χ w := by
      rw [(hWv w hw).1, ← hval _ (hne s hs)]
      exact congrArg pt h2
    exact (hW hw).2 ⟨s, hsm s hs, hχ.bij.1 h3⟩
  · have h2 : ContinuousAt (fun w => value (χ w)) v :=
      (N4_5.continuousAt_value (by rw [hv]; exact OnePoint.coe_ne_infty _)).comp hχ.cont.continuousAt
    have h3 := h2.continuousWithinAt.mem_closure_image hvW
    rw [hv] at h3
    exact h3

end IGBlueprint.Lib.N51_2Fin
