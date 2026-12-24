import IGBlueprint.Lib.N79_1HitOneLowRoot

/-!
# Node 79.1: `LowGeom`

The plane geometry of a contact from above. The proof is the one of `oneCut` (`N79_1HitOneRoot`), read in the strip and with the
contacts on the other side: between two contacts `i y'`, `i y''` of `A` with `y'' < x < y'` the line `G` from `i x`, which leaves the
half disc, meets `A`; from there it follows `F0`, and so `A`, through the time `t`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Dmb

open IGBlueprint IGBlueprint.Lib IGBlueprint.Root79Line2 Set Filter Topology
open scoped Real Classical

/-- The turn of the strip which puts the height `x` of the edge at `0` and the edge on the real line. -/
def turnAt (x : ℝ) (z : ℂ) : ℂ := Complex.I * z + (x:ℂ)

theorem turnAt_im (x : ℝ) (z : ℂ) : (turnAt x z).im = z.re := by simp [turnAt]

theorem turnAt_edge (x y : ℝ) : turnAt x ((y:ℂ)*Complex.I) = ((x - y : ℝ) : ℂ) := by
  unfold turnAt
  rw [mul_comm (y:ℂ), ← mul_assoc, Complex.I_mul_I]
  push_cast
  ring

theorem norm_turnAt (x c : ℝ) (z : ℂ) : turnAt x z = Complex.I * (z - (c:ℂ)*Complex.I) + ((x - c : ℝ) : ℂ) := by
  unfold turnAt
  rw [mul_sub, mul_comm (c:ℂ), ← mul_assoc, Complex.I_mul_I]
  push_cast
  ring

theorem turnAt_cont {C : Curve} {S : Set ℝ} (h : ∀ u ∈ S, ∃ z : ℂ, C.run u = pt z) (x : ℝ) :
    ContinuousOn (fun u => turnAt x (value (C.run u))) S := by
  intro u hu
  obtain ⟨z, e⟩ := h u hu
  have h1 : ContinuousAt value (C.run u) := by
    rw [e]
    exact IGBlueprint.Lib.N1_1.continuousAt_value z
  exact ((continuousAt_const.mul (h1.comp (IGBlueprint.Lib.N17_2Window.continuous_run C).continuousAt)).add
    continuousAt_const).continuousWithinAt

/-- **The line `G` meets `A` between the two contacts.** -/
theorem meets {A G : Curve} {t' t'' x y' y'' tp c ε r : ℝ} (ht : t' ≤ t'') (hx' : x < y') (hx'' : y'' < x)
    (e' : A.run t' = pt ((y':ℂ)*Complex.I)) (e'' : A.run t'' = pt ((y'':ℂ)*Complex.I))
    (hA : ∀ u ∈ Icc t' t'', ∃ z : ℂ, A.run u = pt z ∧ 0 ≤ z.re ∧ ‖z - (tp:ℂ)*Complex.I‖ < r)
    (hr : r + |x - tp| + |x - c| ≤ ε) (hG0 : G.run 0 = pt ((x:ℂ)*Complex.I))
    (hG : ∀ u ∈ unitInterval, ∃ z : ℂ, G.run u = pt z ∧ 0 ≤ z.re) (hG1 : G.run 1 ∉ stripD c ε) :
    ∃ u ∈ unitInterval, ∃ τ ∈ Icc t' t'', G.run u = A.run τ := by
  have h0 : (0:ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have h1 : (1:ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have hJc := turnAt_cont (C := A) (S := Icc t' t'') (fun u hu => (hA u hu).imp fun _ h => h.1) x
  have hKc := turnAt_cont (C := G) (S := unitInterval) (fun u hu => (hG u hu).imp fun _ h => h.1) x
  have im : ∀ {C : Curve} {u : ℝ}, (∃ z : ℂ, C.run u = pt z ∧ 0 ≤ z.re) → 0 ≤ (turnAt x (value (C.run u))).im := by
    rintro C u ⟨z, e, hz⟩
    rw [turnAt_im, e]
    exact hz
  have at_ : ∀ {C : Curve} {u y : ℝ}, C.run u = pt ((y:ℂ)*Complex.I) → turnAt x (value (C.run u)) = ((x - y : ℝ) : ℂ) := by
    intro C u y e
    rw [e]
    exact turnAt_edge x y
  obtain ⟨w, ew, hw⟩ := hG 1 h1
  have far1 : ε - |x - c| ≤ ‖turnAt x w‖ := by
    have h2 : ε ≤ ‖w - (c:ℂ)*Complex.I‖ := by
      by_contra hlt
      exact hG1 ⟨w, ⟨hw, not_le.1 hlt⟩, ew.symm⟩
    have h3 := norm_sub_le (turnAt x w) ((x - c : ℝ) : ℂ)
    rw [show turnAt x w - ((x - c : ℝ) : ℂ) = Complex.I * (w - (c:ℂ)*Complex.I) by rw [norm_turnAt x c]; ring,
      norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at h3
    linarith
  have hmeet : ((fun u => turnAt x (value (G.run u))) '' unitInterval ∩
      (fun u => turnAt x (value (A.run u))) '' Icc t' t'').Nonempty := by
    refine IGBlueprint.Lib.N10_8Fin.cross_far (isCompact_Icc.image_of_continuousOn hJc)
      (isPreconnected_Icc.image _ hJc) ?_ (xL := x - y') (xR := x - y'') (by linarith) (by linarith)
      ⟨t', left_mem_Icc.2 ht, at_ e'⟩ ⟨t'', right_mem_Icc.2 ht, at_ e''⟩
      (isPreconnected_Icc.image _ hKc) ?_ ⟨0, h0, ?_⟩ (b := turnAt x w) ⟨1, h1, ?_⟩ ?_
    · rintro _ ⟨u, hu, rfl⟩
      exact im ((hA u hu).imp fun _ h => ⟨h.1, h.2.1⟩)
    · rintro _ ⟨u, hu, rfl⟩
      exact im (hG u hu)
    · have h2 := at_ hG0
      rw [sub_self, Complex.ofReal_zero] at h2
      exact h2
    · simp only [ew]
      rfl
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨z, e, -, hz⟩ := hA u hu
      simp only [e]
      change ‖turnAt x z‖ < _
      refine lt_of_lt_of_le ?_ far1
      rw [norm_turnAt x tp]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      linarith
  obtain ⟨_, ⟨u, hu, rfl⟩, τ, hτ, e⟩ := hmeet
  refine ⟨u, hu, τ, hτ, ?_⟩
  obtain ⟨a, ea, -⟩ := hG u hu
  obtain ⟨b, eb, -⟩ := hA τ hτ
  simp only [ea, eb] at e
  have e2 : Complex.I * b = Complex.I * a := add_right_cancel e
  rw [ea, eb, mul_left_cancel₀ Complex.I_ne_zero e2]

/-- **`LowGeom`.** -/
theorem lowGeom : LowGeom := by
  intro A F0 a0 t b0 tp c0 ε0 hAs hFs ha0 hat htb0 hb0 hsub hAt hcont hre hfin hstay
  have hab : a0 < b0 := hat.trans htb0
  obtain ⟨κ, hκc, hκm, hκI, hκ⟩ := clock_of_subarc hAs hFs ha0 hab hb0 hsub
  have htm : t ∈ Icc a0 b0 := ⟨hat.le, htb0.le⟩
  have hbm : b0 ∈ Icc a0 b0 := right_mem_Icc.2 hab.le
  refine ⟨?_, 1, one_pos, fun c ε hε _ htpc => ?_⟩
  · obtain ⟨z, hz, e⟩ := hstay (κ t) ⟨(hκI htm).1, (hκm htm hbm htb0).trans_le (hκI hbm).2⟩
    rw [hκ t htm, hAt] at e
    have h2 := hz.2
    rw [OnePoint.coe_injective e, ← sub_mul, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at h2
    exact h2
  set σ := ε - |tp - c| with hσ
  have hσp : 0 < σ := by rw [hσ]; linarith
  -- a short stretch of the path near the contact
  have hNo : IsOpen (pt '' Metric.ball ((tp:ℂ)*Complex.I) (σ/4)) := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  have htN : A.run t ∈ pt '' Metric.ball ((tp:ℂ)*Complex.I) (σ/4) := by
    rw [hAt]
    exact ⟨_, Metric.mem_ball_self (by linarith), rfl⟩
  obtain ⟨δ, hδ, hδs⟩ := Metric.isOpen_iff.1 (hNo.preimage (IGBlueprint.Lib.N17_2Window.continuous_run A)) t htN
  set t1 := max a0 (t - δ/2) with ht1
  set b := min b0 (t + δ/2) with hb
  have ht1t : t1 < t := max_lt hat (by linarith)
  have htb : t < b := lt_min htb0 (by linarith)
  have ha0t1 : a0 ≤ t1 := le_max_left _ _
  have hbb0 : b ≤ b0 := min_le_left _ _
  have hnear : ∀ u ∈ Icc t1 b, ∃ z : ℂ, A.run u = pt z ∧ 0 ≤ z.re ∧ ‖z - (tp:ℂ)*Complex.I‖ < σ/4 := by
    intro u hu
    have h1 : u ∈ Metric.ball t δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h2 : t - δ/2 ≤ u := (le_max_right _ _).trans hu.1
      have h3 : u ≤ t + δ/2 := hu.2.trans (min_le_right _ _)
      constructor <;> linarith
    obtain ⟨z, hz, e⟩ := hδs h1
    obtain ⟨z', e', hz'⟩ := hre u ⟨ha0t1.trans hu.1, hu.2.trans hbb0⟩
    have ezz : z = z' := OnePoint.coe_injective (e.trans e')
    exact ⟨z, e.symm, ezz ▸ hz', by rwa [Metric.mem_ball, dist_eq_norm] at hz⟩
  obtain ⟨t', ht', y', hy', hAt'⟩ := hcont (min (t - t1) (σ/4)) (lt_min (by linarith) (by linarith))
  have ht't1 : t1 < t' := by linarith [ht'.1, min_le_left (t - t1) (σ/4)]
  have hy'σ : y' < tp + σ/4 := by linarith [hy'.2, min_le_right (t - t1) (σ/4)]
  refine ⟨y' - tp, by linarith [hy'.1], fun x hx G hGs hG0 hGre hG1 hfol => ?_⟩
  have hx1 := hx.1
  have hx2 : x < y' := by linarith [hx.2]
  obtain ⟨t'', ht'', y'', hy'', hAt''⟩ := hcont (min (t - t') (x - tp)) (lt_min (by linarith [ht'.2]) (by linarith))
  have ht't'' : t' < t'' := by linarith [ht''.1, min_le_left (t - t') (x - tp)]
  have hxy'' : y'' < x := by linarith [hy''.2, min_le_right (t - t') (x - tp)]
  have hsub'' : Icc t' t'' ⊆ Icc t1 b := Icc_subset_Icc ht't1.le (ht''.2.trans htb).le
  have hxtp : |x - tp| < σ/4 := by
    rw [abs_lt]
    constructor <;> linarith
  have hxc : |x - c| ≤ |x - tp| + |tp - c| := abs_sub_le x tp c
  obtain ⟨u, hu, τ, hτ, huτ⟩ := meets ht't''.le hx2 hxy'' hAt' hAt'' (fun u hu => hnear u (hsub'' hu)) (c := c) (ε := ε)
    (by linarith) hG0 hGre hG1
  have hτ1 : t1 ≤ τ := (hsub'' hτ).1
  have hτt : τ < t := hτ.2.trans_lt ht''.2
  have hτb : τ < b := hτt.trans htb
  have hsubm : Icc τ b ⊆ Icc a0 b0 := Icc_subset_Icc (ha0t1.trans hτ1) hbb0
  have hτm : τ ∈ Icc τ b := left_mem_Icc.2 hτb.le
  have hbm' : b ∈ Icc τ b := right_mem_Icc.2 hτb.le
  -- the stretch of `F0` lies in the small half disc
  have hin : ∀ s ∈ Icc (κ τ) (κ b), F0.run s ∈ stripD c ε := by
    intro s hs
    obtain ⟨q, hq, rfl⟩ := intermediate_value_Icc hτb.le (hκc.mono hsubm) hs
    obtain ⟨z, e, hz, hz'⟩ := hnear q ⟨hτ1.trans hq.1, hq.2⟩
    rw [hκ q (hsubm hq), e]
    refine ⟨z, ⟨hz, ?_⟩, rfl⟩
    rw [show z - (c:ℂ)*Complex.I = (z - (tp:ℂ)*Complex.I) + ((tp - c : ℝ) : ℂ)*Complex.I by push_cast; ring]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hmono := hκm.mono hsubm
  obtain ⟨g, hgm, hgI, -, hge⟩ := hfol hFs hGs hG1 (κ τ) (hκI (hsubm hτm)) u hu ((hκ τ (hsubm hτm)).trans huτ.symm) (κ b)
    ⟨hmono.monotoneOn hτm hbm' hτb.le, (hκI (hsubm hbm')).2⟩ hin
  have hvI : ∀ q ∈ Icc τ b, κ q ∈ Icc (κ τ) (κ b) := fun q hq =>
    ⟨hmono.monotoneOn hτm hq hq.1, hmono.monotoneOn hq hbm' hq.2⟩
  have hτ0 : 0 ≤ τ := ha0.trans (hsubm hτm).1
  have hb1 : b ≤ 1 := hbb0.trans hb0
  have arc : (A.part τ b).subarc G := subarc_of_mono hAs hGs hτ0 hτb hb1 (σ := fun q => g (κ q))
    (fun q hq q' hq' hlt => hgm (hvI q hq) (hvI q' hq') (hmono hq hq' hlt)) (fun q hq => hgI (hvI q hq))
    fun q hq => (hge _ (hvI q hq)).trans (hκ q (hsubm hq))
  obtain ⟨s, hsc, hsm, hsI, hs⟩ := clock_of_subarc hAs hGs hτ0 hτb hb1 arc
  exact ⟨hGs, τ, b, hτ0, hτt, htb, hb1, s, hsc, hsm, hsI, hs⟩

end IGBlueprint.Lib.N79_1Dmb
