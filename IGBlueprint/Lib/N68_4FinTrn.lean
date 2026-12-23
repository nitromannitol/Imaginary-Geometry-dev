import IGBlueprint.Lib.N68_4FinFre
import IGBlueprint.Lib.N64_1FinTrn

/-!
# Node 68.4: the past winds around the seed when its block begins

`inc_same`: two paths with the same ends have the same winding around a point which is joined to the shore off both. So the winding of the filling around a seed, between two
points of the branch of the seed before its cut, is the winding of the branch. `Br.turn`: the branch closes a turn around the seed when the cell is cut (`turn` of `Good`), so
the winding of the filling from the first visit of the root to the beginning of the block is not zero.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ComplexConjugate

namespace IGBlueprint.Lib.N68_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (toRound ofRound)
open IGBlueprint.Lib.N36_2Fin (Past Sv exists_cell isClosed_past)
open IGBlueprint.Lib.N62_7Fin (Clk exists_clocked)
open IGBlueprint.Lib.N23_1 (radialCoverTip)

variable {P P' : ℝ → ℂ} {a b a' b' : ℝ}

/-- The winding around a shore point depends only on the ends. -/
theorem inc_shore {θ : ℝ} (hab : a ≤ b) (hP : ContinuousOn P (Icc a b)) (h1 : ∀ t ∈ Icc a b, ‖P t‖ ≤ 1) (h2 : ∀ t ∈ Icc a b, P t ≠ ea θ) :
    inc (fun t => P t - ea θ) a b = Complex.log (-(conj (ea θ) * (P b - ea θ))) - Complex.log (-(conj (ea θ) * (P a - ea θ))) := by
  have hθ : ‖ea θ‖ = 1 := ea_norm θ
  have hm : ∀ t ∈ Icc a b, (conj (ea θ) * (P t - ea θ)).re < 0 := fun t ht => by
    have h3 := re_lt hθ (h1 t ht) (h2 t ht)
    rw [mul_sub, Complex.sub_re]
    have : (conj (ea θ) * ea θ).re = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hθ]; simp
    linarith
  have hc : ContinuousOn (fun t => conj (ea θ) * (P t - ea θ)) (Icc a b) := continuousOn_const.mul (hP.sub continuousOn_const)
  rw [← inc_slit_neg hab hc hm]
  have hne0 : conj (ea θ) ≠ 0 := by rw [Ne, map_eq_zero]; exact norm_ne_zero_iff.1 (by rw [hθ]; norm_num)
  have n1 : Nz (fun t => P t - ea θ) a b := nz_left hP h2
  have n2 : Nz (fun _ : ℝ => conj (ea θ)) a b := ⟨continuousOn_const, fun _ _ => hne0⟩
  have h4 := inc_mul n2 n1 hab
  have h5 : inc (fun _ : ℝ => conj (ea θ)) a b = 0 := by
    rw [inc_eq (L := fun _ => Complex.log (conj (ea θ))) ⟨continuousOn_const, fun _ _ => Complex.exp_log hne0⟩ hab, sub_self]
  rw [h4, h5, zero_add]

/-- **Two paths with the same ends** have the same winding around a point which is joined to the shore off both. -/
theorem inc_same {κ : ℝ → ℂ} {θ : ℝ} (hab : a ≤ b) (hab' : a' ≤ b') (hP : ContinuousOn P (Icc a b)) (hP' : ContinuousOn P' (Icc a' b'))
    (h1 : ∀ t ∈ Icc a b, ‖P t‖ ≤ 1) (h1' : ∀ t ∈ Icc a' b', ‖P' t‖ ≤ 1) (ha : P a = P' a') (hb : P b = P' b') (hκ : ContinuousOn κ (Icc 0 1)) (k1 : κ 1 = ea θ)
    (o : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc a b, κ t ≠ P u) (o' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc a' b', κ t ≠ P' u) :
    inc (fun t => P t - κ 0) a b = inc (fun t => P' t - κ 0) a' b' := by
  have z01 : (0 : ℝ) ≤ 1 := zero_le_one
  have e1 := box_disj hab z01 hP hκ fun s hs t ht e => o t ht s hs e.symm
  have e2 := box_disj hab' z01 hP' hκ fun s hs t ht e => o' t ht s hs e.symm
  have e3 := inc_shore hab hP h1 (θ := θ) fun t ht e => o 1 ⟨z01, le_rfl⟩ t ht (k1.trans e.symm)
  have e4 := inc_shore hab' hP' h1' (θ := θ) fun t ht e => o' 1 ⟨z01, le_rfl⟩ t ht (k1.trans e.symm)
  rw [← ha, ← hb, ← e3] at e4
  simp only [box, k1] at e1 e2
  rw [← ha, ← hb] at e2
  linear_combination e1 - e2 - e4

/-- **The branch winds around the seed** between two times at which the lifted tip is a turn apart. -/
theorem tip_turn {u : ℂ} (hu : u ∈ H) {W : Angle} (hA : N23_1Fin.AllGen W) {p τ : ℝ≥0} (hpt : p < τ) (hτ : 0 < τ) (e : radialTip W p = radialTip W τ)
    {σ : ℝ} (hσ : σ ≠ 0) (h : radialCoverTip W τ = radialCoverTip W p + σ * (2 * π)) :
    inc (fun x : ℝ => toRound (diskToHalf u (pt (radialTip W ((τ : ℝ) * x).toNNReal))) - toRound (pt u)) ((p : ℝ) / τ) 1 ≠ 0 := by
  have hτ' : (0 : ℝ) < τ := hτ
  let G : ℂ → ℂ := fun w => toRound (diskToHalf u (pt w))
  have m1 : ∀ w ∈ closedBall (0 : ℂ) 1, pt w ∈ closure disc := fun w hw => N47_2Fin.mem_cdisc.2 (mem_closedBall_zero_iff.1 hw)
  have m2 : ∀ w ∈ closedBall (0 : ℂ) 1, diskToHalf u (pt w) ∈ closure half := fun w hw => by rw [← N47_2Fin.image_dth hu]; exact mem_image_of_mem _ (m1 w hw)
  have Gc : ContinuousOn G (closedBall 0 1) := N5_3Fin.continuousOn_toRound.comp (((N59_2Fin.continuous_diskToHalf u hu).comp OnePoint.continuous_coe).continuousOn) m2
  have Gi : InjOn G (closedBall 0 1) := fun w hw w' hw' h' =>
    OnePoint.coe_injective (N47_2Fin.injOn_dth hu (m1 w hw) (m1 w' hw') (N5_3Fin.injOn_toRound (m2 w hw) (m2 w' hw') h'))
  obtain ⟨k, Cc, hk, hE⟩ := edge (convex_closedBall (0 : ℂ) 1) (c := 0) (δ := 1) subset_rfl one_pos Gc Gi
  have hle : (p : ℝ) / τ ≤ 1 := (div_le_one hτ').2 (NNReal.coe_le_coe.2 hpt.le)
  -- the lifted tip in the clock of the unit interval
  let L : ℝ → ℂ := fun x => Complex.I * radialCoverTip W ((τ : ℝ) * x).toNNReal
  have hL : Continuous L := continuous_const.mul ((N23_1Fin.continuous_coverTip hA).comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)))
  have hexp : ∀ x, Complex.exp (L x) = radialTip W ((τ : ℝ) * x).toNNReal := fun x => N64_1Fin.exp_path hA _
  have tc : Continuous fun x : ℝ => radialTip W ((τ : ℝ) * x).toNNReal := by
    have : (fun x : ℝ => radialTip W ((τ : ℝ) * x).toNNReal) = fun x => Complex.exp (L x) := funext fun x => (hexp x).symm
    rw [this]; exact Complex.continuous_exp.comp hL
  have t1 : ∀ x : ℝ, radialTip W ((τ : ℝ) * x).toNNReal ∈ closedBall (0 : ℂ) 1 := fun x => by
    rw [← hexp, mem_closedBall_zero_iff, Complex.norm_exp]
    have h1 : 0 ≤ (radialCoverTip W ((τ : ℝ) * x).toNNReal).im := by
      have := N23_1Fin.radialCoverTip_im_nonneg' hA 0 ((τ : ℝ) * x).toNNReal
      rwa [N23_1Fin.shiftW_zero] at this
    have h2 : (L x).re = -(radialCoverTip W ((τ : ℝ) * x).toNNReal).im := by show (Complex.I * _).re = _; simp
    rw [h2, Real.exp_le_one_iff]; linarith
  have e1 : ((τ : ℝ) * 1).toNNReal = τ := by rw [mul_one]; exact Real.toNNReal_coe
  have e2 : ((τ : ℝ) * (p / τ)).toNNReal = p := by rw [mul_div_cancel₀ _ hτ'.ne']; exact Real.toNNReal_coe
  have h0 : ∀ x ∈ Icc ((p : ℝ) / τ) 1, radialTip W ((τ : ℝ) * x).toNNReal ≠ 0 := fun x _ => by rw [← hexp]; exact Complex.exp_ne_zero _
  have hu0 : diskToHalf u (pt 0) = pt u := N49_1Fin.toHalf_zero
  have h3 := hE (fun x => radialTip W ((τ : ℝ) * x).toNNReal) (fun _ => 0) _ _ hle tc.continuousOn continuousOn_const (fun x _ => t1 x) (fun _ _ => by simp) h0
  have h4 : inc (fun x : ℝ => radialTip W ((τ : ℝ) * x).toNNReal - 0) ((p : ℝ) / τ) 1 = Complex.I * (σ * (2 * π)) := by
    rw [inc_eq (L := L) ⟨hL.continuousOn, fun x _ => by rw [hexp, sub_zero]⟩ hle]
    show Complex.I * radialCoverTip W ((τ : ℝ) * 1).toNNReal - Complex.I * radialCoverTip W ((τ : ℝ) * (p / τ)).toNNReal = _
    rw [e1, e2, h]; ring
  rw [h4, e1, e2, e, add_sub_cancel_right] at h3
  show inc (fun x : ℝ => G (radialTip W ((τ : ℝ) * x).toNNReal) - toRound (pt u)) _ _ ≠ 0
  have h5 : toRound (pt u) = G 0 := by show _ = toRound (diskToHalf u (pt 0)); rw [hu0]
  rw [h5, h3]
  have h6 : (Complex.I * ((σ : ℂ) * (2 * π))).im = σ * (2 * π) := by
    rw [show Complex.I * ((σ : ℂ) * (2 * π)) = ((σ * (2 * π) : ℝ) : ℂ) * Complex.I by push_cast; ring]; simp
  rw [h6]
  exact mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.2 hk) (Complex.ofReal_ne_zero.2 (mul_ne_zero hσ Real.two_pi_pos.ne'))) Complex.I_ne_zero

/-- The end of the branch in the clock of the radial path. -/
theorem past_clock {d : Fusion} (hW : Continuous (radialTip (Fusion.r d).W)) (hd : ∀ t, ‖radialTip (Fusion.r d).W t‖ ≤ 1) (hu : d.u ∈ H) :
    ∃ φ : ℝ → ℝ, Clk φ ∧ ∀ x ∈ Icc (0 : ℝ) 1, (Fusion.past d).run (φ x) = diskToHalf d.u (pt (radialTip (Fusion.r d).W ((Fusion.time d : ℝ) * x).toNNReal)) := by
  have c1 : Continuous fun v : ℝ => pt ((Fusion.r d).tip ((Fusion.time d : ℝ) * v).toNNReal) :=
    OnePoint.continuous_coe.comp (hW.comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)))
  obtain ⟨φ, hφ⟩ := exists_clocked c1.continuousOn
  have c2 : Continuous fun v : ℝ => diskToHalf d.u (((Fusion.r d).arc (Fusion.time d)).run v) :=
    (N59_2Fin.continuous_diskToHalf d.u hu).comp (N59_2Fin.continuous_run _)
  obtain ⟨ψ, hψ⟩ := exists_clocked c2.continuousOn
  refine ⟨ψ ∘ φ, ⟨fun x hx y hy h => hψ.mono (hφ.maps hx) (hφ.maps hy) (hφ.mono hx hy h), hψ.maps.comp hφ.maps, hψ.surj.comp hφ.surj⟩, fun x hx => ?_⟩
  exact (hψ.run (φ x) (hφ.maps hx)).trans (congrArg _ (hφ.run x hx))

variable {A : Curve} {z : SeedList} {C : ℕ → Region} {f : ℕ → SphereMap} {B c : ℕ → Curve} {a : ℕ → ℝ}

/-- **The past winds around the seed when its block begins.** -/
theorem Br.turn (D : Cd A z C f B) (R : Br A z C c a) (i : ℕ) {d : Fusion} (hu : d.u = z i) (hP : (c i).part 0 (a i) = Fusion.past d)
    (hA : N23_1Fin.AllGen (Fusion.r d).W) (hτ : 0 < Fusion.time d) {p : ℝ≥0} (hp : p < Fusion.time d) (e : radialTip (Fusion.r d).W p = radialTip (Fusion.r d).W (Fusion.time d))
    {σ : ℝ} (hσ : σ ≠ 0) (h : radialCoverTip (Fusion.r d).W (Fusion.time d) = radialCoverTip (Fusion.r d).W p + σ * (2 * π)) (hf : (Fusion.past d).finish = f i pole) :
    ∃ t₀ ∈ Ico 0 (A.firstIn (C i)), crv A t₀ = crv A (A.firstIn (C i)) ∧ inc (fun t => crv A t - crv A (tm A z i)) t₀ (A.firstIn (C i)) ≠ 0 := by
  have huH : d.u ∈ H := hu ▸ D.inH i
  have hτ' : (0 : ℝ) < Fusion.time d := hτ
  have tc : Continuous (radialTip (Fusion.r d).W) := by
    have : radialTip (Fusion.r d).W = fun s => Complex.exp (Complex.I * radialCoverTip (Fusion.r d).W s) := funext fun s => (N64_1Fin.exp_path hA s).symm
    rw [this]; exact Complex.continuous_exp.comp (continuous_const.mul (N23_1Fin.continuous_coverTip hA))
  have t1 : ∀ t, ‖radialTip (Fusion.r d).W t‖ ≤ 1 := fun t => by
    rw [← N64_1Fin.exp_path hA, Complex.norm_exp]
    have h1 := N23_1Fin.radialCoverTip_im_nonneg' hA 0 t
    rw [N23_1Fin.shiftW_zero] at h1
    have h2 : (Complex.I * radialCoverTip (Fusion.r d).W t).re = -(radialCoverTip (Fusion.r d).W t).im := by simp
    rw [h2, Real.exp_le_one_iff]; linarith
  obtain ⟨φ, hφ, hφr⟩ := past_clock (d := d) tc t1 huH
  have key := tip_turn huH hA hp hτ e hσ h
  rw [hu] at key hφr
  obtain ⟨θ, θm, θr, θa, θl⟩ := R.clock i
  have ha := R.aI i
  have haI : a i ∈ unitInterval := ⟨ha.1.le, ha.2⟩
  let E : ℝ → ℂ := fun x => toRound (diskToHalf (z i) (pt (radialTip (Fusion.r d).W ((Fusion.time d : ℝ) * x).toNNReal)))
  let g : ℝ → ℝ := fun x => θ (a i * φ x)
  set x₀ : ℝ := (p : ℝ) / Fusion.time d with hx₀
  have x0 : 0 ≤ x₀ := by positivity
  have x1 : x₀ < 1 := (div_lt_one hτ').2 (NNReal.coe_lt_coe.2 hp)
  have am : ∀ x ∈ Icc (0 : ℝ) 1, a i * φ x ∈ Icc 0 (a i) := fun x hx => ⟨mul_nonneg ha.1.le (hφ.maps hx).1, mul_le_of_le_one_right ha.1.le (hφ.maps hx).2⟩
  have gm : MonotoneOn g (Icc 0 1) := fun x hx y hy hxy => θm.monotoneOn (am x hx) (am y hy) (mul_le_mul_of_nonneg_left (hφ.mono hx hy hxy) ha.1.le)
  have hE : ∀ x ∈ Icc (0 : ℝ) 1, crv A (g x) = E x := fun x hx => by
    show toRound (A.run (θ (a i * φ x))) = _
    rw [(θr _ (am x hx)).2, ← N1_1.part_run (c i) haI (hφ.maps hx), hP, hφr x hx]
  have φ1 : φ 1 = 1 := hφ.one
  have g1 : g 1 = A.firstIn (C i) := by show θ (a i * φ 1) = _; rw [φ1, mul_one, θa]
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have m0 : x₀ ∈ Icc (0 : ℝ) 1 := ⟨x0, x1.le⟩
  have Ec : Continuous E := by
    refine N5_3Fin.continuousOn_toRound.comp_continuous ((N59_2Fin.continuous_diskToHalf _ (D.inH i)).comp (OnePoint.continuous_coe.comp (tc.comp (continuous_real_toNNReal.comp
      (continuous_const.mul continuous_id))))) fun x => ?_
    rw [← N47_2Fin.image_dth (D.inH i)]; exact mem_image_of_mem _ (N47_2Fin.mem_cdisc.2 (t1 _))
  have E1 : ∀ x ∈ Icc (0 : ℝ) 1, ‖E x‖ ≤ 1 := fun x hx => by rw [← hE x hx]; exact crv_disc D.tr (θr _ (am x hx)).1
  have e0 : E x₀ = E 1 := by
    show toRound (diskToHalf _ (pt (radialTip _ ((Fusion.time d : ℝ) * (p / Fusion.time d)).toNNReal))) = toRound (diskToHalf _ (pt (radialTip _ ((Fusion.time d : ℝ) * 1).toNNReal)))
    rw [mul_div_cancel₀ _ hτ'.ne', mul_one, Real.toNNReal_coe, Real.toNNReal_coe, e]
  have hs := D.clock i
  have hsI : A.firstIn (C i) ≤ 1 := hs.2.1.le.trans hs.2.2.1
  have hqc : crv A (tm A z i) = toRound (pt (z i)) := by rw [← D.at_seed i]; rfl
  have rc := D.reg i
  have hsc := (D.mem_block i).1
  -- the seed is not on the path before its time
  have nA : ∀ {x : ℝ}, 0 ≤ x → Nz (fun t => crv A t - crv A (tm A z i)) x (A.firstIn (C i)) := fun hx =>
    nz_left ((crv_cont D.tr).mono (Icc_subset_Icc hx hsI)) fun t ht e' => by
      have := rc.2 t ⟨hx.trans ht.1, ht.2.trans hsI⟩ e'; linarith [ht.2]
  have nE : Nz (fun x => E x - crv A (tm A z i)) x₀ 1 := nz_left Ec.continuousOn fun x hx e' => by
    have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨x0.trans hx.1, hx.2⟩
    rw [← hE x hx'] at e'
    have h2 := rc.2 _ (θr _ (am x hx')).1 e'
    have h3 := gm hx' m1 hx'.2
    rw [g1] at h3
    have h4 : g x = tm A z i := h2
    linarith
  -- the same winding before the end
  have same : ∀ x ∈ Icc x₀ 1, g x < A.firstIn (C i) → inc (fun t => crv A t - crv A (tm A z i)) (g x₀) (g x) = inc (fun y => E y - crv A (tm A z i)) x₀ x := fun x hx hlt => by
    have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨x0.trans hx.1, hx.2⟩
    have g0 := (θr _ (am x₀ m0)).1.1
    obtain ⟨κ, t, -, k1, k2, k3, k4, k5⟩ := R.free D i (r := g x) ⟨(θr _ (am x hx')).1.1, hlt⟩
    have h2 := inc_same (P := crv A) (P' := E) (κ := κ) (θ := t) (gm m0 hx' hx.1) hx.1 ((crv_cont D.tr).mono (Icc_subset_Icc g0 (θr _ (am x hx')).1.2)) Ec.continuousOn
      (fun y hy => crv_disc D.tr ⟨g0.trans hy.1, hy.2.trans (θr _ (am x hx')).1.2⟩) (fun y hy => E1 y ⟨x0.trans hy.1, hy.2.trans hx.2⟩) (hE x₀ m0) (hE x hx') k1 k4
      (fun y hy u hu => k5 y hy u ⟨g0.trans hu.1, hu.2⟩) fun y hy u hu => by
        have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨x0.trans hu.1, hu.2.trans hx.2⟩
        rw [← hE u hu']; exact k5 y hy _ ⟨(θr _ (am u hu')).1.1, gm hu' hx' hu.2⟩
    rw [k3] at h2; exact h2
  obtain ⟨LA, lA⟩ := (nA (θr _ (am x₀ m0)).1.1).log (by rw [← g1]; exact gm m0 m1 x1.le)
  obtain ⟨LE, lE⟩ := nE.log x1.le
  have gx : g x₀ ≤ A.firstIn (C i) := by rw [← g1]; exact gm m0 m1 x1.le
  -- the first time at which the clock is at its end
  have hφc := hφ.cont
  have hSc : IsClosed (Icc x₀ 1 ∩ φ ⁻¹' {1}) := (hφc.mono (Icc_subset_Icc x0 le_rfl)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hSb : BddBelow (Icc x₀ 1 ∩ φ ⁻¹' {1}) := ⟨x₀, fun _ h => h.1.1⟩
  obtain ⟨hy, hyφ⟩ := hSc.csInf_mem ⟨1, ⟨x1.le, le_rfl⟩, φ1⟩ hSb
  set y := sInf (Icc x₀ 1 ∩ φ ⁻¹' {1}) with hyd
  have hyφ' : φ y = 1 := hyφ
  have hy01 : y ∈ Icc (0 : ℝ) 1 := ⟨x0.trans hy.1, hy.2⟩
  have hEy : ∀ x ∈ Icc y 1, E x = E 1 := fun x hx => by
    have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hy01.1.trans hx.1, hx.2⟩
    have h2 : φ x = 1 := le_antisymm (hφ.maps hx').2 (hyφ' ▸ hφ.mono hy01 hx' hx.1)
    rw [← hE x hx', ← hE 1 m1]; show crv A (θ _) = crv A (θ _); rw [h2, φ1]
  -- no winding while the branch stands still
  have still : LE 1 - LE y = 0 := by
    rw [← inc_eq (lE.mono hy.1 le_rfl) hy.2, inc_congr (δ := fun _ => E 1 - crv A (tm A z i)) hy.2 (nE.mono hy.1 le_rfl) fun x hx => by
      show E x - _ = E 1 - _
      rw [hEy x hx]]
    have hne : E 1 - crv A (tm A z i) ≠ 0 := nE.2 1 ⟨x1.le, le_rfl⟩
    rw [inc_eq (L := fun _ => Complex.log (E 1 - crv A (tm A z i))) ⟨continuousOn_const, fun _ _ => Complex.exp_log hne⟩ hy.2, sub_self]
  have key' : LE 1 - LE x₀ ≠ 0 := by
    have h2 := inc_eq lE x1.le
    have h3 : inc (fun x => E x - crv A (tm A z i)) x₀ 1 ≠ 0 := by rw [hqc]; exact key
    rwa [h2] at h3
  have hxy : x₀ < y := lt_of_le_of_ne hy.1 fun e' => key' (by rw [e']; exact still)
  have before : ∀ x ∈ Ico x₀ y, g x < A.firstIn (C i) := fun x hx => by
    have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨x0.trans hx.1, hx.2.le.trans hy.2⟩
    have h2 : φ x < 1 := lt_of_le_of_ne (hφ.maps hx').2 fun h' => absurd (csInf_le hSb ⟨⟨hx.1, hx'.2⟩, h'⟩) hx.2.not_ge
    rw [← g1]
    exact θm (am x hx') (am 1 m1) (mul_lt_mul_of_pos_left (by rw [φ1]; exact h2) ha.1)
  refine ⟨g x₀, ⟨(θr _ (am x₀ m0)).1.1, before x₀ ⟨le_rfl, hxy⟩⟩, by rw [hE x₀ m0, e0, ← hE 1 m1, g1], ?_⟩
  rw [inc_eq lA gx]
  suffices hs' : LA (A.firstIn (C i)) - LA (g x₀) = LE y - LE x₀ by
    rw [hs']; intro h'; exact key' (by linear_combination still + h')
  refine eq_of_sub_eq_zero (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨δ₁, d1, h2⟩ := Metric.continuousOn_iff.1 lA.1 _ (right_mem_Icc.2 gx) (ε / 2) (half_pos hε)
  obtain ⟨δ₂, d2, h3⟩ := Metric.continuousOn_iff.1 lE.1 y hy (ε / 2) (half_pos hε)
  obtain ⟨σ₁, s1, s2⟩ := θl δ₁ d1
  -- a time shortly before
  obtain ⟨x, hx, hx1, hx2⟩ : ∃ x ∈ Ico x₀ y, y - δ₂ < x ∧ σ₁ < a i * φ x := by
    have h4 : ContinuousWithinAt (fun x => a i * φ x) (Icc 0 1) y := (continuousWithinAt_const.mul (hφc y hy01))
    have h5 : σ₁ < a i * φ y := by rw [hyφ', mul_one]; exact s1.2
    obtain ⟨δ, hδ, h6⟩ := Metric.mem_nhdsWithin_iff.1 (h4.preimage_mem_nhdsWithin (Ioi_mem_nhds h5))
    obtain ⟨x, hx1, hx2⟩ := exists_between (max_lt (max_lt hxy (by linarith : y - δ₂ < y)) (by linarith : y - δ < y))
    have h7 := max_lt_iff.1 hx1
    have h8 := max_lt_iff.1 h7.1
    exact ⟨x, ⟨h8.1.le, hx2⟩, h8.2, h6 ⟨by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith, x0.trans h8.1.le, hx2.le.trans hy.2⟩⟩
  have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨x0.trans hx.1, hx.2.le.trans hy.2⟩
  have b1 := before x hx
  have b2 : A.firstIn (C i) - δ₁ < g x := s2.trans (θm ⟨s1.1, s1.2.le⟩ (am x hx') hx2)
  have b3 := gm m0 hx' hx.1
  have e1 := same x ⟨hx.1, hx'.2⟩ b1
  rw [inc_eq (lA.mono le_rfl b1.le) b3, inc_eq (lE.mono le_rfl hx'.2) hx.1] at e1
  have c1 := h2 (g x) ⟨b3, b1.le⟩ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have c2 := h3 x ⟨hx.1, hx'.2⟩ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.2])
  rw [dist_eq_norm] at c1 c2
  have : LA (A.firstIn (C i)) - LA (g x₀) - (LE y - LE x₀) = (LE x - LE y) - (LA (g x) - LA (A.firstIn (C i))) := by linear_combination e1
  rw [this, zero_add]
  exact (norm_sub_le _ _).trans (by linarith)

end IGBlueprint.Lib.N68_4Fin
