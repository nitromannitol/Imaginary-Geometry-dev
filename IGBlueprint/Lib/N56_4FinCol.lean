import IGBlueprint.Lib.N56_4FinCut

/-!
# Node 56.4: circle points with two visits are collisions (`ColStep`)

Such a point has three visits in the plane, so at least two sheets, and each sheet is visited once. If the separator is off the tip at the time `t`,
then the tip is seen from a tested cut `s < t` close to `t` on the arc of the turn `0`, so the point is on the past copy of its own sheet.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N56_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N55_1Fin (Bd Wl)
open IGBlueprint.Lib.N56_2Fin (Sh)
open IGBlueprint.Lib.N45_1Fin (drv spast turnIcc test_copy)
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverTip_exp radialCoverTip_im_nonneg radialCoverTip_small)

variable {K ρ : ℝ} {a c : Passage} {d : InwardLift} {w v : ℝ → ℝ}

/-- Three visits give two sheets. -/
theorem sh_three (H : Lf K ρ a c d) (hd : d.valid) {u : ℂ} {s₁ s₂ s₃ : ℝ} (h12 : s₁ < s₂) (h23 : s₂ < s₃) (h1 : d.X s₁ = Complex.exp u)
    (h2 : d.X s₂ = Complex.exp u) (h3 : d.X s₃ = Complex.exp u) : (Sh a c u).Nontrivial := by
  obtain ⟨k₁, e1⟩ := sheet_at hd h1
  obtain ⟨k₂, e2⟩ := sheet_at hd h2
  obtain ⟨k₃, e3⟩ := sheet_at hd h3
  by_contra hc
  rw [Set.not_nontrivial_iff] at hc
  have m : ∀ {k : ℤ} {s : ℝ}, d.L s = deck (-k) u → k ∈ Sh a c u := fun {k s} e => show deck (-k) u ∈ Bd a c from e ▸ H.band s
  rw [hc (m e1) (m e2)] at e1
  rw [hc (m e3) (m e2)] at e3
  exact H.two _ _ _ h12 h23 (e1.trans e2.symm) (e2.trans e3.symm)

/-- **The tip seen from a tested cut.** -/
theorem seen (R : Dr d w) {s x : ℝ} (hx : d.test s (w s) x) {r : ℝ≥0} (ho : d.X (s + r) ∈ d.X '' Iic s) {η : ℝ}
    (h1 : ‖radialCoverTip (drv w s) r - (w s : ℂ)‖ ≤ η) (h2 : η ≤ w s - x) (h3 : w s - x ≤ fullTurn - η) : d.L (s + r) ∈ d.L '' Iic s := by
  have hD := N56_1Fin.dr_of R.val R.drv
  have hP := N45_1Fin.drives_pre R.drv
  have hA := hP.allGen s
  set y := radialCoverTip (drv w s) r with hy
  have hexp : Complex.exp (Complex.I * y) = radialTip (drv w s) r := radialCoverTip_exp hA.cont (hA.gen0 r)
  have hval : d.f s (pt (radialTip (drv w s) r)) = pt (d.X (s + r)) := by
    rw [radialTip, ← hP.read s r _ (RadSew.mem_closure_D_cis _)]
    have := hP.tip (s + r)
    rwa [R.phys] at this
  have hC := N45_1Fin.chart R.drv.1 s
  have hcir : radialTip (drv w s) r ∈ circle := by
    refine (N38_6Fin.tip_closure' hA r).resolve_left fun h => ?_
    have h4 := (hC.in_iff (N23_1Fin.tip_mem_closure hA.cont (hA.gen0 r)) hval).2 h
    rw [N45_1Fin.points_region R.val s, InwardLift.regionAt, R.phys] at h4
    exact connectedComponentIn_subset _ _ h4 ho
  have him : y.im = 0 := by
    have h4 := mem_sphere_zero_iff_norm.1 hcir
    rw [← hexp, Complex.norm_exp, Real.exp_eq_one_iff] at h4
    simpa using h4
  have hre : y = (y.re : ℂ) := Complex.ext (by simp) (by simpa using him)
  have h5 : d.impression s y.re = d.L (s + r) := by
    rw [N45_1Fin.impression_eq, ← hre, hy, ← hP.lift_tip R.drv.1 s r, ← N45_1Fin.impression_eq, (R.drv.2.2 (s + r)).2.1, InwardLift.liftAt, R.phys]
  have h6 : |y.re - w s| ≤ η := by
    have := (Complex.abs_re_le_norm (y - (w s : ℂ))).trans h1
    simpa using this
  rw [abs_le] at h6
  have h7 : y.re ∈ turnIcc x 0 := by
    constructor <;> push_cast <;> linarith [h6.1, h6.2]
  have h8 := test_copy hx h7
  rw [h5] at h8
  obtain ⟨_, ⟨q, hq, rfl⟩, e⟩ := h8
  rw [N55_1Fin.deck0] at e
  rw [R.phys] at hq
  exact ⟨q, hq, e⟩

/-- **Step 1.** -/
theorem colStep : ColStep := by
  intro K ρ a c d w v H R hsep hne t ht
  have bs := R.base
  obtain ⟨hzc, hzs, τ, hτ, htz⟩ := ht
  have h0 : radialTip (drv w 0) 0 = cis (drv w 0 0) := N38_6Fin.tip_zero R.gen
  have hpos : ∀ {r : ℝ≥0}, radialTip (drv w 0) r = radialTip (drv w 0) t → 0 < r := fun {r} hr => pos_iff_ne_zero.2 fun e => hzs (by rw [← hr, e, h0])
  have hX : ∀ {r : ℝ≥0}, radialTip (drv w 0) r = radialTip (drv w 0) t → d.X r = d.X t := fun {r} hr => OnePoint.coe_injective (by
    show pt (d.X r) = pt (d.X t); rw [← bs.val, ← bs.val, hr])
  have ht0 : (0:ℝ) < t := NNReal.coe_pos.2 (hpos rfl)
  obtain ⟨s₀, hs₀, hsX⟩ : ∃ s : ℝ, s ≤ 0 ∧ d.X s = d.X t := by
    rcases bs.rim _ hzc with h | ⟨_, ⟨s, hs, rfl⟩, e⟩
    · rw [bs.val] at h; exact absurd h (OnePoint.coe_ne_infty _)
    · exact ⟨s, hs, OnePoint.coe_injective (e.trans (bs.val t))⟩
  have hu : Complex.exp (d.L t) = d.X t := exp_L R.val t
  have hnt : (Sh a c (d.L t)).Nontrivial :=
    sh_three H R.val (s₁ := s₀) (s₂ := τ 0) (s₃ := τ 1) (hs₀.trans_lt (NNReal.coe_pos.2 (hpos (htz 0)))) (NNReal.coe_lt_coe.2 (hτ (by decide)))
      (hsX.trans hu.symm) ((hX (htz 0)).trans hu.symm) ((hX (htz 1)).trans hu.symm)
  have d0 : deck (-0) (d.L t) = d.L t := by simp [deck]
  have honce : ∀ q, d.L q = d.L t → q = t := fun q hq =>
    H.once _ hnt 0 (show deck (-0) (d.L t) ∈ Bd a c by rw [d0]; exact H.band _) q t (by rw [d0]; exact hq) d0.symm
  obtain ⟨hode, -, ⟨h, -⟩ | ⟨⟨-, hden⟩, hv⟩⟩ := hsep
  · exact absurd h hne
  have vc : Continuous v := continuousOn_univ.1 hode.2.1
  have wc : Continuous w := R.drv.2.1
  by_contra hcis
  set T := {s | ∃ x, d.test s (w s) x} with hT
  have hcl : ∀ s, w s - v s ∈ Icc 0 fullTurn := by
    have h1 : IsClosed {s | w s - v s ∈ Icc 0 fullTurn} := isClosed_Icc.preimage (wc.sub vc)
    have h2 : T ⊆ {s | w s - v s ∈ Icc 0 fullTurn} := fun s ⟨x, hx⟩ => by
      show w s - v s ∈ Icc 0 fullTurn; rw [hv s x hx]; exact hx.1
    exact fun s => h1.closure_subset_iff.2 h2 (hden s)
  obtain ⟨b1, b2⟩ := hcl t
  have b3 : 0 < w t - v t := lt_of_le_of_ne b1 fun e => hcis (by rw [sub_eq_zero.1 e.symm])
  have b4 : w t - v t < fullTurn := lt_of_le_of_ne b2 fun e => hcis (by
    have : w t = v t + fullTurn * ((1 : ℤ) : ℝ) := by push_cast; linarith
    rw [this, N45_1Fin.cis_turn])
  set m := min (w t - v t) (fullTurn - (w t - v t)) with hm
  have hmp : 0 < m := lt_min b3 (by linarith)
  set κ := min (1/80) (m / 200) with hκd
  have hκ : 0 < κ := lt_min (by norm_num) (by positivity)
  have hκ1 : κ ≤ m / 200 := min_le_right _ _
  obtain ⟨δ₁, hδ₁, c1⟩ := Metric.continuousAt_iff.1 (wc.continuousAt (x := (t:ℝ))) (κ / 2) (half_pos hκ)
  obtain ⟨δ₂, hδ₂, c2⟩ := Metric.continuousAt_iff.1 (vc.continuousAt (x := (t:ℝ))) (κ / 2) (half_pos hκ)
  set δ := min (min δ₁ δ₂) (min (κ^2) t) with hδd
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min (by positivity) ht0)
  obtain ⟨s, ⟨x, hx⟩, hs⟩ : ∃ s ∈ T, s ∈ Ioo (t - δ) (t:ℝ) := by
    obtain ⟨s, h1, h2⟩ := hden.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.2 (show (t:ℝ) - δ < t by linarith))
    exact ⟨s, h2, h1⟩
  have e1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have e3 : δ ≤ κ^2 := (min_le_right _ _).trans (min_le_left _ _)
  have e4 : δ ≤ t := (min_le_right _ _).trans (min_le_right _ _)
  have near : ∀ r ∈ Icc s (t:ℝ), |w r - w t| < κ / 2 ∧ |v r - v t| < κ / 2 := fun r hr => by
    have : dist r (t:ℝ) < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2, hs.1]
    exact ⟨c1 (this.trans_le e1), c2 (this.trans_le e2)⟩
  have hr : (0:ℝ) ≤ t - s := by linarith [hs.2]
  have hst : s + ((t - s).toNNReal : ℝ) = t := by rw [Real.coe_toNNReal _ hr]; ring
  have hA := (N45_1Fin.drives_pre R.drv).allGen s
  obtain ⟨f1, f2⟩ := near s ⟨le_rfl, hs.2.le⟩
  rw [abs_lt] at f1 f2
  have g1 := min_le_left (w t - v t) (fullTurn - (w t - v t))
  have g2 := min_le_right (w t - v t) (fullTurn - (w t - v t))
  have h9 := seen R hx (r := (t - s).toNNReal) (η := 61 * κ) (by
      rw [hst]; exact ⟨s₀, by show s₀ ≤ s; linarith [hs.1], hsX⟩) (by
      have h1 := radialCoverTip_small hA.cont (hA.gen0 (t - s).toNNReal) hκ (min_le_left _ _) (by
        rw [Real.coe_toNNReal _ hr]; linarith [hs.1]) (fun r hr' => by
        have h2 : (r:ℝ) ≤ t - s := by have := NNReal.coe_le_coe.2 hr'; rwa [Real.coe_toNNReal _ hr] at this
        have h3 := (near (s + r) ⟨by linarith [r.2], by linarith⟩).1
        have h4 := (near s ⟨le_rfl, hs.2.le⟩).1
        show |w (s + r) - w (s + ((0:ℝ≥0):ℝ))| ≤ κ
        rw [NNReal.coe_zero, add_zero]
        rw [abs_lt] at h3 h4
        rw [abs_le]; constructor <;> linarith [h3.1, h3.2, h4.1, h4.2])
      have h5 : drv w s 0 = w s := by show w (s + ((0:ℝ≥0):ℝ)) = _; simp
      rwa [h5] at h1)
    (by rw [← hv s x hx]; linarith [f1.1, f2.2])
    (by rw [← hv s x hx]; linarith [f1.2, f2.1])
  rw [hst] at h9
  obtain ⟨q, hq, e⟩ := h9
  have := honce q e
  have hq : q ≤ s := hq
  linarith [hs.2]

end IGBlueprint.Lib.N56_4Fin
