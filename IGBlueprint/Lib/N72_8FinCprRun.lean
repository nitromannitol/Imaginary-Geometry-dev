import IGBlueprint.Lib.N72_8FinCprDefs
import IGBlueprint.Lib.N65_3FinFot
import IGBlueprint.Lib.N72_8FinLanCor

/-!
# Node 72.8, B3: a bank of either side runs along one ray through its foot

`back_co`, `runs_of_meet`, `runs_of_back`, `wide_co`: `Ftr.foot_co`, `Ftr.runs_of_meet`, `Ftr.runs_of_foot`, `Ftr.wide_co` (U728) for a bank of either side, with the old right side
read after the projection. The proofs are the same, except the end of `wide_co`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Cpr

open IGBlueprint IGBlueprint.Lib
open Lan
open IGBlueprint.Lib.N28_2Fin (Fol Co LocArc neg)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N62_8Fin (Sample Carried)
open IGBlueprint.Lib.N65_3Fin (Backed inv_clock)

variable {p : ConeProfile} {e : N72_2Fin.Frame} {x : DiskPair} {R : Receiver} {d : IGBlueprint.ConeCollision} {s₀ : Side} {X : Curve} {t l θ : ℝ} {w : Word} {Z : Stage} {g : HField}
  {W W' : Window} {σ ν : ℝ → ℝ} {D : Set ℂ} {F : ℂ → ℂ} {α : ℂ → ℝ}

/-- A ray read in the plane has the germ of its passage. -/
theorem ray_germ {θ : ℝ} {z : ℂ} {h : HField} (hf : N28_2Fin.Fine (around hWin z) (halfRay (dual p.K) θ (dat p e) z h)) {τ : ℝ} (hτ : τ ∈ Lv (dual p.K) θ (dat p e) z h) :
    Germ (Xr (dual p.K) θ (dat p e) z h) (Passage.ray hWin z (halfRay (dual p.K) θ (dat p e) z h) (dual p.K) θ).pos τ τ :=
  N43_2Fin.germ_of_eq (Filter.mem_of_superset ((N43_2Fin.isOpen_alive hf).mem_nhds hτ) fun _ hr => (N43_1Fin.ray_pos_eq hf hr).symm)

/-- **At the foot the ray along the old side and the ray along the bank go on together.** -/
theorem back_co (S : BackOn p x d s₀ X t w Z g R W l σ ν) (c : Cht p e x s₀ θ D F α W') (hV : R.F (realPt R.center) ∈ pt '' (F '' D)) {z₁ z₂ : ℂ}
    (f₁ : N28_2Fin.Fine (around hWin z₁) (halfRay (dual p.K) θ (dat p e) z₁ (out p e x))) (f₂ : N28_2Fin.Fine (around hWin z₂) (halfRay (dual p.K) θ (dat p e) z₂ (out p e x)))
    (gap : ∀ (R : Receiver) (τ β : ℝ), Backed (dual p.K) θ (out p e x) ⟨w, fun _ => 0, g, Z⟩ (Passage.ray hWin z₁ (halfRay (dual p.K) θ (dat p e) z₁ (out p e x)) (dual p.K) θ)
      (Passage.ray hWin z₂ (halfRay (dual p.K) θ (dat p e) z₂ (out p e x)) (dual p.K) θ) R τ β →
        Co (Passage.ray hWin z₁ (halfRay (dual p.K) θ (dat p e) z₁ (out p e x)) (dual p.K) θ).pos (Passage.ray hWin z₂ (halfRay (dual p.K) θ (dat p e) z₂ (out p e x)) (dual p.K) θ).pos τ β)
    {τ₁ τ : ℝ} (h₁ : τ₁ ∈ Lv (dual p.K) θ (dat p e) z₁ (out p e x)) (G : Germ (fun r => value (tof e ((d.old .right).run r))) (Xr (dual p.K) θ (dat p e) z₁ (out p e x)) (ν R.center) τ₁)
    (h₂ : τ ∈ Lv (dual p.K) θ (dat p e) z₂ (out p e x))
    (hco : Co (neg fun r => value (tof e (X.run r))) (neg (Xr (dual p.K) θ (dat p e) z₂ (out p e x))) (-t) (-τ)) :
    Co (Xr (dual p.K) θ (dat p e) z₁ (out p e x)) (Xr (dual p.K) θ (dat p e) z₂ (out p e x)) τ₁ τ := by
  obtain ⟨hl0, hlt⟩ := S.time
  have mt : t ∈ Icc l t := ⟨hlt.le, le_rfl⟩
  have mc : R.center ∈ R.base := ⟨by linarith [S.rad], by linarith [S.rad]⟩
  obtain ⟨o, -⟩ := cht_inv c
  obtain ⟨ρ₀, hρ₀, k1⟩ := rim_small (e := e) (α := α) S.rad S.cont (OnePoint.isOpenEmbedding_coe.isOpenMap _ o) hV
  -- the wall
  obtain ⟨ε, hε, ς, s1, s2⟩ := G
  have cν : ContinuousAt ν R.center := S.oldc.continuousAt (isOpen_Ioo.mem_nhds mc)
  have cς : ContinuousAt ς (ν R.center) := s2.cont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have n1 : ∀ᶠ v in 𝓝 R.center, ν v ∈ Ioo (ν R.center - ε) (ν R.center + ε) ∧ ς (ν v) ∈ Lv (dual p.K) θ (dat p e) z₁ (out p e x) :=
    (cν.eventually (Ioo_mem_nhds (by linarith) (by linarith))).and ((ContinuousAt.comp (f := ν) cς cν).eventually ((N43_2Fin.isOpen_alive f₁).mem_nhds (by
      show ς (ν R.center) ∈ _; rw [s1]; exact h₁)))
  obtain ⟨ρ₂, hρ₂, n2⟩ := Metric.eventually_nhds_iff_ball.1 n1
  set ρ := min ρ₀ ρ₂ with hρd
  have h0 : 0 < ρ := lt_min hρ₀.1 hρ₂
  have hρR : ρ ≤ R.radius := (min_le_left _ _).trans hρ₀.2
  have hV' := k1 ρ ⟨h0, min_le_left _ _⟩
  set R' := rcv R e α ρ with hR'
  have cF := rcv_cont c h0 hρR hV' S.cont
  have mF := rcv_half c hV'
  have hbase : R'.base ⊆ R.base := Ioo_subset_Ioo (by show R.center - R.radius ≤ R.center - ρ; linarith) (by show R.center + ρ ≤ R.center + R.radius; linarith)
  have nb : ∀ v ∈ R'.base, ν v ∈ Ioo (ν R.center - ε) (ν R.center + ε) ∧ ς (ν v) ∈ Lv (dual p.K) θ (dat p e) z₁ (out p e x) := fun v hv => n2 v (by
    have h1 : R.center - ρ < v := hv.1
    have h2 : v < R.center + ρ := hv.2
    rw [Real.ball_eq_Ioo]; exact ⟨by linarith [min_le_right ρ₀ ρ₂], by linarith [min_le_right ρ₀ ρ₂]⟩)
  have mc' : R.center ∈ R'.base := ⟨by show R.center - ρ < _; linarith, by show _ < R.center + ρ; linarith⟩
  -- the arc
  obtain ⟨u, hu, ξ, x1, x2⟩ := hco
  have x3 := N28_4Fin.fol_neg x2
  have ee : ∀ v : ℝ → ℂ, neg (neg v) = v := fun v => by funext r; simp [neg]
  rw [ee, ee, neg_neg] at x3
  have n3 : ∀ᶠ v in 𝓝[Icc l t] t, Z.path.run (σ v) ∈ pt '' ball (R.center : ℂ) ρ :=
    ((N17_2Window.continuous_run Z.path).continuousAt.comp_continuousWithinAt (S.clk t mt)).eventually ((OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds (by
      show Z.path.run (σ t) ∈ _; rw [S.at_]; exact ⟨_, mem_ball_self h0, rfl⟩))
  obtain ⟨δ, hδ, n4⟩ := Metric.mem_nhdsWithin_iff.1 n3
  set a := max (max l (-u)) (t - δ / 2) with ha
  have a1 : l ≤ a := (le_max_left _ _).trans (le_max_left _ _)
  have a2 : -u ≤ a := (le_max_right _ _).trans (le_max_left _ _)
  have a3 : t - δ / 2 ≤ a := le_max_right _ _
  have hat : a < t := max_lt (max_lt hlt (by linarith)) (by linarith)
  have sub : Icc a t ⊆ Icc l t := Icc_subset_Icc_left a1
  have rimm : ∀ v ∈ Icc a t, Z.path.run (σ v) ∈ R'.rim := fun v hv => by
    obtain ⟨y, hy, h1⟩ := n4 (show v ∈ ball t δ ∩ Icc l t from ⟨by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hv.1], by linarith [hv.2]⟩, sub hv⟩)
    obtain ⟨y', h3, -, e2⟩ := N65_3Fin.rim_pt (S.run v (sub hv)).1
    have h4 : y = y' := OnePoint.coe_injective (h1.trans e2)
    rw [← h1]; exact N62_8Fin.mem_rim (d := R') h0 (h4 ▸ h3) (by rw [← dist_eq_norm]; exact (mem_ball.1 hy).le)
  obtain ⟨κ, i1, i2, i3, i4, i5⟩ := inv_clock hat.le (S.clk.mono sub) (S.mono.mono sub)
  have x4 := x3.mono' (s' := a) (u' := t) a2 le_rfl
  have x5 : -ξ (-t) = τ := by rw [x1, neg_neg]
  have B : Backed (dual p.K) θ (out p e x) ⟨w, fun _ => 0, g, Z⟩ (Passage.ray hWin z₁ (halfRay (dual p.K) θ (dat p e) z₁ (out p e x)) (dual p.K) θ)
      (Passage.ray hWin z₂ (halfRay (dual p.K) θ (dat p e) z₂ (out p e x)) (dual p.K) θ) R' τ₁ τ := by
    refine ⟨h0, ⟨isOpen_Ioo, isConnected_Ioo (by show R.center - ρ < R.center + ρ; linarith), hbase.trans S.read.2.2.1, fun v hv => S.read.2.2.2 v (hbase hv)⟩, cF,
      rcv_inj c h0 hρR hV' S.inj, rcv_diff c h0 hρR hV' S.diff, rcv_lift c h0 hρR hV' S.diff S.lift, rcv_field c h0 hρR hV' S.diff S.inj S.lift S.up S.proj S.fld,
      R.center, mc', fun v => ς (ν v), s1, ?_, fun v hv v' hv' h => ?_, fun v hv => ⟨(nb v hv).2, ?_⟩, σ t, S.maps mt, S.at_, σ a,
      ⟨(S.maps (sub ⟨le_rfl, hat.le⟩)).1.le, S.mono (sub ⟨le_rfl, hat.le⟩) mt hat⟩, fun r => -ξ (-κ r), by show -ξ (-κ (σ t)) = τ; rw [i4]; exact x5, ?_, ?_, fun r hr => ?_⟩
    · exact s2.cont.comp (S.oldc.mono hbase) fun v hv => Ioo_subset_Icc_self (nb v hv).1
    · have h' : R.s.opp.sign * v < R.s.opp.sign * v' ∨ True := Or.inr trivial
      have key : ∀ q ∈ R'.base, ∀ q' ∈ R'.base, R.s.sign * q < R.s.sign * q' → ς (ν q') < ς (ν q) := fun q hq q' hq' hlt' =>
        s2.mono (Ioo_subset_Icc_self (nb q' hq').1) (Ioo_subset_Icc_self (nb q hq).1) (S.oldm q (hbase hq) q' (hbase hq') hlt')
      show R.s.opp.sign * ς (ν v) < R.s.opp.sign * ς (ν v')
      cases hs : R.s <;> rw [hs] at key <;> simp only [Side.opp, Side.sign] at key ⊢
      · have := key v' hv' v hv (by linarith); linarith
      · have := key v hv v' hv' (by linarith); linarith
    · have h1 : realPt v ∈ R'.rim := N62_8Fin.real_mem_rim (d := R') (Ioo_subset_Icc_self hv) h0
      rw [N62_8Fin.F_eq mF h1, N43_1Fin.ray_pos_eq f₁ (nb v hv).2]
      refine congrArg pt ((?_ : value (tof e (R.F (realPt v))) = _).trans (s2.pos (ν v) (Ioo_subset_Icc_self (nb v hv).1)).symm)
      show value (tof e _) = value (tof e _)
      unfold tof; rw [S.old v (hbase hv)]
    · exact x4.cont.comp i1 fun r hr => (i5 r hr).1
    · exact fun r hr r' hr' h => x4.mono (i5 r hr).1 (i5 r' hr').1 (i2 hr hr' h)
    · obtain ⟨h1, h2⟩ := i5 r hr
      have h3 : -ξ (-κ r) ∈ Lv (dual p.K) θ (dat p e) z₂ (out p e x) := by
        obtain ⟨N, hN⟩ := h₂
        exact ⟨N, (x5 ▸ (x4.maps h1).2).trans hN⟩
      have h4 : Z.path.run r ∈ R'.rim := by have := rimm _ h1; rwa [h2] at this
      refine ⟨h4, h3, ?_⟩
      rw [N62_8Fin.F_eq mF h4, N43_1Fin.ray_pos_eq f₂ h3]
      refine congrArg pt ((?_ : value (tof e (R.F (Z.path.run r))) = _).trans (x4.pos _ h1).symm)
      have h5 := (S.run _ (sub h1)).2
      rw [h2] at h5; rw [h5]
  exact ((ray_germ f₁ h₁).co.trans (gap R' τ₁ τ B)).trans (ray_germ f₂ h₂).co.symm

/-- **A listed ray runs along `X` at the time `t`, on both sides**, if all listed rays which come along `X` go on with the ray along the old side (`meet`). -/
theorem runs_of_meet {C : Set Sample} {z : ℕ → ℂ} {i₀ : ℕ} {m n : ℤ} {u₀ : ℝ} (hO : IsOpen e.O) (hX : X.Simple) (ht : t ∈ Ioo (0 : ℝ) 1)
    (ok : RayOk C p e z (out p e x)) (hold : Runs p e x (ang p s₀ m n) (z i₀) (d.old .right) u₀)
    (meet : ∀ τ₁ ∈ Lv (dual p.K) (ang p s₀ m n) (dat p e) (z i₀) (out p e x),
      Germ (fun r => value (tof e ((d.old .right).run r))) (Xr (dual p.K) (ang p s₀ m n) (dat p e) (z i₀) (out p e x)) u₀ τ₁ →
      ∀ i, ∀ τ ∈ Lv (dual p.K) (ang p s₀ m n) (dat p e) (z i) (out p e x),
        Co (neg fun r => value (tof e (X.run r))) (neg (Xr (dual p.K) (ang p s₀ m n) (dat p e) (z i) (out p e x))) (-t) (-τ) →
          Co (Xr (dual p.K) (ang p s₀ m n) (dat p e) (z i₀) (out p e x)) (Xr (dual p.K) (ang p s₀ m n) (dat p e) (z i) (out p e x)) τ₁ τ)
    {P : ℂ} (hP : P ∈ H) (hPt : X.run t = pt P) (hc : Cal p e x s₀ (ang p s₀ m n) P)
    (hPO : coneProjection (pt P) ∈ e.O) (aft : ∃ u > t, ∃ κ : ℝ → ℝ, κ t = u₀ ∧ ContinuousOn κ (Icc t u) ∧ StrictMonoOn κ (Icc t u) ∧
      ∀ r ∈ Icc t u, coneProjection ((d.old .right).run (κ r)) = coneProjection (X.run r))
    (hw : ∃ r₀ < t, ∀ v ∈ Ioo r₀ t, coneProjection (X.run v) ∈ e.O → Cal p e x s₀ (ang p s₀ m n) (value (X.run v)) → ∃ i, Runs p e x (ang p s₀ m n) (z i) X v) :
    ∃ i, Runs p e x (ang p s₀ m n) (z i) X t := by
  obtain ⟨D, F, α, W', c, z₀, hz₀, hF⟩ := hc
  obtain ⟨o, g', g1, g2, g3⟩ := cht_inv c
  have hproj : ContinuousAt coneProjection (X.run t) := by
    rw [hPt]
    refine (N72_7Fin.cone_cont).continuousAt (isOpen_ne.mem_nhds fun h => ?_)
    have : P = 0 := OnePoint.coe_injective h
    rw [this] at hP; exact lt_irrefl (0 : ℝ) hP
  have n1 : ∀ᶠ v in 𝓝 t, coneProjection (X.run v) ∈ e.O := (hproj.comp (N17_2Window.continuous_run X).continuousAt).eventually (hO.mem_nhds (by
    show coneProjection (X.run t) ∈ e.O; rw [hPt]; exact hPO))
  have n2 : ∀ᶠ v in 𝓝 t, X.run v ∈ pt '' (F '' D) := (N17_2Window.continuous_run X).continuousAt.eventually
    ((OnePoint.isOpenEmbedding_coe.isOpenMap _ o).mem_nhds (by rw [hPt]; exact ⟨P, ⟨z₀, hz₀, hF⟩, rfl⟩))
  obtain ⟨η, hη, n3⟩ := Metric.eventually_nhds_iff_ball.1 (n1.and (n2.and (isOpen_Ioo.mem_nhds ht)))
  obtain ⟨r₀, hr₀, hw⟩ := hw
  set a := max r₀ (t - η) with ha
  set b := t + η with hb
  have a1 : a < t := max_lt hr₀ (by linarith)
  have n4 : ∀ v ∈ Ioo a b, coneProjection (X.run v) ∈ e.O ∧ X.run v ∈ pt '' (F '' D) ∧ v ∈ Ioo (0 : ℝ) 1 := fun v hv => n3 v (by
    rw [Real.ball_eq_Ioo]; exact ⟨(le_max_right _ _).trans_lt hv.1, hv.2⟩)
  set f : ℝ → ℂ := fun v => value (tof e (X.run v)) with hf
  have gV : ∀ v ∈ Ioo a b, f v ∈ D ∧ X.run v = pt (F (f v)) ∧ ∃ y ∈ F '' D, X.run v = pt y ∧ f v = g' y := fun v hv => by
    obtain ⟨y, hy, e1⟩ := (n4 v hv).2.1
    have e2 : f v = g' y := by show value (tof e (X.run v)) = _; rw [← e1]; exact congrArg value (g3 y hy)
    rw [e2, (g2 y hy).2]; exact ⟨(g2 y hy).1, e1.symm, y, hy, e1.symm, rfl⟩
  have gc : ContinuousOn f (Ioo a b) := fun v hv => by
    obtain ⟨-, -, y, hy, e1, -⟩ := gV v hv
    have h1 : ContinuousAt (fun q : Sph => value (tof e q)) (X.run v) := by
      rw [e1]
      refine OnePoint.continuousAt_coe.2 ?_
      exact (g1.differentiableAt (o.mem_nhds hy)).continuousAt.congr (by
        filter_upwards [o.mem_nhds hy] with q hq
        exact (congrArg value (g3 q hq)).symm)
    exact (ContinuousAt.comp (f := X.run) h1 (N17_2Window.continuous_run X).continuousAt).continuousWithinAt
  have gi : InjOn f (Ioo a b) := fun v hv v' hv' h => hX (Ioo_subset_Icc_self (n4 v hv).2.2) (Ioo_subset_Icc_self (n4 v' hv').2.2) (by rw [(gV v hv).2.1, (gV v' hv').2.1, h])
  have calv : ∀ v ∈ Ioo a b, Cal p e x s₀ (ang p s₀ m n) (value (X.run v)) := fun v hv => ⟨D, F, α, W', c, f v, (gV v hv).1, by rw [(gV v hv).2.1]; rfl⟩
  set c₀ := (a + t) / 2 with hc₀
  have b1 : a < c₀ := by linarith
  have b2 : c₀ < t := by linarith
  have sb : Icc c₀ t ⊆ Ioo a b := fun v hv => ⟨b1.trans_le hv.1, hv.2.trans_lt (by linarith)⟩
  have ga : ∀ v ∈ Icc c₀ t, LocArc f v := fun v hv => by
    obtain ⟨δ, hδ, h1⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (isOpen_Ioo.mem_nhds (sb hv))
    rw [Real.closedBall_eq_Icc] at h1
    exact ⟨δ, hδ, gc.mono h1, gi.mono h1⟩
  have low : ∀ i, ∀ v ∈ Lv (dual p.K) (ang p s₀ m n) (dat p e) (z i) (out p e x), ∀ y ≤ v, y ∈ Lv (dual p.K) (ang p s₀ m n) (dat p e) (z i) (out p e x) :=
    fun i v ⟨N, hN⟩ y hyv => ⟨N, hyv.trans hN⟩
  have wl : ∀ v ∈ Icc c₀ t, v < t → ∃ i, Runs p e x (ang p s₀ m n) (z i) X v := fun v hv hvt =>
    hw v ⟨(le_max_left _ _).trans_lt (sb hv).1, hvt⟩ (n4 v (sb hv)).1 (calv v (sb hv))
  refine N65_4Fin.ride_on (x := f) (y := fun i => Xr (dual p.K) (ang p s₀ m n) (dat p e) (z i) (out p e x)) (B := fun i => Lv (dual p.K) (ang p s₀ m n) (dat p e) (z i) (out p e x))
    (c := c₀) (U := t) low (fun i => N43_2Fin.isOpen_alive (ok.fine s₀ m n i)) (fun i => N43_2Fin.locArc_of_fine (ok.fine s₀ m n i)) (fun i V hV => ?_) ga (ok.keep s₀ m n)
    (wl c₀ ⟨le_rfl, b2.le⟩ b2) (fun v hv => ?_) b2.le
  · have h3 : Icc c₀ V ⊆ Ioo a b := (Icc_subset_Icc_right hV).trans sb
    exact ok.esc s₀ m n i _ (by rintro _ ⟨v, hv, rfl⟩; exact c.up (gV v (h3 hv)).1) (isCompact_Icc.image_of_continuousOn (gc.mono h3))
  rcases hv.2.eq_or_lt with rfl | hvt
  swap
  · exact Or.inl (wl v (Ioc_subset_Icc_self hv) hvt)
  refine Or.inr fun i τ hτ _ hco => ?_
  obtain ⟨τ₁, h₁, G⟩ := hold
  have h1 := meet τ₁ h₁ G i τ hτ hco
  obtain ⟨u, hu, κ, k1, k2, k3, k4⟩ := aft
  have h2 : Co f (fun r => value (tof e ((d.old .right).run r))) v u₀ := ⟨u, hu, κ, k1, k2, k3, fun r hr => by
    show value (tof e ((d.old .right).run (κ r))) = value (tof e (X.run r)); unfold tof; rw [k4 r hr]⟩
  exact (h2.trans G.co).trans h1

/-- **At the foot, from a stage** which comes to the foot. -/
theorem runs_of_back {C : Set Sample} {z : ℕ → ℂ} {i₀ : ℕ} {m n : ℤ} (hO : IsOpen e.O) (S : BackOn p x d s₀ X t w Z g R W l σ ν) (hX : X.Simple) (ht : t ∈ Ioo (0 : ℝ) 1)
    (ok : RayOk C p e z (out p e x))
    (gap : ∀ (i j : ℕ) (R : Receiver) (τ β : ℝ), let a := fun i => Passage.ray hWin (z i) (halfRay (dual p.K) (ang p s₀ m n) (dat p e) (z i) (out p e x)) (dual p.K) (ang p s₀ m n)
      Backed (dual p.K) (ang p s₀ m n) (out p e x) ⟨w, fun _ => 0, g, Z⟩ (a i) (a j) R τ β → Co (a i).pos (a j).pos τ β)
    (hold : Runs p e x (ang p s₀ m n) (z i₀) (d.old .right) (ν R.center)) {P : ℂ} (hP : P ∈ H) (hPt : X.run t = pt P) (hc : Cal p e x s₀ (ang p s₀ m n) P)
    (hPO : coneProjection (pt P) ∈ e.O) (aft : ∃ u > t, ∃ κ : ℝ → ℝ, κ t = ν R.center ∧ ContinuousOn κ (Icc t u) ∧ StrictMonoOn κ (Icc t u) ∧
      ∀ r ∈ Icc t u, coneProjection ((d.old .right).run (κ r)) = coneProjection (X.run r))
    (hw : ∃ r₀ < t, ∀ v ∈ Ioo r₀ t, coneProjection (X.run v) ∈ e.O → Cal p e x s₀ (ang p s₀ m n) (value (X.run v)) → ∃ i, Runs p e x (ang p s₀ m n) (z i) X v) :
    ∃ i, Runs p e x (ang p s₀ m n) (z i) X t := by
  refine runs_of_meet hO hX ht ok hold (fun τ₁ h₁ G i τ hτ hco => ?_) hP hPt hc hPO aft hw
  obtain ⟨D, F, α, W', c, z₀, hz₀, hF⟩ := hc
  have hRP : R.F (realPt R.center) = pt P := by rw [← S.at_, (S.run t ⟨S.time.2.le, le_rfl⟩).2, hPt]
  exact back_co S c (by rw [hRP]; exact ⟨P, ⟨z₀, hz₀, hF⟩, rfl⟩) (ok.fine s₀ m n i₀) (ok.fine s₀ m n i) (gap i₀ i) h₁ G hτ hco

/-- **At the foot, without a stage.** The two rays do not come together, because shortly before the foot `X` is not on the old side; so they go on together, by `free`. -/
theorem wide_co (c : Cht p e x s₀ θ D F α W') {u₀ : ℝ} (hu₀ : 0 < u₀) (hV : ∃ y ∈ F '' D, X.run t = pt y) (e1 : coneProjection ((d.old .right).run u₀) = coneProjection (X.run t))
    (dis : ∃ r₀ < t, ∀ v ∈ Ioo r₀ t, ∀ r ∈ Icc 0 u₀, coneProjection ((d.old .right).run r) ≠ coneProjection (X.run v)) {z₁ z₂ : ℂ}
    (f₁ : N28_2Fin.Fine (around hWin z₁) (halfRay (dual p.K) θ (dat p e) z₁ (out p e x))) (f₂ : N28_2Fin.Fine (around hWin z₂) (halfRay (dual p.K) θ (dat p e) z₂ (out p e x)))
    (free : let a := Passage.ray hWin z₁ (halfRay (dual p.K) θ (dat p e) z₁ (out p e x)) (dual p.K) θ
      let b := Passage.ray hWin z₂ (halfRay (dual p.K) θ (dat p e) z₂ (out p e x)) (dual p.K) θ
      ∀ s ∈ a.I, ∀ t ∈ b.I, a.pos s = b.pos t → ¬ Co (neg a.pos) (neg b.pos) (-s) (-t) → Co a.pos b.pos s t)
    {τ₁ τ : ℝ} (h₁ : τ₁ ∈ Lv (dual p.K) θ (dat p e) z₁ (out p e x)) (G : Germ (fun r => value (tof e ((d.old .right).run r))) (Xr (dual p.K) θ (dat p e) z₁ (out p e x)) u₀ τ₁)
    (h₂ : τ ∈ Lv (dual p.K) θ (dat p e) z₂ (out p e x))
    (hco : Co (neg fun r => value (tof e (X.run r))) (neg (Xr (dual p.K) θ (dat p e) z₂ (out p e x))) (-t) (-τ)) :
    Co (Xr (dual p.K) θ (dat p e) z₁ (out p e x)) (Xr (dual p.K) θ (dat p e) z₂ (out p e x)) τ₁ τ := by
  have g₁ := ray_germ f₁ h₁
  have g₂ := ray_germ f₂ h₂
  obtain ⟨o, g', -, g2, g3⟩ := cht_inv c
  have p2 : Xr (dual p.K) θ (dat p e) z₂ (out p e x) τ = value (tof e (X.run t)) := by
    obtain ⟨u, hu, ξ, x1, x2⟩ := hco
    have := x2.pos (-t) ⟨le_rfl, hu.le⟩
    simpa [neg, x1] using this
  refine (g₁.co.trans (free τ₁ h₁ τ h₂ ?_ fun h3 => ?_)).trans g₂.co.symm
  · rw [g₁.pos, g₂.pos, G.pos, p2]; unfold tof; rw [e1]
  obtain ⟨u, hu, κ, k1, k2⟩ := (((G.co_neg.trans g₁.co_neg).trans h3).trans g₂.co_neg.symm).trans hco.symm
  obtain ⟨r₀, hr₀, dis⟩ := dis
  obtain ⟨y, hy, ey⟩ := hV
  have oS : IsOpen (pt '' (F '' D)) := OnePoint.isOpenEmbedding_coe.isOpenMap _ o
  have mS : X.run t ∈ pt '' (F '' D) := ⟨y, hy, ey.symm⟩
  have m0 : -u₀ ∈ Icc (-u₀) u := ⟨le_rfl, hu.le⟩
  have cκ : ContinuousWithinAt κ (Ioi (-u₀)) (-u₀) := (k2.cont _ m0).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hu)
  have n1 : ∀ᶠ r in 𝓝[>] (-u₀), κ r < -r₀ ∧ X.run (-κ r) ∈ pt '' (F '' D) := by
    have h4 : Tendsto (fun r => X.run (-κ r)) (𝓝[>] (-u₀)) (𝓝 (X.run t)) := by
      have h5 := ((N17_2Window.continuous_run X).tendsto (-κ (-u₀))).comp cκ.neg
      rwa [k1, neg_neg] at h5
    exact (cκ.eventually (Iio_mem_nhds (by rw [k1]; linarith))).and (h4.eventually (oS.mem_nhds mS))
  have n2 : ∀ᶠ r in 𝓝[>] (-u₀), ∃ y₂ ∈ F '' D, coneProjection ((d.old .right).run (-r)) = coneProjection (pt y₂) := by
    have sW : F '' D ⊆ points W' := by rintro _ ⟨q, hq, rfl⟩; exact c.maps hq
    have oI : IsOpen (localCoord coneProjection '' (F '' D)) :=
      QuantumZipper.CA.isOpen_image_of_injOn' o ((Goi.proj_facts (W := W') c.half).1.mono sW) (c.proj.mono sW)
    have cpt : ∀ q ∈ F '' D, coneProjection (pt q) = pt (localCoord coneProjection q) := fun q hq => by
      rw [Goi.proj_plane (c.half (sW hq))]; exact N72_6Fin.cone_pt (Goi.ne0 (c.half (sW hq)))
    have n0 : (d.old .right).run u₀ ≠ pt 0 := fun h => by
      rw [h, N72_5Fin.cone_zero, ey, cpt y hy, Goi.proj_plane (c.half (sW hy))] at e1
      exact Complex.exp_ne_zero _ (OnePoint.coe_injective e1).symm
    have h5 : ContinuousAt (fun r => coneProjection ((d.old .right).run (-r))) (-u₀) := by
      refine ContinuousAt.comp (g := coneProjection) (f := fun r => (d.old .right).run (-r)) ?_ ((N17_2Window.continuous_run _).comp continuous_neg).continuousAt
      rw [neg_neg]; exact N72_7Fin.cone_cont.continuousAt (isOpen_ne.mem_nhds n0)
    have h6 := h5.eventually_mem ((OnePoint.isOpenEmbedding_coe.isOpenMap _ oI).mem_nhds (by
      rw [neg_neg, e1, ey, cpt y hy]; exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩))
    refine (h6.filter_mono nhdsWithin_le_nhds).mono fun r hr => ?_
    obtain ⟨_, ⟨q, hq, rfl⟩, h7⟩ := hr
    exact ⟨q, hq, by rw [cpt q hq]; exact h7.symm⟩
  obtain ⟨r, ⟨⟨h4, y₁, hy₁, e2⟩, y₂, hy₂, e3⟩, h5⟩ := ((n1.and n2).and (Ioo_mem_nhdsGT (lt_min hu (neg_lt_zero.2 hu₀) : -u₀ < min u 0))).exists
  have h6 : r < u := h5.2.trans_le (min_le_left _ _)
  have h7 : r < 0 := h5.2.trans_le (min_le_right _ _)
  have mr : r ∈ Icc (-u₀) u := ⟨h5.1.le, h6.le⟩
  have h8 : -t < κ r := by rw [← k1]; exact k2.mono m0 mr h5.1
  have h9 : value (tof e (X.run (-κ r))) = value (tof e ((d.old .right).run (-r))) := k2.pos r mr
  have h9' : value (tof e (X.run (-κ r))) = value (tof e (pt y₂)) := h9.trans (by unfold tof; rw [e3])
  rw [← e2, g3 y₁ hy₁, g3 y₂ hy₂] at h9'
  have h10 : y₁ = y₂ := by rw [← (g2 y₁ hy₁).2, ← (g2 y₂ hy₂).2]; exact congrArg F h9'
  refine dis (-κ r) ⟨by linarith, by linarith⟩ (-r) ⟨by linarith, by linarith [h5.1]⟩ ?_
  rw [e3, ← e2, h10]

end IGBlueprint.Lib.N72_8Fin.Cpr
