import IGBlueprint.Lib.N72_8FinLanWal
import IGBlueprint.Lib.N72_8FinLanStp
import IGBlueprint.Lib.N72_8FinFrhChg
import IGBlueprint.Lib.N65_4FinIGo

/-!
# Node 72.8: a bank runs along one ray up to a landing and through it

`RayOk`: what is used about the listed rays of a frame. `runs_of_stage` (not random): a held stage runs along the bank `X` on a half disc which stands on the old right side. Shortly
before the time `t` a ray `b` of the frame runs along `X`. It stays along `X` over the collision disk, since another listed ray of the same angle runs there and common incoming arcs go
on; and it stays along `X` at each landing, by 62.8. So it runs along `X` at the time `t` on both sides, also if landings accumulate there.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Lan

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (Fol Co LocArc neg)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N62_8Fin (Sample seen)

/-- **What is used about the listed rays of a frame**, for all angles of the list. -/
structure RayOk (C : Set Sample) (p : ConeProfile) (e : N72_2Fin.Frame) (z : ℕ → ℂ) (h : HField) : Prop where
  fine : ∀ (s : Side) (m n : ℤ) (i : ℕ), N28_2Fin.Fine (around hWin (z i)) (halfRay (dual p.K) (ang p s m n) (dat p e) (z i) h)
  esc : ∀ (s : Side) (m n : ℤ) (i : ℕ), ∀ K ⊆ H, IsCompact K → ∃ a ∈ Lv (dual p.K) (ang p s m n) (dat p e) (z i) h,
    ∀ t ∈ Lv (dual p.K) (ang p s m n) (dat p e) (z i) h, a < t → Xr (dual p.K) (ang p s m n) (dat p e) (z i) h t ∉ K
  keep : ∀ (s : Side) (m n : ℤ) (i j : ℕ), ∀ a ∈ Lv (dual p.K) (ang p s m n) (dat p e) (z i) h, ∀ b ∈ Lv (dual p.K) (ang p s m n) (dat p e) (z j) h,
    Xr (dual p.K) (ang p s m n) (dat p e) (z i) h a = Xr (dual p.K) (ang p s m n) (dat p e) (z j) h b →
    Co (neg (Xr (dual p.K) (ang p s m n) (dat p e) (z i) h)) (neg (Xr (dual p.K) (ang p s m n) (dat p e) (z j) h)) (-a) (-b) →
    Co (Xr (dual p.K) (ang p s m n) (dat p e) (z i) h) (Xr (dual p.K) (ang p s m n) (dat p e) (z j) h) a b
  rds : ∀ (s : Side) (m n : ℤ) (i : ℕ), ∀ A : Curve, A.Simple → ∀ t ∈ Ioo (0 : ℝ) 1, Along (dual p.K) (ang p s m n) (dat p e) (z i) h A t →
    Goi.Rides C (dual p.K) (ang p s m n) h A t

/-- The list of the angles. -/
def lst (p : ConeProfile) (a : Side × ℤ × ℤ) : ℝ := ang p a.1 a.2.1 a.2.2

variable {p : ConeProfile} {e : N72_2Fin.Frame} {x : DiskPair} {s : Side} {R : Receiver} {α : ℂ → ℝ}

/-- Near a visit of the center the path stays in the open small half disc. -/
theorem near_ctr {ρ : ℝ} (h0 : 0 < ρ) {P : Curve} {σ : ℝ → ℝ} {l r t : ℝ} (ht : t ∈ Ioo l r) (hσ : ContinuousOn σ (Icc l r))
    (hc : P.run (σ t) = realPt R.center) (hr : ∀ v ∈ Icc l r, P.run (σ v) ∈ R.rim) :
    ∀ᶠ v in 𝓝 t, ∃ w : ℂ, 0 ≤ w.im ∧ ‖w - R.center‖ < ρ ∧ P.run (σ v) = pt w := by
  have h1 : ContinuousAt (fun v => P.run (σ v)) t := (N17_2Window.continuous_run P).continuousAt.comp (hσ.continuousAt (Icc_mem_nhds ht.1 ht.2))
  have h2 : ∀ᶠ q in 𝓝 (realPt R.center), ∃ w : ℂ, ‖w - R.center‖ < ρ ∧ q = pt w := by
    rw [realPt, pt, OnePoint.nhds_coe_eq, eventually_map]
    filter_upwards [ball_mem_nhds (R.center : ℂ) h0] with w hw
    exact ⟨w, by rwa [mem_ball, dist_eq_norm] at hw, rfl⟩
  rw [ContinuousAt, hc] at h1
  filter_upwards [h1.eventually h2, Icc_mem_nhds ht.1 ht.2] with v ⟨w, hw, e1⟩ hv
  obtain ⟨w', h3, -, e2⟩ := N65_3Fin.rim_pt (hr v hv)
  have h4 : w = w' := OnePoint.coe_injective (e1.symm.trans e2)
  exact ⟨w, h4 ▸ h3, hw, e1⟩

/-- **A ray runs along the bank at the landing, on both sides.** -/
theorem runs_of_stage {C : Set Sample} {z : ℕ → ℂ} {d : IGBlueprint.ConeCollision} {X : Curve} {t q l r : ℝ} {Y : HeldStage} {W : Window} {σ ν : ℝ → ℝ}
    (hO : IsOpen e.O) (S : StageOn p x d s X t Y R q W l r σ ν) (hX : X.Simple) (ok : RayOk C p e z (out p e x))
    (hold : Frh.Cont (dual p.K) (dat p e) z (lst p) (out p e x) Y) {i₀ : ℕ} {m₀ n₀ : ℤ} (hold' : Runs p e x (ang p .right m₀ n₀) (z i₀) (d.old .right) (ν R.center))
    {m n : ℤ} {P : ℂ} (hP : P ∈ H) (hPt : X.run t = pt P) (hc : Cal p e x s (ang p s m n) P) (hPO : coneProjection (pt P) ∈ e.O)
    (hw : ∀ v ∈ Ioo 0 t, X.run v ∈ d.embed '' half → coneProjection (X.run v) ∈ e.O → Cal p e x s (ang p s m n) (value (X.run v)) →
      ∃ i, Runs p e x (ang p s m n) (z i) X v) : ∃ i, Runs p e x (ang p s m n) (z i) X t := by
  obtain ⟨D, F, α, W', c, z₀, hz₀, hF⟩ := hc
  obtain ⟨o, g', -, g2, g3⟩ := cht_inv c
  obtain ⟨l0, hlt, htr, hr1⟩ := S.time
  have mt : t ∈ Icc l r := ⟨hlt.le, htr.le⟩
  have hRP : R.F (realPt R.center) = pt P := by rw [← S.at_, (S.run t mt).2, hPt]
  obtain ⟨ρ₀, hρ₀, k1⟩ := rim_small (e := e) (α := α) S.rad S.cont (OnePoint.isOpenEmbedding_coe.isOpenMap _ o) (by rw [hRP]; exact ⟨P, ⟨z₀, hz₀, hF⟩, rfl⟩)
  obtain ⟨ρ₁, hρ₁, k2⟩ := wall (α := α) S (ok.fine .right m₀ n₀ i₀) hold'
  set ρ := min ρ₀ ρ₁ with hρd
  have h0 : 0 < ρ := lt_min hρ₀.1 hρ₁
  have hρR : ρ ≤ R.radius := (min_le_left _ _).trans hρ₀.2
  have hV := k1 ρ ⟨h0, min_le_left _ _⟩
  set R' := rcv R e α ρ with hR'
  have cF := rcv_cont c h0 hρR hV S.cont
  have mF := rcv_half c hV
  have hbase : R'.base ⊆ R.base := Ioo_subset_Ioo (by show R.center - R.radius ≤ R.center - ρ; linarith) (by show R.center + ρ ≤ R.center + R.radius; linarith)
  have hmeet : R'.meets (Passage.ray hWin (z i₀) (halfRay (dual p.K) (ang p .right m₀ n₀) (dat p e) (z i₀) (out p e x)) (dual p.K) (ang p .right m₀ n₀)) Y.w q :=
    ⟨h0, ⟨isOpen_Ioo, isConnected_Ioo (by show R.center - ρ < R.center + ρ; linarith), hbase.trans S.read.2.2.1, fun v hv => S.read.2.2.2 v (hbase hv)⟩, cF,
      rcv_inj c h0 hρR hV S.inj, rcv_diff c h0 hρR hV S.diff, rcv_lift c h0 hρR hV S.diff S.lift, k2 ρ ⟨h0, min_le_right _ _⟩ hWin cF mF⟩
  have htra := rcv_field c h0 hρR hV S.diff S.inj S.lift S.up S.proj S.fld
  -- the short stretch
  have hproj : ContinuousAt coneProjection (X.run t) := by
    rw [hPt]
    refine (N72_7Fin.cone_cont).continuousAt (isOpen_ne.mem_nhds fun h => ?_)
    have : P = 0 := OnePoint.coe_injective h
    rw [this] at hP; exact lt_irrefl (0 : ℝ) hP
  have n1 : ∀ᶠ v in 𝓝 t, coneProjection (X.run v) ∈ e.O := (hproj.comp (N17_2Window.continuous_run X).continuousAt).eventually (hO.mem_nhds (by
    show coneProjection (X.run t) ∈ e.O; rw [hPt]; exact hPO))
  obtain ⟨η, hη, n2⟩ := Metric.eventually_nhds_iff_ball.1 ((near_ctr h0 ⟨hlt, htr⟩ S.clk S.at_ fun v hv => (S.run v hv).1).and (n1.and (Icc_mem_nhds hlt htr)))
  set a := t - η / 2 with ha
  set b := t + η / 2 with hb
  have n3 : ∀ v ∈ Icc a b, (∃ w : ℂ, 0 ≤ w.im ∧ ‖w - R.center‖ < ρ ∧ Y.X.path.run (σ v) = pt w) ∧ coneProjection (X.run v) ∈ e.O ∧ v ∈ Icc l r := fun v hv =>
    n2 v (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hv.1], by linarith [hv.2]⟩)
  have hat : a < t := by linarith
  have htb : t < b := by linarith
  have hsub : Icc a b ⊆ Icc l r := fun v hv => (n3 v hv).2.2
  have rimm : ∀ v ∈ Icc a b, Y.X.path.run (σ v) ∈ R'.rim := fun v hv => by
    obtain ⟨w, w1, w2, w3⟩ := (n3 v hv).1
    rw [w3]; exact N62_8Fin.mem_rim (d := R') h0 w1 w2.le
  set g : ℝ → ℂ := fun v => value (tof e (X.run v)) with hg
  have gs : ∀ v ∈ Icc a b, g v = seen R' Y.X.path (σ v) := fun v hv => by
    show value (tof e (X.run v)) = value (tof e (R.F (Y.X.path.run (σ v))))
    rw [(S.run v (hsub hv)).2]
  have gV : ∀ v ∈ Icc a b, g v ∈ D ∧ X.run v = pt (F (g v)) := fun v hv => by
    obtain ⟨w, hw, e1⟩ := hV (rimm v hv)
    rw [(S.run v (hsub hv)).2] at e1
    have e2 : g v = g' w := by
      show value (tof e (X.run v)) = _
      rw [← e1]; exact congrArg value (g3 w hw)
    rw [e2, (g2 w hw).2]; exact ⟨(g2 w hw).1, e1.symm⟩
  have gc : ContinuousOn g (Icc a b) := (N62_8Fin.value_cont mF cF ((N17_2Window.continuous_run Y.X.path).comp_continuousOn (S.clk.mono hsub)) rimm).congr gs
  have in01 : ∀ v ∈ Icc a b, v ∈ Ioo (0 : ℝ) 1 := fun v hv => ⟨l0.trans_le (hsub hv).1, (hsub hv).2.trans_lt hr1⟩
  have gi : InjOn g (Icc a b) := fun v hv v' hv' h => hX (Ioo_subset_Icc_self (in01 v hv)) (Ioo_subset_Icc_self (in01 v' hv')) (by rw [(gV v hv).2, (gV v' hv').2, h])
  have calv : ∀ v ∈ Icc a b, Cal p e x s (ang p s m n) (value (X.run v)) := fun v hv =>
    ⟨D, F, α, W', c, g v, (gV v hv).1, by rw [(gV v hv).2]; rfl⟩
  -- the first time
  have mta : t ∈ Icc a b := ⟨hat.le, htb.le⟩
  have hal : l ≤ a := (hsub ⟨le_rfl, (hat.trans htb).le⟩).1
  obtain ⟨c₀, hc₀, k3⟩ := S.near a ⟨hal, hat⟩
  have sb : Icc c₀ t ⊆ Icc a b := Icc_subset_Icc hc₀.1.le htb.le
  have ga : ∀ v ∈ Icc c₀ t, LocArc g v := fun v hv => by
    have h3 : 0 < min (v - a) (b - v) := lt_min (by linarith [hv.1, hc₀.1]) (by linarith [hv.2])
    have h4 : Icc (v - min (v - a) (b - v)) (v + min (v - a) (b - v)) ⊆ Icc a b :=
      Icc_subset_Icc (by linarith [min_le_left (v - a) (b - v)]) (by linarith [min_le_right (v - a) (b - v)])
    exact ⟨_, h3, gc.mono h4, gi.mono h4⟩
  have low : ∀ i, ∀ v ∈ Lv (dual p.K) (ang p s m n) (dat p e) (z i) (out p e x), ∀ w ≤ v, w ∈ Lv (dual p.K) (ang p s m n) (dat p e) (z i) (out p e x) :=
    fun i v ⟨N, hN⟩ w hwv => ⟨N, hwv.trans hN⟩
  have wl : ∀ v ∈ Icc c₀ t, v < t → X.run v ∈ d.embed '' half → ∃ i, Runs p e x (ang p s m n) (z i) X v := fun v hv hvt hh =>
    hw v ⟨(in01 v (sb hv)).1, hvt⟩ hh (n3 v (sb hv)).2.1 (calv v (sb hv))
  refine N65_4Fin.ride_on (x := g) (y := fun i => Xr (dual p.K) (ang p s m n) (dat p e) (z i) (out p e x)) (B := fun i => Lv (dual p.K) (ang p s m n) (dat p e) (z i) (out p e x))
    (c := c₀) (U := t) low (fun i => N43_2Fin.isOpen_alive (ok.fine s m n i)) (fun i => N43_2Fin.locArc_of_fine (ok.fine s m n i)) (fun i V hV => ?_) ga (ok.keep s m n)
    (wl c₀ ⟨le_rfl, hc₀.2.le⟩ hc₀.2 k3) (fun v hv => ?_) hc₀.2.le
  · have h3 : Icc c₀ V ⊆ Icc a b := (Icc_subset_Icc_right hV).trans sb
    exact ok.esc s m n i _ (by rintro _ ⟨v, hv, rfl⟩; exact c.up (gV v (h3 hv)).1) (isCompact_Icc.image_of_continuousOn (gc.mono h3))
  have hv' : v ∈ Icc c₀ t := Ioc_subset_Icc_self hv
  have hcase : Y.X.path.run (σ v) ∈ realPt '' R.base ∨ (v < t ∧ X.run v ∈ d.embed '' half) := by
    rcases hv.2.eq_or_lt with rfl | h
    · exact Or.inl ⟨R.center, ⟨by linarith [S.rad], by linarith [S.rad]⟩, S.at_.symm⟩
    · exact (S.base v ⟨(hsub (sb hv')).1, hv.2⟩).imp id fun h' => ⟨h, h'⟩
  rcases hcase with ⟨y, -, hy⟩ | ⟨h1, h2⟩
  swap
  · exact Or.inl (wl v hv' h1 h2)
  refine Or.inr fun i τ hτ hgy hco => ?_
  have hyb : y ∈ R'.base := by
    obtain ⟨w, -, w2, w3⟩ := (n3 v (sb hv')).1
    have h3 : w = (y : ℂ) := OnePoint.coe_injective (w3.symm.trans hy.symm)
    rw [h3, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at w2
    exact ⟨by show R.center - ρ < y; linarith [w2.1], by show y < R.center + ρ; linarith [w2.2]⟩
  have hfi := ok.fine s m n i
  have hrun : R'.F (Y.X.path.run (σ v)) = pt ((Passage.ray hWin (z i) (halfRay (dual p.K) (ang p s m n) (dat p e) (z i) (out p e x)) (dual p.K) (ang p s m n)).pos τ) := by
    rw [N43_1Fin.ray_pos_eq hfi hτ, N62_8Fin.F_eq mF (rimm v (sb hv'))]
    exact congrArg pt ((gs v (sb hv')).symm.trans hgy)
  have hcon := hold i₀ i (.right, m₀, n₀) (s, m, n) R' q S.low hmeet htra (σ v) (S.maps (hsub (sb hv'))) ⟨y, hyb, hy⟩ τ hτ (hfi.isPath.arc τ hτ) hrun
  exact co_hold (p := a) (R := b) cF mF (by linarith [hv.1, hc₀.1]) (by linarith [hv.2]) (S.clk.mono hsub) (S.mono.mono hsub) (S.maps.mono_left hsub) rimm gs gc gi
    N25_6Fin.ordConnected_alive (low i) (fun u hu => N43_1Fin.ray_pos_eq hfi hu) (N43_2Fin.locArc_of_fine hfi) hτ hco hcon

end IGBlueprint.Lib.N72_8Fin.Lan
