import IGBlueprint.Lib.N72_8FinLanCht
import IGBlueprint.Lib.N43_1FinRay
import IGBlueprint.Lib.N43_2FinLand

/-!
# Node 72.8: the bank of the receiver is a piece of the ray along the old side

`wall`: the base of the stage runs along the old right side, where a ray of the frame runs. So on small half discs the bank of the receiver `rcv` is a piece of this ray, as
`Receiver.meets` asks. `rides_shift`, `rid_of_runs`: a bank rides if a ray of a right angle runs along it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Lan

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (Fol LocArc arc arc_of_fol)
open IGBlueprint.Lib.N28_4Fin (Germ germ_of_fol)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N62_8Fin (Sample sign_sq)

variable {p : ConeProfile} {e : N72_2Fin.Frame} {x : DiskPair} {s : Side} {R : Receiver} {α : ℂ → ℝ}

/-- The bank of a receiver as an arc. -/
theorem bank_arc {d : Receiver} {U : Window} (h0 : 0 < d.radius) (hF : ContinuousOn d.F d.rim) (hm : MapsTo d.F d.rim (onSphere U)) :
    d.bankArc = arc (fun y => value (d.F (realPt (d.center + d.s.sign * y)))) (-d.radius) d.radius := by
  set f : ℝ → Sph := fun y => realPt (d.center + d.s.sign * y) with hf
  have hfc : Continuous f := OnePoint.continuous_coe.comp (by fun_prop)
  have hfm : MapsTo f (Icc (-d.radius) d.radius) d.rim := fun y hy => by
    refine N62_8Fin.real_mem_rim ?_ h0
    cases h : d.s <;> simp only [Side.sign] <;> constructor <;> linarith [hy.1, hy.2]
  have hl : linePiece (d.center - d.s.sign * d.radius) (d.center + d.s.sign * d.radius) = Curve.ofFun fun t => f (-d.radius + (d.radius - -d.radius) * t) := by
    refine N1_2.ofFun_congr fun t _ => ?_
    rw [hf]; dsimp only; congr 1; ring
  have hs : ∀ t ∈ unitInterval, -d.radius + (d.radius - -d.radius) * t ∈ Icc (-d.radius) d.radius := fun t ht => ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hq : Continuous fun t => f (-d.radius + (d.radius - -d.radius) * t) := hfc.comp (by fun_prop)
  rw [Receiver.bankArc, hl, N62_8Fin.map_arc hm hF hq.continuousOn fun t ht => hfm (hs t ht)]
  rfl

/-- **The bank of a small receiver is a piece of the ray along the old side.** -/
theorem wall {d : IGBlueprint.ConeCollision} {X : Curve} {t q l r : ℝ} {Y : HeldStage} {W : Window} {σ ν : ℝ → ℝ} (S : StageOn p x d s X t Y R q W l r σ ν) {θ : ℝ} {z : ℂ}
    (hf : N28_2Fin.Fine (around hWin z) (halfRay (dual p.K) θ (dat p e) z (out p e x))) (hr : Runs p e x θ z (d.old .right) (ν R.center)) :
    ∃ ρ₁ > 0, ∀ ρ ∈ Ioc 0 ρ₁, ∀ U : Window, ContinuousOn (rcv R e α ρ).F (rcv R e α ρ).rim → MapsTo (rcv R e α ρ).F (rcv R e α ρ).rim (onSphere U) →
      let a := Passage.ray hWin z (halfRay (dual p.K) θ (dat p e) z (out p e x)) (dual p.K) θ
      ∃ u ∈ a.I, ∃ v ∈ a.I, u < v ∧ Icc u v ⊆ a.I ∧ InjOn a.pos (Icc u v) ∧ (rcv R e α ρ).bankArc = a.piece u v := by
  obtain ⟨τ, hτ, hG⟩ := hr
  set y := Xr (dual p.K) θ (dat p e) z (out p e x) with hy
  set I := Lv (dual p.K) θ (dat p e) z (out p e x) with hI
  set r₀ := R.radius with hr₀
  set c := R.center with hc
  set β : ℝ → ℂ := fun v => value (tof e (R.F (realPt (c + R.s.sign * v)))) with hβ
  have hb : ∀ v ∈ Icc (-(r₀ / 2)) (r₀ / 2), c + R.s.sign * v ∈ R.base := fun v hv => by
    have := S.rad
    show _ ∈ Ioo _ _
    cases h : R.s <;> simp only [Side.sign] <;> constructor <;> linarith [hv.1, hv.2]
  have F0 : Fol β (fun r => value (tof e ((d.old .right).run r))) (-(r₀ / 2)) (r₀ / 2) fun v => ν (c + R.s.sign * v) := by
    refine ⟨S.oldc.comp (by fun_prop) hb, fun v hv v' hv' h => S.oldm _ (hb v hv) _ (hb v' hv') ?_, fun v hv => ?_⟩
    · rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, sign_sq]; linarith
    · show value (tof e _) = value (tof e _)
      unfold tof
      rw [S.old _ (hb v hv)]
  have hr0 := S.rad
  have G0 := germ_of_fol F0 (s := 0) ⟨by linarith, by linarith⟩
  have e0 : c + R.s.sign * 0 = c := by ring
  rw [e0] at G0
  obtain ⟨ε, hε, ς, h1, h2⟩ := G0.trans hG
  rw [zero_sub, zero_add] at h2
  obtain ⟨δ, hδ, a1, a2⟩ := N43_2Fin.locArc_of_fine hf τ hτ
  obtain ⟨δ', hδ', a3⟩ := Metric.isOpen_iff.1 (N43_2Fin.isOpen_alive hf) τ hτ
  have m0 : (0 : ℝ) ∈ Icc (-ε) ε := ⟨by linarith, hε.le⟩
  obtain ⟨η, hη, a4⟩ := Metric.continuousWithinAt_iff.1 (h2.cont 0 m0) (min δ δ') (lt_min hδ hδ')
  refine ⟨min ε (η / 2), lt_min hε (half_pos hη), fun ρ hρ U hcF hmF => ?_⟩
  have b1 := hρ.2.trans (min_le_left _ _)
  have b2 := hρ.2.trans (min_le_right _ _)
  have h0 := hρ.1
  have a5 : ∀ v ∈ Icc (-ρ) ρ, ς v ∈ Icc (τ - δ) (τ + δ) ∧ ς v ∈ I := fun v hv => by
    have h3 := a4 (x := v) ⟨by linarith [hv.1], by linarith [hv.2]⟩ (by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hv.1, hv.2])
    rw [h1] at h3
    have h4 := h3.trans_le (min_le_left _ _)
    rw [Real.dist_eq, abs_lt] at h4
    exact ⟨⟨by linarith [h4.1], by linarith [h4.2]⟩, a3 (h3.trans_le (min_le_right _ _))⟩
  have h2' := h2.mono' (s' := -ρ) (u' := ρ) (by linarith) b1
  have m1 : -ρ ∈ Icc (-ρ) ρ := ⟨le_rfl, by linarith⟩
  have m2 : ρ ∈ Icc (-ρ) ρ := ⟨by linarith, le_rfl⟩
  have s1 : Icc (ς (-ρ)) (ς ρ) ⊆ Icc (τ - δ) (τ + δ) := Icc_subset_Icc (a5 _ m1).1.1 (a5 _ m2).1.2
  have s2 : Icc (ς (-ρ)) (ς ρ) ⊆ I := N25_6Fin.ordConnected_alive.out (a5 _ m1).2 (a5 _ m2).2
  have ep : EqOn (Passage.ray hWin z (halfRay (dual p.K) θ (dat p e) z (out p e x)) (dual p.K) θ).pos y (Icc (ς (-ρ)) (ς ρ)) := fun v hv => N43_1Fin.ray_pos_eq hf (s2 hv)
  have hlt : ς (-ρ) < ς ρ := h2'.mono m1 m2 (by linarith)
  refine ⟨_, (a5 _ m1).2, _, (a5 _ m2).2, hlt, s2, (a2.mono s1).congr ep.symm, ?_⟩
  have cy := a1.mono s1
  have cβ : ContinuousOn β (Icc (-ρ) ρ) := (cy.comp h2'.cont fun v hv => h2'.maps hv).congr fun v hv => (h2'.pos v hv).symm
  rw [bank_arc h0 hcF hmF, N28_2Fin.piece_arc, N43_1Fin.arc_congr hlt.le ep]
  exact arc_of_fol (show -ρ < ρ by linarith) cβ cy h2'

/-- A constant in the field is a change of the angle. -/
theorem rides_shift {C : Set Sample} {k θ φ : ℝ} {W : Window} {g : Fld W} {A : Curve} {t : ℝ} (h : Goi.Rides C k θ (shift g ((φ - θ) * chi k)) A t) : Goi.Rides C k φ g A t := by
  obtain ⟨v, X, h, f, a, s₀, ρ, ε, κ, r⟩ := h
  have hp : points (win (ball (X.η s₀.toNNReal) ρ)) = ball (X.η s₀.toNNReal) ρ := isOpen_ball.interior_eq
  refine ⟨v, X, h, f, a, s₀, ρ, ε, κ, { r with fld := ?_ }⟩
  rw [r.fld]
  unfold coordField
  rw [N21_2.pullAdd_shift_window (by rw [hp]; exact r.diff) (by rw [hp]; exact r.inj) (by rw [hp]; exact r.maps) (by rw [hp]; exact continuousOn_const.mul r.lift.1),
    N21_2Fin.shift_shift]
  congr 1; ring

/-- **A bank along which a ray of a right angle runs rides.** -/
theorem rid_of_runs {C : Set Sample} {X : Curve} (hX : X.Simple) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {θ : ℝ} {z : ℂ}
    (hf : N28_2Fin.Fine (around hWin z) (halfRay (dual p.K) θ (dat p e) z (out p e x)))
    (hR : ∀ A : Curve, A.Simple → ∀ t ∈ Ioo (0 : ℝ) 1, Along (dual p.K) θ (dat p e) z (out p e x) A t → Goi.Rides C (dual p.K) θ (out p e x) A t)
    (hr : Runs p e x θ z X t) (hc : ∀ P ∈ H, X.run t = pt P → Cal p e x s θ P) : Rid C p x s X t := by
  refine rid_of_window ht fun P hP hPt => ?_
  obtain ⟨D, F, α, W, c, z₀, hz₀, hF⟩ := hc P hP hPt
  obtain ⟨o, g, -, g2, g3⟩ := cht_inv c
  have mP : P ∈ F '' D := ⟨z₀, hz₀, hF⟩
  refine ⟨W, c.half, by rw [← hF]; exact c.maps hz₀, c.proj, rides_shift (θ := θ) ?_⟩
  obtain ⟨τ, hτ, hG⟩ := hr
  have key : ∀ {w : ℂ}, w ∈ F '' D → F (value (tof e (pt w))) = w ∧ value (tof e (pt w)) ∈ D := fun {w} hw => by rw [g3 w hw]; exact ⟨(g2 w hw).2, (g2 w hw).1⟩
  refine rides_of_along hR hX ht (by rw [hPt]; exact OnePoint.coe_ne_infty _) hτ (N43_2Fin.locArc_of_fine hf τ hτ) c.opn c.up c.diff c.inj c.maps c.lift c.fld ?_ ?_
  · have h1 := hG.pos
    rw [h1]
    show value (tof e (X.run t)) ∈ D
    rw [hPt]; exact (key mP).2
  · have h1 : ∀ᶠ r in 𝓝 t, X.run r ∈ pt '' (F '' D) := (N17_2Window.continuous_run X).continuousAt.eventually
      ((OnePoint.isOpenEmbedding_coe.isOpenMap _ o).mem_nhds (by rw [hPt]; exact ⟨P, mP, rfl⟩))
    refine Germ.trans (y := fun r => F (value (tof e (X.run r)))) (N43_2Fin.germ_of_eq (h1.mono fun r hr => ?_)) (N65_4Fin.germ_map hG F)
    obtain ⟨w, hw, e1⟩ := hr
    show value (X.run r) = F (value (tof e (X.run r)))
    rw [← e1]; exact (key hw).1.symm

end IGBlueprint.Lib.N72_8Fin.Lan
