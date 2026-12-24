import IGBlueprint.Lib.N72_8FinRidPsh
import IGBlueprint.Lib.N50_2FinCon

/-!
# Node 72.8: from a ray to the clause `Rid`

`rides_of_along`: a curve which runs near its time `t` along the image of a ray by a conformal map rides there, if simple curves along the ray ride (`RayRid`).
`rid_of_window`: `Rid` from a ride in one window.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N28_2Fin (LocArc)
open Goi (Rides plane corr corr_cont proj_facts rides_push rides_mono)

variable {C : Set Sample} {k θ : ℝ} {W : Window} {g : Fld W} {b : Steps} {z : ℂ} {h : HField} {X : Curve} {t τ : ℝ}

/-- **A curve which runs along the image of a ray rides.** The first hypothesis is the conclusion of `RayRid`. The map `F` is conformal on an open set `D` about the point of the ray at
the time `τ`, and there the field `h` of the ray is the field `g` in the map `F`. Near its time `t` the curve `X` runs along the image of the ray. -/
theorem rides_of_along (hR : ∀ A : Curve, A.Simple → ∀ t ∈ Ioo (0 : ℝ) 1, Along k θ b z h A t → Rides C k θ h A t)
    (hX : X.Simple) (ht : t ∈ Ioo (0 : ℝ) 1) (hXt : X.run t ≠ pole) (hτ : τ ∈ Lv k θ b z h) (ha : LocArc (Xr k θ b z h) τ)
    {D : Set ℂ} {F : ℂ → ℂ} {α : ℂ → ℝ} (hD : IsOpen D) (hDH : D ⊆ H) (hF : DifferentiableOn ℂ F D)
    (hi : InjOn F D) (hm : MapsTo F D (points W)) (hα : Lift D F α) (hg : restrictField (win D) h = coordField (win D) F α (chi k) g)
    (hz : Xr k θ b z h τ ∈ D) (hG : Germ (fun r => value (X.run r)) (fun r => F (Xr k θ b z h r)) t τ) : Rides C k θ g X t := by
  obtain ⟨ε, hε, σ, hσt, hσ⟩ := hG
  obtain ⟨d, hd, a1, -⟩ := ha
  set y : ℝ → ℂ := fun r => Xr k θ b z h (σ r) with hy
  have hσc : ContinuousAt σ t := hσ.cont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hxc : ContinuousAt (Xr k θ b z h) (σ t) := by rw [hσt]; exact a1.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have e0 : ∀ᶠ r in 𝓝 t, r ∈ Ioo (0 : ℝ) 1 ∧ r ∈ Icc (t - ε) (t + ε) :=
    Filter.inter_mem (Ioo_mem_nhds ht.1 ht.2) (Icc_mem_nhds (by linarith) (by linarith))
  have e1 : ∀ᶠ r in 𝓝 t, y r ∈ D ∧ X.run r ≠ pole ∧ σ r ∈ Icc (τ - d) (τ + d) ∧ r ∈ Ioo (0 : ℝ) 1 ∧ r ∈ Icc (t - ε) (t + ε) := by
    refine ((hxc.comp hσc).eventually (hD.mem_nhds (by show Xr k θ b z h (σ t) ∈ D; rw [hσt]; exact hz))).and
      (((N17_2Window.continuous_run X).continuousAt.eventually_ne hXt).and
        ((hσc.eventually (by rw [hσt]; exact Icc_mem_nhds (by linarith) (by linarith))).and e0))
  obtain ⟨δ, hδ, e2⟩ := Metric.eventually_nhds_iff_ball.1 e1
  have hpq : t - δ / 2 < t + δ / 2 := by linarith
  have e3 : ∀ r ∈ Icc (t - δ / 2) (t + δ / 2), y r ∈ D ∧ X.run r ≠ pole ∧ σ r ∈ Icc (τ - d) (τ + d) ∧ r ∈ Ioo (0 : ℝ) 1 ∧ r ∈ Icc (t - ε) (t + ε) := fun r hr =>
    e2 r (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  have e4 : ∀ r ∈ Icc (t - δ / 2) (t + δ / 2), X.run r = pt (F (y r)) := fun r hr => by
    obtain ⟨-, h2, -, -, h5⟩ := e3 r hr
    have h6 : F (y r) = value (X.run r) := hσ.pos r h5
    rw [h6]
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 h2
    rw [← hw]; rfl
  have hyc : ContinuousOn (fun r => pt (y r)) (Icc (t - δ / 2) (t + δ / 2)) := OnePoint.continuous_coe.comp_continuousOn
    (a1.comp (hσ.cont.mono fun r hr => (e3 r hr).2.2.2.2) fun r hr => (e3 r hr).2.2.1)
  have hyi : InjOn (fun r => pt (y r)) (Icc (t - δ / 2) (t + δ / 2)) := fun r hr r' hr' e =>
    hX (Ioo_subset_Icc_self (e3 r hr).2.2.2.1) (Ioo_subset_Icc_self (e3 r' hr').2.2.2.1) (by rw [e4 r hr, e4 r' hr', OnePoint.coe_injective e])
  -- the piece of the ray as a curve
  obtain ⟨A, ψ, P⟩ := N50_2Fin.exists_pm hpq hyc hyi
  obtain ⟨κ, T1, T2, T3, T4⟩ := P.inv
  have mt : t ∈ Icc (t - δ / 2) (t + δ / 2) := ⟨by linarith, by linarith⟩
  have h0 : 0 < ψ t := by rw [← P.zero]; exact P.mono P.mp mt (by linarith)
  have h1 : ψ t < 1 := by rw [← P.one]; exact P.mono mt P.mq (by linarith)
  have hκt : κ (ψ t) = t := T3 t mt
  have hA := hR A (P.simple hyi) (ψ t) ⟨h0, h1⟩ (by
    refine ⟨τ, hτ, min (ψ t) (1 - ψ t), lt_min h0 (by linarith), σ ∘ κ, by rw [Function.comp_apply, hκt, hσt], ?_, ?_, ?_⟩
    all_goals have hs : Icc (ψ t - min (ψ t) (1 - ψ t)) (ψ t + min (ψ t) (1 - ψ t)) ⊆ Icc 0 1 :=
      Icc_subset_Icc (by linarith [min_le_left (ψ t) (1 - ψ t)]) (by linarith [min_le_right (ψ t) (1 - ψ t)])
    · exact hσ.cont.comp (T1.cont.mono hs) fun u hu => (e3 _ (T1.maps u (hs hu))).2.2.2.2
    · exact hσ.mono.comp (T2.mono hs) fun u hu => (e3 _ (T1.maps u (hs hu))).2.2.2.2
    · intro u hu
      show _ = value (A.run u)
      rw [T4 u (hs hu)]; rfl)
  rw [← hκt]
  refine rides_push hA hD hDH hF hi hm hα hg (fun w hw => ?_) (q := 0) (w := 1) ⟨h0, h1⟩ T1.cont T1.mono (fun u hu => (e3 _ (T1.maps u hu)).2.2.2.1) fun u hu w _ hw => ?_
  · rw [T4 _ ⟨h0.le, h1.le⟩, hκt] at hw
    rw [← OnePoint.coe_injective hw]; exact (e3 t mt).1
  · rw [T4 u hu] at hw
    rw [← OnePoint.coe_injective hw]; exact e4 _ (T1.maps u hu)

variable {p : ConeProfile} {x : DiskPair} {s : Side}

/-- The field of the plane on a smaller window. -/
theorem plane_restrict {W W' : Window} (hW : points W ⊆ H) (hi : InjOn (localCoord coneProjection) (points W)) (h : W' ≤ W) :
    restrictField W' (plane p x W) = plane p x W' := by
  obtain ⟨h1, h2⟩ := proj_facts hW
  exact N21_2.restrictField_pullAdd h h1 hi h2 ((corr_cont (p := p)).mono hW) _

/-- **`Rid` from a ride in one window.** -/
theorem rid_of_window (ht : t ∈ Ioo (0 : ℝ) 1) (h : ∀ P ∈ H, X.run t = pt P → ∃ W : Window, points W ⊆ H ∧ P ∈ points W ∧
    InjOn (localCoord coneProjection) (points W) ∧ Rides C (dual p.K) s.θ (plane p x W) X t) : Rid C p x s X t := by
  intro P hP hX
  obtain ⟨W, h1, h2, h3, h4⟩ := h P hP hX
  obtain ⟨δ, hδ, h5⟩ := Metric.isOpen_iff.1 W.isOpen P h2
  refine ⟨δ, hδ, h5.trans h1, h3.mono h5, fun W' hW' hP' => ?_⟩
  have hle : W' ≤ W := hW'.trans h5
  rw [← plane_restrict h1 h3 hle]
  refine rides_mono h4 hle (fun w hw => ?_) ht
  rw [← OnePoint.coe_injective (hX.symm.trans hw)]; exact hP'

end IGBlueprint.Lib.N72_8Fin
