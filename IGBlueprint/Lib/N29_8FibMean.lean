import IGBlueprint.Lib.N29_8FibFree
import IGBlueprint.Lib.N29_8FinValue

/-!
# Node 29.8, one fibre: the identity of the mean in one sample

`mean_id`: with the boundary values between the edges (`BankLim`), beyond the edges and the growth, the pulled mean
is the mean of the forces of the cone word.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N29_8Fib
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Fin IGBlueprint.Lib.N29_8Geo
  IGBlueprint.Lib.N21_2Fin IGBlueprint.Lib.N29_4Fin
open IGBlueprint.Lib.N26_2 (chartBound)

variable {p : Seed} {θ φ d : ℝ} {l : Lens} {a e : PlaneRay} {t : ℝ}

theorem ext_reg (hR : N29_8Geo.Runs p φ e l (timesIn l e) (posIn l e)) (ht : t ∈ timesIn l e) :
    H \ Kf (hp l e) (cks l e t) ⊆ reg l e t := by
  rw [reg_eq hR ht]
  exact fun z hz => ⟨hz.1, exterior_track hz⟩

theorem ext_open (X : HalfPath) (hX : X.valid) (s : ℝ≥0) : IsOpen (H \ Kf X s) ∧ H \ Kf X s ⊆ H :=
  ⟨(Fi_conf hX s).2.image_eq ▸ N24_3Fin.isOpen_image isOpen_H' (Fi_conf hX s).1 (Fi_conf hX s).2.injOn, fun _ hz => hz.1⟩

/-- **The identity of the mean.** -/
theorem mean_id (ha : Clean a) (hb : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1))
    (hp' : p.good) (hR : N29_8Geo.Runs p φ e l (timesIn l e) (posIn l e)) (ht : t ∈ timesIn l e)
    (hz : posIn l e t ∈ H) {W : ℝ≥0 → ℝ} (hW : (hp l e).driven W) {J : ℂ → ℝ}
    (hh : Harmonic (reg l e t) (lmean l p φ J)) (hB : BankLim p φ a e t J)
    (hfree : ∀ u ρ : ℝ, 0 < ρ → H ∩ ball (u : ℂ) ρ ⊆ reg l e t →
      Tendsto (fun v => lmean l p φ J v - (coneHeights p d).mean v) (𝓝[H] (u : ℂ)) (𝓝 0))
    (hgr : ∀ f r, bankChart (H \ Kf (hp l e) (cks l e t)) r f → chartBound (lmean l p φ J ∘ f) r) :
    ∀ v ∈ H \ Kf (hp l e) (cks l e t), lmean l p φ J v =
      (hp l e).forceMean p.q (coneWord p d) (-lam p.q + d) (cks l e t) (W (cks l e t)) 0 v := by
  set X := hp l e with hX
  set s := cks l e t with hs
  have hv : X.valid := run_valid hR.run
  have hi : Function.Injective X.η := run_inj hR.run
  have hs0 : 0 < s := cks_pos hR ht
  have hsH : X.η s ∈ H := by
    have : X.η s = posIn l e t := run_ck hR.run ht
    rw [this]; exact hz
  have hk : kp (timesIn l e) (posIn l e) s = t := kp_ck hR.run ht
  have hc : Cross e l X (kp (timesIn l e) (posIn l e)) := hR.cross
  have hmid := driver_mid hv hi hW hsH
  obtain ⟨ζ, z, hS⟩ := exists_side hc hW hs0 hsH
  obtain ⟨Λ, hΛ⟩ := (Fi_nearId hv s).exists_secArg
  have hO : ∀ v ∈ H, v ∉ X.track s → Complex.exp (l.liftMap v) ∈ off a e t := fun v h1 h2 =>
    (region_off ha hb hR ht h1).2 h2
  have hD : ∀ θ ρ : ℝ, 0 < ρ → (∀ v ∈ H ∩ ball (θ : ℂ) ρ, Complex.exp (Psi e (kp (timesIn l e) (posIn l e) s) v) ∈ off a e t) →
      Tendsto (fun v => J (Complex.exp (Psi e (kp (timesIn l e) (posIn l e) s) v)) -
        (e.extMean p (kp (timesIn l e) (posIn l e) s) (Complex.exp (Psi e (kp (timesIn l e) (posIn l e) s) v)) - φ * p.σ))
        (𝓝[H] (θ : ℂ)) (𝓝 0) := by
    rw [hk]; exact hB
  -- the free side
  have hfr : ∀ (s' : Side) (x : ℝ), s'.sign * X.edge s' s < s'.sign * x →
      Tendsto (fun y => lmean l p φ J (Fi X s y) + p.σ * al X s y) (𝓝[H] (x : ℂ))
        (𝓝 (if s'.sign < 0 then lam p.q - p.r + d else -lam p.q + d)) := by
    intro s' x hx
    obtain ⟨u, hu, hue, -⟩ := Fi_out hv hx
    obtain ⟨ρ, hρ, hdj⟩ := N29_4Fin.free hv hu
    have hu1 : 0 < s'.sign * u := (extent_nonneg hv s' s).trans_lt hu
    have hu0 : u ≠ 0 := fun h => by rw [h, mul_zero] at hu1; exact lt_irrefl _ hu1
    have h1 := hfree u ρ hρ fun v hv' => ext_reg hR ht ⟨hv'.1, fun h => Set.disjoint_left.1 hdj hv'.2 h⟩
    have h2 := h1.add (cone_lim (p := p) (d := d) hu0)
    have h3 : (if u < 0 then lam p.q - p.r + d else -lam p.q + d) =
        if s'.sign < 0 then lam p.q - p.r + d else -lam p.q + d := by
      cases s'
      · have h4 : u < 0 := by simp only [Side.sign] at hu1; linarith
        rw [ite_eq_left h4, ite_eq_left (by simp [Side.sign])]
      · have h4 : 0 < u := by simp only [Side.sign] at hu1; linarith
        rw [ite_eq_right h4.not_gt, ite_eq_right (by simp [Side.sign])]
    rw [h3, zero_add] at h2
    have h5 : Tendsto (Fi X s) (𝓝[H] (x : ℂ)) (𝓝[H] (u : ℂ)) := tendsto_nhdsWithin_iff.2 ⟨by
      rw [← hue]; exact Fi_lim hv s x, by
      filter_upwards [self_mem_nhdsWithin] with y hy using ((Fi_conf hv s).2.mapsTo hy).1⟩
    have h6 := (h2.comp h5).add ((al_free hv hx).const_mul p.σ)
    rw [mul_zero, add_zero] at h6
    refine h6.congr fun y => ?_
    simp only [Function.comp_apply, sub_add_cancel]
  refine force_eq hv hmid.1 hmid.2 hp' (fun v hv' => hh v (ext_reg hR ht hv')) (fun f r hf => hgr f r hf) fun x h1 h2 h3 => ?_
  have hal : ∀ c : ℝ, Tendsto (fun y => lmean l p φ J (Fi X s y) - p.σ * Λ (y, y)) (𝓝[H] (x : ℂ)) (𝓝 c) →
      Tendsto (fun y => lmean l p φ J (Fi X s y) + p.σ * al X s y) (𝓝[H] (x : ℂ)) (𝓝 c) := fun c h => by
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [al_sec hv hΛ hy]; ring
  unfold bankValue
  rcases lt_or_gt_of_ne h1 with c1 | c1
  · rw [ite_eq_left c1]
    have := hfr .left x (by simp only [Side.sign]; linarith)
    rwa [ite_eq_left (by simp [Side.sign])] at this
  rw [ite_eq_right c1.not_gt]
  rcases lt_or_gt_of_ne h2 with c2 | c2
  · rw [ite_eq_left c2]
    exact hal _ (mean_left hc hW hs0 hS hsH hΛ hp' hO hD ⟨c1, c2⟩)
  rw [ite_eq_right c2.not_gt]
  rcases lt_or_gt_of_ne h3 with c3 | c3
  · rw [ite_eq_left c3]
    exact hal _ (mean_right hc hW hs0 hS hsH hΛ hp' hO hD ⟨c2, c3⟩)
  · rw [ite_eq_right c3.not_gt]
    have := hfr .right x (by simp only [Side.sign]; linarith)
    rwa [ite_eq_right (by simp [Side.sign])] at this

end IGBlueprint.Lib.N29_8Fib
