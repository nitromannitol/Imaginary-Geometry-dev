import IGBlueprint.Lib.N27_1FinPair
import IGBlueprint.Lib.N4_3

/-!
# Node 27.1: the corridor from the tip to the wall

`corridor_fits`, `corridor_matched`: the physical corridor satisfies the hypotheses of the corridor
comparison. `corridor_comp`: the field read along it is comparable with the chordal field of `w0`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint LQGMetric IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N24_3Fin IGBlueprint.Lib.N2_2Integrand

theorem points_win_Rg (s r : ℝ) : points (win (Rg s r)) = Rg s r := (isOpen_Rg s r).interior_eq

theorem period_eq {k : ℝ} (hk : 0 < k) : period k = (4 - k) * lam k := by
  have h1 := N4_3.period_div_lam hk
  have h2 : lam k ≠ 0 := by
    unfold lam InteractingSLE.sleLambda
    exact (div_pos Real.pi_pos (Real.sqrt_pos.2 hk)).ne'
  rwa [div_eq_iff h2] at h1

/-- The corridor. -/
def corW (K : Set ℂ) (o : Opening) (G : ℂ → ℂ) (s r : ℝ) (a : ℂ → ℝ) : Corridor :=
  ⟨hWin, win (Rg s r), 0, s, fun u => phys K o (G u), a⟩

section Fits

variable {K : Set ℂ} {o : Opening} {s : ℝ} {G k₀ Q : ℂ → ℂ} {δ : ℝ} (C : Corr K o s G k₀ Q δ)
  {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ} (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃) (hs : s = 1 ∨ s = -1) {r : ℝ} (hr : 0 < r)
include hs hr

theorem contacts_nhds (K : Set ℂ) (o : Opening) (G : ℂ → ℂ) (a : ℂ → ℝ) :
    (corW K o G s r a).contacts ∈ 𝓝 (0 : ℝ) ∧ (corW K o G s r a).contacts ∈ 𝓝 s := by
  have hm : 0 < min r 1 := lt_min hr one_pos
  have key : ∀ c : ℝ, H ∩ ball (c : ℂ) (min r 1) ⊆ Rg s r → (corW K o G s r a).contacts ∈ 𝓝 c := fun c hc => by
    filter_upwards [Ioo_mem_nhds (show c - min r 1 < c by linarith) (show c < c + min r 1 by linarith)] with x hx
    show (x : ℂ) ∈ closure (points (win (Rg s r)))
    rw [points_win_Rg]
    have hxb : (x : ℂ) ∈ ball (c : ℂ) (min r 1) := by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    refine closure_mono hc ?_
    have h1 : (x : ℂ) ∈ closure H := by
      rw [show closure (H : Set ℂ) = {z | 0 ≤ z.im} from Complex.closure_setOfPred_lt_im 0]
      simp
    rw [inter_comm]
    exact isOpen_ball.inter_closure ⟨hxb, h1⟩
  exact ⟨key 0 halfdisc_Rg.1, key s halfdisc_Rg.2⟩

theorem contacts_cases {a : ℂ → ℝ} {x : ℝ} (hx : x ∈ (corW K o G s r a).contacts) : |x| ≤ r ∨ |x - s| ≤ r :=
  closure_Rg_real hs hr (by
    have : (x : ℂ) ∈ closure (points (win (Rg s r))) := hx
    rwa [points_win_Rg] at this)

include C L

theorem corridor_fits {U : Window} (hUp : points U = {z | -1 < z.im}) (hadm : ZBAdmissible U)
    (hrδ : r < δ) {A : Window} (hA : points A = points U \ K) :
    (corW K o G s r (aC K ℓ₁ ℓ₂ ℓ₃)).fits A := by
  have hAU : A ≤ U := by
    show points A ⊆ points U
    rw [hA]; exact sdiff_subset
  have h1 := centre_mem hs hr
  have hHr : IsRegion H := ⟨isOpen_H, ⟨⟨_, h1.1.1⟩, convex_H.isPreconnected⟩⟩
  refine ⟨⟨?_, InteractingSLE.GFF.zbAdmissible_mono hAU hadm⟩, hHr, subset_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    C.phys_diff, C.phys_inj, ?_, C.aC_lift L, fun x hx => ?_⟩
  · rw [hA]; exact ⟨_, C.phys_maps hUp h1.1.1⟩
  · show IsRegion (points (win (Rg s r)))
    rw [points_win_Rg]; exact ⟨isOpen_Rg s r, connected_Rg hs hr⟩
  · show IsCompact (closure (points (win (Rg s r))))
    rw [points_win_Rg]; exact (isBounded_Rg hs).isCompact_closure
  · exact inter_subset_right
  · show points (win (Rg s r)) ⊆ H
    rw [points_win_Rg]; exact Rg_sub
  · show (0 : ℝ) ≠ s
    rcases hs with rfl | rfl <;> norm_num
  · exact mem_interior_iff_mem_nhds.2 (contacts_nhds hs hr K o G _).1
  · exact mem_interior_iff_mem_nhds.2 (contacts_nhds hs hr K o G _).2
  · show MapsTo (fun u => phys K o (G u)) H (points A)
    rw [hA]; exact C.phys_maps hUp
  · refine ⟨δ - r, by linarith, inter_subset_right, fun t ht M hM hMc => ?_⟩
    rw [hA] at hM
    refine C.leaves hUp ?_ hM hMc
    rcases contacts_cases hs hr hx with h | h
    · exact Or.inl ⟨by linarith [ht.1, (abs_le.1 h).1], by linarith [ht.2, (abs_le.1 h).2]⟩
    · exact Or.inr ⟨by linarith [ht.1, (abs_le.1 h).1], by linarith [ht.2, (abs_le.1 h).2]⟩

end Fits

/-- **The comparison of the physical field along the corridor with the chordal field.** -/
theorem corridor_comp {k : ℝ} (hk : flowing k) {e : PlaneRay} {T τ : ℝ} (hg : e.geometricTo T) (hτ : τ ≤ T)
    {U : Window} (hUp : points U = {z | -1 < z.im}) (hadm : ZBAdmissible U) (d : Side)
    {p : Seed} (hp : Flat p) (hpk : p.q = k) {o : Opening} {G k₀ Q : ℂ → ℂ} {δ : ℝ}
    (C : Corr (e.trace τ) o d.sign G k₀ Q δ) {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ} (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃)
    (ho : o.a.w = -e.U τ) (hX : e.X τ ∈ Ioo 0 (2 * π))
    (hn : ∀ x ∈ Ioo (d.sign - δ) (d.sign + δ),
      Tendsto (aC (e.trace τ) ℓ₁ ℓ₂ ℓ₃) (𝓝[H] (x : ℂ)) (𝓝 (d.sign * fullTurn)))
    {A : Window} (hA : points A = points U \ e.trace τ) {g : ℂ → ℝ} (hgh : Harmonic (points A) g)
    (hg0 : ∀ x ∈ Ioo (-δ) δ, Tendsto (fun u => g (phys (e.trace τ) o (G u)) -
        e.extMean p τ (phys (e.trace τ) o (G u))) (𝓝[H] (x : ℂ)) (𝓝 0))
    (hg1 : ∀ x ∈ Ioo (d.sign - δ) (d.sign + δ), Tendsto (fun u => g (phys (e.trace τ) o (G u)) -
        d.sign * lam k) (𝓝[H] (x : ℂ)) (𝓝 0)) :
    ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ →
      Equivalent ((gffLaw A g).map (coordField (win (Rg d.sign r)) (fun u => phys (e.trace τ) o (G u))
          (aC (e.trace τ) ℓ₁ ℓ₂ ℓ₃) (chi k)))
        (((w0 d k).field k).map (restrictField (win (Rg d.sign r)))) := by
  have hs := sign_cases d
  obtain ⟨ε, hε, hεδ, htip⟩ := C.tip_lim hg hτ L hp ho hX
  have hδ := C.chart.pos
  set r₀ := min (ε / 2) (1 / 8) with hr₀
  have hr₀0 : 0 < r₀ := lt_min (by linarith) (by norm_num)
  refine ⟨r₀, hr₀0, fun r hr hrr => ?_⟩
  have hrε : r < ε / 2 := hrr.trans_le (min_le_left _ _)
  have hr8 : r < 1 / 8 := hrr.trans_le (min_le_right _ _)
  have hfit := corridor_fits C L hs hr hUp hadm (by linarith) hA
  refine N25_6Fin.corridors k hk (corW (e.trace τ) o G d.sign r (aC (e.trace τ) ℓ₁ ℓ₂ ℓ₃)) A (w0 d k) g
    hfit (w0_ready d k).1 hgh fun x hx => ?_
  refine ⟨r₀, hr₀0, fun t ht => ?_⟩
  have ht1 : r₀ ≤ ε / 2 := min_le_left _ _
  have ht2 : r₀ ≤ 1 / 8 := min_le_right _ _
  rcases contacts_cases hs hr hx with h | h
  · have h' := abs_le.1 h
    have t1 : t ∈ Ioo (-ε) ε := ⟨by linarith [ht.1, h'.1], by linarith [ht.2, h'.2]⟩
    have a1 := hg0 t ⟨by linarith [t1.1], by linarith [t1.2]⟩
    have a2 := htip t t1
    have a3 := (w0_clear d k).mean_tip k t ⟨by linarith [ht.1, h'.1], by linarith [ht.2, h'.2]⟩
    have a4 := (a1.add a2).add a3
    simp only [add_zero] at a4
    refine a4.congr fun u => ?_
    show _ = g (phys (e.trace τ) o (G u)) - chi k * aC (e.trace τ) ℓ₁ ℓ₂ ℓ₃ u - (w0 d k).mean k u
    rw [hpk, show p.σ = chi k from by rw [← hpk]; rfl]
    have : lam k - 2 * lam k / π * u.arg = π / √k - 2 / √k * u.arg := by
      unfold lam InteractingSLE.sleLambda
      have := Real.pi_pos.ne'
      field_simp
    rw [this]; ring
  · have h' := abs_le.1 h
    have t1 : t ∈ Ioo (d.sign - δ) (d.sign + δ) := ⟨by linarith [ht.1, h'.1], by linarith [ht.2, h'.2]⟩
    have a1 := hg1 t t1
    have a2 := (hn t t1).const_mul (chi k)
    obtain ⟨b1, b2⟩ := w0_target d k (x := t) (by
      rw [abs_lt]; exact ⟨by linarith [ht.1, h'.1], by linarith [ht.2, h'.2]⟩)
    have a3 := (mean_ext (w0 d k) k).2.2 t b2
    rw [show InteractingSLE.forceBoundaryData k (w0 d k).ρL (w0 d k).ρR (w0 d k).xL (w0 d k).xR t =
      (w0 d k).heights k t from rfl, b1] at a3
    have a4 := ((a1.sub a2).sub a3).add_const (d.sign * lam k)
    have e0 : 0 - chi k * (d.sign * fullTurn) - d.sign * (lam k * (k - 3)) + d.sign * lam k = 0 := by
      have h1 := period_eq hk.1
      unfold period at h1
      unfold fullTurn
      linear_combination (-d.sign) * h1
    rw [e0] at a4
    refine a4.congr fun u => ?_
    show _ = g (phys (e.trace τ) o (G u)) - chi k * aC (e.trace τ) ℓ₁ ℓ₂ ℓ₃ u - (w0 d k).mean k u
    ring

end IGBlueprint.Lib.N27_1Fin
