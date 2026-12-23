import IGBlueprint.Lib.N46_1NoiDefs
import IGBlueprint.Lib.N46_1NoiGrm
import IGBlueprint.Lib.N62_8FinBkRead
import IGBlueprint.Lib.N59_2FinBV
import IGBlueprint.Lib.N25_6FinRed
import IGBlueprint.Lib.N21_2PullRestrict

/-!
# Node 46.1, `arc_noise`: a boundary value passes through a real holomorphic map

`exists_germ_at`: a holomorphic injective map near a real point, real on the reals, with the upper side sent to the upper half-plane, has near this
point a germ in the sense of 59.2, on a small disk whose centre is a little to the left of the point.
`bv_through`: so the boundary value zero of a half-plane field gives the boundary value zero of the pulled back field near this point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N46_1Noise

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_2Fin (Germ RH points_half)

/-- A germ moved by real translations. -/
theorem germ_move {G Ψ : ℂ → ℂ} {p q r ρ : ℝ} (g : Germ G Ψ p q r ρ) (a c : ℝ) :
    Germ (fun z => G (z - a) + c) (fun w => Ψ (w - c) + a) (p + a) (q + c) r ρ := by
  have hz : ∀ {z : ℂ} {t b s : ℝ}, z ∈ ball ((t + b : ℝ) : ℂ) s → z - b ∈ ball (t : ℂ) s := fun {z t b s} h => by
    rw [mem_ball, dist_eq_norm] at h ⊢
    rwa [show z - b - t = z - ((t + b : ℝ) : ℂ) by push_cast; ring]
  have hr : ∀ x b : ℝ, (x : ℂ) - b = ((x - b : ℝ) : ℂ) := fun x b => by push_cast; rfl
  have hD : ∀ z, deriv (fun z => G (z - a) + c) z = deriv G (z - a) := fun z => by
    rw [deriv_add_const]; exact deriv_comp_sub_const _ _ _
  refine ⟨⟨?_, fun x hx => ?_⟩, ⟨?_, fun x hx => ?_⟩, fun z h w h' e => ?_, ?_, fun z h => ?_, fun z h => ?_, fun z h => ?_⟩
  · exact (g.rhG.diff.comp (by fun_prop) fun z h => hz h).add_const _
  · have := g.rhG.real (x - a) (hr x a ▸ hz hx)
    show (G ((x : ℂ) - a) + c).im = 0
    rw [hr, Complex.add_im, this]; simp
  · exact (g.rhΨ.diff.comp (by fun_prop) fun z h => hz h).add_const _
  · have := g.rhΨ.real (x - c) (hr x c ▸ hz hx)
    show (Ψ ((x : ℂ) - c) + a).im = 0
    rw [hr, Complex.add_im, this]; simp
  · exact sub_left_injective (g.injΨ (hz h) (hz h') (add_left_injective _ e))
  · show G (((p + a : ℝ) : ℂ) - a) + c = _
    rw [show ((p + a : ℝ) : ℂ) - a = p by push_cast; ring, g.val]; push_cast; rfl
  · rw [hD]; exact g.re _ (hz h)
  · have := g.maps (hz h)
    rw [mem_ball, dist_eq_norm] at this ⊢
    rwa [show G (z - a) + c - ((q + c : ℝ) : ℂ) = G (z - a) - q by push_cast; ring]
  · show Ψ (G (z - a) + c - c) + a = z
    rw [add_sub_cancel_right, g.left _ (hz h), sub_add_cancel]

/-- **The germ near a real point.** -/
theorem exists_germ_at {B : ℂ → ℂ} {x s : ℝ} (hs : 0 < s) (hd : DifferentiableOn ℂ B (ball (x : ℂ) s)) (hi : InjOn B (ball (x : ℂ) s))
    (hre : ∀ z ∈ ball (x : ℂ) s, z.im = 0 → (B z).im = 0) (hup : ∀ z ∈ ball (x : ℂ) s, 0 < z.im → 0 < (B z).im) :
    ∃ G Ψ : ℂ → ℂ, ∃ p q r ρ ρ' : ℝ, x ∈ Ioo p (p + r) ∧ ball (p : ℂ) r ⊆ ball (x : ℂ) s ∧ Germ G Ψ p q r ρ ∧ ρ' < ρ ∧
      MapsTo G (ball (p : ℂ) r) (ball (q : ℂ) ρ') ∧ ∀ z ∈ ball (p : ℂ) r, 0 ≤ z.im → G z = B z := by
  have h00 : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
  have hxs : ∀ z ∈ ball (0 : ℂ) s, z + x ∈ ball (x : ℂ) s := fun z hz => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right]; exact mem_ball_zero_iff.1 hz
  have hBx : B x = (((B x).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hre x (mem_ball_self hs) (Complex.ofReal_im x)])
  set c := (B x).re with hc
  let Φ : ℂ → ℂ := fun z => B (z + x) - c
  have hΦd : DifferentiableOn ℂ Φ (ball 0 s) := (hd.comp (by fun_prop) hxs).sub_const _
  have hhs : halfDisk s ⊆ ball 0 s := inter_subset_right
  have him : ∀ z, (Φ z).im = (B (z + x)).im := fun z => by simp [Φ]
  obtain ⟨G₀, δ, hδs, hG, hGe⟩ := real_germ (Φ := Φ) hs (hΦd.continuousOn.mono inter_subset_left) (hΦd.mono hhs)
    (fun z hz w hw e => add_right_cancel (hi (hxs z (hhs hz)) (hxs w (hhs hw)) (sub_left_injective e)))
    (fun z hz => by show 0 < (Φ z).im; rw [him]; exact hup _ (hxs z (hhs hz)) (by simpa using (show 0 < z.im from hz.1)))
    (fun z hz h => by rw [him]; exact hre _ (hxs z hz) (by simpa using h)) (by show B (0 + x) - c = 0; rw [zero_add, hBx, sub_self])
  have hδ := hG.pos
  -- a smaller disk with positive derivative
  have hdc : ContinuousAt (deriv G₀) 0 := ((hG.diff.deriv isOpen_ball).continuousOn).continuousAt (ball_mem_nhds _ hδ)
  have hd0 : 0 < (deriv G₀ 0).re := by have := (hG.real 0 (by simpa using hδ)).2.2; rwa [h00] at this
  obtain ⟨η₀, hη₀, hη₀d⟩ := Metric.eventually_nhds_iff_ball.1 ((Complex.continuous_re.continuousAt.comp hdc).eventually (Ioi_mem_nhds hd0))
  have hs1 : ball (0 : ℂ) (min δ η₀) ⊆ ball 0 δ := ball_subset_ball (min_le_left _ _)
  obtain ⟨Ψ₀, r, ρ, hr, hrδ, g⟩ := N59_2Fin.exists_germ (G := G₀) (p := 0) (lt_min hδ hη₀)
    ⟨by rw [h00]; exact hG.diff.mono hs1, fun y hy => (hG.real y (by
      have := hs1 (by rwa [h00] at hy); rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at this)).1⟩
    (by rw [h00]; exact fun z hz => hG.low z (hs1 hz)) (by rw [h00]; exact fun z hz => hη₀d z (ball_subset_ball (min_le_right _ _) hz))
  have hG0 : (G₀ ((0 : ℝ) : ℂ)).re = 0 := by rw [h00, hG.zero]; rfl
  rw [hG0] at g
  have hρ : 0 < ρ := dist_nonneg.trans_lt (mem_ball.1 (g.maps (mem_ball_self hr)))
  -- the centre a little to the left
  have hc0 : ContinuousAt G₀ 0 := hG.diff.continuousOn.continuousAt (ball_mem_nhds _ hδ)
  obtain ⟨η₁, hη₁, hη₁m⟩ := Metric.continuousAt_iff.1 hc0 (ρ / 8) (by positivity)
  set η := min η₁ r with hηd
  have hη : 0 < η := lt_min hη₁ hr
  have hball : ∀ z ∈ ball (0 : ℂ) η, G₀ z ∈ ball ((0 : ℝ) : ℂ) (ρ / 8) := fun z hz => by
    have := hη₁m ((mem_ball.1 hz).trans_le (min_le_left _ _)); rwa [hG.zero, ← h00] at this
  have hab : |(-(η / 4))| < η / 2 := by rw [abs_neg, abs_of_pos (by linarith)]; linarith
  obtain ⟨g', hq⟩ := N62_8Fin.recentre g (min_le_right _ _) hball hab (by linarith)
  have hsb : ball ((-(η / 4) : ℝ) : ℂ) (η / 2) ⊆ ball (0 : ℂ) η := by
    refine ball_subset_ball' ?_
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith
  set q₀ := (G₀ ((-(η / 4) : ℝ) : ℂ)).re with hq₀
  have hηδ : η ≤ δ := (min_le_right _ _).trans (hrδ.trans (min_le_left _ _))
  have hback : ∀ z ∈ ball (((-(η / 4) + x : ℝ)) : ℂ) (η / 2), z - x ∈ ball ((-(η / 4) : ℝ) : ℂ) (η / 2) := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz ⊢
    rwa [show z - x - ((-(η / 4) : ℝ) : ℂ) = z - ((-(η / 4) + x : ℝ) : ℂ) by push_cast; ring]
  refine ⟨_, _, -(η / 4) + x, q₀ + c, η / 2, 3 * (ρ / 8), ρ / 4, ⟨by linarith, by linarith⟩, fun z hz => ?_, germ_move g' x c, by linarith, fun z hz => ?_,
    fun z hz h0 => ?_⟩
  · have h1 := hsb (hback z hz)
    rw [mem_ball_zero_iff] at h1
    rw [mem_ball, dist_eq_norm]
    linarith
  · have h1 := hball _ (hsb (hback z hz))
    have h2 : dist (((0 : ℝ)) : ℂ) (q₀ : ℂ) < ρ / 8 := by
      rw [dist_comm, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]; exact hq
    show G₀ (z - x) + c ∈ _
    rw [mem_ball, show dist (G₀ (z - x) + c) ((q₀ + c : ℝ) : ℂ) = dist (G₀ (z - x)) q₀ by
      rw [dist_eq_norm, dist_eq_norm]; congr 1; push_cast; ring]
    linarith [dist_triangle (G₀ (z - x)) ((0 : ℝ) : ℂ) (q₀ : ℂ), mem_ball.1 h1]
  · have h1 := hGe (z - x) (ball_subset_ball hηδ (hsb (hback z hz))) (by simpa using h0)
    show G₀ (z - x) + c = B z
    rw [h1]
    show B (z - x + x) - c + c = B z
    rw [sub_add_cancel, sub_add_cancel]

/-- **The boundary value zero passes through a real holomorphic map.** -/
theorem bv_through {B : ℂ → ℂ} {x s : ℝ} (hs : 0 < s) (hd : DifferentiableOn ℂ B (ball (x : ℂ) s)) (hi : InjOn B (ball (x : ℂ) s))
    (hre : ∀ z ∈ ball (x : ℂ) s, z.im = 0 → (B z).im = 0) (hup : ∀ z ∈ ball (x : ℂ) s, 0 < z.im → 0 < (B z).im)
    {g : HField} (hg : boundaryValue g univ 0) :
    ∃ p r : ℝ, x ∈ Ioo p (p + r) ∧ ball (p : ℂ) r ⊆ ball (x : ℂ) s ∧
      boundaryValue (pullAdd (win (ball (p : ℂ) r ∩ H)) B (fun _ => 0) g) (Ioo p (p + r)) 0 := by
  obtain ⟨G, Ψ, p, q, r, ρ, ρ', hx, hsub, hG, hρ, hm, he⟩ := exists_germ_at hs hd hi hre hup
  refine ⟨p, r, hx, hsub, ?_⟩
  set U := win (ball (p : ℂ) r ∩ H)
  set V := win (ball (q : ℂ) ρ' ∩ H)
  have hU : points U = ball (p : ℂ) r ∩ H := points_half p r
  have hV : points V = ball (q : ℂ) ρ' ∩ H := points_half q ρ'
  have hVH : V ≤ hWin := fun z hz => by
    have : z ∈ points V := hz
    rw [hV] at this; exact this.2
  have b1 : boundaryValue (restrictField V g) {y | Side.right.sign * (y - q) ∈ Ioo 0 ρ'} 0 :=
    N62_8Fin.bv_restrict hVH hV hg (subset_univ _) fun y hy => by
      have h1 : Side.right.sign * (y - q) ∈ Ioo 0 ρ' := hy
      simp only [Side.sign, one_mul] at h1
      constructor <;> linarith [h1.1, h1.2]
  have b2 := N59_2Fin.bv_transport hG le_rfl hρ hm hU hV (β := fun _ => 0) (β₀ := 0) continuousOn_const (fun _ _ => rfl) b1
  have hUs : points U ⊆ ball (x : ℂ) s := hU ▸ inter_subset_left.trans hsub
  have hGB : EqOn G B (points U) := fun z hz => by rw [hU] at hz; exact he z hz.1 (le_of_lt hz.2)
  have hmV : MapsTo B (points U) (points V) := fun z hz => by
    rw [← hGB hz, hV]
    refine ⟨hm (hU ▸ hz).1, ?_⟩
    show 0 < (G z).im
    rw [hGB hz]; exact hup z (hUs hz) (hU ▸ hz).2
  have b3 : pullAdd U G (fun _ => 0) (restrictField V g) = pullAdd U B (fun _ => 0) g := by
    rw [N14_1.pullAdd_congrOn (U := V) (V := U) (b := fun _ => 0) hGB (fun _ _ => rfl) _]
    exact N25_6Fin.pullAdd_restr (hd.mono hUs) (hi.mono hUs) hmV hVH continuousOn_const g
  rw [b3, add_zero] at b2
  refine N62_8Fin.bv_mono b2 fun y hy => ?_
  show Side.right.sign * (y - p) ∈ Ioo 0 r
  simp only [Side.sign, one_mul]; constructor <;> linarith [hy.1, hy.2]

end IGBlueprint.Lib.N46_1Noise
