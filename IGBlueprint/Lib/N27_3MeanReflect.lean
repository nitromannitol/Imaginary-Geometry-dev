import IGBlueprint.Lib.N25_6LaunchReflection
import IGBlueprint.Lib.N27_3CapWitness

/-!
Reflection of a flank map through the unit circle: injectivity up to the real segment and the
real argument lifts there.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib

theorem neBot_nhdsWithin_H (t : ℝ) : (𝓝[IGBlueprint.H] (t : ℂ)).NeBot := by
  have h : Tendsto (fun y : ℝ => (t : ℂ) + y * I) (𝓝[>] 0) (𝓝[IGBlueprint.H] (t : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h0 : Tendsto (fun y : ℝ => (t : ℂ) + y * I) (𝓝 0) (𝓝 ((t : ℂ) + (0 : ℝ) * I)) :=
        (by fun_prop : Continuous fun y : ℝ => (t : ℂ) + y * I).tendsto 0
      simpa using h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      show 0 < ((t : ℂ) + y * I).im
      simpa using hy
  exact h.neBot

theorem neBot_nhdsWithin_H_ball {ρ t : ℝ} (ht : |t| < ρ) :
    (𝓝[IGBlueprint.H ∩ ball 0 ρ] (t : ℂ)).NeBot := by
  have h : (ball (0 : ℂ) ρ) ∈ 𝓝 (t : ℂ) :=
    isOpen_ball.mem_nhds (by simpa [Complex.norm_real] using ht)
  rw [nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds h)]
  exact neBot_nhdsWithin_H t

theorem convex_H_ball (ρ : ℝ) : Convex ℝ (IGBlueprint.H ∩ ball (0 : ℂ) ρ) :=
  (convex_halfSpace_im_gt (0 : ℝ)).inter (convex_ball 0 ρ)

theorem cis_eq_cis {a b : ℝ} : cis a = cis b ↔ ∃ n : ℤ, a = b + n * (2 * π) := by
  unfold cis
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun n => ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := congrArg Complex.im h
    simpa using h1
  · rw [h]; push_cast; ring

theorem norm_cis' (a : ℝ) : ‖cis a‖ = 1 := Complex.norm_exp_ofReal_mul_I a

theorem exp_eq_norm_mul_cis (u : ℂ) : Complex.exp u = (Real.exp u.re : ℂ) * cis u.im := by
  unfold cis
  rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]

/-- The reflected map: holomorphic on the disc, symmetric through the unit circle, with real
positive angular derivative on the diameter. -/
theorem flank_reflect {g : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hd : DifferentiableOn ℂ g IGBlueprint.H) (hi : InjOn g IGBlueprint.H)
    (hm : MapsTo g IGBlueprint.H (ball 0 1)) (h0 : ∀ z ∈ IGBlueprint.H, g z ≠ 0)
    (hlim : ∀ t : ℝ, |t| < ρ → Tendsto (fun z => ‖g z‖) (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 1)) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 ρ) ∧ EqOn G g (ball 0 ρ ∩ IGBlueprint.H) ∧
      (∀ z ∈ ball (0 : ℂ) ρ, conj (G (conj z)) * G z = 1) ∧
      (∀ t : ℝ, |t| < ρ → ∃ d : ℝ, 0 < d ∧ deriv G (t : ℂ) = (d : ℂ) * I * G t) := by
  have step : ∀ t : ℝ, |t| < ρ → ∃ G1 : ℂ → ℂ,
      DifferentiableOn ℂ G1 (ball 0 (ρ - |t|)) ∧
      EqOn G1 (fun z => g (z + t)) (ball 0 (ρ - |t|) ∩ IGBlueprint.H) ∧
      (∀ z ∈ ball (0 : ℂ) (ρ - |t|), z.im = 0 → ‖G1 z‖ = 1) ∧
      ∃ d : ℝ, 0 < d ∧ deriv G1 0 = (d : ℂ) * I * G1 0 := by
    intro t ht
    have hsh : ∀ z ∈ IGBlueprint.H, z + (t : ℂ) ∈ IGBlueprint.H := by
      intro z hz
      show 0 < (z + (t : ℂ)).im
      rw [Complex.add_im, Complex.ofReal_im, add_zero]
      exact hz
    refine IGBlueprint.Lib.N25_6.round_launch_reflection (g := fun z => g (z + t))
      (r := ρ - |t|) (sub_pos.2 ht) ?_ ?_ ?_ ?_ ?_
    · intro z hz
      exact ((hd.differentiableAt (isOpen_halfPlane.mem_nhds (hsh z hz.2))).comp z
        (differentiableAt_id.add_const _)).differentiableWithinAt
    · intro a ha b hb hab
      exact add_right_cancel (hi (hsh a ha.2) (hsh b hb.2) hab)
    · intro z hz
      exact hm (hsh z hz.2)
    · intro z hz
      exact h0 _ (hsh z hz.2)
    · intro s hs
      have hs' : |s| < ρ - |t| := by simpa [Complex.norm_real] using hs
      have hst : |s + t| < ρ := lt_of_le_of_lt (abs_add_le s t) (by linarith)
      refine (hlim (s + t) hst).comp (f := fun z : ℂ => z + (t : ℂ)) ?_
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h1 : Tendsto (fun z : ℂ => z + (t : ℂ)) (𝓝 (s : ℂ)) (𝓝 ((s : ℂ) + t)) :=
          (continuous_id.add continuous_const).tendsto _
        rw [Complex.ofReal_add]
        exact h1.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw using hsh w hw
  obtain ⟨G, hGd, hGe, hGu, -⟩ := step 0 (by simpa using hρ)
  rw [abs_zero, sub_zero] at hGd hGe hGu
  have hEq : EqOn G g (ball 0 ρ ∩ IGBlueprint.H) := fun z hz => by
    simpa using hGe hz
  have hconjball : ∀ z ∈ ball (0 : ℂ) ρ, conj z ∈ ball (0 : ℂ) ρ := by
    intro z hz
    simpa using hz
  have hrefl : ∀ z ∈ ball (0 : ℂ) ρ, HasDerivAt (fun w => conj (G (conj w)))
      (conj (deriv G (conj z))) z := by
    intro z hz
    have h1 := (hGd.differentiableAt (isOpen_ball.mem_nhds (hconjball z hz))).hasDerivAt
    have h2 := h1.conj_conj
    rw [Complex.conj_conj] at h2
    exact h2
  have hK : ∀ z ∈ ball (0 : ℂ) ρ, conj (G (conj z)) * G z = 1 := by
    have hKd : DifferentiableOn ℂ (fun z => conj (G (conj z)) * G z) (ball 0 ρ) := by
      intro z hz
      exact ((hrefl z hz).differentiableAt.mul
        (hGd.differentiableAt (isOpen_ball.mem_nhds hz))).differentiableWithinAt
    have hfr : ∃ᶠ z in 𝓝[≠] (0 : ℂ), conj (G (conj z)) * G z = 1 := by
      have h1 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
        have := (Complex.continuous_ofReal.continuousWithinAt (s := {(0 : ℝ)}ᶜ)
          (x := 0)).tendsto_nhdsWithin (t := {(0 : ℂ)}ᶜ) (fun t ht => by simpa using ht)
        simpa using this
      refine h1.frequently (Eventually.frequently ?_)
      have h2 : ∀ᶠ t : ℝ in 𝓝 0, |t| < ρ := by
        have : Ioo (-ρ) ρ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.2 hρ) hρ
        filter_upwards [this] with t ht using abs_lt.2 ht
      filter_upwards [nhdsWithin_le_nhds h2] with t ht
      have hb : (t : ℂ) ∈ ball (0 : ℂ) ρ := by simpa [Complex.norm_real] using ht
      have h3 := hGu _ hb (Complex.ofReal_im t)
      rw [Complex.conj_ofReal, Complex.conj_mul', h3]
      simp
    have h := (hKd.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
      (analyticOnNhd_const (v := (1 : ℂ))) (convex_ball 0 ρ).isPreconnected
      (mem_ball_self hρ) hfr
    intro z hz
    exact h hz
  refine ⟨G, hGd, hEq, hK, fun t ht => ?_⟩
  obtain ⟨G1, h1d, h1e, -, d, hd0, hde⟩ := step t ht
  have hr : 0 < ρ - |t| := sub_pos.2 ht
  have hsub : ∀ z ∈ ball (0 : ℂ) (ρ - |t|), z + (t : ℂ) ∈ ball (0 : ℂ) ρ := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    have := norm_add_le z (t : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    linarith
  have hGt : DifferentiableOn ℂ (fun z => G (z + t)) (ball 0 (ρ - |t|)) := by
    intro z hz
    exact ((hGd.differentiableAt (isOpen_ball.mem_nhds (hsub z hz))).comp z
      (differentiableAt_id.add_const _)).differentiableWithinAt
  set z0 : ℂ := ((ρ - |t|) / 2 : ℝ) * I with hz0def
  have hz0H : z0 ∈ IGBlueprint.H := by
    show 0 < z0.im
    rw [hz0def]
    simpa using hr
  have hz0b : z0 ∈ ball (0 : ℂ) (ρ - |t|) := by
    rw [mem_ball_zero_iff, hz0def, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have hev : (fun z => G (z + t)) =ᶠ[𝓝 z0] G1 := by
    filter_upwards [isOpen_ball.mem_nhds hz0b, isOpen_halfPlane.mem_nhds hz0H] with z hzb hzH
    have hzt : z + (t : ℂ) ∈ IGBlueprint.H := by
      show 0 < (z + (t : ℂ)).im
      rw [Complex.add_im, Complex.ofReal_im, add_zero]
      exact hzH
    rw [hEq ⟨hsub z hzb, hzt⟩, h1e ⟨hzb, hzH⟩]
  have hall : EqOn (fun z => G (z + t)) G1 (ball 0 (ρ - |t|)) :=
    (hGt.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      (h1d.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected hz0b hev
  refine ⟨d, hd0, ?_⟩
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) (ρ - |t|) := mem_ball_self hr
  have hval : G (t : ℂ) = G1 0 := by simpa using hall h0b
  have hder : deriv (fun z => G (z + t)) 0 = deriv G1 0 :=
    (hall.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0b)).deriv_eq
  rw [deriv_comp_add_const, zero_add] at hder
  rw [hder, hval, hde]

/-- A holomorphic logarithm on a round disc with a prescribed value at the centre. -/
theorem exists_log_round {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball 0 r))
    (h0 : ∀ z ∈ ball (0 : ℂ) r, f z ≠ 0) (c : ℂ) (hc : Complex.exp c = f 0) :
    ∃ F : ℂ → ℂ, F 0 = c ∧ (∀ z ∈ ball (0 : ℂ) r, Complex.exp (F z) = f z) ∧
      ∀ z ∈ ball (0 : ℂ) r, HasDerivAt F (deriv f z / f z) z := by
  have hφ : DifferentiableOn ℂ (fun w => deriv f w / f w) (ball 0 r) :=
    (hf.deriv isOpen_ball).div hf h0
  obtain ⟨F, hF0, hF⟩ := hφ.isExactOn_ball.with_val_at 0 c
  refine ⟨F, hF0, fun z hz => ?_, hF⟩
  have hk : ∀ w ∈ ball (0 : ℂ) r, HasDerivAt (fun w => f w * Complex.exp (-F w)) 0 w := by
    intro w hw
    have h1 : HasDerivAt f (deriv f w) w :=
      (hf.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    refine (h1.mul ((hF w hw).neg.cexp)).congr_deriv ?_
    have := h0 w hw
    simp only [Pi.neg_apply]
    field_simp
    ring
  have hconst := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) r).isPreconnected
    (f := fun w => f w * Complex.exp (-F w))
    (fun w hw => (hk w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hk w hw).deriv) hz (mem_ball_self hr)
  rw [hF0, Complex.exp_neg c, ← hc, mul_inv_cancel₀ (Complex.exp_ne_zero _), Complex.exp_neg,
    mul_inv_eq_one₀ (Complex.exp_ne_zero _)] at hconst
  exact hconst.symm

/-- Two continuous real angles of the same unit vector with the same limit at one point of a
preconnected set agree. -/
theorem eqOn_of_cis {S : Set ℂ} (hS : IsPreconnected S) {f1 f2 : ℂ → ℝ}
    (h1 : ContinuousOn f1 S) (h2 : ContinuousOn f2 S) (h : ∀ z ∈ S, cis (f1 z) = cis (f2 z))
    {x : ℂ} [(𝓝[S] x).NeBot] {l : ℝ} (hl1 : Tendsto f1 (𝓝[S] x) (𝓝 l))
    (hl2 : Tendsto f2 (𝓝[S] x) (𝓝 l)) : EqOn f1 f2 S := by
  set m : ℂ → ℝ := fun z => (f1 z - f2 z) / (2 * π) with hmdef
  have h2π : (0 : ℝ) < 2 * π := Real.two_pi_pos
  have hm : ContinuousOn m S := (h1.sub h2).div_const _
  have hint : ∀ z ∈ S, ∃ n : ℤ, m z = n := by
    intro z hz
    obtain ⟨n, hn⟩ := cis_eq_cis.1 (h z hz)
    refine ⟨n, ?_⟩
    rw [hmdef]
    simp only []
    rw [hn, add_sub_cancel_left, mul_div_cancel_right₀ _ h2π.ne']
  have hconst : ∀ y ∈ S, ∀ z ∈ S, m y = m z := by
    have key : ∀ y ∈ S, ∀ z ∈ S, m y < m z → False := by
      intro y hy z hz hlt
      obtain ⟨a, ha⟩ := hint y hy
      obtain ⟨b, hb⟩ := hint z hz
      have hab : a + 1 ≤ b := by
        rw [ha, hb] at hlt
        exact Int.add_one_le_iff.2 (by exact_mod_cast hlt)
      have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
      have hmem : (a : ℝ) + 1 / 2 ∈ Icc (m y) (m z) :=
        ⟨by rw [ha]; linarith, by rw [hb]; linarith⟩
      obtain ⟨w, hw, hwv⟩ := hS.intermediate_value hy hz hm hmem
      obtain ⟨c, hc⟩ := hint w hw
      rw [hc] at hwv
      have h3 : (2 : ℤ) * c = 2 * a + 1 := by
        have : (2 : ℝ) * c = 2 * a + 1 := by linarith
        exact_mod_cast this
      omega
    intro y hy z hz
    rcases lt_trichotomy (m y) (m z) with h3 | h3 | h3
    · exact (key y hy z hz h3).elim
    · exact h3
    · exact (key z hz y hy h3).elim
  intro y hy
  have hlim0 : Tendsto m (𝓝[S] x) (𝓝 ((l - l) / (2 * π))) := (hl1.sub hl2).div_const _
  have hlimc : Tendsto m (𝓝[S] x) (𝓝 (m y)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz using hconst y hy z hz
  have h0 := tendsto_nhds_unique hlimc hlim0
  rw [sub_self, zero_div, hmdef] at h0
  simp only [] at h0
  rcases div_eq_zero_iff.1 h0 with h4 | h4
  · exact sub_eq_zero.1 h4
  · exact absurd h4 h2π.ne'

/-- The data of a flank after reflection: the map up to the diameter and its angle there. -/
theorem flank_data {g : ℂ → ℂ} {ρ α : ℝ} {δ θ : ℂ → ℝ} (hρ : 0 < ρ)
    (hd : DifferentiableOn ℂ g IGBlueprint.H) (hi : InjOn g IGBlueprint.H)
    (hm : MapsTo g IGBlueprint.H (ball 0 1)) (h0 : ∀ z ∈ IGBlueprint.H, g z ≠ 0)
    (hlim : ∀ t : ℝ, |t| < ρ → Tendsto (fun z => ‖g z‖) (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 1))
    (hg0 : Tendsto g (𝓝[IGBlueprint.H] 0) (𝓝 (cis α)))
    (hδc : ContinuousOn δ IGBlueprint.H) (hθc : ContinuousOn θ IGBlueprint.H)
    (hδ : ∀ w ∈ IGBlueprint.H, ArgOf (δ w) (g w))
    (hθ : ∀ w ∈ IGBlueprint.H, ArgOf (θ w) (deriv g w))
    (hδ0 : Tendsto δ (𝓝[IGBlueprint.H] 0) (𝓝 α))
    (hθ0 : Tendsto θ (𝓝[IGBlueprint.H] 0) (𝓝 (α + π / 2))) :
    ∃ G : ℂ → ℂ, ∃ Δ : ℝ → ℝ,
      DifferentiableOn ℂ G (ball 0 ρ) ∧ EqOn G g (ball 0 ρ ∩ IGBlueprint.H) ∧
      (∀ z ∈ ball (0 : ℂ) ρ, z.im < 0 → 1 < ‖G z‖) ∧
      InjOn G (ball 0 ρ ∩ {z | 0 ≤ z.im}) ∧
      (∀ t : ℝ, |t| < ρ → ∃ d : ℝ, 0 < d ∧ deriv G (t : ℂ) = (d : ℂ) * I * G t) ∧
      Δ 0 = α ∧ StrictMonoOn Δ (Ioo (-ρ) ρ) ∧ ContinuousOn Δ (Ioo (-ρ) ρ) ∧
      (∀ t : ℝ, |t| < ρ → G t = cis (Δ t)) ∧
      (∀ s ∈ Ioo (-ρ) ρ, ∀ t ∈ Ioo (-ρ) ρ, Δ t - Δ s < 2 * π) ∧
      (∀ t : ℝ, |t| < ρ → Tendsto (fun w => 2 * δ w - θ w) (𝓝[IGBlueprint.H] (t : ℂ))
        (𝓝 (Δ t - π / 2))) := by
  obtain ⟨G, hGd, hEq, hK, hder⟩ := flank_reflect hρ hd hi hm h0 hlim
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ
  have hrb : ∀ t : ℝ, |t| < ρ → (t : ℂ) ∈ ball (0 : ℂ) ρ := fun t ht => by
    simpa [Complex.norm_real] using ht
  have hGne : ∀ z ∈ ball (0 : ℂ) ρ, G z ≠ 0 := fun z hz =>
    right_ne_zero_of_mul_eq_one (hK z hz)
  have hnorm : ∀ t : ℝ, |t| < ρ → ‖G t‖ = 1 := by
    intro t ht
    have h1 := hK _ (hrb t ht)
    rw [Complex.conj_ofReal, Complex.conj_mul'] at h1
    have h2 : ‖G t‖ ^ 2 = 1 := by exact_mod_cast h1
    exact (sq_eq_one_iff.1 h2).resolve_right (by
      intro h3
      have := norm_nonneg (G t)
      linarith)
  have hup : ∀ z ∈ ball (0 : ℂ) ρ, z ∈ IGBlueprint.H → ‖G z‖ < 1 := by
    intro z hz hzH
    rw [hEq ⟨hz, hzH⟩]
    simpa using hm hzH
  have hlow : ∀ z ∈ ball (0 : ℂ) ρ, z.im < 0 → 1 < ‖G z‖ := by
    intro z hz hzim
    have hcb : conj z ∈ ball (0 : ℂ) ρ := by simpa using hz
    have hcH : conj z ∈ IGBlueprint.H := by
      show 0 < (conj z).im
      rw [Complex.conj_im]
      linarith
    have h1 := congrArg (‖·‖) (hK z hz)
    simp only [norm_mul, Complex.norm_conj, norm_one] at h1
    have h2 := hup _ hcb hcH
    by_contra h3
    have h4 := mul_le_mul_of_nonneg_left (not_lt.1 h3) (norm_nonneg (G (conj z)))
    linarith
  have hGat : ∀ z ∈ ball (0 : ℂ) ρ, DifferentiableAt ℂ G z := fun z hz =>
    hGd.differentiableAt (isOpen_ball.mem_nhds hz)
  have hderne : ∀ t : ℝ, |t| < ρ → deriv G (t : ℂ) ≠ 0 := by
    intro t ht
    obtain ⟨d, hd0, he⟩ := hder t ht
    rw [he]
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hd0.ne') Complex.I_ne_zero)
      (hGne _ (hrb t ht))
  have hinj : InjOn G (ball 0 ρ ∩ {z | 0 ≤ z.im}) := by
    have hiH : ∀ a ∈ ball (0 : ℂ) ρ, ∀ b ∈ ball (0 : ℂ) ρ, a ∈ IGBlueprint.H →
        b ∈ IGBlueprint.H → G a = G b → a = b := by
      intro a ha b hb haH hbH hab
      rw [hEq ⟨ha, haH⟩, hEq ⟨hb, hbH⟩] at hab
      exact hi haH hbH hab
    have hreal : ∀ z : ℂ, z ∈ ball (0 : ℂ) ρ → z.im = 0 →
        ∃ t : ℝ, |t| < ρ ∧ z = (t : ℂ) := by
      intro z hz hzim
      have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hzim])
      refine ⟨z.re, ?_, e⟩
      rw [mem_ball_zero_iff, e, Complex.norm_real] at hz
      simpa using hz
    rintro a ⟨ha, haim⟩ b ⟨hb, hbim⟩ hab
    rcases (show 0 ≤ a.im from haim).lt_or_eq with hap | haz
    · rcases (show 0 ≤ b.im from hbim).lt_or_eq with hbp | hbz
      · exact hiH a ha b hb hap hbp hab
      · obtain ⟨t, ht, rfl⟩ := hreal b hb hbz.symm
        have h1 := hup a ha hap
        rw [hab, hnorm t ht] at h1
        exact absurd h1 (lt_irrefl 1)
    · obtain ⟨s, hs, rfl⟩ := hreal a ha haz.symm
      rcases (show 0 ≤ b.im from hbim).lt_or_eq with hbp | hbz
      · have h1 := hup b hb hbp
        rw [← hab, hnorm s hs] at h1
        exact absurd h1 (lt_irrefl 1)
      · obtain ⟨t, ht, rfl⟩ := hreal b hb hbz.symm
        by_contra hne
        set ε : ℝ := min (‖(s : ℂ) - (t : ℂ)‖ / 2) (min (ρ - |s|) (ρ - |t|)) with hεdef
        have hεpos : 0 < ε :=
          lt_min (half_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)))
            (lt_min (sub_pos.2 hs) (sub_pos.2 ht))
        have hsubball : ∀ u : ℝ, ε ≤ ρ - |u| → ball (u : ℂ) ε ⊆ ball (0 : ℂ) ρ := by
          intro u hu
          refine ball_subset_ball' ?_
          rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
          linarith
        have hnhds : ∀ u : ℝ, |u| < ρ → G '' ball (u : ℂ) ε ∈ 𝓝 (G u) := by
          intro u hu
          have han : AnalyticAt ℂ G (u : ℂ) :=
            (hGd.analyticOnNhd isOpen_ball) _ (hrb u hu)
          rw [← han.hasStrictDerivAt.map_nhds_eq (hderne u hu)]
          exact image_mem_map (ball_mem_nhds _ hεpos)
        have hv : G (s : ℂ) ∈ closure (ball (0 : ℂ) 1) := by
          rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, hnorm s hs]
        have h2 := hnhds t ht
        rw [← hab] at h2
        obtain ⟨v, ⟨⟨z1, hz1, e1⟩, ⟨z2, hz2, e2⟩⟩, hv1⟩ :=
          mem_closure_iff_nhds.1 hv _ (inter_mem (hnhds s hs) h2)
        have hε1 : ε ≤ ρ - |s| := (min_le_right _ _).trans (min_le_left _ _)
        have hε2 : ε ≤ ρ - |t| := (min_le_right _ _).trans (min_le_right _ _)
        have hup' : ∀ u : ℝ, ε ≤ ρ - |u| → ∀ z ∈ ball (u : ℂ) ε, G z = v →
            z ∈ IGBlueprint.H := by
          intro u hu z hz hzv
          have hzb := hsubball u hu hz
          rw [mem_ball_zero_iff, ← hzv] at hv1
          rcases lt_trichotomy z.im 0 with h3 | h3 | h3
          · exact absurd (hlow z hzb h3) (not_lt.2 hv1.le)
          · obtain ⟨w, hw, rfl⟩ := hreal z hzb h3
            rw [hnorm w hw] at hv1
            exact absurd hv1 (lt_irrefl 1)
          · exact h3
        have h12 := hiH z1 (hsubball s hε1 hz1) z2 (hsubball t hε2 hz2)
          (hup' s hε1 z1 hz1 e1) (hup' t hε2 z2 hz2 e2) (e1.trans e2.symm)
        rw [mem_ball, dist_eq_norm] at hz1 hz2
        rw [← h12] at hz2
        have h5 : ‖(s : ℂ) - (t : ℂ)‖ ≤ ‖z1 - (s : ℂ)‖ + ‖z1 - (t : ℂ)‖ := by
          have h6 := norm_sub_le_norm_sub_add_norm_sub (s : ℂ) z1 (t : ℂ)
          rwa [norm_sub_rev (s : ℂ) z1] at h6
        have h7 : ε ≤ ‖(s : ℂ) - (t : ℂ)‖ / 2 := min_le_left _ _
        linarith
  -- the angle of the reflected map on the diameter
  obtain ⟨L, hL0, hLexp, hLd⟩ := exists_log_round hρ hGd hGne (α * I) (by
    have : (𝓝[IGBlueprint.H] (0 : ℂ)).NeBot := by simpa using neBot_nhdsWithin_H 0
    have h1 : Tendsto G (𝓝[IGBlueprint.H] 0) (𝓝 (G 0)) :=
      (hGat 0 h0b).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : G =ᶠ[𝓝[IGBlueprint.H] 0] g := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds h0b)] with w hw hwb
      exact hEq ⟨hwb, hw⟩
    have h3 := tendsto_nhds_unique h1 (hg0.congr' h2.symm)
    exact h3.symm)
  have hLc : ContinuousOn L (ball 0 ρ) := fun z hz => (hLd z hz).continuousAt.continuousWithinAt
  set Δ : ℝ → ℝ := fun t => (L t).im with hΔdef
  have hIoo : ∀ t ∈ Ioo (-ρ) ρ, |t| < ρ := fun t ht => abs_lt.2 ht
  have hΔd : ∀ t : ℝ, |t| < ρ → ∃ d : ℝ, 0 < d ∧ HasDerivAt Δ d t ∧ deriv G (t : ℂ) = (d : ℂ) * I * G t := by
    intro t ht
    obtain ⟨d, hd0, he⟩ := hder t ht
    refine ⟨d, hd0, ?_, he⟩
    have h1 := (hLd _ (hrb t ht)).comp_ofReal
    have h2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h1
    have h3 : deriv G (t : ℂ) / G t = d * I := by
      rw [he, mul_div_cancel_right₀ _ (hGne _ (hrb t ht))]
    rw [h3] at h2
    simpa [Function.comp_def] using h2
  have hΔc : ContinuousOn Δ (Ioo (-ρ) ρ) := by
    intro t ht
    obtain ⟨d, -, h, -⟩ := hΔd t (hIoo t ht)
    exact h.continuousAt.continuousWithinAt
  have hΔm : StrictMonoOn Δ (Ioo (-ρ) ρ) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) hΔc fun t ht => ?_
    rw [interior_Ioo] at ht
    obtain ⟨d, hd0, h, -⟩ := hΔd t (hIoo t ht)
    rw [h.deriv]
    exact hd0
  have hGcis : ∀ t : ℝ, |t| < ρ → G t = cis (Δ t) := by
    intro t ht
    have h1 := hLexp _ (hrb t ht)
    have h2 := congrArg (‖·‖) h1
    simp only [Complex.norm_exp] at h2
    rw [hnorm t ht, Real.exp_eq_one_iff] at h2
    rw [← h1, exp_eq_norm_mul_cis, h2, Real.exp_zero, Complex.ofReal_one, one_mul]
  have hΔ0 : Δ 0 = α := by
    rw [hΔdef]
    simp only [Complex.ofReal_zero, hL0]
    simp
  have hwind : ∀ s ∈ Ioo (-ρ) ρ, ∀ t ∈ Ioo (-ρ) ρ, Δ t - Δ s < 2 * π := by
    intro s hs t ht
    by_contra hcon
    rw [not_lt] at hcon
    have hπ := Real.two_pi_pos
    have hst : s < t := by
      by_contra h
      have := (hΔm.le_iff_le ht hs).2 (not_lt.1 h)
      linarith
    have hsub : Icc s t ⊆ Ioo (-ρ) ρ := fun u hu => ⟨hs.1.trans_le hu.1, hu.2.trans_lt ht.2⟩
    have hmem : Δ s + 2 * π ∈ Icc (Δ s) (Δ t) := ⟨by linarith, by linarith⟩
    obtain ⟨u, hu, huv⟩ := intermediate_value_Icc hst.le (hΔc.mono hsub) hmem
    have hu' := hIoo u (hsub hu)
    have hGu : G u = G s := by
      rw [hGcis u hu', hGcis s (hIoo s hs), huv]
      exact cis_eq_cis.2 ⟨1, by simp⟩
    have h1 := hinj ⟨hrb u hu', (Complex.ofReal_im u).ge⟩
      ⟨hrb s (hIoo s hs), (Complex.ofReal_im s).ge⟩ hGu
    have h2 : u = s := by exact_mod_cast h1
    rw [h2] at huv
    linarith
  -- the derivative angle
  have hL'ne : ∀ z ∈ ball (0 : ℂ) ρ, deriv G z ≠ 0 := by
    have hHne : ∀ z ∈ ball (0 : ℂ) ρ, z ∈ IGBlueprint.H → deriv G z ≠ 0 := by
      intro z hz hzH
      have hev : G =ᶠ[𝓝 z] g := by
        filter_upwards [isOpen_ball.mem_nhds hz, isOpen_halfPlane.mem_nhds hzH] with w h1 h2
        exact hEq ⟨h1, h2⟩
      rw [hev.deriv_eq]
      exact (hθ z hzH).1
    intro z hz
    rcases lt_trichotomy z.im 0 with h1 | h1 | h1
    · have hcb : conj z ∈ ball (0 : ℂ) ρ := by simpa using hz
      have hcH : conj z ∈ IGBlueprint.H := by
        show 0 < (conj z).im
        rw [Complex.conj_im]
        linarith
      have hr : HasDerivAt (fun w => conj (G (conj w))) (conj (deriv G (conj z))) z := by
        have h2 := (hGat _ hcb).hasDerivAt.conj_conj
        rw [Complex.conj_conj] at h2
        exact h2
      have hp := hr.mul (hGat z hz).hasDerivAt
      have hc : (fun w => conj (G (conj w)) * G w) =ᶠ[𝓝 z] fun _ => (1 : ℂ) := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hK w hw
      have h0' := (hp.congr_of_eventuallyEq hc.symm).unique (hasDerivAt_const z (1 : ℂ))
      intro hz0
      rw [hz0, mul_zero, add_zero] at h0'
      rcases mul_eq_zero.1 h0' with h3 | h3
      · exact hHne _ hcb hcH ((map_eq_zero _).1 h3)
      · exact hGne z hz h3
    · have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h1])
      have ht : |z.re| < ρ := by
        rw [mem_ball_zero_iff, e, Complex.norm_real] at hz
        simpa using hz
      rw [e]
      exact hderne _ ht
    · exact hHne z hz h1
  set h : ℂ → ℂ := fun z => deriv G z / (I * G z) with hhdef
  have hhd : DifferentiableOn ℂ h (ball 0 ρ) :=
    (hGd.deriv isOpen_ball).div (hGd.const_mul I)
      (fun z hz => mul_ne_zero Complex.I_ne_zero (hGne z hz))
  have hhne : ∀ z ∈ ball (0 : ℂ) ρ, h z ≠ 0 := fun z hz =>
    div_ne_zero (hL'ne z hz) (mul_ne_zero Complex.I_ne_zero (hGne z hz))
  have hhreal : ∀ t : ℝ, |t| < ρ → ∃ d : ℝ, 0 < d ∧ h t = (d : ℂ) := by
    intro t ht
    obtain ⟨d, hd0, he⟩ := hder t ht
    refine ⟨d, hd0, ?_⟩
    have := hGne _ (hrb t ht)
    rw [hhdef]
    simp only []
    rw [he, mul_assoc, mul_div_cancel_right₀ _ (mul_ne_zero Complex.I_ne_zero this)]
  obtain ⟨d0, hd0, hh0⟩ := hhreal 0 (by simpa using hρ)
  obtain ⟨M, hM0, hMexp, hMd⟩ := exists_log_round hρ hhd hhne (Real.log d0 : ℂ) (by
    rw [← Complex.ofReal_exp, Real.exp_log hd0]
    simpa using hh0.symm)
  have hMc : ContinuousOn M (ball 0 ρ) := fun z hz => (hMd z hz).continuousAt.continuousWithinAt
  have hMreal : ∀ t : ℝ, |t| < ρ → (M t).im = 0 := by
    set S : Set ℂ := Complex.ofReal '' Ioo (-ρ) ρ with hSdef
    have hSb : S ⊆ ball (0 : ℂ) ρ := by
      rintro _ ⟨t, ht, rfl⟩
      exact hrb t (hIoo t ht)
    have hS : IsPreconnected S :=
      isPreconnected_Ioo.image _ Complex.continuous_ofReal.continuousOn
    have h0S : (0 : ℂ) ∈ S := ⟨0, ⟨neg_lt_zero.2 hρ, hρ⟩, Complex.ofReal_zero⟩
    have : (𝓝[S] (0 : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (subset_closure h0S)
    have hMS : ContinuousOn (fun z => (M z).im) S :=
      Complex.continuous_im.comp_continuousOn (hMc.mono hSb)
    have key : EqOn (fun z => (M z).im) (fun _ => 0) S := by
      refine eqOn_of_cis hS hMS continuousOn_const ?_ (x := 0) (l := 0) ?_ tendsto_const_nhds
      · rintro _ ⟨t, ht, rfl⟩
        obtain ⟨d, hd1, he⟩ := hhreal t (hIoo t ht)
        have h1 := hMexp _ (hrb t (hIoo t ht))
        rw [he, exp_eq_norm_mul_cis] at h1
        have h2 := congrArg (‖·‖) h1
        simp only [norm_mul, norm_cis', mul_one, Complex.norm_real, Real.norm_eq_abs,
          Real.abs_exp, abs_of_pos hd1] at h2
        rw [h2] at h1
        have h3 : cis (M t).im = 1 :=
          mul_left_cancel₀ (a := (d : ℂ)) (by exact_mod_cast hd1.ne') (by rw [mul_one]; exact h1)
        rw [h3]
        simp [cis]
      · have h1 := (hMS 0 h0S).tendsto
        rw [hM0] at h1
        simpa using h1
    intro t ht
    exact key (mem_image_of_mem _ (abs_lt.1 ht))
  -- the two angles
  set T : Set ℂ := IGBlueprint.H ∩ ball 0 ρ with hTdef
  have hTc : IsPreconnected T := (convex_H_ball ρ).isPreconnected
  have hTn : ∀ t : ℝ, |t| < ρ → (𝓝[T] (t : ℂ)).NeBot := fun t ht => neBot_nhdsWithin_H_ball ht
  have hTeq : ∀ t : ℝ, |t| < ρ → 𝓝[T] (t : ℂ) = 𝓝[IGBlueprint.H] (t : ℂ) := fun t ht =>
    nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (hrb t ht)))
  have h00 : |(0 : ℝ)| < ρ := by simpa using hρ
  have : (𝓝[T] (0 : ℂ)).NeBot := by simpa using hTn 0 h00
  have hT0 : 𝓝[T] (0 : ℂ) = 𝓝[IGBlueprint.H] (0 : ℂ) := by simpa using hTeq 0 h00
  have hLlim : ∀ t : ℝ, |t| < ρ → Tendsto (fun z => (L z).im) (𝓝[T] (t : ℂ)) (𝓝 (Δ t)) := by
    intro t ht
    exact ((Complex.continuous_im.continuousAt.comp (hLd _ (hrb t ht)).continuousAt).tendsto
      ).mono_left nhdsWithin_le_nhds
  have hMlim : ∀ t : ℝ, |t| < ρ → Tendsto (fun z => (M z).im) (𝓝[T] (t : ℂ)) (𝓝 0) := by
    intro t ht
    have h1 := ((Complex.continuous_im.continuousAt.comp
      (hMd _ (hrb t ht)).continuousAt).tendsto).mono_left
        (nhdsWithin_le_nhds (s := T) (a := (t : ℂ)))
    rwa [Function.comp_apply, hMreal t ht] at h1
  have hLT : ContinuousOn (fun z => (L z).im) T :=
    Complex.continuous_im.comp_continuousOn (hLc.mono inter_subset_right)
  have hMT : ContinuousOn (fun z => (M z).im) T :=
    Complex.continuous_im.comp_continuousOn (hMc.mono inter_subset_right)
  have hδL : EqOn δ (fun z => (L z).im) T := by
    refine eqOn_of_cis hTc (hδc.mono inter_subset_left) hLT ?_ (x := 0) (l := α) ?_ ?_
    · intro z hz
      have h1 := (hδ z hz.1).2
      have h2 := hLexp z hz.2
      rw [hEq ⟨hz.2, hz.1⟩, exp_eq_norm_mul_cis] at h2
      have h3 := congrArg (‖·‖) h2
      simp only [norm_mul, norm_cis', mul_one, Complex.norm_real, Real.norm_eq_abs,
        Real.abs_exp] at h3
      rw [← h3] at h1
      exact (mul_left_cancel₀ (by exact_mod_cast (Real.exp_pos _).ne') (h2.trans h1)).symm
    · rw [hT0]
      exact hδ0
    · have h1 := hLlim 0 h00
      rw [Complex.ofReal_zero, hΔ0] at h1
      exact h1
  have hθL : EqOn θ (fun z => (M z).im + π / 2 + (L z).im) T := by
    refine eqOn_of_cis hTc (hθc.mono inter_subset_left) ((hMT.add continuousOn_const).add hLT) ?_
      (x := 0) (l := α + π / 2) ?_ ?_
    · intro z hz
      have h1 := (hθ z hz.1).2
      have hev : g =ᶠ[𝓝 z] G := by
        filter_upwards [isOpen_ball.mem_nhds hz.2, isOpen_halfPlane.mem_nhds hz.1] with w h2 h3
        exact (hEq ⟨h2, h3⟩).symm
      rw [hev.deriv_eq] at h1
      have h2 : deriv G z = Complex.exp (M z + (π / 2 : ℝ) * I + L z) := by
        have h3 : h z * (I * G z) = deriv G z :=
          div_mul_cancel₀ _ (mul_ne_zero Complex.I_ne_zero (hGne z hz.2))
        rw [Complex.exp_add, Complex.exp_add, hMexp z hz.2, hLexp z hz.2, ← h3]
        have h4 : Complex.exp (((π / 2 : ℝ) : ℂ) * I) = I := by
          push_cast
          exact Complex.exp_pi_div_two_mul_I
        rw [h4]
        ring
      rw [h2, exp_eq_norm_mul_cis] at h1
      rw [norm_mul, norm_cis', mul_one, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp] at h1
      have h5 := mul_left_cancel₀ (by exact_mod_cast (Real.exp_pos _).ne') h1
      rw [← h5]
      congr 1
      simp
    · rw [hT0]
      exact hθ0
    · have h1 := ((hMlim 0 h00).add_const (π / 2)).add (hLlim 0 h00)
      rw [Complex.ofReal_zero, hΔ0, zero_add, add_comm] at h1
      exact h1
  have hfin : ∀ t : ℝ, |t| < ρ → Tendsto (fun w => 2 * δ w - θ w) (𝓝[IGBlueprint.H] (t : ℂ))
      (𝓝 (Δ t - π / 2)) := by
    intro t ht
    have h1 : Tendsto (fun w => 2 * (L w).im - ((M w).im + π / 2 + (L w).im)) (𝓝[T] (t : ℂ))
        (𝓝 (2 * Δ t - (0 + π / 2 + Δ t))) :=
      ((hLlim t ht).const_mul 2).sub (((hMlim t ht).add_const (π / 2)).add (hLlim t ht))
    have e : 2 * Δ t - (0 + π / 2 + Δ t) = Δ t - π / 2 := by ring
    rw [e] at h1
    rw [← hTeq t ht]
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [hδL hw, hθL hw]
  exact ⟨G, Δ, hGd, hEq, hlow, hinj, hder, hΔ0, hΔm, hΔc, hGcis, hwind, hfin⟩

end IGBlueprint.Lib.N27_3
