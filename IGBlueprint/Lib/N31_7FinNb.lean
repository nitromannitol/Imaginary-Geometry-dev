import IGBlueprint.Lib.N31_7FinPt

/-!
# Node 31.7: a flat neighbourhood of a point which is visited once

`Nb x s f N`: in `N` the path `x` is the horizontal diameter of the flattening `f`. `exists_nb`: such neighbourhoods are
arbitrarily small. `Nb.of_mat`: the same set serves a path which has merged with `x` before, off `N`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N31_7Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N28_2Fin

variable {x y : ℝ → ℂ} {s : ℝ} {f : Flattening} {N : Set ℂ}

/-- The part of `N` on one side. -/
def sd2 (f : Flattening) (N : Set ℂ) (d : Side) : Set ℂ := N ∩ {w | 0 < d.sign * (f.F w).im}

structure Nb (x : ℝ → ℂ) (s : ℝ) (f : Flattening) (N : Set ℂ) : Prop where
  opn : IsOpen N
  conn : IsPreconnected N
  mem : x s ∈ N
  once : ∀ r, x r = x s → r = s
  side : ∀ d, IsPreconnected (sd2 f N d)
  near : ∀ d, ∀ V ∈ 𝓝 (x s), (V ∩ sd2 f N d).Nonempty
  real : ∀ r, x r ∈ N → (f.F (x r)).im = 0
  conv : ∀ r r', x r ∈ N → x r' ∈ N → ∀ t ∈ Icc r r', x t ∈ N
  str : f.straight (pass x) s

/-- **Small flat neighbourhoods.** -/
theorem exists_nb (hx : Sim x s) (hf : f.straight (pass x) s) {O : Set ℂ} (hO : O ∈ 𝓝 (x s)) :
    ∃ N, Nb x s f N ∧ N ⊆ O := by
  obtain ⟨-, h0, V, hV, hmono, hreal⟩ := id hf
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
  have hb : ball s ε ∈ 𝓝 s := ball_mem_nhds _ hε
  have hfar : (closure (x '' (ball s ε)ᶜ))ᶜ ∈ 𝓝 (x s) := isClosed_closure.isOpen_compl.mem_nhds (hx _ hb)
  have h1 : f.F.symm ⁻¹' (O ∩ (closure (x '' (ball s ε)ᶜ))ᶜ) ∈ 𝓝 (0 : ℂ) := by
    refine f.F.symm.continuous.continuousAt.preimage_mem_nhds ?_
    rw [← h0, f.F.symm_apply_apply]
    exact inter_mem hO hfar
  obtain ⟨ρ, hρ, hρs⟩ := Metric.mem_nhds_iff.1 h1
  set N := f.F ⁻¹' ball 0 ρ with hN
  have hsub : ∀ w ∈ N, w ∈ O ∧ w ∉ closure (x '' (ball s ε)ᶜ) := fun w hw => by
    have := hρs hw
    rwa [mem_preimage, f.F.symm_apply_apply] at this
  have htime : ∀ r, x r ∈ N → r ∈ ball s ε := fun r hr => by
    by_contra hcon
    exact (hsub _ hr).2 (subset_closure ⟨r, hcon, rfl⟩)
  have hpre : ∀ S : Set ℂ, IsPreconnected S → IsPreconnected (f.F ⁻¹' S) := fun S hS => by
    have h2 : f.F ⁻¹' S = f.F.symm '' S := (f.F.symm.toEquiv.image_eq_preimage_symm S).symm
    rw [h2]
    exact hS.image _ f.F.symm.continuous.continuousOn
  refine ⟨N, ⟨isOpen_ball.preimage f.F.continuous, hpre _ (convex_ball _ _).isPreconnected, ?_, fun r hr => ?_, fun d => ?_, fun d W hW => ?_,
    fun r hr => hreal r (hεV (htime r hr)), fun r r' hr hr' t ht => ?_, hf⟩, fun w hw => (hsub w hw).1⟩
  · show f.F (x s) ∈ ball 0 ρ
    rw [show f.F (x s) = 0 from h0]; exact mem_ball_self hρ
  · by_contra hne
    refine hx {r}ᶜ (isOpen_compl_singleton.mem_nhds (Ne.symm hne)) ?_
    rw [compl_compl, image_singleton, closure_singleton, hr]; rfl
  · have h2 : sd2 f N d = f.F ⁻¹' (ball 0 ρ ∩ {w : ℂ | 0 < d.sign * w.im}) := rfl
    rw [h2]
    refine hpre _ ((convex_ball _ _).inter ?_).isPreconnected
    have h3 : IsLinearMap ℝ fun w : ℂ => d.sign * w.im :=
      ⟨fun a b => by rw [Complex.add_im]; ring, fun c a => by
        rw [Complex.smul_im, smul_eq_mul, smul_eq_mul]; ring⟩
    exact convex_halfSpace_gt h3 0
  · have he : d.sign * d.sign = 1 := by cases d <;> simp [Side.sign]
    have h2 : Tendsto (fun t : ℝ => f.F.symm ((d.sign * t : ℝ) * Complex.I)) (𝓝[>] 0) (𝓝 (x s)) := by
      have h2 : Continuous fun t : ℝ => f.F.symm ((d.sign * t : ℝ) * Complex.I) :=
        f.F.symm.continuous.comp (by fun_prop)
      have h3 := h2.tendsto 0
      rw [mul_zero, Complex.ofReal_zero, zero_mul, ← show f.F (x s) = 0 from h0, f.F.symm_apply_apply] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    have hNo : N ∈ 𝓝 (x s) := (isOpen_ball.preimage f.F.continuous).mem_nhds (by
      show f.F (x s) ∈ ball 0 ρ
      rw [show f.F (x s) = 0 from h0]; exact mem_ball_self hρ)
    obtain ⟨t, h4, h5⟩ := ((h2.eventually (inter_mem hW hNo)).and self_mem_nhdsWithin).exists
    refine ⟨_, h4.1, h4.2, ?_⟩
    have h6 : (0 : ℝ) < t := h5
    show 0 < d.sign * (f.F (f.F.symm ((d.sign * t : ℝ) * Complex.I))).im
    rw [f.F.apply_symm_apply]
    simpa [← mul_assoc, he] using h6
  · have hs := htime r hr
    have hs' := htime r' hr'
    have hst : t ∈ ball s ε := by
      rw [Real.ball_eq_Ioo] at hs hs' ⊢
      exact ⟨hs.1.trans_le ht.1, ht.2.trans_lt hs'.2⟩
    have k0 := hreal t (hεV hst)
    have k1 : (f.F (x r)).re ≤ (f.F (x t)).re := hmono.monotoneOn (hεV hs) (hεV hst) ht.1
    have k2 : (f.F (x t)).re ≤ (f.F (x r')).re := hmono.monotoneOn (hεV hst) (hεV hs') ht.2
    have k3 : |(f.F (x r)).re| < ρ := (Complex.abs_re_le_norm _).trans_lt (mem_ball_zero_iff.1 hr)
    have k4 : |(f.F (x r')).re| < ρ := (Complex.abs_re_le_norm _).trans_lt (mem_ball_zero_iff.1 hr')
    show f.F (x t) ∈ ball 0 ρ
    have k5 : f.F (x t) = ((f.F (x t)).re : ℂ) := Complex.ext rfl k0
    rw [mem_ball_zero_iff, k5, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    rw [abs_lt] at k3 k4
    exact ⟨by linarith, by linarith⟩

theorem Nb.notMem (h : Nb x s f N) {d : Side} {r : ℝ} (hr : x r ∈ sd2 f N d) : False := by
  have h1 : 0 < d.sign * (f.F (x r)).im := hr.2
  rw [h.real r hr.1, mul_zero] at h1
  exact lt_irrefl _ h1

/-- The same neighbourhood for a path which has merged with `x` before, off `N`. -/
theorem Nb.of_mat (h : Nb x s f N) {s₁ t₁ : ℝ} (hm : Mat y x s₁ t₁) (ht : t₁ < s) (hy : ∀ r ≤ s₁, y r ∉ N) :
    ∃ s', Nb y s' f N ∧ y s' = x s := by
  obtain ⟨e, he⟩ := hm
  set a : Ici s₁ := e.symm ⟨s, ht.le⟩ with ha
  have hea : e a = ⟨s, ht.le⟩ := e.apply_symm_apply _
  have hya : y a = x s := by rw [← he a, hea]
  have has : s₁ < a := by
    refine lt_of_le_of_ne a.2 fun h1 => ?_
    have h2 := hy a h1.symm.le
    rw [hya] at h2; exact h2 h.mem
  have hafter : ∀ r, y r ∈ N → ∃ hr : s₁ ≤ r, x (e ⟨r, hr⟩) = y r := fun r hr => by
    have h1 : s₁ ≤ r := by
      by_contra hcon
      exact hy r (not_le.1 hcon).le hr
    exact ⟨h1, he ⟨r, h1⟩⟩
  refine ⟨a, ⟨h.opn, h.conn, hya ▸ h.mem, fun r hr => ?_, h.side, fun d V hV => h.near d V (hya ▸ hV), fun r hr => ?_, fun r r' hr hr' t ht => ?_, ?_⟩, hya⟩
  · obtain ⟨h1, h2⟩ := hafter r (by rw [hr, hya]; exact h.mem)
    have h3 := h.once _ (h2.trans (hr.trans hya))
    have h4 : (e ⟨r, h1⟩ : Ici t₁) = e a := by rw [hea]; exact Subtype.ext h3
    exact congrArg Subtype.val (e.injective h4)
  · obtain ⟨h1, h2⟩ := hafter r hr
    rw [← h2] at hr ⊢
    exact h.real _ hr
  · obtain ⟨h1, h2⟩ := hafter r hr
    obtain ⟨h1', h2'⟩ := hafter r' hr'
    rw [← h2] at hr
    rw [← h2'] at hr'
    have h3 : s₁ ≤ t := h1.trans ht.1
    rw [← he ⟨t, h3⟩]
    exact h.conv _ _ hr hr' _ ⟨e.monotone (show (⟨r, h1⟩ : Ici s₁) ≤ ⟨t, h3⟩ from ht.1),
      e.monotone (show (⟨t, h3⟩ : Ici s₁) ≤ ⟨r', h1'⟩ from ht.2)⟩
  · obtain ⟨g1, g2, V, hV, g3, g4⟩ := h.str
    have hc : Continuous fun r : Ici s₁ => ((e r : Ici t₁) : ℝ) := continuous_subtype_val.comp e.continuous
    have h1 : (fun r : Ici s₁ => ((e r : Ici t₁) : ℝ)) ⁻¹' V ∈ 𝓝 a := hc.continuousAt.preimage_mem_nhds (by rw [hea]; exact hV)
    obtain ⟨u, hu, hus⟩ := (mem_nhds_subtype _ _ _).1 h1
    have hin : ∀ r ∈ u ∩ Ioi s₁, ∃ hr : s₁ ≤ r, ((e ⟨r, hr⟩ : Ici t₁) : ℝ) ∈ V ∧ x (e ⟨r, hr⟩) = y r := fun r hr => by
      have h2 : s₁ ≤ r := (mem_Ioi.1 hr.2).le
      have h3 : (⟨r, h2⟩ : Ici s₁) ∈ Subtype.val ⁻¹' u := hr.1
      exact ⟨h2, hus h3, he _⟩
    refine ⟨g1, ?_, u ∩ Ioi s₁, inter_mem hu (Ioi_mem_nhds has), fun r hr r' hr' hrr => ?_, fun r hr => ?_⟩
    · show f.F (y a) = 0
      rw [hya]; exact g2
    · obtain ⟨k1, k2, k3⟩ := hin r hr
      obtain ⟨k1', k2', k3'⟩ := hin r' hr'
      have := g3 k2 k2' (e.strictMono (show (⟨r, k1⟩ : Ici s₁) < ⟨r', k1'⟩ from hrr))
      show (f.F (y r)).re < (f.F (y r')).re
      rw [← k3, ← k3']; exact this
    · obtain ⟨k1, k2, k3⟩ := hin r hr
      show (f.F (y r)).im = 0
      rw [← k3]; exact g4 _ k2

end IGBlueprint.Lib.N31_7Fin
