import IGBlueprint.Lib.N4_2Core

/-!
# Node 59.2: the turning number without a simple path

The argument computation of node 4.2 (`N4_2.core`) for a path that need not be injective: the
divided difference only sees the values of the path. The collars at the two real ends are given by
holomorphic extensions `gp`, `gq`. 
-/

set_option autoImplicit false
noncomputable section

open Set Complex Metric Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N59_2Fin

open IGBlueprint.Lib.N4_2 hiding core

/-- The upper half plane, as a plain set. -/
def UH : Set ℂ := {z | 0 < z.im}

/-- A collar at the real point `p`: `g` is the holomorphic extension of `f` across `p`, real and
increasing at `p`. -/
structure Collar (f g : ℂ → ℂ) (p δ : ℝ) : Prop where
  pos : 0 < δ
  diff : DifferentiableOn ℂ g (ball (p : ℂ) δ)
  eq : ∀ z ∈ ball (p : ℂ) δ, 0 < z.im → g z = f z
  real : (g p).im = 0
  im : (deriv g p).im = 0
  re : 0 < (deriv g p).re

theorem Collar.mono {f g : ℂ → ℂ} {p δ δ' : ℝ} (h : Collar f g p δ) (h' : 0 < δ') (hd : δ' ≤ δ) :
    Collar f g p δ' :=
  ⟨h', h.diff.mono (ball_subset_ball hd), fun z hz => h.eq z (ball_subset_ball hd hz), h.real,
    h.im, h.re⟩

/-- The argument computation of node 4.2 for a path that need not be simple. -/
theorem core {f gp gq : ℂ → ℂ} {γ : ℝ → ℂ} {U : Set ℂ} {p q δ : ℝ} {a : ℝ → ℝ}
    (hU : IsOpen U) (hUH : ∀ z ∈ U, 0 < z.im) (hf : DifferentiableOn ℂ f U)
    (hinj : InjOn f U) (hmap : ∀ z ∈ U, 0 < (f z).im)
    (hpq : 2 * δ ≤ |q - p|) (hp : Collar f gp p δ) (hq : Collar f gq q δ)
    (hγc : ContinuousOn γ (Icc 0 1)) (hγ0 : γ 0 = p) (hγ1 : γ 1 = q)
    (hγU : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ U)
    (ha : ContinuousOn a (Icc 0 1)) (hn : a 1 = 0)
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, IGBlueprint.ArgOf (a t) (deriv f (γ t)))
    (hord : 0 < (q - p) * ((gq q).re - (gp p).re)) : a 0 = 0 := by
  have hδ := hp.pos
  have hfr : (gq q).re ≠ (gp p).re := fun h => by rw [h] at hord; simp at hord
  have h0S : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1S : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hcases : ∀ t ∈ Icc (0 : ℝ) 1, t = 0 ∨ t = 1 ∨ t ∈ Ioo (0 : ℝ) 1 := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · exact Or.inl h.symm
    rcases eq_or_lt_of_le ht.2 with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr ⟨h, h'⟩)
  have real_eq : ∀ z : ℂ, z.im = 0 → z = (z.re : ℂ) := fun z h =>
    Complex.ext (by simp) (by simp [h])
  have hp_mem : (p : ℂ) ∈ ball (p : ℂ) δ := mem_ball_self hδ
  have hq_mem : (q : ℂ) ∈ ball (q : ℂ) δ := mem_ball_self hδ
  have hdisj : ∀ z ∈ ball (p : ℂ) δ, z ∉ ball (q : ℂ) δ := by
    intro z hzp hzq
    rw [mem_ball] at hzp hzq
    have h1 : dist (p : ℂ) (q : ℂ) < 2 * δ := by
      calc dist (p : ℂ) (q : ℂ) ≤ dist z p + dist z q := dist_triangle_left _ _ _
        _ < 2 * δ := by linarith
    rw [Complex.dist_eq, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_sub_comm] at h1
    linarith
  have hpq_ne : p ≠ q := by
    intro h
    rw [h, sub_self, abs_zero] at hpq
    linarith
  -- the glued holomorphic function
  let G : ℂ → ℂ := fun z =>
    if z ∈ ball (p : ℂ) δ then gp z else if z ∈ ball (q : ℂ) δ then gq z else f z
  have hGp : ∀ z ∈ ball (p : ℂ) δ, G z = gp z := fun z hz => if_pos hz
  have hGq : ∀ z ∈ ball (q : ℂ) δ, G z = gq z := fun z hz => by
    show (if z ∈ ball (p : ℂ) δ then gp z else if z ∈ ball (q : ℂ) δ then gq z else f z) = gq z
    rw [if_neg (fun h => hdisj z h hz), if_pos hz]
  have hGU : ∀ z ∈ U, G z = f z := by
    intro z hz
    by_cases h1 : z ∈ ball (p : ℂ) δ
    · rw [hGp z h1]; exact hp.eq z h1 (hUH z hz)
    by_cases h2 : z ∈ ball (q : ℂ) δ
    · rw [hGq z h2]; exact hq.eq z h2 (hUH z hz)
    show (if z ∈ ball (p : ℂ) δ then gp z else if z ∈ ball (q : ℂ) δ then gq z else f z) = f z
    rw [if_neg h1, if_neg h2]
  have hVo : IsOpen (U ∪ ball (p : ℂ) δ ∪ ball (q : ℂ) δ) :=
    (hU.union isOpen_ball).union isOpen_ball
  have hGd : DifferentiableOn ℂ G (U ∪ ball (p : ℂ) δ ∪ ball (q : ℂ) δ) := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    rcases hz with (hzU | hzp) | hzq
    · refine (hf.differentiableAt (hU.mem_nhds hzU)).congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds hzU] with w hw using hGU w hw
    · refine (hp.diff.differentiableAt (isOpen_ball.mem_nhds hzp)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hzp] with w hw using hGp w hw
    · refine (hq.diff.differentiableAt (isOpen_ball.mem_nhds hzq)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hzq] with w hw using hGq w hw
  -- the curve
  have hGpp : G p = gp p := hGp p hp_mem
  have hGqq : G q = gq q := hGq q hq_mem
  have hγV : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U ∪ ball (p : ℂ) δ ∪ ball (q : ℂ) δ := by
    intro t ht
    rcases hcases t ht with rfl | rfl | h
    · rw [hγ0]; exact Or.inl (Or.inr hp_mem)
    · rw [hγ1]; exact Or.inr hq_mem
    · exact Or.inl (Or.inl (hγU t h))
  have hfγc : ContinuousOn (fun t => G (γ t)) (Icc 0 1) := hGd.continuousOn.comp hγc hγV
  have himf : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (G (γ t)).im := by
    intro t ht
    rcases hcases t ht with rfl | rfl | h
    · rw [hγ0, hGpp, hp.real]
    · rw [hγ1, hGqq, hq.real]
    · rw [hGU _ (hγU t h)]; exact (hmap _ (hγU t h)).le
  have himγ : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (γ t).im := by
    intro t ht
    rcases hcases t ht with rfl | rfl | h
    · simp [hγ0]
    · simp [hγ1]
    · exact (hUH _ (hγU t h)).le
  have hfpq : G p ≠ G q := fun h => hfr (by rw [← hGpp, ← hGqq, h])
  have hγ0' : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ 0 → γ t ≠ p := by
    intro t ht h0 h
    rcases hcases t ht with rfl | rfl | h'
    · exact h0 rfl
    · exact hpq_ne (by rw [hγ1] at h; exact_mod_cast h.symm)
    · have := hUH _ (hγU t h'); rw [h, ofReal_im] at this; exact lt_irrefl _ this
  have hγ1' : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ 1 → γ t ≠ q := by
    intro t ht h0 h
    rcases hcases t ht with rfl | rfl | h'
    · exact hpq_ne (by rw [hγ0] at h; exact_mod_cast h)
    · exact h0 rfl
    · have := hUH _ (hγU t h'); rw [h, ofReal_im] at this; exact lt_irrefl _ this
  have hpim : (G p).im = 0 := by rw [hGpp]; exact hp.real
  have hqim : (G q).im = 0 := by rw [hGqq]; exact hq.real
  have hin : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (G (γ t)).im := fun t ht => by
    rw [hGU _ (hγU t ht)]; exact hmap _ (hγU t ht)
  have hfγinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, G (γ s) = G (γ t) → γ s = γ t := by
    intro s hs t ht h
    rcases hcases s hs with rfl | rfl | hs' <;> rcases hcases t ht with rfl | rfl | ht'
    · rfl
    · rw [hγ0, hγ1] at h; exact absurd h hfpq
    · have := hin t ht'; rw [← h, hγ0, hpim] at this; exact absurd this (lt_irrefl 0)
    · rw [hγ0, hγ1] at h; exact absurd h.symm hfpq
    · rfl
    · have := hin t ht'; rw [← h, hγ1, hqim] at this; exact absurd this (lt_irrefl 0)
    · have := hin s hs'; rw [h, hγ0, hpim] at this; exact absurd this (lt_irrefl 0)
    · have := hin s hs'; rw [h, hγ1, hqim] at this; exact absurd this (lt_irrefl 0)
    · rw [hGU _ (hγU s hs'), hGU _ (hγU t ht')] at h
      exact hinj (hγU s hs') (hγU t ht') h
  -- the divided difference on the square
  let Q : ℝ × ℝ → ℂ := fun x => dd G (γ x.1) (γ x.2)
  have hQc : ContinuousOn Q (Icc 0 1 ×ˢ Icc 0 1) := by
    have h1 : ContinuousOn (fun x : ℝ × ℝ => (γ x.1, γ x.2)) (Icc 0 1 ×ˢ Icc 0 1) :=
      (hγc.comp continuousOn_fst fun x hx => hx.1).prodMk
        (hγc.comp continuousOn_snd fun x hx => hx.2)
    exact (continuousOn_dd hVo hGd).comp h1 fun x hx => ⟨hγV _ hx.1, hγV _ hx.2⟩
  have hQdiag : ∀ s t, γ s = γ t → Q (s, t) = deriv G (γ s) := fun s t h => by
    show dd G (γ s) (γ t) = _
    rw [dd, if_pos h, h]
  have hQoff : ∀ s t, γ s ≠ γ t → Q (s, t) = (G (γ s) - G (γ t)) / (γ s - γ t) := by
    intro s t hst
    show dd G (γ s) (γ t) = _
    rw [dd, if_neg hst]
  have hderU : ∀ t ∈ Ioo (0 : ℝ) 1, deriv G (γ t) = deriv f (γ t) := by
    intro t ht
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [hU.mem_nhds (hγU t ht)] with w hw using hGU w hw
  have hderp : deriv G p = deriv gp p := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [isOpen_ball.mem_nhds hp_mem] with w hw using hGp w hw
  have hderq : deriv G q = deriv gq q := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [isOpen_ball.mem_nhds hq_mem] with w hw using hGq w hw
  have hQ0 : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, Q x ≠ 0 := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    by_cases hst : γ s = γ t
    · rw [hQdiag s t hst]
      rcases hcases s hs with rfl | rfl | h
      · rw [hγ0, hderp]
        intro h0
        have := hp.re
        rw [h0] at this
        simp at this
      · rw [hγ1, hderq]
        intro h0
        have := hq.re
        rw [h0] at this
        simp at this
      · rw [hderU s h]
        exact (hd s h).1
    · rw [hQoff s t hst]
      exact div_ne_zero (sub_ne_zero.2 fun h => hst (hfγinj s hs t ht h)) (sub_ne_zero.2 hst)
  -- the three lifts
  have hdiagc : ContinuousOn (fun t => Q (t, t)) (Icc 0 1) :=
    hQc.comp (continuousOn_id.prodMk continuousOn_id) fun t ht => ⟨ht, ht⟩
  have hαQ : ∀ t ∈ Icc (0 : ℝ) 1, IGBlueprint.ArgOf (a t) (Q (t, t)) :=
    argOf_Icc_of_Ioo hdiagc ha (fun t ht => hQ0 _ ⟨ht, ht⟩) fun t ht => by
      rw [hQdiag t t rfl, hderU t ht]
      exact hd t ht
  have hnear0 : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] (0 : ℝ), t ≠ 0 → 0 < (γ t - p).im := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
      with t ht ht1 htt
    rw [sub_im, ofReal_im, sub_zero]
    exact hUH _ (hγU t ⟨lt_of_le_of_ne ht.1 (Ne.symm htt), ht1⟩)
  have hnear1 : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] (1 : ℝ), t ≠ 1 → 0 < (γ t - q).im := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)]
      with t ht ht0 htt
    rw [sub_im, ofReal_im, sub_zero]
    exact hUH _ (hγU t ⟨ht0, lt_of_le_of_ne ht.2 htt⟩)
  have hβ := edge (fun s => G (γ s) - G p) (fun s => γ s - p) (fun s => Q (s, 0)) 0
    (hfγc.sub continuousOn_const) (hγc.sub continuousOn_const)
    (hQc.comp (continuousOn_id.prodMk continuousOn_const) fun t ht => ⟨ht, h0S⟩) h0S
    (by simp only [hγ0, sub_self]) (by simp only [hγ0, sub_self])
    (fun t ht htt => sub_ne_zero.2 fun h => hγ0' t ht htt (by
      rw [← hγ0]; exact hfγinj t ht 0 h0S (by rw [hγ0]; exact h)))
    (fun t ht htt => sub_ne_zero.2 (hγ0' t ht htt))
    (fun t ht => by rw [sub_im, hpim, sub_zero]; exact himf t ht)
    (fun t ht => by rw [sub_im, ofReal_im, sub_zero]; exact himγ t ht)
    (fun t ht htt => by rw [hQoff t 0 (by rw [hγ0]; exact hγ0' t ht htt), hγ0])
    (by rw [hQdiag 0 0 rfl, hγ0, hderp]; exact ⟨hp.im, hp.re⟩) hnear0
  have hε := edge (fun t => G (γ t) - G q) (fun t => γ t - q) (fun t => Q (1, t)) 1
    (hfγc.sub continuousOn_const) (hγc.sub continuousOn_const)
    (hQc.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨h1S, ht⟩) h1S
    (by simp only [hγ1, sub_self]) (by simp only [hγ1, sub_self])
    (fun t ht htt => sub_ne_zero.2 fun h => hγ1' t ht htt (by
      rw [← hγ1]; exact hfγinj t ht 1 h1S (by rw [hγ1]; exact h)))
    (fun t ht htt => sub_ne_zero.2 (hγ1' t ht htt))
    (fun t ht => by rw [sub_im, hqim, sub_zero]; exact himf t ht)
    (fun t ht => by rw [sub_im, ofReal_im, sub_zero]; exact himγ t ht)
    (fun t ht htt => by
      rw [hQoff 1 t (by rw [hγ1]; exact (hγ1' t ht htt).symm), hγ1,
        ← neg_sub (G (γ t)) (G q), ← neg_sub (γ t) (q : ℂ), neg_div_neg_eq])
    (by rw [hQdiag 1 1 rfl, hγ1, hderq]; exact ⟨hq.im, hq.re⟩) hnear1
  have key := square_increment_arg Q hQc hQ0 a _ _ ha hβ.1 hε.1 hαQ hβ.2 hε.2
  simp only [hγ0, hγ1, sub_self, arg_zero, hn] at key
  rw [hGpp, hGqq] at key
  have hform : a 0 = (arg (((gp p).re : ℂ) - (gq q).re) - arg ((p : ℂ) - q)) -
      (arg (((gq q).re : ℂ) - (gp p).re) - arg ((q : ℂ) - p)) := by
    rw [← real_eq (gp p) hp.real, ← real_eq (gq q) hq.real]
    linarith
  exact (final_arith (gp p).re (gq q).re p q (a 0) hpq_ne (Ne.symm hfr) hform).1 hord

end IGBlueprint.Lib.N59_2Fin
