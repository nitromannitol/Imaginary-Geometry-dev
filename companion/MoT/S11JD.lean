import InteractingSLE.Spec.Sec5.Aux61TwoSReflect
import IGBlueprint.Chordal

/-! # 11-J, conformal maps of `ℍ` and reflection

`im_tendsto`: if `f(v)` tends to a finite point outside the image domain, then `Im v → 0`.
`exists_glue`: a univalent map of `ℍ` into `ℍ` whose imaginary part tends to `0` at the real points `x < U` extends by reflection to a
univalent map of `ℂ \ [U,∞)`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Bornology Metric QuantumZipper QuantumZipper.CA
open InteractingSLE.Sec5.Aux61TwoS (IsPosReflect exists_isPosReflect)
open scoped ComplexConjugate

namespace MoT.S11J

theorem neBot_H (x : ℝ) : (𝓝[H] (x : ℂ)).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.1 (by rw [Car.closure_H_eq_Hbar]; exact Car.ofReal_mem_Hbar x)

/-- A continuous map `f` of `ℍ` into `W` with `f(∞) = ∞`: if `f(v) → c ∉ W`, then `Im v → 0`. -/
theorem im_tendsto {f : ℂ → ℂ} {W : Set ℂ} (hf : ContinuousOn f H) (hm : MapsTo f H W)
    (hinf : Tendsto f (cobounded ℂ ⊓ 𝓟 H) (cobounded ℂ)) {α : Type*} {l : Filter α} {v : α → ℂ} (hv : ∀ᶠ a in l, v a ∈ H)
    {c : ℂ} (hc : c ∉ W) (h : Tendsto (fun a => f (v a)) l (𝓝 c)) : Tendsto (fun a => (v a).im) l (𝓝 0) := by
  have h1 : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 H, ‖c‖ + 1 ≤ ‖f z‖ :=
    (tendsto_norm_atTop_iff_cobounded.2 hinf).eventually_ge_atTop _
  rw [eventually_inf_principal, ← comap_norm_atTop, eventually_comap] at h1
  obtain ⟨M, hM⟩ := eventually_atTop.1 h1
  rw [Metric.tendsto_nhds]
  intro ε hε
  set K : Set ℂ := closedBall 0 M ∩ {z | ε ≤ z.im} with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hKH : K ⊆ H := fun z hz => lt_of_lt_of_le hε hz.2
  have hcl := (hKc.image_of_continuousOn (hf.mono hKH)).isClosed
  have hcK : c ∉ f '' K := fun ⟨z, hz, e⟩ => hc (e ▸ hm (hKH hz))
  have h2 := h.eventually (hcl.isOpen_compl.mem_nhds hcK)
  have h3 : ∀ᶠ a in l, ‖f (v a)‖ < ‖c‖ + 1 := h.norm.eventually_lt_const (by linarith)
  filter_upwards [hv, h2, h3] with a ha h4 h5
  have ha0 : 0 < (v a).im := ha
  rw [Real.dist_eq, sub_zero, abs_of_pos ha0]
  by_contra hcon
  refine h4 ⟨v a, ⟨?_, not_lt.1 hcon⟩, rfl⟩
  rw [mem_closedBall_zero_iff]
  by_contra h6
  exact absurd (hM _ (not_le.1 h6).le _ rfl ha) (not_le.2 h5)

/-- **Reflection of a univalent map of `ℍ` across `(-∞,U)`.** -/
theorem exists_glue {g : ℂ → ℂ} {U : ℝ} (hd : DifferentiableOn ℂ g H) (hi : InjOn g H) (hm : MapsTo g H H)
    (him : ∀ x : ℝ, x < U → Tendsto (fun z => (g z).im) (𝓝[H] (x : ℂ)) (𝓝 0)) :
    ∃ ψ : ℂ → ℂ, EqOn ψ g H ∧ DifferentiableOn ℂ ψ {z | z.im ≠ 0 ∨ z.re < U} ∧ InjOn ψ {z | z.im ≠ 0 ∨ z.re < U} ∧
      (∀ z ∈ {z : ℂ | z.im ≠ 0 ∨ z.re < U}, ψ (conj z) = conj (ψ z)) ∧ (∀ x : ℝ, x < U → (ψ x).im = 0) ∧
      StrictMonoOn (fun x : ℝ => (ψ x).re) (Iio U) ∧
      ∀ x : ℝ, x < U → 𝓝[H] (ψ x) ≤ map ψ (𝓝[H] (x : ℂ)) := by
  have hR : ∀ x : ℝ, x < U → ∃ G, IsPosReflect g G x (U - x) := fun x hx => by
    refine exists_isPosReflect (sub_pos.2 hx) (hd.mono inter_subset_left) (hm.mono_left inter_subset_left)
      (hi.mono inter_subset_left) fun y hy => him y ?_
    have h1 : |y - x| < U - x := by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] at hy; exact hy
    linarith [(abs_lt.1 h1).2]
  classical
  set ψ : ℂ → ℂ := fun z => if 0 < z.im then g z else if z.im < 0 then conj (g (conj z)) else extendFrom H g z with hψ
  have hψH : EqOn ψ g H := fun z hz => ite_eq_left (show 0 < z.im from hz)
  have hψL : ∀ z : ℂ, z.im < 0 → ψ z = conj (g (conj z)) := fun z hz => by
    simp only [hψ]; rw [ite_eq_right (not_lt.2 hz.le), ite_eq_left hz]
  have hψR : ∀ x : ℝ, ψ x = extendFrom H g x := fun x => by simp [hψ]
  -- near a real point `ψ` is the reflection
  have hloc : ∀ x : ℝ, x < U → ∀ G, IsPosReflect g G x (U - x) → EqOn ψ G (ball (x : ℂ) (U - x)) := by
    intro x hx G hG z hz
    rcases lt_trichotomy z.im 0 with h | h | h
    · have hcb := conj_mem_ball_ofReal hz
      have hcH : conj z ∈ H := show 0 < (conj z).im by rw [Complex.conj_im]; linarith
      rw [hψL z h, ← hG.eqOn ⟨hcH, hcb⟩, hG.conj_eq z hz, Complex.conj_conj]
    · have hzr : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h])
      rw [hzr] at hz ⊢
      have := neBot_H z.re
      rw [hψR]
      exact extendFrom_eq (by rw [Car.closure_H_eq_Hbar]; exact Car.ofReal_mem_Hbar _) (hG.tendsto hz)
    · rw [hψH h, hG.eqOn ⟨h, hz⟩]
  have hreal : ∀ x : ℝ, x < U → (ψ x).im = 0 := fun x hx => by
    obtain ⟨G, hG⟩ := hR x hx
    have hxb : (x : ℂ) ∈ ball (x : ℂ) (U - x) := mem_ball_self (sub_pos.2 hx)
    rw [hloc x hx G hG hxb]; exact hG.im_eq_zero hxb
  have hder : ∀ x : ℝ, x < U → DifferentiableAt ℂ ψ x ∧ 0 < (deriv ψ x).re := fun x hx => by
    obtain ⟨G, hG⟩ := hR x hx
    have hxb : (x : ℂ) ∈ ball (x : ℂ) (U - x) := mem_ball_self (sub_pos.2 hx)
    have he : ψ =ᶠ[𝓝 (x : ℂ)] G := eventuallyEq_of_mem (isOpen_ball.mem_nhds hxb) (hloc x hx G hG)
    exact ⟨(hG.diff.differentiableAt (isOpen_ball.mem_nhds hxb)).congr_of_eventuallyEq he,
      by rw [he.deriv_eq]; exact (hG.deriv_pos hxb).2⟩
  have hreE : ∀ z : ℂ, z.im = 0 → z = ((z.re : ℝ) : ℂ) := fun z h => Complex.ext (by simp) (by simp [h])
  have hψd : DifferentiableOn ℂ ψ {z | z.im ≠ 0 ∨ z.re < U} := by
    intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    rcases lt_trichotomy z.im 0 with h | h | h
    · have hcH : conj z ∈ H := show 0 < (conj z).im by rw [Complex.conj_im]; linarith
      have h1 := (hd.differentiableAt (isOpen_H.mem_nhds hcH)).conj_conj
      rw [Complex.conj_conj] at h1
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds h] with w hw
      exact hψL w hw
    · rw [hreE z h]; exact (hder _ (hz.resolve_left (not_not.2 h))).1
    · exact (hd.differentiableAt (isOpen_H.mem_nhds h)).congr_of_eventuallyEq
        (eventuallyEq_of_mem (isOpen_H.mem_nhds h) hψH)
  have hconj : ∀ z ∈ {z : ℂ | z.im ≠ 0 ∨ z.re < U}, ψ (conj z) = conj (ψ z) := by
    intro z hz
    rcases lt_trichotomy z.im 0 with h | h | h
    · have hcH : conj z ∈ H := show 0 < (conj z).im by rw [Complex.conj_im]; linarith
      rw [hψL z h, hψH hcH, Complex.conj_conj]
    · have h1 := hreal _ (hz.resolve_left (not_not.2 h))
      rw [← hreE z h] at h1
      rw [Complex.conj_eq_iff_im.2 h, Complex.conj_eq_iff_im.2 h1]
    · rw [hψL (conj z) (by rw [Complex.conj_im]; linarith [show 0 < z.im from h]), Complex.conj_conj, hψH h]
  -- the sign of the imaginary part is kept
  have hpos : ∀ z ∈ {z : ℂ | z.im ≠ 0 ∨ z.re < U}, ψ z ∈ H → z ∈ H := by
    intro z hz h1
    rcases lt_trichotomy z.im 0 with h | h | h
    · have hcH : conj z ∈ H := show 0 < (conj z).im by rw [Complex.conj_im]; linarith
      have h2 : 0 < (g (conj z)).im := hm hcH
      have h3 : 0 < (ψ z).im := h1
      rw [hψL z h, Complex.conj_im] at h3; linarith
    · have h2 := hreal _ (hz.resolve_left (not_not.2 h))
      rw [← hreE z h] at h2
      have h3 : 0 < (ψ z).im := h1
      linarith
    · exact h
  have hopen : IsOpen {z : ℂ | z.im ≠ 0 ∨ z.re < U} :=
    (isOpen_ne.preimage Complex.continuous_im).union (isOpen_lt Complex.continuous_re continuous_const)
  have hmap : ∀ x : ℝ, x < U → 𝓝[H] (ψ x) ≤ map ψ (𝓝[H] (x : ℂ)) := by
    intro x hx S hS
    rw [mem_map] at hS
    obtain ⟨O, hO, hOS⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hS
    have hxD : (x : ℂ) ∈ {z : ℂ | z.im ≠ 0 ∨ z.re < U} := Or.inr (by simpa using hx)
    have hs : HasStrictDerivAt ψ (deriv ψ x) x := (hψd.analyticAt (hopen.mem_nhds hxD)).hasStrictDerivAt
    have hd0 : deriv ψ x ≠ 0 := fun h => by have := (hder x hx).2; rw [h] at this; simp at this
    have h1 : ψ '' (O ∩ {z : ℂ | z.im ≠ 0 ∨ z.re < U}) ∈ 𝓝 (ψ x) := by
      rw [← hs.map_nhds_eq hd0]; exact image_mem_map (inter_mem hO (hopen.mem_nhds hxD))
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨_, h1, ?_⟩
    rintro _ ⟨⟨a, ha, rfl⟩, haH⟩
    exact hOS ⟨ha.1, hpos a ha.2 haH⟩
  refine ⟨ψ, hψH, hψd, ?_, hconj, hreal, ?_, hmap⟩
  · -- injectivity
    have hrr : ∀ x y : ℝ, x < U → y < U → ψ x = ψ y → x = y := by
      intro x y hx hy hxy
      by_contra hne
      have hne' : (x : ℂ) ≠ y := fun h => hne (by exact_mod_cast h)
      obtain ⟨O₁, O₂, h1, h2, h3, h4, h5⟩ := t2_separation hne'
      have a1 := hmap x hx (image_mem_map (inter_mem_nhdsWithin H (h1.mem_nhds h3)))
      have a2 := hmap y hy (image_mem_map (inter_mem_nhdsWithin H (h2.mem_nhds h4)))
      rw [← hxy] at a2
      have hn : (𝓝[H] (ψ x)).NeBot := by
        rw [hreE _ (hreal x hx)]; exact neBot_H _
      obtain ⟨w, ⟨a, ha, e1⟩, b, hb, e2⟩ := hn.nonempty_of_mem (inter_mem a1 a2)
      have hab : a = b := hi ha.1 hb.1 (by rw [← hψH ha.1, ← hψH hb.1, e1, e2])
      exact Set.disjoint_left.1 h5 ha.2 (hab ▸ hb.2)
    have hHH : ∀ a ∈ {z : ℂ | z.im ≠ 0 ∨ z.re < U}, ∀ b ∈ {z : ℂ | z.im ≠ 0 ∨ z.re < U}, a ∈ H → ψ a = ψ b → a = b := by
      intro a _ b hb haH hab
      have h1 : ψ a ∈ H := by rw [hψH haH]; exact hm haH
      have hbH := hpos b hb (hab ▸ h1)
      exact hi haH hbH (by rw [← hψH haH, ← hψH hbH, hab])
    have hcD : ∀ a ∈ {z : ℂ | z.im ≠ 0 ∨ z.re < U}, conj a ∈ {z : ℂ | z.im ≠ 0 ∨ z.re < U} := fun a ha =>
      ha.imp (fun h => by rw [Complex.conj_im]; exact neg_ne_zero.2 h) fun h => by rwa [Complex.conj_re]
    have hLL : ∀ a ∈ {z : ℂ | z.im ≠ 0 ∨ z.re < U}, ∀ b ∈ {z : ℂ | z.im ≠ 0 ∨ z.re < U}, a.im < 0 → ψ a = ψ b → a = b := by
      intro a ha b hb haL hab
      have h1 := hHH _ (hcD a ha) _ (hcD b hb) (show 0 < (conj a).im by rw [Complex.conj_im]; linarith)
        (by rw [hconj a ha, hconj b hb, hab])
      simpa using congrArg conj h1
    intro a ha b hb hab
    rcases lt_trichotomy a.im 0 with h | h | h
    · exact hLL a ha b hb h hab
    · rcases lt_trichotomy b.im 0 with h' | h' | h'
      · exact (hLL b hb a ha h' hab.symm).symm
      · have h1 := ha.resolve_left (not_not.2 h)
        have h2 := hb.resolve_left (not_not.2 h')
        rw [hreE a h, hreE b h'] at hab ⊢
        rw [hrr _ _ h1 h2 hab]
      · exact (hHH b hb a ha h' hab.symm).symm
    · exact hHH a ha b hb h hab
  · have hdr : ∀ x : ℝ, x < U → HasDerivAt (fun x : ℝ => (ψ x).re) (deriv ψ x).re x := fun x hx =>
      (hder x hx).1.hasDerivAt.real_of_complex
    refine strictMonoOn_of_deriv_pos (convex_Iio U) (fun x hx => (hdr x hx).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Iio] at hx
    rw [(hdr x hx).deriv]; exact (hder x hx).2

end MoT.S11J
