import MoT.S11JA
import MoT.S11JD
import MoT.S11JDef

/-! # 11-J, the transition map on the left side

`transition_left`: `ψ_t = F_t⁻¹ ∘ F`, extended by reflection, for the left side of the curve. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Bornology Metric QuantumZipper QuantumZipper.CA
open IGBlueprint (Side)
open InteractingSLE.Sec5.Aux61TwoS (exists_isPosReflect)

namespace MoT.S11J

variable {η : ℝ → ℂ}

theorem isClosed_slit (hη : IsSimpleChord η) (t : ℝ) : IsClosed (η '' Icc 0 t) :=
  (isCompact_Icc.image_of_continuousOn (hη.2.1.mono fun _ hx => hx.1)).isClosed

/-- A negative real point is an accessible point of the slit half-plane: `F_t⁻¹` has only one limit there. -/
theorem slit_unique (hη : IsSimpleChord η) {t : ℝ} {Ft Θ : ℂ → ℂ} (hd : DifferentiableOn ℂ Ft H)
    (hb : BijOn Ft H (H \ η '' Icc 0 t)) (hinf : Tendsto Ft (cobounded ℂ ⊓ 𝓟 H) (cobounded ℂ))
    (hΘd : DifferentiableOn ℂ Θ (H \ η '' Icc 0 t)) (hΘb : BijOn Θ (H \ η '' Icc 0 t) H)
    (hΘ : ∀ w ∈ H \ η '' Icc 0 t, Ft (Θ w) = w) {x : ℝ} (hx : x < 0) : ∃ L : ℂ, Tendsto Θ (𝓝[H] (x : ℂ)) (𝓝 L) := by
  have hxK : (x : ℂ) ∉ η '' Icc 0 t := by
    rintro ⟨r, hr, e⟩
    rcases hr.1.eq_or_lt with rfl | h
    · rw [hη.1] at e; exact hx.ne (by exact_mod_cast e.symm)
    · have h1 : 0 < (η r).im := hη.2.2.2.1 r h
      rw [e] at h1; simp at h1
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isClosed_slit hη t).isOpen_compl _ hxK
  have hsub : H ∩ ball (x : ℂ) δ ⊆ H \ η '' Icc 0 t := fun z hz => ⟨hz.1, hball hz.2⟩
  obtain ⟨G, hG⟩ := exists_isPosReflect hδ (hΘd.mono hsub) (hΘb.mapsTo.mono_left hsub) (hΘb.injOn.mono hsub) fun y hy => by
    have hev : ∀ᶠ z in 𝓝[H] (y : ℂ), z ∈ H \ η '' Icc 0 t := by
      filter_upwards [inter_mem_nhdsWithin H (isOpen_ball.mem_nhds hy)] with z hz using hsub hz
    refine im_tendsto (c := (y : ℂ)) hd.continuousOn hb.mapsTo hinf (hev.mono fun z hz => hΘb.mapsTo hz)
      (fun h => lt_irrefl (0 : ℝ) (by simpa using (show 0 < ((y : ℝ) : ℂ).im from h.1))) ?_
    exact (tendsto_id.mono_left nhdsWithin_le_nhds).congr' (hev.mono fun z hz => (hΘ z hz).symm)
  exact ⟨_, hG.tendsto (mem_ball_self hδ)⟩

theorem transition_left (hη : IsSimpleChord η) {t p U : ℝ} (hp : 0 < p) (hU : 0 < U) {F G Ft : ℂ → ℂ}
    (hFd : DifferentiableOn ℂ F H) (hFi : InjOn F H) (hFm : MapsTo F H (H \ η '' Icc 0 t))
    (hGF : EqOn G F H) (hGc : ContinuousOn G Hbar) (hGi : InjOn G Hbar) (hG0 : G 0 = 0) (hG1 : G (-1) = -p)
    (hGU : ∀ x : ℝ, x < U → G x ∉ H \ η '' Icc 0 t) (hFt : SlitChart η t .left p Ft) :
    ∃ ψ, Transition .left U F Ft ψ := by
  have hxb : ∀ x : ℝ, (x : ℂ) ∈ Hbar := Car.ofReal_mem_Hbar
  have hlim : ∀ x : ℝ, Tendsto F (𝓝[H] (x : ℂ)) (𝓝 (G x)) := fun x =>
    Car.tendsto_nhdsWithin_H_of_extension hGF hGc (hxb x)
  have hW : IsOpen (H \ η '' Icc 0 t) := isOpen_H.sdiff (isClosed_slit hη t)
  -- the inverse of the slit chart
  set Θ := Function.invFunOn Ft H with hΘ
  have hΘr : ∀ w ∈ H \ η '' Icc 0 t, Ft (Θ w) = w := fun w hw => hFt.bij.invOn_invFunOn.2 hw
  have hΘl : ∀ z ∈ H, Θ (Ft z) = z := fun z hz => hFt.bij.invOn_invFunOn.1 hz
  have hΘb : BijOn Θ (H \ η '' Icc 0 t) H := BijOn.symm hFt.bij.invOn_invFunOn.symm hFt.bij
  have hΘd : DifferentiableOn ℂ Θ (H \ η '' Icc 0 t) := fun w hw => by
    obtain ⟨z, hz, rfl⟩ := hFt.bij.surjOn hw
    exact (Koebe.hasDerivAt_invFunOn_of_injOn isOpen_H hFt.diff hFt.bij.injOn hz).differentiableAt.differentiableWithinAt
  set g : ℂ → ℂ := fun z => Θ (F z) with hg
  have hgm : MapsTo g H H := fun z hz => hΘb.mapsTo (hFm hz)
  have hFg : ∀ z ∈ H, Ft (g z) = F z := fun z hz => hΘr _ (hFm hz)
  obtain ⟨ψ, hψg, hψd, hψi, hψc, hψr, hψm, hψn⟩ := exists_glue (g := g) (U := U) (hΘd.comp hFd hFm)
    (fun a ha b hb h => hFi ha hb (hΘb.injOn (hFm ha) (hFm hb) h)) hgm fun x hx =>
      im_tendsto hFt.diff.continuousOn hFt.bij.mapsTo hFt.infty (eventually_mem_nhdsWithin.mono fun z hz => hgm hz) (hGU x hx)
        ((hlim x).congr' (eventually_mem_nhdsWithin.mono fun z hz => (hFg z hz).symm))
  -- boundary values of the slit chart
  have hbd : ∀ x : ℝ, x < U → Tendsto Ft (𝓝[H] (ψ x)) (𝓝 (G x)) := by
    intro x hx
    refine Tendsto.mono_left ?_ (hψn x hx)
    rw [tendsto_map'_iff]
    exact (hlim x).congr' (eventually_mem_nhdsWithin.mono fun z hz => by
      rw [Function.comp_apply, hψg hz, hFg z hz])
  have hreE : ∀ x : ℝ, x < U → ψ x = (((ψ x).re : ℝ) : ℂ) := fun x hx => Complex.ext (by simp) (by simp [hψr x hx])
  have hopen : IsOpen {z : ℂ | z.im ≠ 0 ∨ z.re < U} :=
    (isOpen_ne.preimage Complex.continuous_im).union (isOpen_lt Complex.continuous_re continuous_const)
  have hψat : ∀ x : ℝ, x < U → ContinuousAt ψ x := fun x hx =>
    (hψd.differentiableAt (hopen.mem_nhds (Or.inr (by simpa using hx)))).continuousAt
  have hunit : Tendsto Ft (𝓝[H] ((-1 : ℝ) : ℂ)) (𝓝 ((-p : ℝ) : ℂ)) := by
    have := hFt.unit; simpa [Side.sign] using this
  -- `ψ(-1) = -1`
  have h1 : ψ ((-1 : ℝ) : ℂ) = ((-1 : ℝ) : ℂ) := by
    obtain ⟨L, hL⟩ := slit_unique hη hFt.diff hFt.bij hFt.infty hΘd hΘb hΘr (neg_lt_zero.2 hp)
    have hin : ∀ {f : ℂ → ℂ}, MapsTo f H H → Tendsto f (𝓝[H] ((-1 : ℝ) : ℂ)) (𝓝 ((-p : ℝ) : ℂ)) →
        Tendsto (fun z => Θ (f z)) (𝓝[H] ((-1 : ℝ) : ℂ)) (𝓝 L) := fun hm h =>
      hL.comp (tendsto_nhdsWithin_iff.2 ⟨h, eventually_mem_nhdsWithin.mono fun z hz => hm hz⟩)
    have hn := neBot_H (-1)
    have e1 : L = ((-1 : ℝ) : ℂ) := by
      refine tendsto_nhds_unique ((hin (fun z hz => (hFt.bij.mapsTo hz).1) hunit).congr' ?_)
        (tendsto_id.mono_left nhdsWithin_le_nhds)
      exact eventually_mem_nhdsWithin.mono fun z hz => hΘl z hz
    have e2 : L = ψ ((-1 : ℝ) : ℂ) := by
      have h2 : Tendsto F (𝓝[H] ((-1 : ℝ) : ℂ)) (𝓝 ((-p : ℝ) : ℂ)) := by
        have := hlim (-1); push_cast at this ⊢; rwa [hG1] at this
      refine tendsto_nhds_unique (hin (fun z hz => (hFm hz).1) h2) ?_
      exact ((hψat (-1) (by linarith)).tendsto.mono_left nhdsWithin_le_nhds).congr'
        (eventually_mem_nhdsWithin.mono fun z hz => hψg hz)
    rw [← e2, e1]
  -- `ψ(0) = 0`
  have hz0 : ∀ x : ℝ, x < U → ψ x = 0 → x = 0 := by
    intro x hx h
    have h2 := hbd x hx
    rw [h] at h2
    have hn := neBot_H 0
    rw [Complex.ofReal_zero] at hn
    have h3 : G x = G 0 := by rw [hG0]; exact tendsto_nhds_unique h2 hFt.zero
    have := hGi (hxb x) (by simpa using hxb 0) h3
    exact_mod_cast this
  have h0 : ψ ((0 : ℝ) : ℂ) = 0 := by
    have hc : ContinuousOn (fun x : ℝ => (ψ x).re) (Icc (-1) 0) := fun x hx =>
      ((Complex.continuous_re.continuousAt.comp (hψat x (hx.2.trans_lt hU))).comp
        Complex.continuous_ofReal.continuousAt).continuousWithinAt
    rcases lt_trichotomy (ψ ((0 : ℝ) : ℂ)).re 0 with h | h | h
    · exfalso
      obtain ⟨y, hy, hyl⟩ := hFt.ray (ψ ((0 : ℝ) : ℂ)).re (by simp only [Side.sign]; linarith)
      have h2 := hbd 0 hU
      rw [hreE 0 hU] at h2
      have hn := neBot_H (ψ ((0 : ℝ) : ℂ)).re
      have h3 := tendsto_nhds_unique hyl h2
      rw [Complex.ofReal_zero, hG0] at h3
      have h4 : y = 0 := by exact_mod_cast h3
      rw [h4] at hy; simp at hy
    · rw [hreE 0 hU, h]; simp
    · obtain ⟨v, hv, hv0⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 0 by norm_num) hc
        (show (0 : ℝ) ∈ Icc (ψ ((-1 : ℝ) : ℂ)).re (ψ ((0 : ℝ) : ℂ)).re by
          rw [h1]; exact ⟨by simp, h.le⟩)
      have hvU : v < U := hv.2.trans_lt hU
      have h2 : ψ v = 0 := by rw [hreE v hvU, show (ψ v).re = 0 from hv0]; simp
      have h3 := hz0 v hvU h2
      rw [h3] at h2; exact h2
  have hext : ∀ x : ℝ, extendFrom H F x = G x := fun x =>
    extendFrom_eq (by rw [Car.closure_H_eq_Hbar]; exact hxb x) (hlim x)
  have hside : ∀ x : ℝ, -U < Side.left.sign * x ↔ x < U := fun x => by
    simp only [Side.sign]; constructor <;> intro h <;> linarith
  have hcut : cutPlane .left U = {z : ℂ | z.im ≠ 0 ∨ z.re < U} := by
    ext z; exact or_congr Iff.rfl (hside z.re)
  have hs1 : ((Side.left.sign : ℝ) : ℂ) = ((-1 : ℝ) : ℂ) := rfl
  refine ⟨ψ, ⟨hcut ▸ hψd, hcut ▸ hψi, fun z hz => by rw [hψg hz]; exact hgm hz, fun z hz => by rw [hψg hz]; exact hFg z hz,
    hcut ▸ hψc, fun x hx => hψr x ((hside x).1 hx), ?_, by simpa using h0, by rw [hs1]; exact h1,
    fun x hx => by rw [hext]; exact hbd x ((hside x).1 hx), fun h32 z hz => ?_⟩⟩
  · intro x hx y hy hxy
    exact hψm ((hside x).1 hx) ((hside y).1 hy) hxy
  · have hball : ball (0 : ℂ) U ⊆ {z : ℂ | z.im ≠ 0 ∨ z.re < U} := fun w hw =>
      Or.inr ((Complex.re_le_norm w).trans_lt (by simpa using hw))
    exact univalent_bound h32 (hψd.mono hball) (hψi.mono hball) (by simpa using h0) (e := ((-1 : ℝ) : ℂ)) (by simp) h1 hz

end MoT.S11J
