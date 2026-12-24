import IGBlueprint.Lib.N78_MuaSidC
import IGBlueprint.Lib.N78_MuaRch
import InteractingSLE.Spec.Sec5.Aux61TwoSReflect

/-!
# Node 78.1, `terminal_limit`: a side domain of the strip and its chart

`Sd m Y M Ω Φ`: `Ω` is a part of the strip `0 < re < m` which contains the far upper part and the half discs at the points of the edge above the height `Y`; `Φ` maps
`H` onto `Ω` and keeps infinity. `Sd.im_zero`: the inverse chart tends to the real line at the boundary of `Ω`. `Sd.top`: it tends to infinity at the upper end
(the proof is that of `top_end` of the other group, N78_MuaSidC).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped Real

namespace IGBlueprint.Lib.N78_Mxm

open IGBlueprint
open IGBlueprint.E3.Piece (expStrip cay expStrip_mem expStrip_inj expStrip_surj norm_expStrip cay_at cay_lt cay_near cay_inf exp_tendsto neBot_inf)

/-- A side domain with its chart. -/
structure Sd (m Y M : ℝ) (Ω : Set ℂ) (Φ : ℂ → ℂ) : Prop where
  pos : 0 < m
  sub : ∀ w ∈ Ω, 0 < w.re ∧ w.re < m
  conf : QuantumZipper.K3.IsConformalOnto Φ H Ω
  inf : Tendsto Φ (cocompact ℂ ⊓ 𝓟 H) (cocompact ℂ)
  low : ∀ w ∈ Ω, -M ≤ w.im
  high : ∀ w : ℂ, 0 < w.re → w.re < m → M < w.im → w ∈ Ω
  edge : ∀ y : ℝ, Y < y → ∃ δ > 0, ∀ w : ℂ, dist w ((m : ℂ) + y * Complex.I) < δ → w.re < m → w ∈ Ω

variable {m Y M : ℝ} {Ω : Set ℂ} {Φ : ℂ → ℂ}

/-- The inverse chart. -/
def Kin (Φ : ℂ → ℂ) : ℂ → ℂ := invFunOn Φ H

namespace Sd

theorem mem (S : Sd m Y M Ω Φ) {z : ℂ} (hz : z ∈ H) : Φ z ∈ Ω := by rw [← S.conf.image_eq]; exact ⟨z, hz, rfl⟩

theorem kin_mem (S : Sd m Y M Ω Φ) {w : ℂ} (hw : w ∈ Ω) : Kin Φ w ∈ H ∧ Φ (Kin Φ w) = w := by
  have h : ∃ z ∈ H, Φ z = w := by have := hw; rwa [← S.conf.image_eq] at this
  exact ⟨invFunOn_mem h, invFunOn_eq h⟩

theorem kin_left (S : Sd m Y M Ω Φ) {z : ℂ} (hz : z ∈ H) : Kin Φ (Φ z) = z := S.conf.injOn.leftInvOn_invFunOn hz

theorem kin_diff (S : Sd m Y M Ω Φ) : DifferentiableOn ℂ (Kin Φ) Ω := by
  have hB : SupercriticalConformalCovariance.IsConformalBijection Φ QuantumZipper.H Ω :=
    ⟨S.conf.diffOn, by have := S.conf.injOn.bijOn_image; rwa [S.conf.image_eq] at this⟩
  exact (InteractingSLE.isConformalBijection_invFunOn QuantumZipper.isOpen_H hB).1

theorem kin_inj (S : Sd m Y M Ω Φ) : InjOn (Kin Φ) Ω := fun a ha b hb e => by
  rw [← (S.kin_mem ha).2, ← (S.kin_mem hb).2, e]

/-- Bounded points of the domain have bounded places in the chart. -/
theorem bdd (S : Sd m Y M Ω Φ) (C : ℝ) : ∃ R : ℝ, ∀ w ∈ Ω, ‖w‖ ≤ C → ‖Kin Φ w‖ ≤ R := by
  have h1 : Φ ⁻¹' (closedBall 0 C)ᶜ ∈ cocompact ℂ ⊓ 𝓟 H := S.inf (isCompact_closedBall (0 : ℂ) C).compl_mem_cocompact
  obtain ⟨K, hK, h2⟩ := mem_cocompact.1 (mem_inf_principal.1 h1)
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine ⟨R, fun w hw hC => ?_⟩
  by_contra hn
  have h3 : Kin Φ w ∈ Kᶜ := fun h => hn (mem_closedBall_zero_iff.1 (hR h))
  have h4 := h2 h3 (S.kin_mem hw).1
  exact h4 (by show Φ (Kin Φ w) ∈ _; rw [(S.kin_mem hw).2]; exact mem_closedBall_zero_iff.2 hC)

/-- **At the boundary the inverse chart tends to the real line.** -/
theorem im_zero (S : Sd m Y M Ω Φ) {X : Type*} {l : Filter X} {φ : X → ℂ} {q : ℂ} (h : Tendsto φ l (𝓝 q)) (hm : ∀ᶠ x in l, φ x ∈ Ω) (hq : q ∉ Ω) :
    Tendsto (fun x => (Kin Φ (φ x)).im) l (𝓝 0) := by
  obtain ⟨R, hR⟩ := S.bdd (‖q‖ + 1)
  refine tendsto_order.2 ⟨fun a ha => hm.mono fun x hx => ha.trans (show 0 < (Kin Φ (φ x)).im from (S.kin_mem hx).1), fun ε hε => ?_⟩
  have hCs : closedBall (0 : ℂ) R ∩ {z | ε ≤ z.im} ⊆ H := fun z hz => hε.trans_le hz.2
  have hC : IsCompact (closedBall (0 : ℂ) R ∩ {z | ε ≤ z.im}) := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have h1 := (hC.image_of_continuousOn (S.conf.diffOn.continuousOn.mono hCs)).isClosed.isOpen_compl.mem_nhds
    (show q ∈ (Φ '' (closedBall (0 : ℂ) R ∩ {z | ε ≤ z.im}))ᶜ from fun ⟨z, hz, e⟩ => hq (e ▸ S.mem (hCs hz)))
  have h2 : ∀ᶠ x in l, ‖φ x‖ < ‖q‖ + 1 := h.norm.eventually (gt_mem_nhds (by linarith))
  filter_upwards [h.eventually h1, h2, hm] with x h3 h4 h5
  by_contra hn
  exact h3 ⟨Kin Φ (φ x), ⟨mem_closedBall_zero_iff.2 (hR _ h5 h4.le), not_lt.1 hn⟩, (S.kin_mem h5).2⟩

/-- **At the upper end the inverse chart tends to infinity.** -/
theorem top (S : Sd m Y M Ω Φ) (R : ℝ) : ∃ T : ℝ, ∀ w ∈ Ω, T < w.im → R < ‖Kin Φ w‖ := by
  have hm := S.pos
  have hmaps : ∀ z ∈ H, 0 < (Φ z).re ∧ (Φ z).re < m ∧ -M ≤ (Φ z).im := fun z hz =>
    ⟨(S.sub _ (S.mem hz)).1, (S.sub _ (S.mem hz)).2, S.low _ (S.mem hz)⟩
  have hr0 : 0 < Real.exp (-(π / m * M)) := Real.exp_pos _
  set G : ℂ → ℂ := fun z => expStrip m (Φ z) with hGdef
  have hGH : ∀ z ∈ H, G z ∈ H := fun z hz => expStrip_mem hm (hmaps z hz).1 (hmaps z hz).2.1
  have hGinj : InjOn G H := fun a ha b hb e =>
    S.conf.injOn ha hb (expStrip_inj hm (hmaps a ha).1 (hmaps a ha).2.1 (hmaps b hb).1 (hmaps b hb).2.1 e)
  have hGd : DifferentiableOn ℂ G H := by
    have : Differentiable ℂ (expStrip m) := by unfold expStrip; fun_prop
    exact this.comp_differentiableOn S.conf.diffOn
  have hdisk : halfDisk (Real.exp (-(π / m * M))) ⊆ G '' H := by
    intro ζ hζ
    rw [N30_2Fin.mem_halfDisk] at hζ
    obtain ⟨w, h1, h2, h3, e⟩ := expStrip_surj hm hζ.1 hζ.2
    exact ⟨Kin Φ w, (S.kin_mem (S.high w h1 h2 h3)).1, by show expStrip m (Φ (Kin Φ w)) = ζ; rw [(S.kin_mem (S.high w h1 h2 h3)).2, e]⟩
  have hB : SupercriticalConformalCovariance.IsConformalBijection G QuantumZipper.H (G '' QuantumZipper.H) := ⟨hGd, hGinj.bijOn_image⟩
  have hF := InteractingSLE.isConformalBijection_invFunOn QuantumZipper.isOpen_H hB
  set F := invFunOn G QuantumZipper.H with hFdef
  have hFH : ∀ ζ ∈ G '' H, F ζ ∈ H := fun ζ hζ => hF.2.mapsTo hζ
  have hGF : ∀ ζ ∈ G '' H, G (F ζ) = ζ := fun ζ hζ => Function.invFunOn_eq hζ
  have hFG : ∀ z ∈ H, F (G z) = z := fun z hz => hGinj.leftInvOn_invFunOn hz
  have hΘd : DifferentiableOn ℂ (fun ζ => cay (F ζ)) (halfDisk (Real.exp (-(π / m * M)))) := by
    intro ζ hζ
    have hz := hFH ζ (hdisk hζ)
    exact DifferentiableAt.comp_differentiableWithinAt ζ (cay_at (le_of_lt (show (0 : ℝ) < (F ζ).im from hz))) ((hF.1 ζ (hdisk hζ)).mono hdisk)
  have hΘm : MapsTo (fun ζ => cay (F ζ)) (halfDisk (Real.exp (-(π / m * M)))) (ball 0 1) :=
    fun ζ hζ => mem_ball_zero_iff.2 (cay_lt (hFH ζ (hdisk hζ)))
  have hbd : ∀ x' ∈ Ioo (-Real.exp (-(π / m * M))) (Real.exp (-(π / m * M))), Tendsto (fun ζ => ‖cay (F ζ)‖) (𝓝[QuantumZipper.H] (x' : ℂ)) (𝓝 1) := by
    intro x' hx'
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hδ0 : 0 < ε / 8 := by positivity
    set C : Set ℂ := closedBall 0 (2 * (1 / (ε / 8))) ∩ {z | ε / 8 ≤ z.im} with hC
    have hKH : C ⊆ H := fun z hz => lt_of_lt_of_le hδ0 hz.2
    have hKc : IsCompact C := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
    have hx'K : (x' : ℂ) ∉ G '' C := by
      rintro ⟨z, hz, e⟩
      have h0 : (0 : ℝ) < (G z).im := hGH z (hKH hz)
      rw [e, Complex.ofReal_im] at h0
      exact lt_irrefl _ h0
    have hnb := (hKc.image_of_continuousOn (hGd.continuousOn.mono hKH)).isClosed.isOpen_compl.mem_nhds hx'K
    filter_upwards [N30_2Fin.halfDisk_mem_nhdsWithin hx', mem_nhdsWithin_of_mem_nhds hnb] with ζ hζ hζK
    have hz := hFH _ (hdisk hζ)
    have hz' : 0 < (F ζ).im := hz
    have hcond : (F ζ).im < ε / 8 ∨ 1 / (ε / 8) < |(F ζ).re| ∨ 1 / (ε / 8) < (F ζ).im := by
      by_contra hc
      simp only [not_or, not_lt] at hc
      refine hζK ⟨F ζ, ⟨mem_closedBall_zero_iff.2 ?_, hc.1⟩, hGF ζ (hdisk hζ)⟩
      have := Complex.norm_le_abs_re_add_abs_im (F ζ)
      rw [abs_of_pos hz'] at this
      linarith [hc.2.1, hc.2.2]
    have h1 := cay_near hδ0 hz hcond
    have h2 := cay_lt hz
    show dist ‖cay (F ζ)‖ 1 < ε
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith
  obtain ⟨ω, -, hω, -⟩ := N30_2Fin.boundary_value hr0 hΘd hΘm hbd
  have hT1 : Tendsto G (cocompact ℂ ⊓ 𝓟 QuantumZipper.H) (𝓝[QuantumZipper.H] 0) :=
    exp_tendsto hm (eventually_inf_principal.2 (Eventually.of_forall fun z hz => hmaps z hz)) S.inf
  have hc1 : Tendsto cay (cocompact ℂ ⊓ 𝓟 QuantumZipper.H) (𝓝 ω) :=
    (hω.comp hT1).congr' (eventually_inf_principal.2 (Eventually.of_forall fun z hz => by
      show cay (F (G z)) = cay z
      rw [hFG z hz]))
  have : (cocompact ℂ ⊓ 𝓟 QuantumZipper.H).NeBot := neBot_inf
  have e1 : ω = 1 := tendsto_nhds_unique hc1 cay_inf
  rw [e1] at hω
  -- a place with bounded norm has its Cayley image away from `1`
  have hR : 0 < 2 / (|R| + 2) := by positivity
  have h3 := (Metric.tendsto_nhds.1 hω) _ hR
  obtain ⟨δ, hδ, h4⟩ := Metric.mem_nhdsWithin_iff.1 h3
  have hκ : 0 < π / m := div_pos Real.pi_pos hm
  refine ⟨-(Real.log δ) / (π / m), fun w hw ht => ?_⟩
  obtain ⟨a1, a2⟩ := S.kin_mem hw
  have h5 : expStrip m w ∈ ball (0 : ℂ) δ := by
    rw [mem_ball_zero_iff, norm_expStrip, ← Real.lt_log_iff_exp_lt hδ]
    have := (div_lt_iff₀ hκ).1 ht
    linarith
  have h6 := h4 ⟨h5, expStrip_mem hm (S.sub w hw).1 (S.sub w hw).2⟩
  have h7 : F (expStrip m w) = Kin Φ w := by
    have := hFG _ a1
    rwa [show G (Kin Φ w) = expStrip m w by show expStrip m (Φ (Kin Φ w)) = _; rw [a2]] at this
  have h6 : dist (cay (F (expStrip m w))) 1 < 2 / (|R| + 2) := h6
  rw [h7] at h6
  set z := Kin Φ w with hz
  have hz0 : z + Complex.I ≠ 0 := E3.Piece.cay_ne (le_of_lt (show (0 : ℝ) < z.im from a1))
  have h8 : cay z - 1 = -(2 * Complex.I) / (z + Complex.I) := by
    unfold cay; rw [div_sub_one hz0]; congr 1; ring
  rw [dist_eq_norm, h8, norm_div, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat] at h6
  have hn : 0 < ‖z + Complex.I‖ := norm_pos_iff.2 hz0
  have h9 : |R| + 2 < ‖z + Complex.I‖ := by
    rw [div_lt_div_iff_of_pos_left two_pos hn (by positivity)] at h6; exact h6
  have h10 : ‖z + Complex.I‖ ≤ ‖z‖ + 1 := (norm_add_le _ _).trans (by rw [Complex.norm_I])
  linarith [le_abs_self R]

end Sd

end IGBlueprint.Lib.N78_Mxm
