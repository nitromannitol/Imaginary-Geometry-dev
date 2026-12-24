import IGBlueprint.Lib.N27_4_DiskAtlas
import QuantumZipper.Proofs.GFF.K3.Conformal

/-!
# Node 78.1: the boundary lemma for a side chart

`Φ` maps `H` conformally onto a component of the strip `0 < re < M` off a closed set `K` and keeps infinity. At a point `p` of the edge `re = M`
off `K` the inverse map extends by reflection. So if `Φ` tends to `p` along any filter in `H`, that filter tends to one real point, and `Φ` tends
to `p` there (`bdry_point`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open QuantumZipper (H)
open Function (invFunOn invFunOn_mem invFunOn_eq)
open QuantumZipper.K3 (IsConformalOnto)

namespace IGBlueprint.Lib.N78_Muc

/-- The vertical strip. -/
def vst (M : ℝ) : Set ℂ := {w | w.re ∈ Ioo 0 M}

theorem vst_open (M : ℝ) : IsOpen (vst M) := isOpen_Ioo.preimage Complex.continuous_re

variable {M : ℝ} {K : Set ℂ} {w₀ p : ℂ} {Φ : ℂ → ℂ}

theorem H_isOpen : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

/-- The half disc at an edge point off `K` lies in every component which it meets. -/
theorem half_disc (hp : p.re = M) {r : ℝ} (hrM : r ≤ M) (hK : Disjoint (ball p r) K) {v : ℂ} (hv : v ∈ ball p r) (hv' : v.re < M)
    (hU : v ∈ connectedComponentIn (vst M \ K) w₀) : ball p r ∩ {w | w.re < M} ⊆ connectedComponentIn (vst M \ K) w₀ := by
  have hc : Convex ℝ (ball p r ∩ {w : ℂ | w.re < M}) := (convex_ball p r).inter (convex_halfSpace_re_lt M)
  have hs : ball p r ∩ {w : ℂ | w.re < M} ⊆ vst M \ K := by
    rintro w ⟨h1, h2⟩
    refine ⟨⟨?_, h2⟩, fun h => disjoint_left.1 hK h1 h⟩
    have h3 := (Complex.abs_re_le_norm (w - p)).trans_lt (by rwa [← dist_eq_norm] : ‖w - p‖ < r)
    rw [Complex.sub_re, hp, abs_lt] at h3
    linarith
  rw [connectedComponentIn_eq hU]
  exact hc.isPreconnected.subset_connectedComponentIn ⟨hv, hv'⟩ hs

/-- The imaginary part of the inverse map goes to 0 at the points off the component. -/
theorem inv_small {U : Set ℂ} (hΦ : IsConformalOnto Φ H U) (hinf : Tendsto Φ (cocompact ℂ ⊓ 𝓟 H) (cocompact ℂ)) {q : ℂ} (hq : q ∉ U)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ w in 𝓝 q, ∀ z ∈ H, Φ z = w → z.im < ε := by
  have h1 : ∀ᶠ z in cocompact ℂ, z ∈ H → ‖q‖ + 1 < ‖Φ z‖ :=
    eventually_inf_principal.1 (hinf.eventually ((tendsto_norm_cocompact_atTop (E := ℂ)).eventually_gt_atTop (‖q‖ + 1)))
  obtain ⟨C, hC, hC'⟩ := mem_cocompact.1 h1
  have hc : IsCompact (C ∩ {z : ℂ | ε ≤ z.im}) := hC.inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hs : C ∩ {z : ℂ | ε ≤ z.im} ⊆ H := fun z hz => hε.trans_le hz.2
  have hi : IsCompact (Φ '' (C ∩ {z : ℂ | ε ≤ z.im})) := hc.image_of_continuousOn (hΦ.diffOn.continuousOn.mono hs)
  have hn : q ∉ Φ '' (C ∩ {z : ℂ | ε ≤ z.im}) := by
    rintro ⟨z, hz, e⟩
    exact hq (hΦ.image_eq ▸ e ▸ mem_image_of_mem Φ (hs hz))
  filter_upwards [hi.isClosed.isOpen_compl.mem_nhds hn, ball_mem_nhds q one_pos] with w h2 h3 z hz e
  by_contra h4
  by_cases h5 : z ∈ C
  · exact h2 ⟨z, ⟨h5, not_lt.1 h4⟩, e⟩
  · have h6 : ‖q‖ + 1 < ‖Φ z‖ := hC' h5 hz
    rw [e] at h6
    rw [mem_ball, dist_eq_norm] at h3
    have := norm_le_norm_add_norm_sub q w
    rw [norm_sub_rev q w] at this
    linarith

/-- **The boundary lemma.** -/
theorem bdry_point (hK : IsClosed K) (hM : 0 < M) (hΦ : IsConformalOnto Φ H (connectedComponentIn (vst M \ K) w₀))
    (hinf : Tendsto Φ (cocompact ℂ ⊓ 𝓟 H) (cocompact ℂ)) (hp : p.re = M) (hpK : p ∉ K) {l : Filter ℂ} [l.NeBot] (hl : l ≤ 𝓟 H)
    (h : Tendsto Φ l (𝓝 p)) : ∃ ξ : ℝ, l ≤ 𝓝 (ξ : ℂ) ∧ Tendsto Φ (𝓝[H] (ξ : ℂ)) (𝓝 p) := by
  set U := connectedComponentIn (vst M \ K) w₀ with hU
  have hlH : ∀ᶠ z in l, z ∈ H := hl (mem_principal_self H)
  have hin : ∀ z ∈ H, Φ z ∈ U := fun z hz => hΦ.image_eq ▸ mem_image_of_mem Φ hz
  have hUs : ∀ w ∈ U, w.re < M := fun w hw => (connectedComponentIn_subset _ _ hw).1.2
  obtain ⟨r₀, hr₀, hr₀'⟩ := Metric.isOpen_iff.1 hK.isOpen_compl p hpK
  set r := min r₀ M with hr
  have hr0 : 0 < r := lt_min hr₀ hM
  have hdis : Disjoint (ball p r) K := disjoint_left.2 fun w hw hw' => hr₀' (ball_subset_ball (min_le_left _ _) hw) hw'
  have hnear := h.eventually (ball_mem_nhds p hr0)
  obtain ⟨z₁, hz₁, hz₁'⟩ := (hnear.and hlH).exists
  have hhd := half_disc hp (min_le_right _ _) hdis hz₁ (hUs _ (hin _ hz₁')) (hin _ hz₁')
  have hinv : ∀ w ∈ U, ∃ z ∈ H, Φ z = w := fun w hw => by rw [← hΦ.image_eq] at hw; exact hw
  set Ψ := invFunOn Φ H with hΨ
  have hΨm : ∀ w ∈ U, Ψ w ∈ H := fun w hw => invFunOn_mem (hinv w hw)
  have hΨe : ∀ w ∈ U, Φ (Ψ w) = w := fun w hw => invFunOn_eq (hinv w hw)
  have hΨΦ : ∀ z ∈ H, Ψ (Φ z) = z := fun z hz => hΦ.injOn (hΨm _ (hin z hz)) hz (hΨe _ (hin z hz))
  have hΨd : DifferentiableOn ℂ Ψ U := (QuantumZipper.K3.isConformalOnto_symm hΦ).diffOn
  -- the coordinate of the half disc
  have hmap : ∀ u ∈ ball ((0 : ℝ) : ℂ) r ∩ H, p + Complex.I * u ∈ U := by
    rintro u ⟨h1, h2⟩
    refine hhd ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm] at h1 ⊢
      rw [Complex.ofReal_zero, sub_zero] at h1
      rwa [add_sub_cancel_left, norm_mul, Complex.norm_I, one_mul]
    · have h3 : (0 : ℝ) < u.im := h2
      show (p + Complex.I * u).re < M
      simp [hp, h3]
  obtain ⟨G, g1, g2, g3, g4, g5⟩ := N27_4.exists_schwarz_inj_extension_of_im_zero (Φ := fun u => Ψ (p + Complex.I * u)) (x₀ := 0) hr0
    (hΨd.comp (by fun_prop) hmap) (fun u hu => hΨm _ (hmap u hu))
    (fun u hu v hv e => by
      have e1 := congrArg Φ e
      simp only [hΨe _ (hmap u hu), hΨe _ (hmap v hv)] at e1
      exact mul_left_cancel₀ Complex.I_ne_zero (add_left_cancel e1))
    (by
      intro t ht
      have hq : p + Complex.I * (t : ℂ) ∉ U := fun hq => by
        have := hUs _ hq
        simp [hp] at this
      have hc : Tendsto (fun u : ℂ => p + Complex.I * u) (𝓝[H] (t : ℂ)) (𝓝 (p + Complex.I * t)) :=
        ((by fun_prop : Continuous fun u : ℂ => p + Complex.I * u).tendsto _).mono_left nhdsWithin_le_nhds
      have hb : ∀ᶠ u in 𝓝[H] (t : ℂ), u ∈ ball ((0 : ℝ) : ℂ) r := mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (by
        rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        constructor <;> linarith [ht.1, ht.2]))
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [hc.eventually (inv_small hΦ hinf hq hε), hb, self_mem_nhdsWithin] with u h1 h2 h3
      have h4 := hmap u ⟨h2, h3⟩
      have h5 : 0 < (Ψ (p + Complex.I * u)).im := hΨm _ h4
      rw [Real.dist_eq, sub_zero, abs_of_pos h5]
      exact h1 _ (hΨm _ h4) (hΨe _ h4))
  have h0 : (0 : ℂ) ∈ ball ((0 : ℝ) : ℂ) r := by simpa using hr0
  have hG0 : (G 0).im = 0 := g3 0 h0 rfl
  have hcoe : ((G 0).re : ℂ) = G 0 := Complex.ext (by simp) (by simp [hG0])
  have hGa : AnalyticOnNhd ℂ G (ball ((0 : ℝ) : ℂ) r) := g1.analyticOnNhd isOpen_ball
  have hopen : ∀ ε > (0 : ℝ), ε ≤ r → G '' ball 0 ε ∈ 𝓝 (G 0) := fun ε hε hεr => by
    have hs : ball (0 : ℂ) ε ⊆ ball ((0 : ℝ) : ℂ) r := by simpa using ball_subset_ball (x := (0 : ℂ)) hεr
    have ho : IsOpen (G '' ball 0 ε) :=
      (g1.mono hs |> fun hd => QuantumZipper.K3.IsConformalOnto.isOpen_target
        (⟨isOpen_ball, hd, g5.mono hs, rfl, fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hd (g5.mono hs) hz⟩ :
          IsConformalOnto G (ball 0 ε) (G '' ball 0 ε)))
    exact ho.mem_nhds ⟨0, mem_ball_self hε, rfl⟩
  refine ⟨(G 0).re, ?_, ?_⟩ <;> rw [hcoe]
  · have h1 : Tendsto (fun z => -Complex.I * (Φ z - p)) l (𝓝 0) := by
      have := ((h.sub_const p).const_mul (-Complex.I))
      simpa using this
    have h2 : Tendsto (fun z => G (-Complex.I * (Φ z - p))) l (𝓝 (G 0)) :=
      ((g1.continuousOn.continuousAt (isOpen_ball.mem_nhds h0)).tendsto).comp h1
    refine (tendsto_id'.1 (h2.congr' ?_))
    filter_upwards [hlH, h1.eventually (isOpen_ball.mem_nhds h0)] with z hz hz'
    have e : p + Complex.I * (-Complex.I * (Φ z - p)) = Φ z := by linear_combination (-(Φ z - p)) * Complex.I_sq
    have hzH : -Complex.I * (Φ z - p) ∈ H := by
      have := hUs _ (hin z hz)
      show 0 < (-Complex.I * (Φ z - p)).im
      simp [hp, this]
    rw [g2 ⟨hz', hzH⟩]
    show Ψ _ = z
    rw [e, hΨΦ z hz]
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have h1 := hopen (min ε r) (lt_min hε hr0) (min_le_right _ _)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with ζ h2 h3
    obtain ⟨v, hv, rfl⟩ := h2
    have hvε : ‖v‖ < min ε r := by simpa using hv
    have hvr : v ∈ ball ((0 : ℝ) : ℂ) r := by simpa using hvε.trans_le (min_le_right _ _)
    have h3' : 0 < (G v).im := h3
    have hvH : v ∈ H := by
      show 0 < v.im
      rcases lt_trichotomy v.im 0 with h4 | h4 | h4
      · exact absurd (g4 v hvr h4) (by linarith)
      · exact absurd (g3 v hvr h4) h3'.ne'
      · exact h4
    rw [g2 ⟨hvr, hvH⟩]
    show dist (Φ (Ψ _)) p < ε
    rw [hΨe _ (hmap v ⟨hvr, hvH⟩), dist_eq_norm]
    simpa using hvε.trans_le (min_le_left _ _)

end IGBlueprint.Lib.N78_Muc
