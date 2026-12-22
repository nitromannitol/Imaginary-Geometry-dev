import IGBlueprint.Lib.N74_1CollarBase
import IGBlueprint.Lib.N74_1Chart

/-!
# Node 74.1, (D3): univalence across a collar of an arc, and the comparison of chords

(IG.tex, proof of Lemma "The derivative at the seed": "Thus `h F_v` is defined inside a
fixed-width collar of `A_v` and avoids zero there … Reflection gives univalence across `A_v` …
Koebe distortion on a bounded chain of disks therefore gives `|h F_v(A_v)| ≍ |(h F_v)'(o_v)|`".)

* `collar`: a map of the disc into the disc, univalent and nonvanishing near an arc of the circle,
  with boundary values of modulus one along the arc, extends univalently across a collar of the
  arc of half the width (Schwarz reflection `z ↦ 1 / conj z`);
* `chord_comparable`: for a univalent map on a collar, the chord between the images of the ends of
  the arc is comparable with the derivative at any point of the arc;
* `deriv_eq_of_eqOn`: two maps analytic at a circle point that agree on the inner half of a disc
  about it have the same derivative there.
-/

open Set Filter Topology Metric ComplexConjugate
open scoped Real

namespace IGBlueprint.Lib.N74_1Collar

open IGBlueprint IGBlueprint.Lib.N74_1Full IGBlueprint.Lib.N74_1Refl IGBlueprint.Lib.N74_1Chart

local notation "D" => ball (0 : ℂ) 1

/-! ### The collar for the chart transition of a ray -/

section Ray

variable {e : PlaneRay} (hg : e.generated) (ht : Tendsto e.η atTop (Bornology.cobounded ℂ))
  (hs : e.path.Simple) (hA : e.path ∈ properCurves) {G : SphereMap}
  (hG : Extended G disc e.path.traceᶜ)
include hg ht hs hA hG

/-- **Univalence of the chart transition across a collar**, given clearance of the whole trace
and of the centre of the chart. -/
theorem collar_ray (v : ℝ) {α β δ : ℝ} (hδ : 0 < δ)
    (hclr : ∀ z ∈ D ∩ V α β (3 * δ),
      e.inv v (pt z) ∈ e.path.traceᶜ ∧ e.inv v (pt z) ≠ G (pt 0)) :
    ∃ Ψ : ℂ → ℂ, DifferentiableOn ℂ Ψ (V α β δ) ∧ InjOn Ψ (V α β δ) ∧
      EqOn Ψ (localCoord (InverseOn G disc ∘ e.inv v)) (D ∩ V α β δ) := by
  classical
  set ψ := localCoord (InverseOn G disc ∘ e.inv v) with hψdef
  set W := D ∩ V α β (3 * δ) with hW
  have hWo : IsOpen W := isOpen_ball.inter (isOpen_V _ _ _)
  have hne : ∀ z ∈ W, e.inv v (pt z) ≠ pole := fun z hz h =>
    (hclr z hz).1 (h ▸ N74_1Access.pole_mem_trace hA)
  have hψU : ∀ z ∈ W, ψ z ∈ D ∧ G (pt (ψ z)) = e.inv v (pt z) := fun z hz => by
    have hzt := (hclr z hz).1
    set w := value (e.inv v (pt z))
    have hw : e.inv v (pt z) = pt w := (pt_value (hne z hz)).symm
    rw [hw] at hzt
    obtain ⟨q, hq, hqi, hGq⟩ := chi_spec hG hzt
    have hl : ψ z = q := by
      show value (InverseOn G disc (e.inv v (pt z))) = q
      rw [hw, hqi]; rfl
    rw [hl, hw]; exact ⟨hq, hGq⟩
  have hext_v := (N74_1Scale.inv_spec hg v).1.1
  have hhd := chart_differentiableOn hA hG
  have hhi := chart_injOn hA hG
  have hψW : ∀ z ∈ W, ψ z ∈ D ∧ localCoord G (ψ z) = localCoord (e.inv v) z := by
    intro z hz
    obtain ⟨h1, h2⟩ := hψU z hz
    refine ⟨h1, ?_⟩
    show value (G (pt (ψ z))) = value (e.inv v (pt z))
    rw [h2]
  have hψd : DifferentiableOn ℂ ψ W := by
    intro z hz
    obtain ⟨hzW, hhz⟩ := hψW z hz
    have hk : DifferentiableAt ℂ (localCoord (e.inv v)) z :=
      hext_v.1.2.2.2.2 z (mem_disc hz.1) (hne z hz)
    have hinv := QuantumZipper.CA.Koebe.hasDerivAt_invFunOn_of_injOn isOpen_ball hhd hhi hzW
    rw [hhz] at hinv
    have heq : (Function.invFunOn (localCoord G) D ∘ localCoord (e.inv v)) =ᶠ[𝓝 z] ψ := by
      filter_upwards [hWo.mem_nhds hz] with z' hz'
      obtain ⟨hW', hh'⟩ := hψW z' hz'
      show Function.invFunOn (localCoord G) D (localCoord (e.inv v) z') = ψ z'
      rw [← hh']; exact hhi.leftInvOn_invFunOn hW'
    exact ((hinv.comp z hk.hasDerivAt).differentiableAt.congr_of_eventuallyEq
      heq.symm).differentiableWithinAt
  have hsub : D ∩ V α β (2 * δ) ⊆ W := inter_subset_inter_right _ (V_mono (by linarith))
  refine collar hδ (hψd.mono hsub) (fun z hz => (hψU z (hsub hz)).1) ?_ ?_ ?_
  · intro z hz z' hz' h
    have h1 := (hψU z (hsub hz)).2
    have h2 := (hψU z' (hsub hz')).2
    rw [h] at h1
    exact OnePoint.coe_injective ((bij hg ht hs v).injOn (mem_disc hz.1) (mem_disc hz'.1)
      (h1.symm.trans h2))
  · intro z hz h0
    apply (hclr z (hsub hz)).2
    rw [← (hψU z (hsub hz)).2, h0]
  · intro z₀ hz₀1 hz₀
    have hball : ball z₀ δ ⊆ V α β (3 * δ) := by
      have := ball_subset_V_add (r' := δ) hz₀
      rwa [show 2 * δ + δ = 3 * δ by ring] at this
    set U := D ∩ ball z₀ δ with hU
    have hUW : U ⊆ W := fun z hz => ⟨hz.1, hball hz.2⟩
    have hcl : z₀ ∈ closure U := by
      have := (isOpen_ball (x := z₀) (ε := δ)).inter_closure (t := D)
        ⟨mem_ball_self hδ, by rw [closure_ball _ one_ne_zero]; exact mem_closedBall_zero_iff.2 hz₀1.le⟩
      rwa [inter_comm] at this
    obtain ⟨c, hc, hcz⟩ := circle_mem hg ht hs v hz₀1
    have hb : ∀ q ∈ D, G (pt q) ≠ e.inv v (pt z₀) := by
      intro q hq hqb
      apply hG.1.2.2.1.mapsTo (mem_disc hq)
      rw [hqb]
      exact pt_trace_subset hg ht v (circle_mem hg ht hs v hz₀1)
    have hUB : U ⊆ closedBall 0 1 := fun z hz => ball_subset_closedBall hz.1
    obtain ⟨L, hL1, -, hL⟩ := tendsto_of_fiber (chart_contOn hG)
      (fun a a' h => by
        show ∃ β ∈ Ioo a a', G (pt (cis β)) ≠ e.inv v (pt z₀)
        rw [← hcz]; exact not_const_chart hA hG c h)
      ((convex_ball _ _).inter (convex_ball _ _)) hcl (hψd.continuousOn.mono hUW)
      (fun z hz => (hψU z (hUW hz)).1) (G := fun z => e.inv v (pt z))
      ((contOn hg v z₀ (mem_closedBall_zero_iff.2 hz₀1.le)).mono_left (nhdsWithin_mono _ hUB))
      (fun z hz => (hψU z (hUW hz)).2) hb
    refine ⟨L, hL1, ?_⟩
    rwa [nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z₀ hδ))] at hL

end Ray

/-! ### (D3) from arcs with clearance -/

/-- An arc `cis '' [α, β]` through the seed access `cis θ` of the cut `v`, with ends at least `δ`
apart, whose collar of width `3δ` the transition at `v` carries off the whole trace and off the
centre of the chart `G`. -/
def ArcAt (e : PlaneRay) (G : SphereMap) (v δ α β θ : ℝ) : Prop :=
  α ≤ θ ∧ θ ≤ β ∧ β - α ≤ 2 * π ∧ cis θ = N74_1Ray.seed e v ∧ δ ≤ ‖cis β - cis α‖ ∧
    ∀ z ∈ D ∩ V α β (3 * δ), e.inv v (pt z) ∈ e.path.traceᶜ ∧ e.inv v (pt z) ≠ G (pt 0)

/-- **(D3) in arc form.** Uniformly, for some chart and its four accesses: arcs about both seeds
with uniform clearance; at the inner cut the transition carries the ends of the arc to the two
accesses of `p` (in either order); at the outer cut it carries them to points a uniform distance apart; and the
accesses of `b` are a uniform distance from each other and from those of `p`. -/
def ArcData (B : Set Curve) : Prop :=
  ∃ δ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ e : PlaneRay,
    e.generated → Tendsto e.η atTop (Bornology.cobounded ℂ) → e.path.Simple →
    e.path.map (dilation (Real.exp n)) ∈ B →
    e.path.map (dilation (Real.exp (-(n : ℝ)))) ∈ B →
    ∃ (G : SphereMap) (p₁ p₂ b₁ b₂ : ℂ), ChartData e n G p₁ p₂ b₁ b₂ ∧
      c ≤ ‖b₁ - b₂‖ ∧ c ≤ ‖p₁ - b₁‖ ∧ c ≤ ‖p₂ - b₂‖ ∧
      (∃ α β θ : ℝ, ArcAt e G (-(n : ℝ)) δ α β θ ∧
        ((Tendsto (localCoord (InverseOn G disc ∘ e.inv (-(n : ℝ)))) (𝓝[D] (cis α)) (𝓝 p₁) ∧
          Tendsto (localCoord (InverseOn G disc ∘ e.inv (-(n : ℝ)))) (𝓝[D] (cis β)) (𝓝 p₂)) ∨
         (Tendsto (localCoord (InverseOn G disc ∘ e.inv (-(n : ℝ)))) (𝓝[D] (cis α)) (𝓝 p₂) ∧
          Tendsto (localCoord (InverseOn G disc ∘ e.inv (-(n : ℝ)))) (𝓝[D] (cis β)) (𝓝 p₁)))) ∧
      (∃ α β θ : ℝ, ArcAt e G n δ α β θ ∧ ∃ q₁ q₂ : ℂ,
        Tendsto (localCoord (InverseOn G disc ∘ e.inv n)) (𝓝[D] (cis α)) (𝓝 q₁) ∧
        Tendsto (localCoord (InverseOn G disc ∘ e.inv n)) (𝓝[D] (cis β)) (𝓝 q₂) ∧
        c ≤ ‖q₁ - q₂‖)

section Ray

variable {e : PlaneRay} (hg : e.generated) (ht : Tendsto e.η atTop (Bornology.cobounded ℂ))
  (hs : e.path.Simple) (hA : e.path ∈ properCurves) {G : SphereMap}
  (hG : Extended G disc e.path.traceᶜ)
include hg ht hs hA hG

/-- **The derivative at the seed against the chord of the arc.** -/
theorem arc_deriv (v : ℝ) {δ α β θ : ℝ} (hδ : 0 < δ) (harc : ArcAt e G v δ α β θ) {q₁ q₂ : ℂ}
    (hq₁ : Tendsto (localCoord (InverseOn G disc ∘ e.inv v)) (𝓝[D] (cis α)) (𝓝 q₁))
    (hq₂ : Tendsto (localCoord (InverseOn G disc ∘ e.inv v)) (𝓝[D] (cis β)) (𝓝 q₂))
    {ψ : ℂ → ℂ} (hψ : EqOn ψ (localCoord (InverseOn G disc ∘ e.inv v))
      (pt ⁻¹' (e.inv v ⁻¹' e.path.traceᶜ) ∩ IGBlueprint.D))
    (hψa : AnalyticAt ℂ ψ (N74_1Ray.seed e v)) :
    ‖q₂ - q₁‖ ≤ Kc δ * ‖deriv ψ (N74_1Ray.seed e v)‖ ∧
      ‖deriv ψ (N74_1Ray.seed e v)‖ ≤ Kc δ * ‖q₂ - q₁‖ ∧ ‖q₁‖ ≤ 1 ∧ ‖q₂‖ ≤ 1 := by
  obtain ⟨hαθ, hθβ, h2π, hseed, hsep, hclr⟩ := harc
  set T := localCoord (InverseOn G disc ∘ e.inv v) with hT
  obtain ⟨Ψ, hΨd, hΨi, hΨeq⟩ := collar_ray hg ht hs hA hG v hδ hclr
  have hVo := isOpen_V α β δ
  have hab : α ≤ β := hαθ.trans hθβ
  have hmem : ∀ φ ∈ Icc α β, cis φ ∈ V α β δ := fun φ hφ => ball_subset_V hφ (mem_ball_self hδ)
  have hcl : ∀ φ : ℝ, (𝓝[D] (cis φ)).NeBot := fun φ => mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [closure_ball _ one_ne_zero]; exact mem_closedBall_zero_iff.2 (norm_cis' φ).le)
  have hlim : ∀ φ ∈ Icc α β, ∀ q, Tendsto T (𝓝[D] (cis φ)) (𝓝 q) → Ψ (cis φ) = q := by
    intro φ hφ q hq
    haveI := hcl φ
    have h1 : Tendsto Ψ (𝓝[D] (cis φ)) (𝓝 (Ψ (cis φ))) :=
      (hΨd.differentiableAt (hVo.mem_nhds (hmem φ hφ))).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have h2 : Ψ =ᶠ[𝓝[D] (cis φ)] T :=
      Filter.mem_of_superset (inter_mem_nhdsWithin D (hVo.mem_nhds (hmem φ hφ)))
        fun z hz => hΨeq hz
    exact tendsto_nhds_unique (h1.congr' h2) hq
  -- the values of the transition lie in the disc
  have hTD : ∀ z ∈ D ∩ V α β (3 * δ), ‖T z‖ ≤ 1 := by
    intro z hz
    have hzt := (hclr z hz).1
    have hne : e.inv v (pt z) ≠ pole := fun h => hzt (h ▸ N74_1Access.pole_mem_trace hA)
    have hw : e.inv v (pt z) = pt (value (e.inv v (pt z))) := (pt_value hne).symm
    rw [hw] at hzt
    obtain ⟨q, hq, hqi, -⟩ := chi_spec hG hzt
    have : T z = q := by
      show value (InverseOn G disc (e.inv v (pt z))) = q
      rw [hw, hqi]; rfl
    rw [this]; exact (mem_ball_zero_iff.1 hq).le
  have hqn : ∀ φ ∈ Icc α β, ∀ q, Tendsto T (𝓝[D] (cis φ)) (𝓝 q) → ‖q‖ ≤ 1 := by
    intro φ hφ q hq
    haveI := hcl φ
    refine le_of_tendsto hq.norm (Filter.mem_of_superset (inter_mem_nhdsWithin D
      ((isOpen_V α β (3 * δ)).mem_nhds (V_mono (by linarith) (hmem φ hφ)))) fun z hz => hTD z hz)
  have hα : α ∈ Icc α β := ⟨le_rfl, hab⟩
  have hβ : β ∈ Icc α β := ⟨hab, le_rfl⟩
  have h1 := hlim α hα q₁ hq₁
  have h2 := hlim β hβ q₂ hq₂
  obtain ⟨c1, c2⟩ := chord_comparable hΨd hΨi hδ (fun φ hφ => ball_subset_V hφ) hab h2π hsep
    ⟨hαθ, hθβ⟩
  rw [h1, h2] at c1 c2
  have hθn : ‖cis θ‖ = 1 := norm_cis' θ
  have hΨa : AnalyticAt ℂ Ψ (cis θ) := Complex.analyticAt_iff_eventually_differentiableAt.2
    (eventually_of_mem (hVo.mem_nhds (hmem θ ⟨hαθ, hθβ⟩)) fun z hz =>
      hΨd.differentiableAt (hVo.mem_nhds hz))
  have hder : deriv ψ (N74_1Ray.seed e v) = deriv Ψ (cis θ) := by
    rw [← hseed]
    refine deriv_eq_of_eqOn hθn hδ (by rw [hseed]; exact hψa) hΨa fun z hz => ?_
    have hzV : z ∈ V α β δ := ball_subset_V ⟨hαθ, hθβ⟩ hz.2
    have hzt := (hclr z ⟨hz.1, V_mono (by linarith) hzV⟩).1
    rw [hψ ⟨hzt, hz.1⟩, hΨeq ⟨hz.1, hzV⟩]
  rw [hder]
  exact ⟨c1, c2, hqn α hα q₁ hq₁, hqn β hβ q₂ hq₂⟩

end Ray

theorem norm_sub_le_two {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x - y‖ ≤ 2 := by
  linarith [norm_sub_le x y]

/-- **`UnifComparison` from arcs with clearance.** -/
theorem unif_of_arcData (B : Set Curve) (hs : B ⊆ properCurves ∩ {c | c.Simple})
    (h : ArcData B) : UnifComparison B := by
  obtain ⟨δ, hδ, c, hc, N, hD⟩ := h
  set K := Kc δ with hKdef
  have hK : 0 < K := Kc_pos hδ
  set C := 1 + 2 * K + K / c + 4 * K / c + 2 * K / c ^ 2 with hCdef
  have hKc : 0 < K / c := div_pos hK hc
  have h4Kc : 0 < 4 * K / c := by positivity
  have h2Kc : 0 < 2 * K / c ^ 2 := by positivity
  have hC1 : 1 < C := by linarith
  have hC0 : 0 < C := by linarith
  refine ⟨C, hC1, N, fun n hn e hg ht hsimp h1 h2 => ?_⟩
  obtain ⟨G, p₁, p₂, b₁, b₂, hdat, hb12, hpb1, hpb2, ⟨αs, βs, θs, harcs, hp⟩,
    ⟨αt, βt, θt, harct, q₁, q₂, hq1, hq2, hq12⟩⟩ := hD n hn e hg ht hsimp h1 h2
  have hA : e.path ∈ properCurves :=
    N74_1Prop.mem_properCurves_of_map hsimp (Real.exp_pos _).ne' (hs h1).1
  refine ⟨G, p₁, p₂, b₁, b₂, hdat, fun ψs ψt hψs hψsa hψt hψta => ?_⟩
  have hss : ‖p₂ - p₁‖ ≤ Kc δ * ‖deriv ψs (N74_1Ray.seed e (-(n : ℝ)))‖ ∧
      ‖deriv ψs (N74_1Ray.seed e (-(n : ℝ)))‖ ≤ Kc δ * ‖p₂ - p₁‖ := by
    rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · obtain ⟨s1, s2, -, -⟩ := arc_deriv hg ht hsimp hA hdat.1 _ hδ harcs hp1 hp2 hψs hψsa
      exact ⟨s1, s2⟩
    · obtain ⟨s1, s2, -, -⟩ := arc_deriv hg ht hsimp hA hdat.1 _ hδ harcs hp1 hp2 hψs hψsa
      rw [norm_sub_rev] at s1 s2
      exact ⟨s1, s2⟩
  obtain ⟨s1, s2⟩ := hss
  obtain ⟨t1, t2, hq1n, hq2n⟩ := arc_deriv hg ht hsimp hA hdat.1 _ hδ harct hq1 hq2 hψt hψta
  have hn : ∀ z ∈ ({p₁, p₂, b₁, b₂} : Set ℂ), ‖z‖ ≤ 1 := fun z hz => by
    have := hdat.2.1 z hz
    change z ∈ frontier (ball (0 : ℂ) 1) at this
    rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at this
    exact this.le
  have np1 := hn p₁ (by simp)
  have np2 := hn p₂ (by simp)
  have nb1 := hn b₁ (by simp)
  have nb2 := hn b₂ (by simp)
  set ds := ‖deriv ψs (N74_1Ray.seed e (-(n : ℝ)))‖ with hds
  set dt := ‖deriv ψt (N74_1Ray.seed e n)‖ with hdt
  set P := ‖p₁ - p₂‖ with hP
  have hP' : ‖p₂ - p₁‖ = P := norm_sub_rev _ _
  rw [hP'] at s1 s2
  have hq' : ‖q₂ - q₁‖ = ‖q₁ - q₂‖ := norm_sub_rev _ _
  rw [hq'] at t1 t2
  have hP0 : 0 ≤ P := norm_nonneg _
  have hds0 : 0 ≤ ds := norm_nonneg _
  have hdt0 : 0 ≤ dt := norm_nonneg _
  set X := ‖p₁ - b₁‖ with hX
  set Y := ‖p₂ - b₂‖ with hY
  set Bb := ‖b₁ - b₂‖ with hBb
  have hX2 : X ≤ 2 := norm_sub_le_two np1 nb1
  have hY2 : Y ≤ 2 := norm_sub_le_two np2 nb2
  have hB2 : Bb ≤ 2 := norm_sub_le_two nb1 nb2
  have hXY : 0 < X * Y := mul_pos (hc.trans_le hpb1) (hc.trans_le hpb2)
  have hXY4 : X * Y ≤ 4 := by nlinarith [hc.trans_le hpb1, hc.trans_le hpb2]
  have hXYc : c ^ 2 ≤ X * Y := by nlinarith [hc.trans_le hpb1, hc.trans_le hpb2]
  have hcr : crossR p₁ p₂ b₁ b₂ = P * Bb / (X * Y) := rfl
  -- the cross ratio against the chord of the `p`-accesses
  have hlow : P * c / 4 ≤ crossR p₁ p₂ b₁ b₂ := by
    rw [hcr, le_div_iff₀ hXY]
    have : P * c * (X * Y) ≤ P * c * 4 := mul_le_mul_of_nonneg_left hXY4 (by positivity)
    have : P * c ≤ P * Bb := mul_le_mul_of_nonneg_left hb12 hP0
    linarith
  have hup : crossR p₁ p₂ b₁ b₂ ≤ 2 * P / c ^ 2 := by
    rw [hcr, div_le_iff₀ hXY]
    have hc2 : 0 < c ^ 2 := by positivity
    have e1 : 2 * P / c ^ 2 * c ^ 2 = 2 * P := by field_simp
    have : 2 * P / c ^ 2 * c ^ 2 ≤ 2 * P / c ^ 2 * (X * Y) :=
      mul_le_mul_of_nonneg_left hXYc (by positivity)
    have : P * Bb ≤ P * 2 := mul_le_mul_of_nonneg_left hB2 hP0
    linarith
  have hq2' : ‖q₁ - q₂‖ ≤ 2 := norm_sub_le_two hq1n hq2n
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `C⁻¹ ≤ dt`
    have hle : K / c ≤ C := by linarith
    have : C⁻¹ ≤ (K / c)⁻¹ := inv_anti₀ hKc hle
    rw [inv_div] at this
    refine this.trans ?_
    rw [div_le_iff₀ hK]
    linarith [hq12.trans t1]
  · have := mul_le_mul_of_nonneg_left hq2' hK.le
    linarith
  · have hle : 4 * K / c ≤ C := by linarith
    have hCi : C⁻¹ ≤ c / (4 * K) := by
      have := inv_anti₀ h4Kc hle; rwa [inv_div] at this
    calc C⁻¹ * ds ≤ c / (4 * K) * (K * P) :=
          mul_le_mul hCi s2 hds0 (by positivity)
      _ = P * c / 4 := by field_simp
      _ ≤ _ := hlow
  · have hle : 2 * K / c ^ 2 ≤ C := by linarith
    calc crossR p₁ p₂ b₁ b₂ ≤ 2 * P / c ^ 2 := hup
      _ ≤ 2 * (K * ds) / c ^ 2 := by gcongr
      _ = 2 * K / c ^ 2 * ds := by ring
      _ ≤ C * ds := mul_le_mul_of_nonneg_right hle hds0

end IGBlueprint.Lib.N74_1Collar
