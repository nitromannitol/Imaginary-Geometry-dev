import IGBlueprint.Lib.N74_1Cut
import IGBlueprint.Lib.N74_1Norm

/-!
# Node 74.1, (D3): the chart and the accesses at the ends of the arcs

(IG.tex, proof of Lemma "The derivative at the seed": "Use a full chart `h` taking `e^t y` to zero,
with `y` fixed off the limiting outer arc … Reflection gives univalence across `A_v`, including its
ends: the two slits agree on a longer arc with the same accesses".)

* `recentre`: a uniformization of a region by the disc composed with a disc automorphism, with any
  prescribed point of the disc sent to the centre;
* `chart_centre`: a chart of the complement of the trace with a prescribed centre off the trace;
* `end_limits`: at the ends of an arc of `ArcGeomAt`, the chart transition has limits on the unit
  circle, which are accesses of the images of the ends;
* `ends_ne`: these two limits are distinct;
* `order_four`: two accesses of `p` and two of `b` in cyclic order after relabelling;
* `ChartSep`, `chartAcc_of_sep`: `N74_1Cut.ChartAcc` from the uniform separation of the accesses.
-/

noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N74_1Acc

open IGBlueprint IGBlueprint.Lib.N74_1Norm IGBlueprint.Lib.N74_1Ubc IGBlueprint.Lib.N74_1Cut

local notation "D" => ball (0 : ℂ) 1

/-! ### Recentring a chart -/

/-- **Recentring.** A uniformization of `U` by the disc, composed with a disc automorphism sending
`0` to `z₀`. -/
theorem recentre {U : Region} {f : SphereMap} (hf : Extended f disc U) {z₀ : ℂ} (hz₀ : z₀ ∈ D) :
    ∃ F : SphereMap, Extended F disc U ∧ F (pt 0) = f (pt z₀) := by
  have ha : ‖z₀‖ < 1 := mem_ball_zero_iff.1 hz₀
  have hl : ‖(1 : ℂ)‖ = 1 := norm_one
  set M := mob z₀ 1 with hM
  have hM0 : M 0 = z₀ := mob_zero
  classical
  let F : SphereMap := fun x => if x ∈ closure disc then f (pt (M (value x))) else pole
  have hFpt : ∀ z : ℂ, ‖z‖ ≤ 1 → F (pt z) = f (pt (M z)) := fun z hz => by
    have : pt z ∈ closure disc := by
      rw [IGBlueprint.Lib.N76.closure_disc]
      exact ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩
    simp only [F, this, ↓reduceIte]
    rfl
  have hDle : ∀ {z : ℂ}, z ∈ D → ‖z‖ ≤ 1 := fun hz => (mem_ball_zero_iff.1 hz).le
  have hcl : ContinuousOn F (closure disc) := by
    rw [IGBlueprint.Lib.N76.closure_disc]
    have hv : ContinuousOn value (pt '' closedBall (0 : ℂ) 1) := by
      rintro _ ⟨z, -, rfl⟩
      refine ContinuousAt.continuousWithinAt ?_
      show ContinuousAt value ((z : OnePoint ℂ))
      rw [OnePoint.continuousAt_coe]
      exact continuousAt_id
    have hvm : MapsTo value (pt '' closedBall (0 : ℂ) 1) (closedBall 0 1) := by
      rintro _ ⟨z, hz, rfl⟩
      exact hz
    have h1 : ContinuousOn (fun x => pt (M (value x))) (pt '' closedBall (0 : ℂ) 1) :=
      OnePoint.continuous_coe.comp_continuousOn ((continuousOn_mob ha hl).comp hv hvm)
    have h1m : MapsTo (fun x => pt (M (value x))) (pt '' closedBall (0 : ℂ) 1) (closure disc) := by
      rintro _ ⟨z, hz, rfl⟩
      rw [IGBlueprint.Lib.N76.closure_disc]
      exact ⟨M z, mem_closedBall_zero_iff.2 (mob_mem_closedBall ha hl
        (mem_closedBall_zero_iff.1 hz)), rfl⟩
    refine (hf.2.comp h1 h1m).congr ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hFpt z (mem_closedBall_zero_iff.1 hz)
  have hptD : ∀ {z : ℂ}, pt z ∈ disc → z ∈ D := fun h => by
    obtain ⟨z', hz', he⟩ := h
    rwa [← OnePoint.coe_injective he]
  refine ⟨F, ⟨⟨hf.1.1, hf.1.2.1, ⟨?_, ?_, ?_⟩, hcl.mono subset_closure, ?_⟩, hcl⟩, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [hFpt z (hDle hz)]
    exact hf.1.2.2.1.mapsTo (mem_image_of_mem pt (mob_mem_ball ha hl hz))
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
    rw [hFpt z (hDle hz), hFpt w (hDle hw)] at h
    have := OnePoint.coe_injective (hf.1.2.2.1.injOn (mem_image_of_mem pt (mob_mem_ball ha hl hz))
      (mem_image_of_mem pt (mob_mem_ball ha hl hw)) h)
    rw [injOn_mob ha hl (ball_subset_closedBall hz) (ball_subset_closedBall hw) this]
  · intro y hy
    obtain ⟨_, ⟨u, hu, rfl⟩, hyu⟩ := hf.1.2.2.1.surjOn hy
    obtain ⟨z, hz, hzu⟩ := surjOn_mob ha hl hu
    exact ⟨pt z, mem_image_of_mem pt hz, by rw [hFpt z (hDle hz), show M z = u from hzu, hyu]⟩
  · intro z hz hp
    have hzD := hptD hz
    have heq : localCoord F =ᶠ[𝓝 z] localCoord f ∘ M := by
      filter_upwards [isOpen_ball.mem_nhds hzD] with w hw
      show value (F (pt w)) = value (f (pt (M w)))
      rw [hFpt w (hDle hw)]
    have hd : DifferentiableAt ℂ (localCoord f) (M z) :=
      hf.1.2.2.2.2 (M z) (mem_image_of_mem pt (mob_mem_ball ha hl hzD))
        (by rwa [← hFpt z (hDle hzD)])
    exact (hd.comp z (differentiableAt_mob ha hl (hDle hzD))).congr_of_eventuallyEq heq
  · rw [hFpt 0 (by simp), hM0]

/-- **A chart with a prescribed centre** off the trace of a simple curve. -/
theorem chart_centre {A : Curve} (hs : A.Simple) {y : ℂ} (hy : pt y ∉ A.trace) :
    ∃ G : SphereMap, Extended G disc A.traceᶜ ∧ G (pt 0) = pt y := by
  obtain ⟨f, hf⟩ := N74_1Full.exists_chart hs
  obtain ⟨_, ⟨z₀, hz₀, rfl⟩, hfz⟩ := hf.1.2.2.1.surjOn (show pt y ∈ A.traceᶜ from hy)
  obtain ⟨F, hF, hF0⟩ := recentre hf hz₀
  exact ⟨F, hF, hF0.trans hfz⟩

/-! ### The accesses at the ends of the arcs -/

/-- **Limits at the ends of an arc.** For an arc of `ArcGeomAt` at a cut `v`, the chart transition
`localCoord (InverseOn G disc ∘ e.inv v)` has limits on the unit circle at both ends of the arc,
equal to the values at the ends of a holomorphic injective extension across a collar; they are
accesses of the images of the ends. -/
theorem end_limits (B : Set Curve) (hB : @IsCompact Curve IGBlueprint.curveTopology B)
    (hsB : B ⊆ properCurves ∩ {c | c.Simple}) {d : ℝ} (hd : 0 < d) {v : ℝ} {e : PlaneRay}
    (hg : e.generated) (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) (hs : e.path.Simple)
    (hA : e.path ∈ properCurves) (heB : e.path.map (dilation (Real.exp (-v))) ∈ B)
    {G : SphereMap} (hG : Extended G disc e.path.traceᶜ) {α β θ : ℝ}
    (hgeo : ArcGeomAt e G v d α β θ) :
    ∃ Ψ : ℂ → ℂ, ∃ δ > (0 : ℝ), InjOn Ψ (N74_1Collar.V α β δ) ∧
      (‖Ψ (cis α)‖ = 1 ∧ G (pt (Ψ (cis α))) = e.inv v (pt (cis α)) ∧
        Tendsto (localCoord (InverseOn G disc ∘ e.inv v)) (𝓝[D] (cis α)) (𝓝 (Ψ (cis α)))) ∧
      (‖Ψ (cis β)‖ = 1 ∧ G (pt (Ψ (cis β))) = e.inv v (pt (cis β)) ∧
        Tendsto (localCoord (InverseOn G disc ∘ e.inv v)) (𝓝[D] (cis β)) (𝓝 (Ψ (cis β)))) := by
  obtain ⟨r, hr, hclr⟩ := clear_of B hB hsB hd
  obtain ⟨hαθ, hθβ, -, -, -, -, hdat⟩ := hgeo
  have hcl := hclr v e hg ht hs heB G α β hdat
  set δ := r / 3 with hδdef
  have hδ : 0 < δ := by positivity
  have hclr3 : ∀ z ∈ D ∩ N74_1Collar.V α β (3 * δ),
      e.inv v (pt z) ∈ e.path.traceᶜ ∧ e.inv v (pt z) ≠ G (pt 0) := by
    rw [show 3 * δ = r by rw [hδdef]; ring]; exact hcl
  obtain ⟨Ψ, hΨd, hΨi, hΨe⟩ := N74_1Collar.collar_ray hg ht hs hA hG v hδ hclr3
  set ψ := localCoord (InverseOn G disc ∘ e.inv v) with hψ
  have hVsub : N74_1Collar.V α β δ ⊆ N74_1Collar.V α β (3 * δ) :=
    N74_1Collar.V_mono (by linarith)
  -- values of the transition in the disc
  have hψD : ∀ z ∈ D ∩ N74_1Collar.V α β δ, ψ z ∈ D ∧ G (pt (ψ z)) = e.inv v (pt z) := by
    intro z hz
    have hzt := (hclr3 z ⟨hz.1, hVsub hz.2⟩).1
    have hne : e.inv v (pt z) ≠ pole := fun h => hzt (h ▸ N74_1Access.pole_mem_trace hA)
    set w := value (e.inv v (pt z))
    have hw : e.inv v (pt z) = pt w := (N74_1Full.pt_value hne).symm
    rw [hw] at hzt
    obtain ⟨q, hq, hqi, hGq⟩ := N74_1Chart.chi_spec hG hzt
    have hl : ψ z = q := by
      show value (InverseOn G disc (e.inv v (pt z))) = q
      rw [hw, hqi]; rfl
    rw [hl, hw]; exact ⟨hq, hGq⟩
  have hend : ∀ φ ∈ Icc α β, ‖Ψ (cis φ)‖ = 1 ∧ G (pt (Ψ (cis φ))) = e.inv v (pt (cis φ)) ∧
      Tendsto ψ (𝓝[D] (cis φ)) (𝓝 (Ψ (cis φ))) := by
    intro φ hφ
    set ζ := cis φ with hζ
    have hζn : ‖ζ‖ = 1 := N74_1Full.norm_cis' φ
    have hζV : ζ ∈ N74_1Collar.V α β δ := N74_1Collar.ball_subset_V hφ (mem_ball_self hδ)
    have hVn : N74_1Collar.V α β δ ∈ 𝓝 ζ := (N74_1Collar.isOpen_V α β δ).mem_nhds hζV
    have hΨc : ContinuousAt Ψ ζ :=
      (hΨd.differentiableAt hVn).continuousAt
    have hev : ∀ᶠ z in 𝓝[D] ζ, z ∈ D ∩ N74_1Collar.V α β δ :=
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hVn)
    have hlim : Tendsto ψ (𝓝[D] ζ) (𝓝 (Ψ ζ)) :=
      (hΨc.tendsto.mono_left nhdsWithin_le_nhds).congr' (hev.mono fun z hz => hΨe hz)
    have hNe : (𝓝[D] ζ).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_ball _ one_ne_zero]
      exact mem_closedBall_zero_iff.2 hζn.le
    have hle : ‖Ψ ζ‖ ≤ 1 := by
      have : ∀ᶠ z in 𝓝[D] ζ, ψ z ∈ closedBall (0 : ℂ) 1 :=
        hev.mono fun z hz => ball_subset_closedBall (hψD z hz).1
      exact mem_closedBall_zero_iff.1 (isClosed_closedBall.mem_of_tendsto hlim this)
    -- the value of the chart at the limit
    have h1 : Tendsto (fun z => G (pt (ψ z))) (𝓝[D] ζ) (𝓝 (G (pt (Ψ ζ)))) := by
      have hc := N74_1Chart.chart_contOn hG (Ψ ζ) (mem_closedBall_zero_iff.2 hle)
      refine hc.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, ?_⟩)
      exact hev.mono fun z hz => mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 (hψD z hz).1).le
    have h2 : Tendsto (fun z => G (pt (ψ z))) (𝓝[D] ζ) (𝓝 (e.inv v (pt ζ))) := by
      have hc := N74_1Refl.contOn hg v ζ (mem_closedBall_zero_iff.2 hζn.le)
      refine (hc.tendsto.mono_left (nhdsWithin_mono _ ball_subset_closedBall)).congr' ?_
      exact hev.mono fun z hz => (hψD z hz).2.symm
    have hGv : G (pt (Ψ ζ)) = e.inv v (pt ζ) := tendsto_nhds_unique h1 h2
    refine ⟨?_, hGv, hlim⟩
    rcases hle.lt_or_eq with hlt | heq
    · exfalso
      have hin := hG.1.2.2.1.mapsTo (N74_1Full.mem_disc (mem_ball_zero_iff.2 hlt))
      rw [hGv] at hin
      exact hin (N74_1Chart.pt_trace_subset hg ht v (N74_1Refl.circle_mem hg ht hs v hζn))
    · exact heq
  have hαβ : α ≤ β := hαθ.trans hθβ
  exact ⟨Ψ, δ, hδ, hΨi, hend α ⟨le_rfl, hαβ⟩, hend β ⟨hαβ, le_rfl⟩⟩

/-- **The two ends give two accesses**: with the extension of `end_limits`, distinct end points of
the arc have distinct limits. -/
theorem ends_ne {Ψ : ℂ → ℂ} {α β δ : ℝ} (hδ : 0 < δ) (hΨi : InjOn Ψ (N74_1Collar.V α β δ))
    (hαβ : α ≤ β) (hne : cis α ≠ cis β) : Ψ (cis α) ≠ Ψ (cis β) := fun h =>
  hne (hΨi (N74_1Collar.ball_subset_V ⟨le_rfl, hαβ⟩ (mem_ball_self hδ))
    (N74_1Collar.ball_subset_V ⟨hαβ, le_rfl⟩ (mem_ball_self hδ)) h)

/-! ### Four accesses in cyclic order, either labelling -/

/-- **Cyclic order** of two given accesses of `p` and two given accesses of `b`, after relabelling
within each pair. -/
theorem order_four {A : Curve} {f : SphereMap} (hs : A.Simple) (hA : A ∈ properCurves)
    (hf : Extended f disc A.traceᶜ) {p b : Sph} (hpb : p ≠ b) (hpT : p ∈ A.trace)
    (hbT : b ∈ A.trace) (hp0 : p ≠ pole) (hb0 : b ≠ pole) {ζ₁ ζ₂ ξ₁ ξ₂ : ℂ} (hζ₁ : ‖ζ₁‖ = 1)
    (hζ₂ : ‖ζ₂‖ = 1) (hζne : ζ₁ ≠ ζ₂) (hfζ₁ : f (pt ζ₁) = p) (hfζ₂ : f (pt ζ₂) = p)
    (hξ₁ : ‖ξ₁‖ = 1) (hξ₂ : ‖ξ₂‖ = 1) (hξne : ξ₁ ≠ ξ₂) (hfξ₁ : f (pt ξ₁) = b)
    (hfξ₂ : f (pt ξ₂) = b) :
    ∃ P₁ P₂ B₁ B₂ : ℂ, ((P₁ = ζ₁ ∧ P₂ = ζ₂) ∨ (P₁ = ζ₂ ∧ P₂ = ζ₁)) ∧
      ((B₁ = ξ₁ ∧ B₂ = ξ₂) ∨ (B₁ = ξ₂ ∧ B₂ = ξ₁)) ∧
      ∃ θ₁ θ₂ θ₃ θ₄ : ℝ, P₁ = cis θ₁ ∧ P₂ = cis θ₂ ∧ B₁ = cis θ₃ ∧ B₂ = cis θ₄ ∧
        θ₁ < θ₂ ∧ θ₂ < θ₃ ∧ θ₃ < θ₄ ∧ θ₄ < θ₁ + 2 * π := by
  have hpole := N74_1Access.pole_mem_trace hA
  set α₁ := Complex.arg ζ₁
  have hcα₁ : cis α₁ = ζ₁ := N74_1Full.cis_arg hζ₁
  obtain ⟨α₂, hα₂, hcα₂⟩ := N74_1Full.exists_cis_Ioo hζ₁ hζ₂ hζne.symm
  have hξζ : ∀ {ξ : ℂ}, f (pt ξ) = b → ∀ {ζ : ℂ}, f (pt ζ) = p → ξ ≠ ζ := fun hξ ζ hζ h =>
    hpb (by rw [← hζ, ← hξ, h])
  have key : ∀ (x₁ x₂ : ℂ) (β₁ β₂ : ℝ), ((x₁ = ξ₁ ∧ x₂ = ξ₂) ∨ (x₁ = ξ₂ ∧ x₂ = ξ₁)) →
      f (pt x₁) = b → f (pt x₂) = b →
      β₁ ∈ Ioo α₁ (α₁ + 2 * π) → β₂ ∈ Ioo α₁ (α₁ + 2 * π) → cis β₁ = x₁ → cis β₂ = x₂ →
      β₁ < β₂ →
      ∃ P₁ P₂ B₁ B₂ : ℂ, ((P₁ = ζ₁ ∧ P₂ = ζ₂) ∨ (P₁ = ζ₂ ∧ P₂ = ζ₁)) ∧
        ((B₁ = ξ₁ ∧ B₂ = ξ₂) ∨ (B₁ = ξ₂ ∧ B₂ = ξ₁)) ∧
        ∃ θ₁ θ₂ θ₃ θ₄ : ℝ, P₁ = cis θ₁ ∧ P₂ = cis θ₂ ∧ B₁ = cis θ₃ ∧ B₂ = cis θ₄ ∧
          θ₁ < θ₂ ∧ θ₂ < θ₃ ∧ θ₃ < θ₄ ∧ θ₄ < θ₁ + 2 * π := by
    intro x₁ x₂ β₁ β₂ hx hfx₁ hfx₂ β₁m β₂m hc₁ hc₂ hlt
    have hβα : ∀ {β : ℝ} {x : ℂ}, cis β = x → f (pt x) = b → β ≠ α₂ := fun hc hfx h =>
      hξζ hfx hfζ₂ (by rw [← hc, h, hcα₂])
    rcases lt_or_gt_of_ne (hβα hc₁ hfx₁) with h1 | h1
    · rcases lt_or_gt_of_ne (hβα hc₂ hfx₂) with h2 | h2
      · refine ⟨ζ₂, ζ₁, x₁, x₂, Or.inr ⟨rfl, rfl⟩, hx,
          α₂, α₁ + 2 * π, β₁ + 2 * π, β₂ + 2 * π, hcα₂.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [N74_1Full.cis_add_two_pi, hcα₁]
        · rw [N74_1Full.cis_add_two_pi, hc₁]
        · rw [N74_1Full.cis_add_two_pi, hc₂]
        · linarith [hα₂.2]
        · linarith [β₁m.1]
        · linarith
        · linarith
      · exact absurd ⟨⟨β₁m.1, h1⟩, ⟨h2, β₂m.2⟩⟩ (N74_1Access.not_interlaced hs hpole hf hpb hpT
          hbT hp0 hb0 hα₂.1 hα₂.2 (by rw [hcα₁]; exact hfζ₁) (by rw [hcα₂]; exact hfζ₂)
          (by rw [hc₁]; exact hfx₁) (by rw [hc₂]; exact hfx₂))
    · exact ⟨ζ₁, ζ₂, x₁, x₂, Or.inl ⟨rfl, rfl⟩, hx, α₁, α₂, β₁, β₂, hcα₁.symm, hcα₂.symm,
        hc₁.symm, hc₂.symm, hα₂.1, h1, hlt, β₂m.2⟩
  obtain ⟨β₁, β₁m, hc₁⟩ := N74_1Full.exists_cis_Ioo hζ₁ hξ₁ (hξζ hfξ₁ hfζ₁)
  obtain ⟨β₂, β₂m, hc₂⟩ := N74_1Full.exists_cis_Ioo hζ₁ hξ₂ (hξζ hfξ₂ hfζ₁)
  have hβne : β₁ ≠ β₂ := fun h => hξne (by rw [← hc₁, ← hc₂, h])
  rcases lt_or_gt_of_ne hβne with h | h
  · exact key ξ₁ ξ₂ β₁ β₂ (Or.inl ⟨rfl, rfl⟩) hfξ₁ hfξ₂ β₁m β₂m hc₁ hc₂ h
  · exact key ξ₂ ξ₁ β₂ β₁ (Or.inr ⟨rfl, rfl⟩) hfξ₂ hfξ₁ β₂m β₁m hc₂ hc₁ h

/-! ### `ChartAcc` from uniform separations -/

/-- **Uniform separation of accesses**: what `ChartAcc` needs beyond the results above. A centre `y`
off the trace, far out, such that for every chart of the complement of the trace centred at `y`
the accesses of `p` (first radius `exp (-n) / 8`), of `b` (last radius `8 exp n`) and of `p_n`
(first radius `exp n / 8`) are uniformly separated. -/
def ChartSep (B : Set Curve) (d : ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ e : PlaneRay,
    e.generated → Tendsto e.η atTop (Bornology.cobounded ℂ) → e.path.Simple →
    e.path.map (dilation (Real.exp n)) ∈ B →
    e.path.map (dilation (Real.exp (-(n : ℝ)))) ∈ B →
    ∃ y : ℂ, pt y ∉ e.path.trace ∧ (1 / 8 + d) * Real.exp n ≤ ‖y‖ ∧
      ∀ G : SphereMap, Extended G disc e.path.traceᶜ → G (pt 0) = pt y →
      (∀ x₁ x₂ x₃ x₄ : ℂ, ‖x₁‖ = 1 → ‖x₂‖ = 1 → ‖x₃‖ = 1 → ‖x₄‖ = 1 →
        G (pt x₁) = e.path.run (e.path.firstRadius (Real.exp (-(n : ℝ)) / 8)) →
        G (pt x₂) = e.path.run (e.path.firstRadius (Real.exp (-(n : ℝ)) / 8)) → x₁ ≠ x₂ →
        G (pt x₃) = e.path.run (e.path.lastRadius (8 * Real.exp n)) →
        G (pt x₄) = e.path.run (e.path.lastRadius (8 * Real.exp n)) → x₃ ≠ x₄ →
        c ≤ ‖x₃ - x₄‖ ∧ c ≤ ‖x₁ - x₃‖ ∧ c ≤ ‖x₁ - x₄‖ ∧ c ≤ ‖x₂ - x₃‖ ∧ c ≤ ‖x₂ - x₄‖) ∧
      (∀ x₁ x₂ : ℂ, ‖x₁‖ = 1 → ‖x₂‖ = 1 →
        G (pt x₁) = e.path.run (e.path.firstRadius (Real.exp n / 8)) →
        G (pt x₂) = e.path.run (e.path.firstRadius (Real.exp n / 8)) → x₁ ≠ x₂ →
        c ≤ ‖x₁ - x₂‖)

/-- **`ChartAcc` from `ChartSep`.** -/
theorem chartAcc_of_sep (B : Set Curve) (hB : @IsCompact Curve IGBlueprint.curveTopology B)
    (hsB : B ⊆ properCurves ∩ {c | c.Simple}) {d : ℝ} (hd : 0 < d) (h : ChartSep B d) :
    ChartAcc B d := by
  obtain ⟨c, hc, N, hN⟩ := h
  obtain ⟨δs, hδs, hsep⟩ := sep_of B hB hsB hd
  refine ⟨c, hc, N, fun n hn e hg ht hs h1 h2 α β θ α' β' θ' hcs hct => ?_⟩
  have hA : e.path ∈ properCurves :=
    N74_1Prop.mem_properCurves_of_map hs (Real.exp_pos _).ne' (hsB h1).1
  have hpole := N74_1Access.pole_mem_trace hA
  obtain ⟨y, hy, hyn, hGy⟩ := hN n hn e hg ht hs h1 h2
  obtain ⟨G, hGe, hG0⟩ := chart_centre hs hy
  obtain ⟨hsepb, hsepq⟩ := hGy G hGe hG0
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hfar : ∀ g, G (pt 0) = pt g → (1 / 8 + d) * Real.exp n ≤ ‖g‖ := fun g hg => by
    rw [hG0] at hg; rw [← OnePoint.coe_injective hg]; exact hyn
  have hfar' : ∀ g, G (pt 0) = pt g → (1 / 8 + d) * Real.exp (-(n : ℝ)) ≤ ‖g‖ := fun g hg =>
    le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity))
      (hfar g hg)
  have h1' : e.path.map (dilation (Real.exp (-(-(n : ℝ))))) ∈ B := by rwa [neg_neg]
  -- the inner arc
  obtain ⟨Ψ, δ, hδ, hΨi, ⟨hα1, hαG, hαT⟩, ⟨hβ1, hβG, hβT⟩⟩ :=
    end_limits B hB hsB hd hg ht hs hA h1' hGe (geomAt_of_cut hcs hfar')
  obtain ⟨hpα, hpβ⟩ := ends_first hg ht hs hA hcs
  obtain ⟨hc1, hc2, hc3, -, hc5, hc6, -⟩ := hcs
  have hneα : cis α ≠ cis β := by
    intro h
    have := hsep _ e hg ht h1' α β (hc1.trans hc2) hc3 hc5 hc6
    rw [h, sub_self, norm_zero] at this
    linarith
  have hζne := ends_ne hδ hΨi (hc1.trans hc2) hneα
  -- the outer arc
  obtain ⟨Ψ', δ', hδ', hΨi', ⟨hα1', hαG', hαT'⟩, ⟨hβ1', hβG', hβT'⟩⟩ :=
    end_limits B hB hsB hd hg ht hs hA h2 hGe (geomAt_of_cut hct hfar)
  obtain ⟨hqα, hqβ⟩ := ends_first hg ht hs hA hct
  obtain ⟨hd1, hd2, hd3, -, hd5, hd6, -⟩ := hct
  have hneα' : cis α' ≠ cis β' := by
    intro h
    have := hsep _ e hg ht h2 α' β' (hd1.trans hd2) hd3 hd5 hd6
    rw [h, sub_self, norm_zero] at this
    linarith
  have hqne := ends_ne hδ' hΨi' (hd1.trans hd2) hneα'
  -- the points `p` and `b`
  have hr1 : 0 < Real.exp (-(n : ℝ)) / 8 := by positivity
  have hr2 : 0 < 8 * Real.exp n := by positivity
  obtain ⟨hτ, hτr⟩ := N74_1Access.firstRadius_mem hA hr1
  obtain ⟨hσ, hσr⟩ := N74_1Access.lastRadius_mem hA hr2
  set p := e.path.run (e.path.firstRadius (Real.exp (-(n : ℝ)) / 8)) with hpdef
  set b := e.path.run (e.path.lastRadius (8 * Real.exp n)) with hbdef
  have hpb : p ≠ b := by
    intro h
    have h1 := N74_1Access.norm_of_mem_radiusSet hτr
    rw [h, N74_1Access.norm_of_mem_radiusSet hσr] at h1
    have h2 : Real.exp (-(n : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by simp)
    have h3 : 1 ≤ Real.exp (n : ℝ) := Real.one_le_exp (by positivity)
    linarith
  have hpT : p ∈ e.path.trace := N74_1Full.run_mem_trace (Ioo_subset_Icc_self hτ)
  have hbT : b ∈ e.path.trace := N74_1Full.run_mem_trace (Ioo_subset_Icc_self hσ)
  have hp0 : p ≠ pole := N74_1Access.run_ne_pole hA ⟨hτ.1.le, hτ.2⟩
  have hb0 : b ≠ pole := N74_1Access.run_ne_pole hA ⟨hσ.1.le, hσ.2⟩
  obtain ⟨ξ₁, ξ₂, hξ₁, hξ₂, hξne, hfξ₁, hfξ₂⟩ := N74_1Full.two_accesses hs hpole hGe hσ
  have hGα : G (pt (Ψ (cis α))) = p := hαG.trans hpα
  have hGβ : G (pt (Ψ (cis β))) = p := hβG.trans hpβ
  obtain ⟨P₁, P₂, B₁, B₂, hP, hBB, hθ⟩ := order_four hs hA hGe hpb hpT hbT hp0 hb0 hα1 hβ1 hζne
    hGα hGβ hξ₁ hξ₂ hξne hfξ₁ hfξ₂
  have hPf : ‖P₁‖ = 1 ∧ ‖P₂‖ = 1 ∧ G (pt P₁) = p ∧ G (pt P₂) = p ∧ P₁ ≠ P₂ := by
    rcases hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hα1, hβ1, hGα, hGβ, hζne⟩
    · exact ⟨hβ1, hα1, hGβ, hGα, hζne.symm⟩
  have hBf : ‖B₁‖ = 1 ∧ ‖B₂‖ = 1 ∧ G (pt B₁) = b ∧ G (pt B₂) = b ∧ B₁ ≠ B₂ := by
    rcases hBB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hξ₁, hξ₂, hfξ₁, hfξ₂, hξne⟩
    · exact ⟨hξ₂, hξ₁, hfξ₂, hfξ₁, hξne.symm⟩
  obtain ⟨nP₁, nP₂, gP₁, gP₂, neP⟩ := hPf
  obtain ⟨nB₁, nB₂, gB₁, gB₂, neB⟩ := hBf
  obtain ⟨s1, s2, -, -, s5⟩ := hsepb P₁ P₂ B₁ B₂ nP₁ nP₂ nB₁ nB₂ gP₁ gP₂ neP gB₁ gB₂ neB
  have hqs := hsepq _ _ hα1' hβ1' (hαG'.trans hqα) (hβG'.trans hqβ) hqne
  refine ⟨G, P₁, P₂, B₁, B₂, ⟨hGe, ?_, hθ, gP₁, gP₂, neP, gB₁, gB₂, neB⟩, s1, s2, s5, hfar,
    ?_, Ψ' (cis α'), Ψ' (cis β'), hαT', hβT', hqs⟩
  · intro z hz
    rcases hz with h | h | h | h
    · rw [h]; exact N74_1.mem_frontier_D nP₁
    · rw [h]; exact N74_1.mem_frontier_D nP₂
    · rw [h]; exact N74_1.mem_frontier_D nB₁
    · rw [mem_singleton_iff.1 h]; exact N74_1.mem_frontier_D nB₂
  · rcases hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hαT, hβT⟩
    · exact Or.inr ⟨hαT, hβT⟩

end IGBlueprint.Lib.N74_1Acc
