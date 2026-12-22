import IGBlueprint.Lib.N25_6OpeningAbsoluteField
import IGBlueprint.Lib.N25_6OpeningBranches
import IGBlueprint.Lib.N27_1RayRead
import IGBlueprint.Lib.N37_3G1
import IGBlueprint.Lib.N5_3LiftDivide
import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.N21_3ExtLog

/-!
# The phase of the own-field correction (node 27.3)

For an opening of the lifted word, the own-field correction is minus `chi k` times the phase of the
flank chart `f` (read from the lifts of `LaunchFlank`) pulled back by the chart change `F`, plus the
argument of `F'`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N25_6 (exteriorPhase)

/-- Two continuous arguments of one function on a preconnected set which agree in the limit at a
point of its closure are equal. -/
theorem arg_eq_of_tendsto {S : Set ℂ} (hS : IsPreconnected S) {x : ℂ} (hx : x ∈ closure S)
    {a b : ℂ → ℝ} {g : ℂ → ℂ} (ha : ContinuousOn a S) (hb : ContinuousOn b S)
    (hag : ∀ z ∈ S, ArgOf (a z) (g z)) (hbg : ∀ z ∈ S, ArgOf (b z) (g z))
    (h : Tendsto (fun z => a z - b z) (𝓝[S] x) (𝓝 0)) : EqOn a b S := by
  set d : ℂ → ℝ := fun z => a z - b z with hd
  have hdc : ContinuousOn d S := ha.sub hb
  have hint : ∀ z ∈ S, ∃ n : ℤ, d z = n * (2 * π) := by
    intro z hz
    obtain ⟨hg0, hga⟩ := hag z hz
    obtain ⟨-, hgb⟩ := hbg z hz
    have hn : (‖g z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hg0)
    have hcis : cis (a z) = cis (b z) := mul_left_cancel₀ hn (hga.symm.trans hgb)
    unfold cis at hcis
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hcis
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simp at this
    simp only [hd]
    linarith
  have hconst : ∀ z1 ∈ S, ∀ z2 ∈ S, ¬ d z1 < d z2 := by
    intro z1 h1 z2 h2 hlt
    obtain ⟨n1, e1⟩ := hint z1 h1
    obtain ⟨n2, e2⟩ := hint z2 h2
    have hπ : (0:ℝ) < π := Real.pi_pos
    have hn : n1 < n2 := by
      have : (n1 : ℝ) < n2 := by
        rw [e1, e2] at hlt
        exact lt_of_mul_lt_mul_right hlt (by positivity)
      exact_mod_cast this
    have hle : (n1 : ℝ) + 1 ≤ n2 := by exact_mod_cast hn
    have hmid : (n1 : ℝ) * (2 * π) + π ∈ Icc (d z1) (d z2) := by
      rw [e1, e2]
      constructor
      · linarith
      · nlinarith
    obtain ⟨z, hz, hzd⟩ := hS.intermediate_value h1 h2 hdc hmid
    obtain ⟨m, hm⟩ := hint z hz
    rw [hm] at hzd
    have h2m : (2 * (m : ℝ)) * π = (2 * (n1 : ℝ) + 1) * π := by linarith
    have h3 : (2 * (m : ℝ)) = 2 * (n1 : ℝ) + 1 := mul_right_cancel₀ hπ.ne' h2m
    have h4 : 2 * m = 2 * n1 + 1 := by exact_mod_cast h3
    omega
  intro z hz
  have hne : NeBot (𝓝[S] x) := mem_closure_iff_nhdsWithin_neBot.1 hx
  have hdz : Tendsto d (𝓝[S] x) (𝓝 (d z)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rcases lt_trichotomy (d y) (d z) with hlt | heq | hlt
    · exact absurd hlt (hconst y hy z hz)
    · exact heq.symm
    · exact absurd hlt (hconst z hz y hy)
  have h0 : d z = 0 := tendsto_nhds_unique hdz h
  simp only [hd] at h0
  linarith

theorem own_phase {k : ℝ} (hk : flowing k) {b : PlaneRay} {s : ℝ}
    (hrec : reciprocalDisk (b.trace s) s (b.inv s))
    {o : Opening} {N : Nest} (ho : o.a = b.lifted (Seed.flow k 0 0).ρ s) (hu : o.usable N)
    {f : ℂ → ℂ} (hfd : DifferentiableOn ℂ f H) (hfm : MapsTo f H (b.exterior s))
    (δ θ : ℂ → ℝ) (hδc : ContinuousOn δ H) (hδ : ∀ w ∈ H, ArgOf (δ w) (b.jCoord s (f w)))
    (hδ0 : Tendsto δ (𝓝[H] (0:ℂ)) (𝓝 (-(b.U s))))
    (hθ0 : Tendsto θ (𝓝[H] (0:ℂ)) (𝓝 (-(b.U s) + π / 2)))
    (hlift : Lift H f (fun w => exteriorPhase b s (f w) - 2 * δ w + θ w))
    (F : ℂ → ℂ) (A : ℂ → ℝ)
    (hF : DifferentiableOn ℂ F (points N.outer.inside))
    (hFm : MapsTo F (points N.outer.inside) H)
    (hfF : ∀ w ∈ points N.outer.inside, f (F w) = localCoord (b.inv s) (o.f w))
    (hjf : ∀ w ∈ points N.outer.inside, b.jCoord s (f (F w)) = o.f w)
    (hA : Lift (points N.outer.inside) F A)
    (hA0 : Tendsto A (𝓝[points N.outer.inside] (0:ℂ)) (𝓝 0))
    (hF0 : Tendsto F (𝓝[points N.outer.inside] (0:ℂ)) (𝓝 0))
    {w : ℂ} (hw : w ∈ points N.outer.inside) :
    o.windowTerm N k (Seed.flow k 0 0).b w -
        b.chartTerm (Seed.flow k 0 0) s (localCoord (b.inv s) (o.f w)) =
      -chi k * (exteriorPhase b s (f (F w)) - 2 * δ (F w) + θ (F w) + A w) := by
  set U := points N.outer.inside with hU
  have hH : IsOpen H := by
    show IsOpen {z : ℂ | 0 < z.im}
    exact isOpen_lt continuous_const Complex.continuous_im
  have hUo : IsOpen U := N.outer.inside.isOpen
  have hNv : N.outer.valid := hu.2.1.2.2.1
  have h0 : (0:ℂ) ∈ closure U := N27_1.zero_mem_closure_points hNv
  have hpc : IsPreconnected U := (N37_3.isConnected_points hNv).isPreconnected
  have hFt : Tendsto F (𝓝[U] (0:ℂ)) (𝓝[H] (0:ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hF0, by
      filter_upwards [self_mem_nhdsWithin] with z hz using hFm hz⟩
  obtain ⟨⟨hac, ha0, haa⟩, ⟨hbc, hb0, hbb⟩⟩ := N25_6.opening_sameBranch_specs o N hu
  have haw : o.a.w = -(b.U s) := by rw [ho]; rfl
  have h0K : (0:ℂ) ∈ closure (points N.outer.inside) := h0
  have hAlim : ∀ (g : ℂ → ℝ) (α : ℝ), ContinuousOn g (closure U) → g 0 = α →
      Tendsto g (𝓝[U] (0:ℂ)) (𝓝 α) := by
    intro g α hg hg0
    exact hg0 ▸ (hg 0 h0).mono subset_closure
  have hFmem : ∀ z ∈ U, F z ∈ H := fun z hz => hFm hz
  have hFc : ContinuousOn F U := hF.continuousOn
  have e1 : EqOn (Opening.sameBranch N o.f o.a.w) (fun z => δ (F z)) U := by
    refine arg_eq_of_tendsto (g := o.f) hpc h0 (hac.mono subset_closure)
      (hδc.comp hFc hFm) (fun z hz => haa z (subset_closure hz)) (fun z hz => ?_) ?_
    · have := hδ (F z) (hFmem z hz)
      rwa [hjf z hz] at this
    · have h1 := hAlim _ _ hac ha0
      have h2 : Tendsto (fun z => δ (F z)) (𝓝[U] (0:ℂ)) (𝓝 (-(b.U s))) := hδ0.comp hFt
      have := h1.sub h2
      rw [haw, sub_self] at this
      rw [haw]
      exact this
  have hjd : ∀ z ∈ H, DifferentiableAt ℂ (b.jCoord s) (f z) := fun z hz =>
    (N21_3.hasDerivAt_jCoord hrec (hfm hz)).differentiableAt
  have hfda : ∀ z ∈ H, DifferentiableAt ℂ f z := fun z hz =>
    hfd.differentiableAt (hH.mem_nhds hz)
  have hθarg : ∀ z ∈ H, ArgOf (θ z) (deriv (b.jCoord s ∘ f) z) := by
    intro z hz
    have hE := N25_6.exteriorPhase_arg hrec (hfm hz)
    have hj := hδ z hz
    have hq := N5_3LiftDivide.argOf_quotient (N4_5X.argOf_mul hj hj) hE
    have hl := hlift.2 z hz
    have h := N4_5X.argOf_mul hq hl
    have hj0 : b.jCoord s (f z) ≠ 0 := hj.1
    have hj' : deriv (b.jCoord s) (f z) ≠ 0 := by
      intro he
      exact hE.1 (by rw [he, div_zero])
    have hval : b.jCoord s (f z) * b.jCoord s (f z) /
          ((b.jCoord s (f z)) ^ 2 / deriv (b.jCoord s) (f z)) * deriv f z =
        deriv (b.jCoord s ∘ f) z := by
      rw [deriv_comp z (hjd z hz) (hfda z hz)]
      field_simp
    rw [hval] at h
    convert h using 1
    ring
  have hθc : ContinuousOn θ H := by
    have hE : ContinuousOn (fun z => exteriorPhase b s (f z)) H :=
      (N25_6.continuousOn_exteriorPhase hrec).comp hfd.continuousOn hfm
    refine ((hlift.1.sub hE).add (hδc.const_mul 2)).congr (fun z _ => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have e2 : EqOn (Opening.sameBranch N (deriv o.f) (o.a.w + π / 2))
      (fun z => θ (F z) + A z) U := by
    refine arg_eq_of_tendsto (g := deriv o.f) hpc h0 (hbc.mono subset_closure)
      ((hθc.comp hFc hFm).add hA.1) (fun z hz => hbb z (subset_closure hz)) (fun z hz => ?_) ?_
    · have hFz : DifferentiableAt ℂ F z := hF.differentiableAt (hUo.mem_nhds hz)
      have hjfd : DifferentiableAt ℂ (b.jCoord s ∘ f) (F z) :=
        (hjd _ (hFmem z hz)).comp (F z) (hfda _ (hFmem z hz))
      have heq : o.f =ᶠ[𝓝 z] ((b.jCoord s ∘ f) ∘ F) := by
        filter_upwards [hUo.mem_nhds hz] with y hy
        exact (hjf y hy).symm
      have hd : deriv o.f z = deriv (b.jCoord s ∘ f) (F z) * deriv F z := by
        rw [heq.deriv_eq]
        exact deriv_comp z hjfd hFz
      rw [hd]
      exact N4_5X.argOf_mul (hθarg _ (hFmem z hz)) (hA.2 z hz)
    · have h1 := hAlim _ _ hbc hb0
      have h2 : Tendsto (fun z => θ (F z) + A z) (𝓝[U] (0:ℂ)) (𝓝 (-(b.U s) + π / 2 + 0)) :=
        (hθ0.comp hFt).add hA0
      have := h1.sub h2
      rw [haw, add_zero, sub_self] at this
      rw [haw]
      exact this
  have h := N25_6.ordinary_opening_field_term hk hrec ho hu hw
  simp only [Function.comp_apply] at h
  rw [h, e1 hw, e2 hw, ← hfF w hw]
  ring

end IGBlueprint.Lib.N27_3
