import IGBlueprint.Lib.N79_1FedRwcEnd
import IGBlueprint.Lib.N79_1FedRwcRfl
import IGBlueprint.Lib.N79_1FedBevVal
import IGBlueprint.Lib.N4_5H
import IGBlueprint.Lib.N4_5J
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N8_2ArcFarChart
import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N14_1PocketClosure
import IGBlueprint.Lib.N27_1_ExpTurn

/-!
# `ChartPart` of node 79.1

`Pull`: the inverse chart of the pocket on the half disc of a door. `pull_of`: the open door lies in one pocket, and the flat side goes to the shore of the curve.
`exists_turn`: two branches of the argument differ by a constant multiple of `2π`. `chartPart`: the assembly.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1FedRwc

open IGBlueprint IGBlueprint.Lib.N79_1FedPsd IGBlueprint.Lib.N79_1FedRwd IGBlueprint.Lib.N79_1FedRwf
open IGBlueprint.AnnularCut (halfDisc)

/-- `Φ₀` is the door `d`, read by the chart of the pocket `p`. -/
structure Pull (p : Pocket) (d : Door) (Φ₀ : ℂ → ℂ) : Prop where
  cont : ContinuousOn Φ₀ d.low
  inj : InjOn Φ₀ d.low
  diff : DifferentiableOn ℂ Φ₀ (points (halfDisc d.c (2 * (d.ε : ℝ))))
  up : ∀ ζ ∈ points (halfDisc d.c (2 * (d.ε : ℝ))), 0 < (Φ₀ ζ).im
  real : ∀ x : ℝ, |x + d.c| < 2 * (d.ε : ℝ) → ∃ t ∈ p.side.opp.ray, Φ₀ x = (t : ℂ)
  chart : ∀ ζ ∈ d.low, p.chart (pt (Φ₀ ζ)) = pt (d.Θ ζ)

theorem mem_low {d : Door} {ζ : ℂ} (h : ζ ∈ points (halfDisc d.c (2 * (d.ε : ℝ)))) : ζ ∈ d.low := by
  rw [points_half] at h; exact ⟨h.1.le, h.2⟩

/-- The open door lies in one pocket. -/
theorem exists_pocket {c : Curve} (hG : N4_5I.Good c) {d : Door} {o ρ : ℝ} (hd : d.On (wallOf c o ρ) o ρ) :
    ∃ p : Pocket, p.ofChord c ∧ ∀ ζ ∈ points (halfDisc d.c (2 * (d.ε : ℝ))), d.Θ ζ ∈ points p.dom := by
  have h0 : (0:ℝ) < d.ε := by exact_mod_cast hd.pos
  have hoff : ∀ ζ ∈ points (halfDisc d.c (2 * (d.ε : ℝ))), d.Θ ζ ∈ H \ c.finiteTrace := fun ζ hζ => by
    have hi : 0 < ζ.im := by rw [points_half] at hζ; exact hζ.1
    obtain ⟨h1, h2, h3⟩ := hd.room ζ (mem_low hζ) hi
    exact ⟨h2, fun h => h1 ⟨mem_closedBall_iff_norm.2 h3.le, h⟩⟩
  obtain ⟨ζ₀, hζ₀⟩ := half_nonempty d.c (show 0 < 2 * (d.ε : ℝ) by linarith)
  obtain ⟨p, hp, he⟩ := N4_5H.all_pocket hG.1 hG.2.1 hG.2.2.1 hG.2.2.2.1 hG.2.2.2.2 ⟨_, hoff ζ₀ hζ₀, rfl⟩
  refine ⟨p, hp, fun ζ hζ => he ▸ ?_⟩
  exact ((half_convex _ _).isPreconnected.image d.Θ hd.diff.continuousOn).subset_connectedComponentIn (mem_image_of_mem _ hζ₀)
    (image_subset_iff.2 hoff) (mem_image_of_mem _ hζ)

/-- **The door, read by the chart of the pocket.** -/
theorem pull_of {c : Curve} {d : Door} {o ρ : ℝ} (hd : d.On (wallOf c o ρ) o ρ) {p : Pocket} (hp : p.ofChord c)
    (hin : ∀ ζ ∈ points (halfDisc d.c (2 * (d.ε : ℝ))), d.Θ ζ ∈ points p.dom) : ∃ Φ₀, Pull p d Φ₀ := by
  obtain ⟨-, -, -, hcomp, ⟨⟨⟨⟨-, -, hbij, -, -⟩, hcont⟩, -, -⟩, hinj⟩, -, hbase, -, -, -⟩ := id hp
  obtain ⟨hFd, -, hFi, hFim, -⟩ := N4_5J.pocket_facts hp
  set V := points (halfDisc d.c (2 * (d.ε : ℝ))) with hV
  have hdom : ∀ w ∈ points p.dom, pt w ∉ c.trace := fun w hw => by
    obtain ⟨z, -, hz⟩ := hcomp
    rw [hz] at hw
    exact (connectedComponentIn_subset _ _ hw).2
  let ψ : SphereMap := InverseOn p.chart (closure half)
  have hψ : ∀ y ∈ closure half, ψ (p.chart y) = y := fun y hy => by
    obtain ⟨h1, h2⟩ := N14_1.inverseOn_spec (mem_image_of_mem p.chart hy)
    exact hinj h1 hy h2
  have hcl : ∀ ζ ∈ d.low, pt (d.Θ ζ) ∈ p.chart '' closure half := fun ζ hζ => by
    rw [N14_1.pocket_chart_image_closure hp]
    have h1 : ContinuousWithinAt (fun ζ => pt (d.Θ ζ)) V ζ :=
      (OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt (hd.cont ζ hζ)).mono fun _ h => mem_low h
    refine closure_mono ?_ (h1.mem_closure_image (lw_closure _ _ hζ))
    rintro _ ⟨ζ', h', rfl⟩
    exact ⟨_, hin ζ' h', rfl⟩
  let g : ℂ → Sph := fun ζ => ψ (pt (d.Θ ζ))
  have hg1 : ∀ ζ ∈ d.low, g ζ ∈ closure half := fun ζ hζ => (N14_1.inverseOn_spec (hcl ζ hζ)).1
  have hg2 : ∀ ζ ∈ d.low, p.chart (g ζ) = pt (d.Θ ζ) := fun ζ hζ => (N14_1.inverseOn_spec (hcl ζ hζ)).2
  have hgc : ContinuousOn g d.low := (N14_1.continuousOn_inverseOn isClosed_closure.isCompact hcont hinj).comp
    (OnePoint.continuous_coe.comp_continuousOn hd.cont) hcl
  have hgi : InjOn g d.low := fun ζ hζ ζ' hζ' h =>
    hd.inj hζ hζ' (OnePoint.coe_injective ((hg2 ζ hζ).symm.trans ((congrArg p.chart h).trans (hg2 ζ' hζ'))))
  have hgV : ∀ ζ ∈ V, g ζ ∈ half := fun ζ hζ => by
    obtain ⟨y, hy, he⟩ := hbij.surjOn ⟨_, hin ζ hζ, rfl⟩
    have : g ζ = y := hinj (hg1 ζ (mem_low hζ)) (subset_closure hy) ((hg2 ζ (mem_low hζ)).trans he.symm)
    rwa [this]
  have hx0 : ∀ {x : ℝ}, |x + d.c| < 2 * (d.ε : ℝ) → (x : ℂ) ∈ d.low := fun {x} h =>
    ⟨le_rfl, by rwa [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]⟩
  have hx1 : ∀ x ∈ Ioo (-(d.c : ℝ) - 2 * d.ε) (-(d.c : ℝ) + 2 * d.ε), |x + d.c| < 2 * (d.ε : ℝ) := fun x hx => by
    rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
  -- the flat side is on the shore of the curve
  have hsh : ∀ x ∈ Ioo (-(d.c : ℝ) - 2 * d.ε) (-(d.c : ℝ) + 2 * d.ε), g x ∈ shore p.side.opp := fun x hx => by
    have h1 := hx0 (hx1 x hx)
    have h2 : p.chart (g x) ∈ c.trace := by rw [hg2 _ h1]; exact (hd.wall x (hx1 x hx)).2
    rcases N7_3.closure_half_cases p.side (hg1 _ h1) with h | h | ⟨z, hz, h⟩ | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · obtain ⟨w, hw, e⟩ := hbij.mapsTo (show pt z ∈ half from ⟨z, hz, rfl⟩)
      rw [h, ← e] at h2
      exact absurd h2 (hdom w hw)
    · exact absurd h2 (Set.disjoint_left.1 hbase ⟨_, h, rfl⟩)
    · exact .inr (.inr h)
  have hray := inner_ray (g := fun x : ℝ => g x) (hgc.comp Complex.continuous_ofReal.continuousOn fun x hx => hx0 (hx1 x hx))
    (fun x hx y hy h => Complex.ofReal_injective (hgi (hx0 (hx1 x hx)) (hx0 (hx1 y hy)) h)) hsh
  have hreal : ∀ x : ℝ, |x + d.c| < 2 * (d.ε : ℝ) → ∃ t ∈ p.side.opp.ray, g x = pt (t : ℂ) := fun x hx => by
    obtain ⟨t, ht, e⟩ := hray x (by rw [abs_lt] at hx; constructor <;> linarith [hx.1, hx.2])
    exact ⟨t, ht, e.symm⟩
  have hfin : ∀ ζ ∈ d.low, pt (value (g ζ)) = g ζ := fun ζ hζ => by
    rcases hζ.1.eq_or_lt with h | h
    · have e : ζ = ((ζ.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h])
      have h2 := hζ.2
      rw [e, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs] at h2
      obtain ⟨t, -, ht⟩ := hreal ζ.re h2
      rw [e, ht]; rfl
    · obtain ⟨z, -, hz⟩ := hgV ζ (by rw [hV, points_half]; exact ⟨h, hζ.2⟩)
      rw [← hz]; rfl
  refine ⟨fun ζ => value (g ζ), fun ζ hζ => ?_, fun ζ hζ ζ' hζ' h => ?_, ?_, fun ζ hζ => ?_, fun x hx => ?_, fun ζ hζ => ?_⟩
  · have h1 : ContinuousAt value (g ζ) := by rw [← hfin ζ hζ]; exact N8_2Arc.continuousAt_value _
    exact ContinuousAt.comp_continuousWithinAt (f := g) (g := value) h1 (hgc ζ hζ)
  · exact hgi hζ hζ' (by rw [← hfin ζ hζ, ← hfin ζ' hζ']; exact congrArg pt h)
  · -- the inverse of the chart is holomorphic
    have hleft : ∀ z ∈ QuantumZipper.H, value (ψ (pt (localCoord p.chart z))) = z := fun z hz => by
      have h1 : pt z ∈ half := ⟨z, hz, rfl⟩
      obtain ⟨w, -, e⟩ := hbij.mapsTo h1
      have h2 : pt (localCoord p.chart z) = p.chart (pt z) := by
        show pt (value (p.chart (pt z))) = _
        rw [← e]; rfl
      rw [h2, hψ _ (subset_closure h1)]; rfl
    have h3 := SmallGammaGeodesics.CC.differentiableOn_leftInv (ψ := fun w => value (ψ (pt w))) QuantumZipper.isOpen_H hFd hFi hleft
    rw [hFim] at h3
    exact h3.comp hd.diff hin
  · obtain ⟨z, hz, e⟩ := hgV ζ hζ
    show 0 < (value (g ζ)).im
    rw [← e]; exact hz
  · obtain ⟨t, ht, e⟩ := hreal x hx
    exact ⟨t, ht, by show value (g x) = _; rw [e]; rfl⟩
  · show p.chart (pt (value (g ζ))) = _
    rw [hfin ζ hζ, hg2 ζ hζ]

/-- **Two branches of the argument.** -/
theorem exists_turn {V : Set ℂ} (hV : IsPreconnected V) {f : ℂ → ℂ} {a b : ℂ → ℝ} (ha : Lift V f a) (hb : Lift V f b) :
    ∃ n : ℤ, ∀ z ∈ V, a z = b z + n * (2 * π) := by
  rcases V.eq_empty_or_nonempty with rfl | ⟨z₀, h₀⟩
  · exact ⟨0, fun z hz => absurd hz (notMem_empty z)⟩
  have hk : ∀ z ∈ V, ∃ k : ℤ, a z - b z = k * (2 * π) := fun z hz => N79_1FedBev.arg_two (ha.2 z hz) (hb.2 z hz)
  have h2 : (2 * π) ≠ 0 := Real.two_pi_pos.ne'
  have hc : ContinuousOn (fun z => (a z - b z) / (2 * π)) V := (ha.1.sub hb.1).div_const _
  have hm : MapsTo (fun z => (a z - b z) / (2 * π)) V (range ((↑) : ℤ → ℝ)) := fun z hz => by
    obtain ⟨k, e⟩ := hk z hz
    exact ⟨k, by simp only [e]; rw [mul_div_cancel_right₀ _ h2]⟩
  have : DiscreteTopology (range ((↑) : ℤ → ℝ)) := (Int.isClosedEmbedding_coe_real.isEmbedding.toHomeomorph.symm.isEmbedding).discreteTopology
  obtain ⟨n, hn⟩ := hm h₀
  refine ⟨n, fun z hz => ?_⟩
  have h3 := hV.constant_of_mapsTo ⟨this⟩ hc hm hz h₀
  simp only at h3 hn
  rw [← hn, div_eq_iff h2] at h3
  linarith

/-- **`ChartPart`.** -/
theorem chartPart : ChartPart := by
  intro c hG d o ρ hd
  have h0 : (0:ℝ) < d.ε := by exact_mod_cast hd.pos
  obtain ⟨p, hp, hin⟩ := exists_pocket hG hd
  obtain ⟨Φ₀, hP⟩ := pull_of hd hp hin
  obtain ⟨Φ, a, hΦ, he⟩ := exists_inner h0 hP.cont hP.inj hP.diff (fun x hx => by obtain ⟨t, -, e⟩ := hP.real x hx; rw [e]; exact Complex.ofReal_im t) hP.up
  obtain ⟨hFd, hFm, hFi, -, hAc⟩ := N4_5J.pocket_facts hp
  have hcal : p.calibrated := hp.2.2.2.2.2.2.2.2.2
  have hx0 : ∀ {x : ℝ}, |x + d.c| < 2 * (d.ε : ℝ) → (x : ℂ) ∈ d.low := fun {x} h =>
    ⟨le_rfl, by rwa [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]⟩
  have hch : ∀ ζ ∈ d.low, p.chart (pt (Φ ζ)) = pt (d.Θ ζ) := fun ζ hζ => by rw [he hζ]; exact hP.chart ζ hζ
  have hFΦ : ∀ ζ ∈ d.low, localCoord p.chart (Φ ζ) = d.Θ ζ := fun ζ hζ => by
    show value (p.chart (pt (Φ ζ))) = _
    rw [hch ζ hζ]; rfl
  refine ⟨p, hp, Φ, a, hΦ, fun x hx => ?_, hch, ?_⟩
  · obtain ⟨t, ht, e⟩ := hP.real x hx
    rw [he (hx0 hx), e, Complex.ofReal_re]; exact ht
  -- the two branches
  set V := points (halfDisc d.c (2 * (d.ε : ℝ))) with hV
  have hVo : IsOpen V := (halfDisc d.c (2 * (d.ε : ℝ))).isOpen
  have hΦH : ∀ ζ ∈ V, Φ ζ ∈ QuantumZipper.H := fun ζ hζ => by rw [he (mem_low hζ)]; exact hP.up ζ hζ
  have hΦd : DifferentiableOn ℂ Φ V := hP.diff.congr fun ζ hζ => he (mem_low hζ)
  have hlift : Lift V d.Θ fun ζ => p.arg (Φ ζ) + a ζ := by
    refine ⟨(hAc.comp hΦd.continuousOn hΦH).add hΦ.lift.1, fun ζ hζ => ?_⟩
    have h1 : deriv d.Θ ζ = deriv (localCoord p.chart) (Φ ζ) * deriv Φ ζ := by
      have h2 : d.Θ =ᶠ[𝓝 ζ] localCoord p.chart ∘ Φ := by
        filter_upwards [hVo.mem_nhds hζ] with w hw using (hFΦ w (mem_low hw)).symm
      rw [h2.deriv_eq]
      exact deriv_comp ζ (hFd.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (hΦH ζ hζ))) (hΦd.differentiableAt (hVo.mem_nhds hζ))
    rw [h1]
    exact N27_1.Q025.argOf_mul (hcal.1.2 _ (hΦH ζ hζ)) (hΦ.lift.2 ζ hζ)
  obtain ⟨n, hn⟩ := exists_turn (half_convex _ _).isPreconnected hlift hd.lift
  refine ⟨n, fun q h => ?_⟩
  -- the field
  have hsub : points (halfDisc d.c d.ε) ⊆ V := by
    rw [hV, points_half, points_half]; exact fun ζ h => ⟨h.1, h.2.trans (by linarith)⟩
  have h1 := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := halfDisc d.c d.ε) (f := localCoord p.chart) (g := Φ) (a := fun z => -chi q * p.arg z)
    (b := fun z => -chi q * a z) hFd hFi hFm (continuousOn_const.mul hAc) (hΦd.mono hsub) ((hP.inj.congr fun ζ hζ => (he hζ).symm).mono fun ζ h => mem_low (hsub h))
    (fun ζ hζ => hΦH ζ (hsub hζ)) (continuousOn_const.mul (hΦ.lift.1.mono hsub)) h
  refine h1.trans (N14_1.pullAdd_congrOn (fun ζ hζ => hFΦ ζ (mem_low (hsub hζ))) (fun ζ hζ => ?_) h)
  show -chi q * p.arg (Φ ζ) + -chi q * a ζ = -chi q * (d.α ζ + n * (2 * π))
  rw [← hn ζ (hsub hζ)]; ring

end IGBlueprint.Lib.N79_1FedRwc
