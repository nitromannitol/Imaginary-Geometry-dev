import IGBlueprint.Lib.N27_1ChartIdent
import IGBlueprint.Lib.N27_1OpeningLift

/-! Node 27.1 (board draft, igc-c2): the ray-step read, assembled.

For a usable opening with a small nest (closed outer cap in `closedBall 0 (3R)`) and the lifted
word of the exit stop, `InteriorTests`' read `o.fromExit N p s x` has as field part the pullback of
`x.2` through `F = chart (inv s) ∘ o.f`, plus `−A·θ − b·log‖F‖ − σ·φ + c`. Here `θ` and `φ` are
continuous lifts of `arg F` and `arg F′` on the open outer cap (`ray_read_eq`).

Cap facts: `isConnected_points'` reproduces the proof of `N37_3.isConnected_points` (N37_3G1
reaches S27, so it is not imported; provenance recorded). The other facts come from `Cap.valid`
and `Cap.within`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

/-- (Proof as in `N37_3.isConnected_points`.) -/
theorem isConnected_points' {A : Cap} (hA : A.valid) : IsConnected (points A.inside) := by
  obtain ⟨z₀, hz₀, hU⟩ := hA.2.2.2.2.2.1
  have hind : Topology.IsInducing ((↑) : ℂ → OnePoint ℂ) :=
    OnePoint.isOpenEmbedding_coe.isInducing
  have hc : IsConnected (onSphere A.inside) := by
    rw [hU]
    exact isConnected_connectedComponentIn_iff.2 hz₀
  obtain ⟨_, z, hz, -⟩ := hc.1
  exact ⟨⟨z, hz⟩, hind.isPreconnected_image.1 hc.2⟩

theorem im_pos_of_mem {A : Cap} (hA : A.valid) {w : ℂ} (hw : w ∈ points A.inside) :
    0 < w.im := by
  obtain ⟨z₀, -, hU⟩ := hA.2.2.2.2.2.1
  have h1 : pt w ∈ onSphere A.inside := ⟨w, hw, rfl⟩
  rw [hU] at h1
  obtain ⟨y, hy, hyw⟩ := (connectedComponentIn_subset _ _ h1).1
  have : y = w := OnePoint.coe_injective hyw
  rw [← this]; exact hy

theorem points_subset_of_within {A B : Cap} (h : A.within B) :
    points A.inside ⊆ points B.inside := by
  intro w hw
  obtain ⟨y, hy, hyw⟩ := h.2.2.1 ⟨w, hw, rfl⟩
  have : y = w := OnePoint.coe_injective hyw
  rw [← this]; exact hy

theorem continuousOn_f_of_im (o : Opening) (hz : 0 < o.z.im) {S : Set ℂ}
    (hS : ∀ w ∈ S, 0 < w.im) : ContinuousOn o.f S := by
  have hne : ∀ w ∈ S, w - star o.z ≠ 0 := by
    intro w hw h
    have := congrArg Complex.im (sub_eq_zero.1 h)
    rw [Complex.star_def, Complex.conj_im] at this
    linarith [hS w hw]
  show ContinuousOn (fun w => o.poleImage * (w - o.z) / (w - star o.z)) S
  exact (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).div
    (continuousOn_id.sub continuousOn_const) hne

/-- `0` lies in the closed cap: `realPt 0` is on the frontier, through the flat. -/
theorem zero_mem_closure_points {A : Cap} (hA : A.valid) : (0 : ℂ) ∈ closure (points A.inside) := by
  have hind : Topology.IsInducing ((↑) : ℂ → OnePoint ℂ) :=
    OnePoint.isOpenEmbedding_coe.isInducing
  rw [hind.closure_eq_preimage_closure_image]
  have hfr : realPt 0 ∈ frontier (onSphere A.inside) := by
    rw [hA.2.2.2.2.2.2.1]
    exact Or.inr ⟨0, ⟨hA.1.le, hA.2.1.le⟩, rfl⟩
  exact frontier_subset_closure hfr

/-- **`sameBranch` of the opening is the explicit lift on a small nest.** -/
theorem sameBranch_f_eq (o : Opening) (N : Nest) (hN : N.valid) (hR : 0 < o.R)
    (hz : 8 * o.R < o.z.im) (hK : closure (points N.outer.inside) ⊆ closedBall 0 (3 * o.R)) :
    ∀ w ∈ closure (points N.outer.inside),
      Opening.sameBranch N o.f o.a.w w = OpeningLift.liftF o w := by
  have hpc : IsPreconnected (closure (points N.outer.inside)) :=
    (isConnected_points' hN.2.2.1).2.closure
  have h0 := zero_mem_closure_points hN.2.2.1
  obtain ⟨hc₁, h0₁, ha₁⟩ := OpeningLift.sameBranch_f_spec o N hR hz hK
  obtain ⟨hc₂, h0₂, ha₂⟩ := OpeningLift.exists_lift_f o hR hz hK
  intro w hw
  have hT : ∀ z ∈ closure (points N.outer.inside), ∃ n : ℤ,
      (fun z => Opening.sameBranch N o.f o.a.w z - OpeningLift.liftF o z) z = n * fullTurn :=
    fun z hz' => ArcTurn.argOf_sub (ha₁ z hz') (ha₂ z hz')
  have := turn_const hpc (hc₁.sub hc₂) hT hw h0
  simp only [Pi.sub_apply, h0₁, h0₂, sub_self] at this
  linarith

/-- **`sameBranch` of the opening's derivative is the explicit lift on a small nest.** -/
theorem sameBranch_df_eq (o : Opening) (N : Nest) (hN : N.valid) (hR : 0 < o.R)
    (hz : 8 * o.R < o.z.im) (hK : closure (points N.outer.inside) ⊆ closedBall 0 (3 * o.R)) :
    ∀ w ∈ closure (points N.outer.inside),
      Opening.sameBranch N (deriv o.f) (o.a.w + π / 2) w = OpeningLift.liftDF o w := by
  have hpc : IsPreconnected (closure (points N.outer.inside)) :=
    (isConnected_points' hN.2.2.1).2.closure
  have h0 := zero_mem_closure_points hN.2.2.1
  obtain ⟨hc₁, h0₁, ha₁⟩ := OpeningLift.sameBranch_df_spec o N hR hz hK
  obtain ⟨hc₂, h0₂, ha₂⟩ := OpeningLift.exists_lift_df o hR hz hK
  intro w hw
  have hT : ∀ z ∈ closure (points N.outer.inside), ∃ n : ℤ,
      (fun z => Opening.sameBranch N (deriv o.f) (o.a.w + π / 2) z - OpeningLift.liftDF o z) z =
        n * fullTurn :=
    fun z hz' => ArcTurn.argOf_sub (ha₁ z hz') (ha₂ z hz')
  have := turn_const hpc (hc₁.sub hc₂) hT hw h0
  simp only [Pi.sub_apply, h0₁, h0₂, sub_self] at this
  linarith

/-- **The window term in closed form on a small nest.** -/
theorem windowTerm_eq (o : Opening) (N : Nest) (hN : N.valid) (hR : 0 < o.R)
    (hz : 8 * o.R < o.z.im) (hK : closure (points N.outer.inside) ⊆ closedBall 0 (3 * o.R))
    (q b : ℝ) {w : ℂ} (hw : w ∈ closure (points N.outer.inside)) :
    o.windowTerm N q b w = o.a.strength q * OpeningLift.liftF o w + b * Real.log ‖o.f w‖ -
      chi q * OpeningLift.liftDF o w := by
  show o.a.strength q * Opening.sameBranch N o.f o.a.w w + b * Real.log ‖o.f w‖ -
      chi q * Opening.sameBranch N (deriv o.f) (o.a.w + π / 2) w = _
  rw [sameBranch_f_eq o N hN hR hz hK w hw, sameBranch_df_eq o N hN hR hz hK w hw]

variable {e : PlaneRay} {s : ℝ}

/-- **The ray-step read.** -/
theorem ray_read_eq {U : Window} (hf : reciprocalDisk (e.trace s) s (e.inv s)) (p : Seed)
    (hq : 0 < p.q) (o : Opening) (N : Nest) (hu : o.usable N)
    (ho : o.a = e.lifted p.ρ s)
    (hsmall : closure (points N.outer.inside) ⊆ closedBall 0 (3 * o.R))
    (x : ExitPair U) (hx : x.1 = e) :
    ∃ (θ φ : ℂ → ℝ) (c : ℝ), ContinuousOn θ (points N.outer.inside) ∧
      (∀ z ∈ points N.outer.inside, ArgOf (θ z) (N21_3.chart (e.inv s) (o.f z))) ∧
      ContinuousOn φ (points N.outer.inside) ∧
      (∀ z ∈ points N.outer.inside,
        ArgOf (φ z) (deriv (N21_3.chart (e.inv s)) (o.f z) * deriv o.f z)) ∧
      (o.fromExit N p s x).2 = pullAdd N.middle.inside (fun z => N21_3.chart (e.inv s) (o.f z))
        (fun z => -p.A * θ z - p.b * Real.log ‖N21_3.chart (e.inv s) (o.f z)‖ - p.σ * φ z + c)
        x.2 := by
  obtain ⟨⟨-, hR, hz8, -⟩, hN, hzc⟩ := hu
  have hz : 0 < o.z.im := by linarith
  set S := points N.outer.inside with hSdef
  have hSH : ∀ w ∈ S, 0 < w.im := fun w hw => im_pos_of_mem hN.2.2.1 hw
  have hfc : ContinuousOn o.f S := continuousOn_f_of_im o hz hSH
  have hfK : MapsTo o.f S (N21_3.puncDisc : Set ℂ) := fun w hw =>
    OpeningLift.f_mem_puncDisc o hz (hSH w hw) (fun h => hzc (h ▸ subset_closure hw))
  have hs1 := OpeningLift.sameBranch_f_spec o N hR hz8 hsmall
  have hs2 := OpeningLift.sameBranch_df_spec o N hR hz8 hsmall
  have h₁ := hs1.1.mono (subset_closure : S ⊆ closure S)
  have h₁a : ∀ z ∈ S, ArgOf (Opening.sameBranch N o.f o.a.w z) (o.f z) :=
    fun z hz => hs1.2.2 z (subset_closure hz)
  have h₂ := hs2.1.mono (subset_closure : S ⊆ closure S)
  have h₂a : ∀ z ∈ S,
      ArgOf (Opening.sameBranch N (deriv o.f) (o.a.w + π / 2) z) (deriv o.f z) :=
    fun z hz => hs2.2.2 z (subset_closure hz)
  have hK : IsPreconnected S := (isConnected_points' hN.2.2.1).2
  have hstr : o.a.strength p.q = p.a := by rw [ho]; exact strength_lifted p e s hq
  obtain ⟨θ, φ, hθ, hθa, hφ, hφa⟩ := exists_lifts_F hf o N hfc hfK h₁ h₁a h₂ h₂a
  obtain ⟨c, hc⟩ := exists_window_chart_const hf p o N hK hstr hfc hfK h₁ h₁a h₂ h₂a hθ hθa hφ hφa
  have hMS : points N.middle.inside ⊆ S := points_subset_of_within hN.2.2.2.2
  exact ⟨θ, φ, c, hθ, hθa, hφ, hφa, fromExit_read_eq hf p o N x hx hMS hc⟩

end IGBlueprint.Lib.N27_1
