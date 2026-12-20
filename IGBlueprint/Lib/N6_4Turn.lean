import IGBlueprint.Lib.N4_6BoundaryTurn

/-! Node 6.4, interior tips. The integer turn of a continuous derivative
argument is locally constant along regular reflected boundary points, and
it needs the argument only on the half-balls of those points. One anchor
with zero limit fixes the turn to zero throughout a connected interval. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Classical

namespace IGBlueprint.Lib.N6_4

open IGBlueprint IGBlueprint.Lib.N4_6PositiveReal IGBlueprint.Lib.N4_5X
open IGBlueprint.Lib.N4_5

/-- A reflected regular point carries a locally constant integer turn,
for a lift given only on its half-ball. -/
theorem local_turn {F G : ℂ → ℂ} {a : ℂ → ℝ} {x r : ℝ} (hr : 0 < r)
    (hL : Lift (ball (x : ℂ) r ∩ QuantumZipper.H) F a)
    (hd : DifferentiableOn ℂ G (ball (x : ℂ) r))
    (he : EqOn G F (ball (x : ℂ) r ∩ QuantumZipper.H))
    (hreal : ∀ z ∈ ball (x : ℂ) r, z.im = 0 → (G z).im = 0)
    (hm : MapsTo G (ball (x : ℂ) r ∩ QuantumZipper.H) QuantumZipper.H)
    (hi : InjOn G (ball (x : ℂ) r ∩ QuantumZipper.H)) :
    ∃ δ > 0, ∃ n : ℤ, ∀ y : ℝ, (y : ℂ) ∈ ball (x : ℂ) δ →
      Tendsto a (𝓝[QuantumZipper.H] (y : ℂ)) (𝓝 ((n : ℝ)*(2*Real.pi))) := by
  obtain ⟨d,hd0,hder⟩ := reflected_deriv_positive hr hd hreal hm hi
  have hdc : ContinuousOn (deriv G) (ball (x : ℂ) r) :=
    (hd.analyticOnNhd isOpen_ball).deriv.continuousOn
  have hdpos : 0 < (deriv G x).re := by rw [hder,ofReal_re]; exact hd0
  have hev : ∀ᶠ z in 𝓝 (x : ℂ), 0 < (deriv G z).re :=
    (continuous_re.continuousAt.comp ((hdc _ (mem_ball_self hr)).continuousAt
      (ball_mem_nhds _ hr))).tendsto.eventually (Ioi_mem_nhds hdpos)
  obtain ⟨ρ,hρ,hρd⟩ := Metric.eventually_nhds_iff.1 hev
  let δ := min r ρ / 2
  have hδ : 0 < δ := div_pos (lt_min hr hρ) (by norm_num)
  have hδr : δ < r := by dsimp [δ]; linarith [min_le_left r ρ]
  have hδρ : δ < ρ := by dsimp [δ]; linarith [min_le_right r ρ]
  let D := ball (x : ℂ) δ ∩ QuantumZipper.H
  have hDpc : IsPreconnected D :=
    ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hsub : D ⊆ ball (x : ℂ) r ∩ QuantumZipper.H :=
    inter_subset_inter (ball_subset_ball hδr.le) subset_rfl
  have hDo : IsOpen D := isOpen_ball.inter QuantumZipper.isOpen_H
  have hargpos (z : ℂ) (hz : z ∈ ball (x : ℂ) δ) : 0 < (deriv G z).re :=
    hρd (ball_subset_ball hδρ.le hz)
  have hderEq : EqOn (deriv G) (deriv F) D := (he.mono hsub).deriv hDo
  let b := fun z => a z - Complex.arg (deriv G z)
  have hb : ContinuousOn b D := (hL.1.mono hsub).sub
    (continuousOn_arg.comp (hdc.mono (inter_subset_left.trans (ball_subset_ball hδr.le)))
      (fun z hz => Or.inl (hargpos z hz.1)))
  have hbT : MapsTo b D TT := by
    intro z hz
    have h := argOf_sub_mem_TT (hL.2 z (hsub hz))
    change a z - Complex.arg (deriv G z) ∈ TT
    rwa [hderEq hz]
  let z₀ := (x : ℂ)+((δ/2 : ℝ) : ℂ)*I
  have hz₀ : z₀ ∈ D := by
    refine ⟨?_,?_⟩
    · change dist z₀ (x : ℂ) < δ
      rw [dist_eq_norm,show z₀ - (x : ℂ) = ((δ/2 : ℝ) : ℂ)*I by simp [z₀],norm_mul,norm_I,
        mul_one,norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
      linarith
    · change 0 < z₀.im
      simp [z₀,show 0 < δ/2 by positivity]
  obtain ⟨n,hn⟩ := hbT hz₀
  change n • (2 * Real.pi) = b z₀ at hn
  rw [zsmul_eq_mul] at hn
  have hconst (z : ℂ) (hz : z ∈ D) : b z = (n : ℝ)*(2*Real.pi) :=
    (hDpc.constant_of_mapsTo isDiscrete_TT hb hbT hz hz₀).trans hn.symm
  refine ⟨δ,hδ,n,?_⟩
  intro y hy
  have hyr := ball_subset_ball hδr.le hy
  have hdim : (deriv G y).im = 0 := by
    apply im_deriv_eq_zero ((hd.differentiableAt (isOpen_ball.mem_nhds hyr)).hasDerivAt)
    filter_upwards [continuous_ofReal.tendsto y |>.eventually (isOpen_ball.mem_nhds hyr)] with t ht
    exact hreal _ ht (by simp)
  have harg0 : Complex.arg (deriv G y) = 0 := by
    have h : deriv G y = ((deriv G y).re : ℂ) := by apply Complex.ext <;> simp [hdim]
    rw [h]
    exact Complex.arg_ofReal_of_nonneg (hargpos _ hy).le
  have hlim : Tendsto (Complex.arg ∘ deriv G) (𝓝[QuantumZipper.H] (y : ℂ)) (𝓝 0) := by
    rw [← harg0]
    exact ((continuousAt_arg (Or.inl (hargpos _ hy))).comp ((hdc _ hyr).continuousAt
      (isOpen_ball.mem_nhds hyr))).tendsto.mono_left nhdsWithin_le_nhds
  have hlim' := hlim.add_const ((n : ℝ)*(2*Real.pi))
  rw [zero_add] at hlim'
  refine hlim'.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hy),self_mem_nhdsWithin] with z hz hzH
  have hh := hconst z ⟨hz,hzH⟩
  change a z - Complex.arg (deriv G z) = _ at hh
  change Complex.arg (deriv G z) + _ = a z
  linarith

/-- The local reflected regularity data of a map at a real point, with a
continuous derivative argument on the half-ball. -/
def TurnRegular (F : ℂ → ℂ) (a : ℂ → ℝ) (x : ℝ) : Prop :=
  ∃ ε > 0, ∃ G : ℂ → ℂ, Lift (ball (x : ℂ) ε ∩ QuantumZipper.H) F a ∧
    DifferentiableOn ℂ G (ball (x : ℂ) ε) ∧ EqOn G F (ball (x : ℂ) ε ∩ QuantumZipper.H) ∧
    (∀ z ∈ ball (x : ℂ) ε, z.im = 0 → (G z).im = 0) ∧
    MapsTo G (ball (x : ℂ) ε ∩ QuantumZipper.H) QuantumZipper.H ∧
    InjOn G (ball (x : ℂ) ε ∩ QuantumZipper.H)

/-- **One integer turn along a connected interval of regular points.** -/
theorem interval_turn {F : ℂ → ℂ} {a : ℂ → ℝ} {l r : ℝ} (hlr : l < r)
    (hext : ∀ x ∈ Ioo l r, TurnRegular F a x) :
    ∃ n : ℤ, ∀ x ∈ Ioo l r,
      Tendsto a (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 ((n : ℝ)*(2*Real.pi))) := by
  let b (x : ℝ) := limUnder (𝓝[QuantumZipper.H] (x : ℂ)) a
  have hloc (x : ℝ) (hx : x ∈ Ioo l r) : ∃ δ > 0, ∃ n : ℤ, ∀ y : ℝ,
      (y : ℂ) ∈ ball (x : ℂ) δ → b y = (n : ℝ)*(2*Real.pi) ∧
        Tendsto a (𝓝[QuantumZipper.H] (y : ℂ)) (𝓝 (b y)) := by
    obtain ⟨ε,hε,G,hL,hd,he,hreal,hm,hi⟩ := hext x hx
    obtain ⟨δ,hδ,n,hn⟩ := local_turn hε hL hd he hreal hm hi
    refine ⟨δ,hδ,n,fun y hy => ?_⟩
    haveI : (𝓝[QuantumZipper.H] (y : ℂ)).NeBot := nhdsWithin_QH_neBot y
    have hh : b y = (n : ℝ)*(2*Real.pi) := Tendsto.limUnder_eq (hn y hy)
    exact ⟨hh,by rw [hh]; exact hn y hy⟩
  have hBm : MapsTo b (Ioo l r) TT := by
    intro x hx
    obtain ⟨δ,hδ,n,hn⟩ := hloc x hx
    rw [(hn x (mem_ball_self hδ)).1]
    exact mem_TT n
  have hBc : ContinuousOn b (Ioo l r) := by
    intro x hx
    obtain ⟨δ,hδ,n,hn⟩ := hloc x hx
    have he : b =ᶠ[𝓝 x] fun _ => (n : ℝ)*(2*Real.pi) :=
      ((continuous_ofReal.continuousAt (x := x)).tendsto.eventually (ball_mem_nhds _ hδ)).mono
        fun y hy => (hn y hy).1
    exact (continuousAt_const.congr_of_eventuallyEq he).continuousWithinAt
  obtain ⟨x,hx⟩ := nonempty_Ioo.2 hlr
  obtain ⟨n,hn⟩ := hBm hx
  change n • (2 * Real.pi) = b x at hn
  rw [zsmul_eq_mul] at hn
  refine ⟨n,?_⟩
  intro y hy
  obtain ⟨δ,hδ,m,hm⟩ := hloc y hy
  have hb := (isPreconnected_Ioo.constant_of_mapsTo isDiscrete_TT hBc hBm hy hx).trans hn.symm
  rw [← hb]
  exact (hm y (mem_ball_self hδ)).2

/-- **Anchored turn.** A zero limit at one point of a connected interval
of regular points gives a zero limit at every point of it. -/
theorem anchored_turn {F : ℂ → ℂ} {a : ℂ → ℝ} {l r : ℝ}
    (hext : ∀ x ∈ Ioo l r, TurnRegular F a x) {x₁ : ℝ} (hx₁ : x₁ ∈ Ioo l r)
    (h₁ : Tendsto a (𝓝[QuantumZipper.H] (x₁ : ℂ)) (𝓝 0)) :
    ∀ x ∈ Ioo l r, Tendsto a (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 0) := by
  obtain ⟨n,hn⟩ := interval_turn (hx₁.1.trans hx₁.2) hext
  haveI : (𝓝[QuantumZipper.H] (x₁ : ℂ)).NeBot := nhdsWithin_QH_neBot x₁
  have he := tendsto_nhds_unique (hn x₁ hx₁) h₁
  intro x hx
  have h := hn x hx
  rwa [he] at h

end IGBlueprint.Lib.N6_4
