import IGBlueprint.Lib.N11_4TrimGeomParts
import IGBlueprint.Lib.N11_4TrimChoiceOffA
import IGBlueprint.Lib.N5_3FinDisk
import InteractingSLE.Foundations.OrientationWinding

/-! # Node 11.4: the field `Room.flankOffRay` on trimmed records

In the disc: the flank set of the side `t` carries a path from the end point of the first end to a point of the closed
ray of `t` which lies beyond the window.  Closed by the arc of the circle back, it winds round the points just above
a point `q` of the window and not round the region of the base point, which reaches the ray of the other side. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real unitInterval

noncomputable section

namespace IGBlueprint.Lib.N11_4
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4F
  IGBlueprint.Lib.N11_4BorelChart InteractingSLE.Orientation

namespace Choice
namespace OffRay

/-! ### In the disc -/

/-- `f`, then `g`. -/
def join (f g : ℝ → ℂ) (s : ℝ) : ℂ := if s ≤ 1 / 2 then f (2 * s) else g (2 * s - 1)

theorem join_zero (f g : ℝ → ℂ) : join f g 0 = f 0 := by
  rw [join, if_pos (by norm_num), mul_zero]

theorem join_one (f g : ℝ → ℂ) : join f g 1 = g 1 := by
  rw [join, if_neg (by norm_num)]
  norm_num

theorem continuousOn_join {f g : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (h : f 1 = g 0) : ContinuousOn (join f g) (Icc 0 1) := by
  have m1 : MapsTo (fun s : ℝ => 2 * s) (Icc 0 (1 / 2)) (Icc 0 1) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have m2 : MapsTo (fun s : ℝ => 2 * s - 1) (Icc (1 / 2) 1) (Icc 0 1) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have c1 : ContinuousOn (join f g) (Icc 0 (1 / 2)) :=
    (hf.comp (by fun_prop : Continuous fun s : ℝ => 2 * s).continuousOn m1).congr fun s hs => by
      simp [join, hs.2, -one_div]
  have c2 : ContinuousOn (join f g) (Icc (1 / 2) 1) :=
    (hg.comp (by fun_prop : Continuous fun s : ℝ => 2 * s - 1).continuousOn m2).congr fun s hs => by
      rcases hs.1.eq_or_lt with e | e
      · subst e
        rw [join, if_pos le_rfl]
        norm_num [h]
      · simp [join, not_le.2 e, -one_div]
  have := c1.union_of_isClosed c2 isClosed_Icc isClosed_Icc
  rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at this

theorem image_join (f g : ℝ → ℂ) : join f g '' Icc 0 1 ⊆ f '' Icc 0 1 ∪ g '' Icc 0 1 := by
  rintro _ ⟨s, hs, rfl⟩
  unfold join
  split
  · rename_i h
    exact Or.inl ⟨2 * s, ⟨by linarith [hs.1], by linarith⟩, rfl⟩
  · rename_i h
    exact Or.inr ⟨2 * s - 1, ⟨by linarith [not_le.1 h], by linarith [hs.2]⟩, rfl⟩

/-- The winding number of a loop of two paths is the sum of the increments of their logarithms. -/
theorem join_wind {f g Lf Lg : ℝ → ℂ} {z : ℂ} (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (h : f 1 = g 0) (h' : g 1 = f 0) (fz : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ z) (gz : ∀ t ∈ Icc (0 : ℝ) 1, g t ≠ z)
    (cf : ContinuousOn Lf (Icc 0 1)) (cg : ContinuousOn Lg (Icc 0 1))
    (ef : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (Lf t) = f t - z)
    (eg : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (Lg t) = g t - z) :
    (Lf 1 - Lf 0) + (Lg 1 - Lg 0) = (windNum (join f g) z : ℂ) * (2 * π * Complex.I) := by
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  set L := join Lf (fun s => Lg s - Lg 0 + Lf 1) with hL
  have cL : ContinuousOn L (Icc 0 1) :=
    continuousOn_join cf ((cg.sub continuousOn_const).add continuousOn_const) (by ring)
  have off : ∀ t ∈ Icc (0 : ℝ) 1, join f g t ≠ z := by
    intro t ht he
    rcases image_join f g ⟨t, ht, rfl⟩ with ⟨s, hs, es⟩ | ⟨s, hs, es⟩
    · exact fz s hs (es.trans he)
    · exact gz s hs (es.trans he)
  have ex : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (L t) = join f g t - z := by
    intro t ht
    simp only [hL, join]
    split
    · rename_i k
      exact ef _ ⟨by linarith [ht.1], by linarith⟩
    · rename_i k
      have m : 2 * t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [not_le.1 k], by linarith [ht.2]⟩
      have n0 : g 0 - z ≠ 0 := sub_ne_zero.2 (gz 0 i0)
      rw [Complex.exp_add, Complex.exp_sub, eg _ m, eg 0 i0, ef 1 i1, h]
      exact div_mul_cancel₀ _ n0
  have := windNum_spec (continuousOn_join hf hg h) off (by rw [join_zero, join_one, h']) cL ex
  rw [← this, hL, join_one, join_zero]
  ring

/-- A loop in the closed disc does not wind round a point off it which is not inside the open disc. -/
theorem wind_outer {δ : ℝ → ℂ} (hδ : ContinuousOn δ (Icc 0 1)) (hl : δ 0 = δ 1) (h1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖δ t‖ ≤ 1)
    {w : ℂ} (hw : 1 ≤ ‖w‖) (hwδ : w ∉ δ '' Icc 0 1) : windNum δ w = 0 := by
  set S := segment ℝ w ((2 : ℝ) • w) with hS
  have off : Disjoint S (δ '' Icc 0 1) := by
    rw [Set.disjoint_left]
    intro y hy hyδ
    rw [hS, segment_eq_image'] at hy
    obtain ⟨a, ha, rfl⟩ := hy
    have e : w + a • ((2 : ℝ) • w - w) = (1 + a) • w := by module
    simp only [e] at hyδ
    rcases ha.1.eq_or_lt with a0 | a0
    · rw [← a0, add_zero, one_smul] at hyδ
      exact hwδ hyδ
    obtain ⟨t, ht, et⟩ := hyδ
    have n : ‖(1 + a) • w‖ = (1 + a) * ‖w‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    have := h1 t ht
    rw [et, n] at this
    nlinarith
  rw [windNum_eq_of_isPreconnected hδ hl (convex_segment _ _).isPreconnected off (left_mem_segment ℝ _ _)
    (right_mem_segment ℝ w ((2 : ℝ) • w))]
  refine windNum_eq_zero_of_norm_lt hδ hl fun t ht => (h1 t ht).trans_lt ?_
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

/-- The arc of the circle from the angle `a` to the angle `b`. -/
def arc (a b : ℝ) (u : ℝ) : ℂ := Complex.exp ((((1 - u) * a + u * b : ℝ) : ℂ) * Complex.I)

theorem continuous_arc (a b : ℝ) : Continuous (arc a b) := by
  unfold arc
  fun_prop

theorem norm_arc (a b u : ℝ) : ‖arc a b u‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem arc_zero (a b : ℝ) : arc a b 0 = Complex.exp ((a : ℂ) * Complex.I) := by simp [arc]

theorem arc_one (a b : ℝ) : arc a b 1 = Complex.exp ((b : ℂ) * Complex.I) := by simp [arc]

/-- **The side of a cross cut.**  `γ` runs in the closed disc from the angle `θ₀` to the angle `θ₁`.  `U` is a
piece of the open disc off `γ`, joined by `V` to a boundary point off the arc from `θ₁` to `θ₀`.  Then the closure of
`U` meets the circle only on `γ` or on the arc the other way round, from `θ₁` to `θ₀ - 2π`. -/
theorem disc_side {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) (h1 : ∀ u ∈ Icc (0 : ℝ) 1, ‖γ u‖ ≤ 1) {θ₀ θ₁ : ℝ}
    (e0 : γ 0 = Complex.exp ((θ₀ : ℂ) * Complex.I)) (e1 : γ 1 = Complex.exp ((θ₁ : ℂ) * Complex.I))
    {U V : Set ℂ} (hU : IsPreconnected U) (hUb : U ⊆ ball 0 1) (hUγ : Disjoint U (γ '' Icc 0 1))
    (hV : IsPreconnected V) (hVγ : Disjoint V (γ '' Icc 0 1)) (hVgg1 : Disjoint V (arc θ₁ θ₀ '' Icc 0 1))
    (hUV : (U ∩ V).Nonempty) {w₁ : ℂ} (hw₁ : w₁ ∈ V) (n₁ : ‖w₁‖ = 1) {q : ℂ} (nq : ‖q‖ = 1)
    (qγ : q ∉ γ '' Icc 0 1) (qgg1 : q ∉ arc θ₁ (θ₀ - 2 * π) '' Icc 0 1) : q ∉ closure U := by
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  set gg1 := arc θ₁ θ₀ with hgg1
  set gg2 := arc θ₁ (θ₀ - 2 * π) with hgg2
  have cgg1 : ContinuousOn gg1 (Icc 0 1) := (continuous_arc _ _).continuousOn
  have cgg2 : ContinuousOn gg2 (Icc 0 1) := (continuous_arc _ _).continuousOn
  have turn : Complex.exp (((θ₀ - 2 * π : ℝ) : ℂ) * Complex.I) = Complex.exp ((θ₀ : ℂ) * Complex.I) := by
    have : (((θ₀ - 2 * π : ℝ) : ℂ) * Complex.I) = (θ₀ : ℂ) * Complex.I - 2 * π * Complex.I := by
      push_cast
      ring
    rw [this, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  have j1 : γ 1 = gg1 0 := by rw [e1, hgg1, arc_zero]
  have j0 : gg1 1 = γ 0 := by rw [e0, hgg1, arc_one]
  have j1' : γ 1 = gg2 0 := by rw [e1, hgg2, arc_zero]
  have j0' : gg2 1 = γ 0 := by rw [e0, hgg2, arc_one, turn]
  -- the sum of the increments
  have key : ∀ (τ : ℝ → ℂ), ContinuousOn τ (Icc 0 1) → γ 1 = τ 0 → τ 1 = γ 0 → ∀ z, z ∉ γ '' Icc 0 1 →
      z ∉ τ '' Icc 0 1 → ∀ Lγ Lτ : ℝ → ℂ, ContinuousOn Lγ (Icc 0 1) → ContinuousOn Lτ (Icc 0 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (Lγ t) = γ t - z) → (∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (Lτ t) = τ t - z) →
      (Lγ 1 - Lγ 0) + (Lτ 1 - Lτ 0) = (windNum (join γ τ) z : ℂ) * (2 * π * Complex.I) := by
    intro τ cτ a b z zγ zτ Lγ Lτ cγ' cτ' eγ eτ
    exact join_wind hγ cτ a b (fun t ht e => zγ ⟨t, ht, e⟩) (fun t ht e => zτ ⟨t, ht, e⟩) cγ' cτ' eγ eτ
  have loop : ∀ (τ : ℝ → ℂ), ContinuousOn τ (Icc 0 1) → γ 1 = τ 0 → τ 1 = γ 0 → (∀ t, ‖τ t‖ = 1) →
      ContinuousOn (join γ τ) (Icc 0 1) ∧ join γ τ 0 = join γ τ 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, ‖join γ τ t‖ ≤ 1 := by
    intro τ cτ a b n
    refine ⟨continuousOn_join hγ cτ a, by rw [join_zero, join_one, b], fun t ht => ?_⟩
    rcases image_join γ τ ⟨t, ht, rfl⟩ with ⟨s, hs, es⟩ | ⟨s, -, es⟩
    · rw [← es]
      exact h1 s hs
    · rw [← es, n]
  obtain ⟨cl, ll, nl⟩ := loop gg1 cgg1 j1 j0 (norm_arc _ _)
  obtain ⟨cl', ll', nl'⟩ := loop gg2 cgg2 j1' j0' (norm_arc _ _)
  -- on `U` the first loop does not wind
  have offV : Disjoint V (join γ gg1 '' Icc 0 1) :=
    (disjoint_union_right.2 ⟨hVγ, hVgg1⟩).mono_right (image_join _ _)
  have offU : Disjoint U (join γ gg1 '' Icc 0 1) := by
    refine (disjoint_union_right.2 ⟨hUγ, ?_⟩).mono_right (image_join _ _)
    rw [Set.disjoint_left]
    rintro y hy ⟨t, -, rfl⟩
    have := hUb hy
    rw [mem_ball_zero_iff, norm_arc] at this
    exact lt_irrefl _ this
  obtain ⟨a, aU, aV⟩ := hUV
  have W0 : ∀ u ∈ U, windNum (join γ gg1) u = 0 := by
    intro u hu
    have o : w₁ ∉ join γ gg1 '' Icc 0 1 := Set.disjoint_left.1 offV hw₁
    have w := wind_outer cl ll nl n₁.ge o
    rw [windNum_eq_of_isPreconnected cl ll hU offU hu aU, windNum_eq_of_isPreconnected cl ll hV offV aV hw₁, w]
  intro hq
  have closed : IsClosed (γ '' Icc 0 1 ∪ gg2 '' Icc 0 1) :=
    ((isCompact_Icc.image_of_continuousOn hγ).union (isCompact_Icc.image_of_continuousOn cgg2)).isClosed
  obtain ⟨r, r0, rsub⟩ := Metric.isOpen_iff.1 closed.isOpen_compl q (fun h => h.elim qγ qgg1)
  obtain ⟨u, uU, du⟩ := Metric.mem_closure_iff.1 hq r r0
  have um : u ∈ ball q r := by rwa [mem_ball, dist_comm]
  have ballOff : Disjoint (ball q r) (join γ gg2 '' Icc 0 1) :=
    (subset_compl_iff_disjoint_right.1 rsub).mono_right (image_join _ _)
  have q' : q ∉ join γ gg2 '' Icc 0 1 := Set.disjoint_left.1 ballOff (mem_ball_self r0)
  have W1 : windNum (join γ gg2) u = 0 := by
    rw [windNum_eq_of_isPreconnected cl' ll' (convex_ball q r).isPreconnected ballOff um (mem_ball_self r0)]
    exact wind_outer cl' ll' nl' nq.ge q'
  have uγ : u ∉ γ '' Icc 0 1 := Set.disjoint_left.1 hUγ uU
  have ugg2 : u ∉ gg2 '' Icc 0 1 := fun h => rsub um (Or.inr h)
  have nu : ‖u‖ < 1 := mem_ball_zero_iff.1 (hUb uU)
  have ugg1 : u ∉ gg1 '' Icc 0 1 := by
    rintro ⟨t, -, rfl⟩
    rw [norm_arc] at nu
    exact lt_irrefl _ nu
  obtain ⟨Lγ, c1, x1⟩ := exists_lift hγ (w := u) fun t ht e => uγ ⟨t, ht, e⟩
  obtain ⟨Lgg1, c2, x2⟩ := exists_lift cgg1 (w := u) fun t ht e => ugg1 ⟨t, ht, e⟩
  obtain ⟨Lgg2, c3, x3⟩ := exists_lift cgg2 (w := u) fun t ht e => ugg2 ⟨t, ht, e⟩
  have s1 := key gg1 cgg1 j1 j0 u uγ ugg1 Lγ Lgg1 c1 c2 x1 x2
  have s2 := key gg2 cgg2 j1' j0' u uγ ugg2 Lγ Lgg2 c1 c3 x1 x3
  rw [W0 u uU] at s1
  rw [W1] at s2
  -- the two arcs make the whole circle, which winds once round `u`
  set ρ : ℝ → ℂ := fun t => gg2 (1 - t) with hρ
  have m1 : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have c1m : ContinuousOn (fun t : ℝ => 1 - t) (Icc 0 1) := (by fun_prop : Continuous fun t : ℝ => 1 - t).continuousOn
  have cρ : ContinuousOn ρ (Icc 0 1) := cgg2.comp c1m m1
  have a1 : gg1 1 = ρ 0 := by
    change gg1 1 = gg2 (1 - 0)
    rw [sub_zero, j0, j0']
  have a0 : ρ 1 = gg1 0 := by
    change gg2 (1 - 1) = gg1 0
    rw [sub_self, ← j1, j1']
  have nρ : ∀ t, ‖ρ t‖ = 1 := fun t => norm_arc _ _ _
  have circ : ∀ z : ℂ, ‖z‖ < 1 → z ∉ join gg1 ρ '' Icc 0 1 := by
    intro z hz h
    rcases image_join gg1 ρ h with ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩
    · rw [norm_arc] at hz
      exact lt_irrefl _ hz
    · rw [nρ] at hz
      exact lt_irrefl _ hz
  have ballc : Disjoint (ball (0 : ℂ) 1) (join gg1 ρ '' Icc 0 1) :=
    Set.disjoint_left.2 fun z hz => circ z (mem_ball_zero_iff.1 hz)
  have cj := continuousOn_join cgg1 cρ a1
  have lj : join gg1 ρ 0 = join gg1 ρ 1 := by rw [join_zero, join_one, a0]
  have off0 : ∀ t ∈ Icc (0 : ℝ) 1, gg1 t ≠ 0 := fun t _ h => by
    have := norm_arc θ₁ θ₀ t
    rw [← hgg1, h, norm_zero] at this
    exact zero_ne_one this
  have offρ : ∀ t ∈ Icc (0 : ℝ) 1, ρ t ≠ 0 := fun t _ h => by
    have := nρ t
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have at0 := join_wind (z := 0) cgg1 cρ a1 a0 off0 offρ
    (Lf := fun t => (((1 - t) * θ₁ + t * θ₀ : ℝ) : ℂ) * Complex.I)
    (Lg := fun t => (((1 - (1 - t)) * θ₁ + (1 - t) * (θ₀ - 2 * π) : ℝ) : ℂ) * Complex.I)
    (by fun_prop : Continuous _).continuousOn (by fun_prop : Continuous _).continuousOn
    (fun t _ => by rw [sub_zero]; rfl) (fun t _ => by rw [sub_zero]; rfl)
  have w0 : windNum (join gg1 ρ) 0 = 1 := by
    have e : (windNum (join gg1 ρ) 0 : ℂ) * (2 * π * Complex.I) = 1 * (2 * π * Complex.I) := by
      rw [← at0]
      push_cast
      ring
    exact_mod_cast mul_right_cancel₀ Complex.two_pi_I_ne_zero e
  have wu : windNum (join gg1 ρ) u = 1 := by
    rw [← w0]
    exact windNum_eq_of_isPreconnected cj lj (convex_ball 0 1).isPreconnected ballc (mem_ball_zero_iff.2 nu)
      (mem_ball_self one_pos)
  have s3 := join_wind (z := u) cgg1 cρ a1 a0 (fun t ht e => ugg1 ⟨t, ht, e⟩)
    (fun t ht e => ugg2 ⟨1 - t, m1 ht, e⟩) c2 (c3.comp c1m m1) x2 (fun t ht => x3 _ (m1 ht))
  rw [wu] at s3
  simp only [Function.comp, sub_self, sub_zero] at s3
  have : (2 : ℂ) * π * Complex.I = 0 := by
    push_cast at s1 s2 s3
    linear_combination -s3 + s1 - s2
  exact Complex.two_pi_I_ne_zero this

/-! ### On the sphere -/

open OffAProof

theorem coe_mem_cl {w : ℂ} (hw : 0 ≤ w.im) : ((w : Sph)) ∈ closure half := by
  have h : w ∈ closure {z : ℂ | 0 < z.im} := by rwa [Complex.closure_setOf_lt_im]
  refine map_mem_closure OnePoint.continuous_coe h fun z hz => ?_
  exact ⟨z, hz, rfl⟩

theorem dil_coe (a : ℝ) (w : ℂ) : dilation a (w : Sph) = (((a : ℂ) * w : ℂ) : Sph) := rfl

theorem value_coe (w : ℂ) : value (w : Sph) = w := rfl

theorem dil_half (a : ℝ) {p : Sph} (hp : p ∈ half) : dilation (Real.exp a) p ∈ half := by
  obtain ⟨w, hw, rfl⟩ := hp
  change dilation (Real.exp a) (w : Sph) ∈ half
  rw [dil_coe, coe_mem_half, Complex.im_ofReal_mul]
  exact mul_pos (Real.exp_pos _) hw

/-- The trace of a cut is the initial arc of the outward curve up to the cut. -/
theorem cut_trace {c : Curve} (hc : c.Simple) (e : End) (Z : Set Sph) {s : ℝ} (hs : s ∈ unitInterval)
    (hp : (e.outward c).run s = (c.cutTo e Z).finish) : (c.cutTo e Z).trace = (e.outward c).run '' Icc 0 s := by
  set a := e.outward c with ha
  set b := a.rev with hb
  have as' : a.Simple := outward_simple hc e
  have bs : b.Simple := N14_1.simple_rev as'
  have tr : b.trace = a.trace := N14_1.trace_rev_eq a
  set τ := b.firstTime Z with hτ
  have τ01 : τ ∈ unitInterval := ⟨N2_9.firstTime_nonneg _ _, N2_9.firstTime_le_one _ _⟩
  have eq : c.cutTo e Z = (b.part τ 1).rev := by
    show (b.after (b.through Z)).rev = _
    rw [N14_1.after_through_simple bs Z]
  have trA : (c.cutTo e Z).trace = b.run '' Icc τ 1 := by
    rw [eq, N14_1.trace_rev_eq, N15_1.trace_part b τ01.1 τ01.2 le_rfl]
  have fin : (c.cutTo e Z).finish = b.run τ := by
    rw [eq, rev_finish']
    exact Lib.N1_1J.part_start _ _ _
  have start : (c.cutTo e Z).finish = a.run s := hp.symm
  apply Subset.antisymm
  · rw [trA]
    set C := a.run '' Icc 0 s with hC
    have e0 : C = a.run '' uIcc 0 s := by rw [uIcc_of_le hs.1]
    have pC : IsPreconnected C := e0 ▸ isPreconnected_arc a unitInterval.zero_mem hs
    have sC : C ⊆ b.trace := by
      rw [tr]
      exact image_mono (Icc_subset_Icc le_rfl hs.2)
    have m1 : b.run τ ∈ C := by
      rw [← fin, start]
      exact ⟨s, ⟨hs.1, le_rfl⟩, rfl⟩
    have m2 : b.run 1 ∈ C := by
      have h : b.finish = a.start := rev_finish' a
      change b.finish ∈ C
      rw [h]
      exact ⟨0, ⟨le_rfl, hs.1⟩, rfl⟩
    have := sub_min bs pC sC τ01 unitInterval.one_mem m1 m2
    rwa [uIcc_of_le τ01.2] at this
  · set A := (c.cutTo e Z).trace with hA
    have pA : IsPreconnected A := by
      rw [trA]
      have : b.run '' Icc τ 1 = b.run '' uIcc τ 1 := by rw [uIcc_of_le τ01.2]
      rw [this]
      exact isPreconnected_arc b τ01 unitInterval.one_mem
    have sA : A ⊆ a.trace := by
      rw [trA, ← tr]
      exact image_mono (Icc_subset_Icc τ01.1 le_rfl)
    have m0 : a.run 0 ∈ A := by
      rw [trA]
      refine ⟨1, ⟨τ01.2, le_rfl⟩, ?_⟩
      have h : b.finish = a.start := rev_finish' a
      exact h
    have m1 : a.run s ∈ A := by
      rw [← start, fin, trA]
      exact ⟨τ, ⟨le_rfl, τ01.2⟩, rfl⟩
    have := sub_min as' pA sA unitInterval.zero_mem hs m0 m1
    rwa [uIcc_of_le hs.1] at this

theorem cut_time {c : Curve} (hc : c.Simple) (e : End) {Z : Set Sph} (h : (c.cutTo e Z).finish ∈ c.trace) :
    ∃ s ∈ unitInterval, (e.outward c).run s = (c.cutTo e Z).finish ∧
      (c.cutTo e Z).trace = (e.outward c).run '' Icc 0 s := by
  rw [← outward_trace e c] at h
  obtain ⟨s, hs, es⟩ := h
  exact ⟨s, hs, es, cut_trace hc e Z hs es⟩

theorem cut_sub {c : Curve} (hc : c.Simple) (e : End) {Z : Set Sph} (h : (c.cutTo e Z).finish ∈ c.trace) :
    (c.cutTo e Z).trace ⊆ c.trace := by
  obtain ⟨s, hs, -, tr⟩ := cut_time hc e h
  rw [tr]
  conv_rhs => rw [← outward_trace e c]
  exact image_mono (Icc_subset_Icc le_rfl hs.2)

/-- A point of a gate is less than `d` below, for `d` above the height of the gate. -/
theorem gate_shallow {J : Junction} (hJ : J.OK) {κ : Shape} {t : Side} {P : Piece} (hP : J.flank κ t = some P)
    (h d : ℝ) (hd : h + J.L ≤ d) {z : Sph} (hz : z ∈ P.X.gate J.e h) : z ∉ J.e.near d := by
  obtain ⟨-, hB, hA, -⟩ := flank_facts hJ hP
  obtain ⟨w, hw, rfl⟩ := hz
  have hwa : w ∈ P.X.B.area := by
    obtain ⟨q, hq, rfl⟩ := hw
    exact ⟨q, hq.1, rfl⟩
  rw [near_up, N11_4F.mem_near_iff _ _ (hB.2.2 hwa), not_lt]
  have := (N11_4F.depth_box J.e hB hA hwa).2
  have := hJ.pos
  linarith

/-- The boundary of the window below `d` is at the level `d`. -/
theorem frontier_near (e : End) (d : ℝ) {y : Sph} (hy : y ∈ closure (e.near d)) (hn : y ∉ e.near d) :
    y ∈ extendedLevel e d := by
  have hc : IsClosed ((fun w : ℂ => (w : Sph)) '' closedBall 0 (Real.exp (-d))) :=
    ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
  have sub : e.near d ⊆ e.turn ⁻¹' ((fun w : ℂ => (w : Sph)) '' closedBall 0 (Real.exp (-d))) := by
    rw [near_eq]
    exact preimage_mono (image_mono ball_subset_closedBall)
  obtain ⟨w, hw, ew⟩ := closure_minimal sub (hc.preimage (turn_cont e)) hy
  have ew' : y = e.turn (w : Sph) := by
    have h := congrArg e.turn ew
    simp only [turn_turn'] at h
    exact h.symm
  have nw : ‖w‖ = Real.exp (-d) := by
    refine le_antisymm (mem_closedBall_zero_iff.1 hw) (not_lt.1 fun h => hn ?_)
    rw [ew']
    exact turn_near e h
  have w0 : w ≠ 0 := by
    intro h
    rw [h, norm_zero] at nw
    exact (Real.exp_pos _).ne nw
  have lv : Real.log ‖w‖ = -d := by rw [nw, Real.log_exp]
  rw [ew']
  show ¬ high (e.sign * d) (e.turn (w : Sph)) ∧ ¬ low (e.sign * d) (e.turn (w : Sph))
  have key : ∀ (u : ℂ), u ≠ 0 → Real.log ‖u‖ = e.sign * d →
      ¬ high (e.sign * d) (u : Sph) ∧ ¬ low (e.sign * d) (u : Sph) := by
    intro u u0 hu
    have l : level (u : Sph) = e.sign * d := hu
    constructor
    · rintro (h | ⟨-, h⟩)
      · exact OnePoint.coe_ne_infty u h
      · rw [l] at h
        exact lt_irrefl _ h
    · rintro (h | ⟨-, h⟩)
      · exact u0 (OnePoint.coe_injective h)
      · rw [l] at h
        exact lt_irrefl _ h
  cases e
  · rw [turn_bottom]
    refine key w w0 ?_
    rw [lv]
    simp [End.sign]
  · rw [turn_top, exch_coe w0]
    refine key _ (neg_ne_zero.2 (inv_ne_zero w0)) ?_
    rw [norm_neg, norm_inv, Real.log_inv, lv]
    simp [End.sign]

/-- **A curve stays out of the window until it first reaches the level.** -/
theorem through_shallow (b : Curve) (e : End) (d : ℝ) (h0 : b.start ∉ closure (e.near d)) :
    ∀ p ∈ (b.through (extendedLevel e d)).trace, p ∉ e.near d := by
  intro p hp h
  set Z := extendedLevel e d with hZ
  rw [show b.through Z = b.part 0 (b.firstTime Z) from rfl,
    N15_1.trace_part b le_rfl (N2_9.firstTime_nonneg _ _) (N2_9.firstTime_le_one _ _)] at hp
  obtain ⟨u, hu, rfl⟩ := hp
  have u1 : u ≤ 1 := hu.2.trans (N2_9.firstTime_le_one _ _)
  have pc : IsPreconnected (b.run '' Icc 0 u) :=
    isPreconnected_Icc.image _ ((run_cont' b).mono (Icc_subset_Icc le_rfl u1))
  have front : ∃ y ∈ b.run '' Icc 0 u, y ∈ closure (e.near d) ∧ y ∉ e.near d := by
    by_contra no
    have cover : b.run '' Icc 0 u ⊆ e.near d ∪ (closure (e.near d))ᶜ := by
      intro y hy
      by_cases k : y ∈ closure (e.near d)
      · exact Or.inl (by_contra fun k' => no ⟨y, hy, k, k'⟩)
      · exact Or.inr k
    obtain ⟨y, -, y1, y2⟩ := pc _ _ (isOpen_near e d) isClosed_closure.isOpen_compl cover
      ⟨b.run u, ⟨u, ⟨hu.1, le_rfl⟩, rfl⟩, h⟩ ⟨b.run 0, ⟨0, ⟨le_rfl, hu.1⟩, rfl⟩, h0⟩
    exact y2 (subset_closure y1)
  obtain ⟨y, ⟨v, hv, ev⟩, fy⟩ := front
  have yZ : b.run v ∈ Z := by
    rw [ev]
    exact frontier_near e d fy.1 fy.2
  have le : b.firstTime Z ≤ v :=
    csInf_le ⟨0, fun z hz => by
      rcases hz with rfl | hz
      · exact zero_le_one
      · exact hz.1.1⟩ (Or.inr ⟨⟨hv.1, hv.2.trans u1⟩, yZ⟩)
  have : u = v := le_antisymm (hu.2.trans le) hv.2
  rw [this, ev] at h
  exact fy.2 h

section Far

variable {J : Junction} {κ : Shape} {t : Side} {P : Piece} {c₀ : Curve} {D₀ H : ℝ}

theorem farTail_start : (farTail J κ c₀ D₀ t P).start = (c₀.cutTo J.e (cutOf J κ t D₀)).finish := by
  unfold farTail
  rw [N27_4.start_through_eq]
  exact Lib.N1_1J.part_start _ 1 0

theorem farTail_sub : (farTail J κ c₀ D₀ t P).trace ⊆ (c₀.cutTo J.e (cutOf J κ t D₀)).trace := by
  unfold farTail Curve.through
  rw [N15_1.trace_part _ le_rfl (N2_9.firstTime_nonneg _ _) (N2_9.firstTime_le_one _ _)]
  refine (image_mono (Icc_subset_Icc le_rfl (N2_9.firstTime_le_one _ _))).trans ?_
  exact (N14_1.trace_rev_eq (c₀.cutTo J.e (cutOf J κ t D₀))).le

theorem farTail_shallow (hJ : J.OK) (hκ : J.allows κ) (hP : J.flank κ t = some P) (hc : FlankAt J D₀ H κ t c₀) :
    ∀ p ∈ (farTail J κ c₀ D₀ t P).trace, p ∉ J.e.near (D₀ + P.off + 10 * J.L) := by
  refine through_shallow _ J.e _ fun k => ?_
  have m := (cut_mem hJ hκ hc).1
  have m' : (c₀.cutTo J.e (cutOf J κ t D₀)).finish ∈ P.X.gate J.e (D₀ + P.off) := by
    unfold cutOf at m ⊢
    rw [hP] at m ⊢
    exact m
  have h : (c₀.cutTo J.e (cutOf J κ t D₀)).rev.start = (c₀.cutTo J.e (cutOf J κ t D₀)).finish :=
    Lib.N1_1J.part_start _ 1 0
  rw [h] at k
  have far := gate_shallow hJ hP (D₀ + P.off) (D₀ + P.off + 5 * J.L) (by have := hJ.pos; linarith) m'
  have sub : closure (J.e.near (D₀ + P.off + 10 * J.L)) ⊆ J.e.near (D₀ + P.off + 5 * J.L) := by
    intro y hy
    by_cases hn : y ∈ J.e.near (D₀ + P.off + 10 * J.L)
    · exact near_mono J.e (by have := hJ.pos; linarith) hn
    have l := frontier_near J.e _ hy hn
    obtain ⟨w, ew, nw⟩ := atLevel_turn (e := J.e) l
    have : y = J.e.turn (w : Sph) := by rw [← ew, turn_turn']
    rw [this]
    refine turn_near J.e ?_
    rw [nw]
    exact Real.exp_lt_exp.2 (by have := hJ.pos; linarith)
  exact far (sub k)

/-- A closing carries a path from the end of the trimmed flank to the end point. -/
theorem closing_joined (hJ : J.OK) (hκ : J.allows κ) (hP : J.flank κ t = some P) (hc : FlankAt J D₀ H κ t c₀)
    (D : ℝ) (c : Curve) (hgate : cutPoint J.e c ∈ P.X.gate J.e (D + P.off))
    (hv : ∃ v : ℂ, J.e.turn (farTail J κ c₀ D₀ t P).finish = (v : Sph) ∧ 0 ≤ v.im) :
    JoinedIn (closing J κ c₀ D₀ D t c ∩ closure half) (J.e.turn (pt 0)) (cutPoint J.e c) := by
  obtain ⟨v, ev, v0⟩ := hv
  have hB := (flank_facts hJ hP).2.1
  set f := farTail J κ c₀ D₀ t P with hf
  set a := c₀.cutTo J.e (cutOf J κ t D₀) with ha
  set m := dilation (Real.exp (J.e.sign * (D - D₀))) with hm
  have cl : closing J κ c₀ D₀ D t c = m '' tailSet J κ c₀ D₀ t P ∪
      link P.X.B J.e (D + P.off) (m a.finish) (cutPoint J.e c) := by
    unfold closing
    rw [hP]
  have mc : Continuous m := dil_cont _
  have mh : ∀ y ∈ closure half, m y ∈ closure half := fun y hy => dil_mem_closure_half _ hy
  have asub : a.trace ⊆ c₀.trace := cut_sub hc.simple J.e (cut_mem hJ hκ hc).2
  have fcl : f.trace ⊆ closure half := fun p hp => hc.chord.2.2 (asub (farTail_sub hp))
  -- the ray
  have r1 : JoinedIn (closing J κ c₀ D₀ D t c ∩ closure half) (J.e.turn (pt 0)) (m f.finish) := by
    refine JoinedIn.ofLine (f := fun r : ℝ => m (J.e.turn (((r : ℂ) * v : ℂ) : Sph))) ?_ ?_ ?_ ?_
    · exact (mc.comp ((turn_cont J.e).comp (OnePoint.continuous_coe.comp
        (Complex.continuous_ofReal.mul continuous_const)))).continuousOn
    · have : ((((0 : ℝ) : ℂ) * v : ℂ) : Sph) = pt 0 := by
        rw [Complex.ofReal_zero, zero_mul]
        rfl
      rw [this]
      have k : J.e.turn (m (J.e.turn (pt 0))) = pt 0 := by
        rw [hm, turn_dil, turn_turn']
        show dilation _ (((0 : ℝ) : ℂ) : Sph) = (((0 : ℝ) : ℂ) : Sph)
        rw [dil_coe, Complex.ofReal_zero, mul_zero]
      rw [← turn_turn' J.e (m (J.e.turn (pt 0))), k]
    · have : ((((1 : ℝ) : ℂ) * v : ℂ) : Sph) = (v : Sph) := by rw [Complex.ofReal_one, one_mul]
      rw [this, ← ev, turn_turn']
    · rintro _ ⟨r, hr, rfl⟩
      have e1 : J.e.turn (((r : ℂ) * v : ℂ) : Sph) ∈ endRay J.e f.finish := by
        refine ⟨⟨r, hr⟩, ?_⟩
        show J.e.turn (dilation r (J.e.turn f.finish)) = _
        rw [ev, dil_coe]
      refine ⟨?_, mh _ (turn_mem_closure_half _ (coe_mem_cl ?_))⟩
      · rw [cl]
        exact Or.inl ⟨_, Or.inr e1, rfl⟩
      · rw [Complex.im_ofReal_mul]
        exact mul_nonneg hr.1 v0
  -- the far tail
  have r2 : JoinedIn (closing J κ c₀ D₀ D t c ∩ closure half) (m f.finish) (m a.finish) := by
    have pc : IsPathConnected (m '' f.trace) :=
      ((convex_Icc (0 : ℝ) 1).isPathConnected (nonempty_Icc.2 zero_le_one)).image' (run_cont' f) |>.image mc
    have h1 : m f.finish ∈ m '' f.trace := mem_image_of_mem _ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    have h0 : m a.finish ∈ m '' f.trace := by
      refine mem_image_of_mem _ ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      exact farTail_start
    refine (pc.joinedIn _ h1 _ h0).mono ?_
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨?_, mh _ (fcl hp)⟩
    rw [cl]
    exact Or.inl ⟨p, Or.inl hp, rfl⟩
  -- the piece of the gate
  have r3 : JoinedIn (closing J κ c₀ D₀ D t c ∩ closure half) (m a.finish) (cutPoint J.e c) := by
    have m0 := (cut_mem hJ hκ hc).1
    have h0 : a.finish ∈ P.X.gate J.e (D₀ + P.off) := by
      rw [← ha] at m0
      unfold cutOf at m0
      rw [hP] at m0
      exact m0
    have hfin : m a.finish ∈ dilation (Real.exp (J.e.sign * (D + P.off))) '' P.X.B.v := by
      obtain ⟨w, hw, ew⟩ := h0
      refine ⟨w, hw, ?_⟩
      rw [← ew, hm, dil_exp]
      congr 2
      ring_nf
    refine JoinedIn.ofLine (f := linkPoint P.X.B J.e (D + P.off) (m a.finish) (cutPoint J.e c))
      (continuous_linkPoint hB _ _ _ _).continuousOn (linkPoint_zero hB _ _ _ hfin)
      (linkPoint_one hB _ _ _ hgate) ?_
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [cl]
      exact Or.inr ⟨u, hu, rfl⟩
    · refine dil_mem_closure_half _ (subset_closure (hB.2.2 ?_))
      exact mem_image_of_mem _ (vPoint_mem_frame _ _ _)
  exact (r1.trans r2).trans r3

end Far

/-- Two windows at the two ends, of depths with nonnegative sum, do not meet. -/
theorem near_apart {e e' : End} (h : e ≠ e') {d d' : ℝ} (hd : 0 ≤ d + d') {w : Sph} (h1 : w ∈ e.near d)
    (h2 : w ∈ e'.near d') : False := by
  obtain ⟨u, eu, nu⟩ := near_turn h1
  obtain ⟨u', eu', nu'⟩ := near_turn h2
  have ex : e'.turn w = exchange (e.turn w) := by
    cases e <;> cases e'
    · exact absurd rfl h
    · rw [turn_bottom, turn_top]
    · rw [turn_bottom, turn_top, exch_exch]
    · exact absurd rfl h
  rw [eu, eu'] at ex
  by_cases u0 : u = 0
  · rw [u0, exch_zero] at ex
    exact OnePoint.coe_ne_infty _ ex
  rw [exch_coe u0] at ex
  have := OnePoint.coe_injective ex
  rw [this, norm_neg, norm_inv] at nu'
  have p : 0 < ‖u‖ := norm_pos_iff.2 u0
  have : Real.exp d < ‖u‖⁻¹ := by
    have := inv_strictAnti₀ p nu
    rwa [← Real.exp_neg, neg_neg] at this
  have : Real.exp (-d') ≤ Real.exp d := Real.exp_le_exp.2 (by linarith)
  linarith

/-! ### The angle in the disc -/

open IGBlueprint.Lib.N5_3Fin

theorem round_coe (w : ℂ) : toRound (w : Sph) = (w - Complex.I) / (w + Complex.I) := rfl

/-- The angle of the image of the point `-s` of the line. -/
def ang (s : ℝ) : ℝ := 2 * Real.arctan s⁻¹

theorem ang_pos {s : ℝ} (hs : 0 < s) : 0 < ang s ∧ ang s < π := by
  have h1 : 0 < Real.arctan s⁻¹ := by
    have := Real.arctan_strictMono (inv_pos.2 hs)
    rwa [Real.arctan_zero] at this
  have h2 := Real.arctan_lt_pi_div_two s⁻¹
  unfold ang
  constructor <;> linarith

theorem ang_anti {s r : ℝ} (hs : 0 < s) (h : s < r) : ang r < ang s := by
  have := Real.arctan_strictMono (inv_strictAnti₀ hs h)
  unfold ang
  linarith

theorem round_neg {s : ℝ} (hs : 0 < s) :
    toRound ((((-s : ℝ)) : ℂ) : Sph) = Complex.exp ((ang s : ℂ) * Complex.I) := by
  set φ := Real.arctan s⁻¹ with hφ
  have hc : 0 < Real.cos φ := Real.cos_arctan_pos _
  have hsn : Real.sin φ = Real.cos φ * s⁻¹ := by
    have t := Real.tan_arctan s⁻¹
    rw [← hφ, Real.tan_eq_sin_div_cos, div_eq_iff hc.ne'] at t
    rw [t, mul_comm]
  have s0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have a : Complex.exp ((φ : ℂ) * Complex.I) = ((Real.cos φ : ℂ) / s) * (s + Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hsn]
    push_cast
    field_simp
  have b : Complex.exp (-(φ : ℂ) * Complex.I) = ((Real.cos φ : ℂ) / s) * (s - Complex.I) := by
    rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hsn]
    push_cast
    field_simp
    ring
  have e : (ang s : ℂ) * Complex.I = (φ : ℂ) * Complex.I - (-(φ : ℂ) * Complex.I) := by
    unfold ang
    rw [← hφ]
    push_cast
    ring
  have k : ((Real.cos φ : ℂ) / s) ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.2 hc.ne') s0
  rw [e, Complex.exp_sub, a, b, mul_div_mul_left _ _ k, round_coe]
  push_cast
  rw [← neg_div_neg_eq]
  congr 1 <;> ring

theorem round_lt {w : ℂ} (hw : 0 < w.im) : ‖toRound (w : Sph)‖ < 1 := by
  have n : w + Complex.I ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
    linarith
  rw [round_coe, norm_div, div_lt_one (norm_pos_iff.2 n)]
  refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
  nlinarith

theorem round_im {x : ℝ} (hx : 0 < x) : (toRound ((x : ℂ) : Sph)).im < 0 := by
  have n : (x : ℂ) + Complex.I ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
  have k : 0 < Complex.normSq ((x : ℂ) + Complex.I) := Complex.normSq_pos.2 n
  rw [round_coe, Complex.div_im]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  rw [div_sub_div_same]
  exact div_neg_of_neg_of_pos (by nlinarith) k

/-! ### The field -/

section Main

variable {J₀ J₁ : Junction} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ} {x₀ x : MidChord}

/-- **The field `Room.flankOffRay` at the record of one chord.**  Besides the two chords it uses the order of the two
closing rays at the first end, and a point deep at that end which lies in the region of the base point. -/
theorem off_ray (E : MidChord.Ends J₀ J₁) (a₀ : J₀.allows .redraw) (a₁ : J₁.allows .redraw)
    (ok₀ : x₀.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hs₀ : HalfFlanks x₀)
    (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x)
    (order : ∀ (D : ℝ) (t : Side), J₀.e.turn '' t.physicalRay = realPt '' Iio 0 →
      dirOf J₀ .redraw x₀ D t.opp < dirOf J₀ .redraw x₀ D t)
    (deep : ∃ q, AtDeep J₀ .redraw x₀ x q ∧
      dilation (Real.exp (midS J₁ .redraw (trim J₀ J₁ .redraw x))) q ∈ bare J₀ J₁ x₀ (trim J₀ J₁ .redraw x))
    (t : Side) (hray : J₀.e.turn '' t.physicalRay = realPt '' Iio 0) (P : Piece) (hP : J₀.flank .redraw t = some P)
    (hfin : (farTail J₀ .redraw (x₀.c t) x₀.D₀ t P).finish ∈ half) :
    closure (bare J₀ J₁ x₀ (trim J₀ J₁ .redraw x)) ∩
        dilation (Real.exp (midT J₀ J₁ .redraw (trim J₀ J₁ .redraw x))) ''
          (J₀.e.near (-(5 * J₀.L)) ∩ J₀.e.turn '' (realPt '' Iio 0)) ⊆
      ⋃ t', seenFlank J₀ J₁ x₀ (trim J₀ J₁ .redraw x) t' := by
  set z := trim J₀ J₁ .redraw x with hz
  rintro y ⟨hy, w, ⟨wn, _, ⟨s0, s0n, rfl⟩, rfl⟩, rfl⟩
  by_contra hno
  have L0 := E.ok₀.pos
  have LL := E.scale
  have o0 := off_bounds E.ok₀ .redraw
  have o1 := off_bounds E.ok₁ .redraw
  have po := (o0.2.2 t P hP).1
  have ap := ok.apart
  have ne : J₀.e ≠ J₁.e := E.other
  set h₀ := x.height₀ J₀ .redraw with hh0
  have h0e : h₀ = x.D₀ + (J₀.box .redraw).off := rfl
  set F : Set Sph := flankSet J₀ J₁ .redraw x₀ z t with hF
  have hz1 : z.1.1 = x.D₀ := rfl
  have hz2 : z.1.2 = x.D₁ := rfl
  set S := midS J₁ .redraw z with hS
  -- the point of the window
  set q : Sph := dilation (Real.exp (J₀.e.sign * h₀)) (J₀.e.turn (realPt s0)) with hq
  have yq : dilation (Real.exp (midT J₀ J₁ .redraw z)) (J₀.e.turn (realPt s0)) = dilation (Real.exp S) q := by
    rw [hq, dil_exp]
    congr 2
    change J₀.e.sign * (z.1.1 + (J₀.box .redraw).off) + S = S + J₀.e.sign * h₀
    rw [hz1, h0e, add_comm]
  set s := -(Real.exp (-h₀) * s0) with hsd
  have s0' : s0 < 0 := s0n
  have spos : 0 < s := by
    have := mul_neg_of_pos_of_neg (Real.exp_pos (-h₀)) s0'
    linarith
  have tq : J₀.e.turn q = ((((-s : ℝ)) : ℂ) : Sph) := by
    rw [hq, turn_dil, turn_turn', hsd, neg_neg]
    change dilation (Real.exp (-h₀)) ((s0 : ℂ) : Sph) = _
    rw [dil_coe]
    push_cast
    rfl
  have sw : s < Real.exp (5 * J₀.L - h₀) := by
    obtain ⟨u, eu, nu⟩ := near_turn wn
    rw [turn_turn'] at eu
    have : (s0 : ℂ) = u := OnePoint.coe_injective eu
    rw [← this, Complex.norm_real, Real.norm_of_nonpos s0'.le, neg_neg] at nu
    have := mul_lt_mul_of_pos_left nu (Real.exp_pos (-h₀))
    rw [← Real.exp_add, neg_add_eq_sub] at this
    rw [hsd, ← mul_neg]
    exact this
  -- the region of the base point, seen from the first end
  set Ub : Set Sph := dilation (Real.exp (-S)) '' bare J₀ J₁ x₀ z with hUb
  have back : ∀ p : Sph, dilation (Real.exp S) (dilation (Real.exp (-S)) p) = p := fun p =>
    dil_cancel _ _ (add_neg_cancel S) p
  have back' : ∀ p : Sph, dilation (Real.exp (-S)) (dilation (Real.exp S) p) = p := fun p =>
    dil_cancel _ _ (neg_add_cancel S) p
  have Uh : ∀ p ∈ Ub, p ∈ half ∧ p ∉ F := by
    rintro _ ⟨p, hp, rfl⟩
    have hp' := connectedComponentIn_subset _ _ hp
    have ph : p ∈ half := by
      by_contra k
      exact hp' (Or.inl k)
    refine ⟨dil_half _ ph, fun k => hp' (Or.inr (mem_iUnion.2 ⟨t, ?_⟩))⟩
    exact ⟨_, k, back p⟩
  have qF : q ∉ F := fun k => by
    refine hno (mem_iUnion.2 ⟨t, ?_⟩)
    rw [yq]
    exact mem_image_of_mem _ k
  have qU : q ∈ closure Ub := by
    have := map_mem_closure (dil_cont (-S)) hy (mapsTo_image _ (bare J₀ J₁ x₀ z))
    rwa [yq, back'] at this
  -- the flank set near the first end
  have flank₀ := flankAt₀ ok₀ hs₀ t
  have flank₁ := flankAt₁ ok₀ hs₀ t
  have flx₀ := flankAt₀ ok hs t
  have flx₁ := flankAt₁ ok hs t
  set c := x.c t with hc
  set a := J₀.e.outward c with ha
  have cm₀ := cut_mem E.ok₀ a₀ flx₀
  have cm₁ := cut_mem E.ok₁ a₁ flx₁
  have cp := cutPoint_trim E a₀ a₁ ok hs t
  rw [← hz, ← hc] at cp
  set τ := z.2.1 t with hτ
  set k₀ := (c.cutTo J₀.e (cutOf J₀ .redraw t x.D₀)).finish with hk0
  set k₁ := (c.cutTo J₁.e (cutOf J₁ .redraw t x.D₁)).finish with hk1
  have τc : τ.trace ⊆ c.trace := trim_sub E a₀ a₁ ok hs t
  have gate₀ : k₀ ∈ P.X.gate J₀.e (x.D₀ + P.off) := by
    have m := cm₀.1
    unfold cutOf at m
    rw [hP] at m
    exact m
  -- the trimmed flank is not deep
  have shallow : ∀ p ∈ τ.trace, p ∉ J₀.e.near (x.D₀ + 8 * J₀.L) := by
    intro p hp
    obtain ⟨s₀, hs0, es0, tr0⟩ := cut_time flx₀.simple J₀.e cm₀.2
    obtain ⟨s₁, hs1, es1⟩ : ∃ s₁ ∈ unitInterval, a.run s₁ = k₁ := by
      have m := cm₁.2
      rw [← outward_trace J₀.e c] at m
      obtain ⟨u, hu, e⟩ := m
      exact ⟨u, hu, e⟩
    rw [← ha, ← hk0] at es0
    rw [← ha] at tr0
    have far : k₁ ∉ J₀.e.near (x.D₀ + P.off - 8 * J₀.L) := other_far E a₀ a₁ ok hs t hP
    have deep0 : k₀ ∈ J₀.e.near (x.D₀ + P.off - 6 * J₀.L) := gate_near E.ok₀ hP _ gate₀
    have lt : s₀ < s₁ := by
      rcases lt_trichotomy s₀ s₁ with h | h | h
      · exact h
      · refine absurd (near_mono J₀.e (show x.D₀ + P.off - 8 * J₀.L ≤ x.D₀ + P.off - 6 * J₀.L by linarith) deep0) ?_
        rw [← es0, h, es1]
        exact far
      · refine absurd deep0 ?_
        rw [← es0]
        exact flank_late E.ok₀ hP flx₀.simple flx₀.chord flx₀.ok hs1 hs0 h.le (by rw [← ha, es1]; exact far)
    have as' : a.Simple := outward_simple flx₀.simple J₀.e
    have τa : τ.trace = a.run '' Icc s₀ s₁ := by
      have e1 : τ.trace = (c.between k₀ k₁).trace := by
        rw [hτ, hz]
        exact trim_eq E a₀ a₁ ok hs t
      obtain ⟨i, hi, j, hj, ei, ej, tb⟩ := between_trace c cm₀.2 cm₁.2
      have pc : IsPreconnected (c.run '' uIcc i j) := isPreconnected_arc c hi hj
      have sc : c.run '' uIcc i j ⊆ a.trace := by
        rw [outward_trace]
        exact image_mono (uIcc_subset_Icc hi hj)
      have m0 : a.run s₀ ∈ c.run '' uIcc i j := by
        rw [es0, ← ei]
        exact mem_image_of_mem _ left_mem_uIcc
      have m1 : a.run s₁ ∈ c.run '' uIcc i j := by
        rw [es1, ← ej]
        exact mem_image_of_mem _ right_mem_uIcc
      have s1 := sub_min as' pc sc hs0 hs1 m0 m1
      rw [uIcc_of_le lt.le] at s1
      have pa : IsPreconnected (a.run '' Icc s₀ s₁) := by
        rw [← uIcc_of_le lt.le]
        exact isPreconnected_arc a hs0 hs1
      have sa : a.run '' Icc s₀ s₁ ⊆ c.trace := by
        rw [← outward_trace J₀.e c]
        exact image_mono (Icc_subset_Icc hs0.1 hs1.2)
      have n0 : c.run i ∈ a.run '' Icc s₀ s₁ := by
        rw [ei, ← es0]
        exact ⟨s₀, ⟨le_rfl, lt.le⟩, rfl⟩
      have n1 : c.run j ∈ a.run '' Icc s₀ s₁ := by
        rw [ej, ← es1]
        exact ⟨s₁, ⟨lt.le, le_rfl⟩, rfl⟩
      have s2 := sub_min flx₀.simple pa sa hi hj n0 n1
      rw [e1, tb]
      exact s2.antisymm s1
    have sub : a.run '' Ioc s₀ s₁ ⊆ c.trace \ (c.cutTo J₀.e (cutOf J₀ .redraw t x.D₀)).trace := by
      rintro _ ⟨u, hu, rfl⟩
      have um : u ∈ unitInterval := ⟨hs0.1.trans hu.1.le, hu.2.trans hs1.2⟩
      refine ⟨by rw [← outward_trace J₀.e c]; exact ⟨u, um, rfl⟩, ?_⟩
      rw [tr0]
      rintro ⟨v, hv, e⟩
      have : v = u := as' ⟨hv.1, hv.2.trans hs0.2⟩ um e
      linarith [hu.1, hv.2]
    have cl : τ.trace ⊆ closure (c.trace \ (c.cutTo J₀.e (cutOf J₀ .redraw t x.D₀)).trace) := by
      rw [τa]
      refine Subset.trans ?_ (closure_mono sub)
      have : Icc s₀ s₁ = closure (Ioc s₀ s₁) := (closure_Ioc lt.ne).symm
      rw [this]
      refine ContinuousOn.image_closure ((run_cont' a).mono ?_)
      rw [closure_Ioc lt.ne]
      exact Icc_subset_Icc hs0.1 hs1.2
    obtain ⟨cq, sub2, st⟩ := beyond_central E.ok₀ a₀ hP flx₀
    exact central_shallow E.ok₀ hP st x.D₀ (sub2 (cl hp))
  -- deep at the first end, the flank set is the closing ray
  have ray : ∀ u : ℂ, u ≠ 0 → ‖u‖ < Real.exp (-(x.D₀ + 12 * J₀.L)) → J₀.e.turn (u : Sph) ∈ F →
      Complex.arg u = dirOf J₀ .redraw x₀ x.D₀ t := by
    intro u u0 nu hu
    set w := J₀.e.turn (u : Sph) with hw
    have wd : w ∈ J₀.e.near (x.D₀ + 12 * J₀.L) := turn_near J₀.e nu
    rcases hu with (hu | hu) | hu
    · exact absurd (near_mono J₀.e (by linarith) wd) (shallow w hu)
    · unfold closing at hu
      rw [hP] at hu
      rcases hu with ⟨p, hp, ep⟩ | hu
      swap
      · obtain ⟨r, hr, er⟩ := hu
        refine absurd wd ?_
        rw [← er]
        unfold linkPoint
        rw [near_up]
        have hB := (flank_facts E.ok₀ hP).2.1
        have hA := (flank_facts E.ok₀ hP).2.2.1
        have area : vPoint P.X.B (gateHeight P.X.B J₀.e (z.1.1 + P.off) (dilation (Real.exp (J₀.e.sign *
            (z.1.1 - x₀.D₀))) ((x₀.c t).cutTo J₀.e (cutOf J₀ .redraw t x₀.D₀)).finish))
            (gateHeight P.X.B J₀.e (z.1.1 + P.off) (cutPoint J₀.e τ)) r ∈ P.X.B.area :=
          mem_image_of_mem _ (vPoint_mem_frame _ _ _)
        rw [N11_4F.mem_near_iff _ _ (hB.2.2 area), not_lt]
        have := (N11_4F.depth_box J₀.e hB hA area).2
        rw [hz1] at this ⊢
        linarith [po.2]
      rw [hz1] at ep
      rcases hp with hp | ⟨r, er⟩
      · refine absurd wd fun k => ?_
        rw [← ep, near_up] at k
        refine farTail_shallow E.ok₀ a₀ hP flank₀ p hp (near_mono J₀.e ?_ k)
        linarith [po.2]
      · obtain ⟨v, ev⟩ : ∃ v : ℂ, J₀.e.turn (farTail J₀ .redraw (x₀.c t) x₀.D₀ t P).finish = (v : Sph) := by
          obtain ⟨v, -, e⟩ := turn_mem_half J₀.e hfin
          exact ⟨v, e.symm⟩
        have e1 : J₀.e.turn w = (((Real.exp (-(x.D₀ - x₀.D₀)) : ℂ) * (((r : ℝ) : ℂ) * v) : ℂ) : Sph) := by
          rw [← ep, turn_dil, ← er]
          dsimp only
          rw [turn_turn', ev, dil_coe, dil_coe]
        rw [hw, turn_turn'] at e1
        have e2 := OnePoint.coe_injective e1
        have r0 : (0 : ℝ) < r := by
          rcases r.2.1.eq_or_lt with h | h
          · rw [← h, Complex.ofReal_zero, zero_mul, mul_zero] at e2
            exact absurd e2 u0
          · exact h
        unfold dirOf
        rw [hP]
        simp only []
        rw [turn_dil, ev, dil_coe, value_coe, e2, Complex.arg_real_mul _ (Real.exp_pos _),
          Complex.arg_real_mul _ r0, Complex.arg_real_mul _ (Real.exp_pos _)]
    · exfalso
      unfold closing at hu
      cases hQ : J₁.flank .redraw t with
      | none =>
        rw [hQ] at hu
        exact hu
      | some Q =>
        rw [hQ] at hu
        have qo := (o1.2.2 t Q hQ).1
        have hB := (flank_facts E.ok₁ hQ).2.1
        have hA := (flank_facts E.ok₁ hQ).2.2.1
        have wd1 : w ∈ J₁.e.near (x.D₁ + Q.off - 8 * J₁.L) := by
          have cm := cut_mem E.ok₁ a₁ flank₁
          have gk : ((x₀.c t).cutTo J₁.e (cutOf J₁ .redraw t x₀.D₁)).finish ∈ Q.X.gate J₁.e (x₀.D₁ + Q.off) := by
            have m := cm.1
            unfold cutOf at m ⊢
            rw [hQ] at m ⊢
            exact m
          have tail : ∀ p ∈ (farTail J₁ .redraw (x₀.c t) x₀.D₁ t Q).trace,
              p ∈ J₁.e.near (x₀.D₁ + Q.off - 8 * J₁.L) := by
            intro p hp
            obtain ⟨u1, hu1, eu1, tr1⟩ := cut_time flank₁.simple J₁.e cm.2
            have m := farTail_sub hp
            rw [tr1] at m
            obtain ⟨v, hv, rfl⟩ := m
            by_contra k
            have := flank_late E.ok₁ hQ flank₁.simple flank₁.chord flank₁.ok
              ⟨hv.1, hv.2.trans hu1.2⟩ hu1 hv.2 k
            rw [eu1] at this
            exact this (gate_near E.ok₁ hQ _ gk)
          have moved : ∀ p, p ∈ J₁.e.near (x₀.D₁ + Q.off - 8 * J₁.L) →
              dilation (Real.exp (J₁.e.sign * (x.D₁ - x₀.D₁))) p ∈ J₁.e.near (x.D₁ + Q.off - 8 * J₁.L) := by
            intro p hp
            rw [near_up]
            convert hp using 2
            ring
          rcases hu with ⟨p, hp, ep⟩ | ⟨r, hr, er⟩
          · rw [hz2] at ep
            rw [← ep]
            refine moved p ?_
            rcases hp with hp | ⟨r, er⟩
            · exact tail p hp
            · have f1 := tail _ (show (farTail J₁ .redraw (x₀.c t) x₀.D₁ t Q).finish ∈ _ from
                ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
              obtain ⟨v, ev, nv⟩ := near_turn f1
              rw [← er]
              dsimp only
              rw [ev, dil_coe]
              refine turn_near J₁.e (lt_of_le_of_lt ?_ nv)
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg r.2.1]
              exact mul_le_of_le_one_left (norm_nonneg _) r.2.2
          · rw [← er]
            unfold linkPoint
            rw [near_up, hz2]
            refine box_near J₁.e hB hA (by have := E.ok₁.pos; linarith) ?_
            exact mem_image_of_mem _ (vPoint_mem_frame _ _ _)
        refine near_apart ne ?_ wd wd1
        have o02 := o0.1.2
        have o12 := o1.1.2
        have e0 : x.height₀ J₀ .redraw = x.D₀ + (J₀.box .redraw).off := rfl
        have e1 : x.height₁ J₁ .redraw = x.D₁ + (J₁.box .redraw).off := rfl
        rw [← hh0] at e0
        linarith [qo.1]
  -- the point deep in the region of the base point
  obtain ⟨qd, ⟨rd, θ, rd0, hθ, eqd, qdn⟩, qdb⟩ := deep
  have qdU : qd ∈ Ub := ⟨_, qdb, back' qd⟩
  set dc : ℝ → ℂ := fun φ => (rd : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) with hdc
  have tqd : J₀.e.turn qd = ((dc θ : ℂ) : Sph) := by
    rw [eqd, turn_turn']
    rfl
  have ndc : ∀ φ, ‖dc φ‖ = rd := fun φ => by
    rw [hdc]
    dsimp only
    rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg rd0.le]
  have imdc : ∀ φ, (dc φ).im = rd * Real.sin φ := fun φ => by
    rw [hdc]
    dsimp only
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have rdn : rd < Real.exp (-(x.D₀ + 12 * J₀.L)) := by
    obtain ⟨u, eu, nu⟩ := near_turn qdn
    rw [tqd] at eu
    rwa [← OnePoint.coe_injective eu, ndc] at nu
  have ord := order x.D₀ t hray
  have maxt : max (dirOf J₀ .redraw x₀ x.D₀ .left) (dirOf J₀ .redraw x₀ x.D₀ .right) =
      dirOf J₀ .redraw x₀ x.D₀ t := by
    cases t
    · exact max_eq_left ord.le
    · exact max_eq_right ord.le
  have θt : θ < dirOf J₀ .redraw x₀ x.D₀ t := maxt ▸ hθ.2
  have argr : ∀ s' : Side, -π < dirOf J₀ .redraw x₀ x.D₀ s' ∧ dirOf J₀ .redraw x₀ x.D₀ s' ≤ π := by
    intro s'
    unfold dirOf
    split
    · exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
    · split
      · exact ⟨by linarith [Real.pi_pos], le_rfl⟩
      · exact ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  have θl : -π < θ := lt_trans (lt_min (argr .left).1 (argr .right).1) hθ.1
  have θr : θ < π := θt.trans_le (argr t).2
  have θ0 : 0 < θ := by
    have h := (Uh qd qdU).1
    have h' := turn_mem_half J₀.e h
    rw [tqd, coe_mem_half, imdc] at h'
    by_contra k
    have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 k) θl.le
    nlinarith
  -- the path from the end point to a point of the closed ray beyond the window
  set Sg : Set Sph := F ∩ closure half with hSg
  set e₀ := J₀.e.turn (pt 0) with he0
  have gk₁ : ∀ Q, J₁.flank .redraw t = some Q → cutPoint J₁.e τ ∈ Q.X.gate J₁.e (x.D₁ + Q.off) := by
    intro Q hQ
    rw [cp.2]
    have m := cm₁.1
    unfold cutOf at m
    rw [hQ] at m
    exact m
  have j₀ : JoinedIn Sg e₀ k₀ := by
    obtain ⟨v, -, ev⟩ := turn_mem_half J₀.e hfin
    have vi : 0 ≤ v.im := by
      have h := turn_mem_half J₀.e hfin
      rw [← ev] at h
      exact (coe_mem_half.1 h).le
    have := closing_joined E.ok₀ a₀ hP flank₀ x.D₀ τ (by rw [cp.1]; exact gate₀) ⟨v, ev.symm, vi⟩
    rw [cp.1] at this
    refine this.mono (inter_subset_inter_left _ fun p hp => ?_)
    exact Or.inl (Or.inr hp)
  have j₁ : JoinedIn Sg k₀ k₁ := by
    have pc : IsPathConnected τ.trace :=
      ((convex_Icc (0 : ℝ) 1).isPathConnected (nonempty_Icc.2 zero_le_one)).image' (run_cont' τ)
    have h0 : k₀ ∈ τ.trace := cp.1 ▸ cutPoint_mem_trace _ _
    have h1 : k₁ ∈ τ.trace := cp.2 ▸ cutPoint_mem_trace _ _
    refine (pc.joinedIn _ h0 _ h1).mono fun p hp => ?_
    exact ⟨Or.inl (Or.inl hp), flx₀.chord.2.2 (τc hp)⟩
  obtain ⟨r, θ₁, jr, er, θ10, θ1q⟩ : ∃ (r : Sph) (θ₁ : ℝ), JoinedIn Sg e₀ r ∧
      toRound (J₀.e.turn r) = Complex.exp ((θ₁ : ℂ) * Complex.I) ∧ 0 ≤ θ₁ ∧ θ₁ < ang s := by
    have exch : ∀ p, J₀.e.turn p = exchange (J₁.e.turn p) := by
      intro p
      cases h0 : J₀.e <;> cases h1 : J₁.e
      · exact absurd (h0.trans h1.symm) ne
      · rw [turn_bottom, turn_top, exch_exch]
      · rw [turn_bottom, turn_top]
      · exact absurd (h0.trans h1.symm) ne
    cases hQ : J₁.flank .redraw t with
    | some Q =>
      refine ⟨J₁.e.turn (pt 0), 0, ?_, ?_, le_rfl, (ang_pos spos).1⟩
      swap
      · rw [exch, turn_turn']
        change toRound (exchange (((0 : ℝ) : ℂ) : Sph)) = _
        rw [Complex.ofReal_zero, exch_zero, zero_mul, Complex.exp_zero]
        rfl
      have cm := cut_mem E.ok₁ a₁ flank₁
      have qo := (o1.2.2 t Q hQ).1
      have f1 : (farTail J₁ .redraw (x₀.c t) x₀.D₁ t Q).finish ∈ J₁.e.near (x₀.D₁ + Q.off - 8 * J₁.L) ∧
          (farTail J₁ .redraw (x₀.c t) x₀.D₁ t Q).finish ∈ closure half := by
        have m : (farTail J₁ .redraw (x₀.c t) x₀.D₁ t Q).finish ∈ (farTail J₁ .redraw (x₀.c t) x₀.D₁ t Q).trace :=
          ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
        have m' := farTail_sub m
        refine ⟨?_, flank₁.chord.2.2 (cut_sub flank₁.simple J₁.e cm.2 m')⟩
        obtain ⟨u1, hu1, eu1, tr1⟩ := cut_time flank₁.simple J₁.e cm.2
        rw [tr1] at m'
        obtain ⟨v, hv, ev⟩ := m'
        have gk : ((x₀.c t).cutTo J₁.e (cutOf J₁ .redraw t x₀.D₁)).finish ∈ Q.X.gate J₁.e (x₀.D₁ + Q.off) := by
          have m := cm.1
          unfold cutOf at m ⊢
          rw [hQ] at m ⊢
          exact m
        rw [← ev]
        by_contra k
        have := flank_late E.ok₁ hQ flank₁.simple flank₁.chord flank₁.ok ⟨hv.1, hv.2.trans hu1.2⟩ hu1 hv.2 k
        rw [eu1] at this
        exact this (gate_near E.ok₁ hQ _ gk)
      obtain ⟨v, ev, -⟩ := near_turn f1.1
      have vi : 0 ≤ v.im := by
        have h := turn_mem_closure_half J₁.e f1.2
        rw [ev] at h
        exact coe_mem_closure_half h
      have := closing_joined E.ok₁ a₁ hQ flank₁ x.D₁ τ (gk₁ Q hQ) ⟨v, ev, vi⟩
      rw [cp.2] at this
      have j₂ : JoinedIn Sg (J₁.e.turn (pt 0)) k₁ :=
        this.mono (inter_subset_inter_left _ fun p hp => Or.inr hp)
      exact (j₀.trans j₁).trans j₂.symm
    | none =>
      have off := ok.flanks₁ t
      rw [hQ] at off
      have m := cm₁.1
      unfold cutOf at m
      rw [hQ] at m
      obtain ⟨u, eu, nu⟩ := atLevel_turn (e := J₁.e) (d := J₁.deep x.D₁) m
      have u0 : u ≠ 0 := by
        intro h
        rw [h, norm_zero] at nu
        exact (Real.exp_pos _).ne nu
      have dp := (o1.2.1 x.D₁).2
      have e1 : x.height₁ J₁ .redraw = x.D₁ + (J₁.box .redraw).off := rfl
      have k1u : k₁ = J₁.e.turn (u : Sph) := by rw [← eu, turn_turn']
      have k1n : k₁ ∈ J₁.e.near (x.height₁ J₁ .redraw - 20 * J₁.L) := by
        rw [k1u]
        refine turn_near J₁.e ?_
        rw [nu]
        exact Real.exp_lt_exp.2 (by have := E.ok₁.pos; linarith)
      have k1r : k₁ ∈ closure t.physicalRay := off ⟨cm₁.2, k1n⟩
      have k1n' := map_mem_closure (turn_cont J₀.e) k1r (mapsTo_image _ t.physicalRay)
      rw [hray, exch, eu, exch_coe u0] at k1n'
      set w₀ : ℂ := -u⁻¹ with hw0
      have w0r : w₀.im = 0 ∧ w₀.re ≤ 0 := by
        have h : w₀ ∈ closure (((↑) : ℝ → ℂ) '' Iio 0) := by
          rw [(OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.closure_eq_preimage_closure_image, image_image]
          exact k1n'
        have cl : IsClosed {v : ℂ | v.im = 0 ∧ v.re ≤ 0} :=
          (isClosed_eq Complex.continuous_im continuous_const).inter
            (isClosed_le Complex.continuous_re continuous_const)
        refine closure_minimal ?_ cl h
        rintro _ ⟨x', hx', rfl⟩
        exact ⟨Complex.ofReal_im _, le_of_lt hx'⟩
      set ρ₁ := Real.exp (J₁.deep x.D₁) with hρ1
      have nw : ‖w₀‖ = ρ₁ := by rw [hw0, norm_neg, norm_inv, nu, Real.exp_neg, inv_inv]
      have ew : w₀ = (((-ρ₁ : ℝ)) : ℂ) := by
        have h1 : w₀ = ((w₀.re : ℝ) : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact w0r.1)
        rw [h1, Complex.norm_real, Real.norm_of_nonpos w0r.2] at nw
        rw [h1, ← nw, neg_neg]
      have sρ : s < ρ₁ := by
        refine sw.trans (Real.exp_lt_exp.2 ?_)
        linarith
      refine ⟨k₁, ang ρ₁, j₀.trans j₁, ?_, (ang_pos (Real.exp_pos _)).1.le, ang_anti spos sρ⟩
      rw [exch, eu, exch_coe u0, ← hw0, ew, round_neg (Real.exp_pos _)]
  -- in the disc
  set path := jr.somePath with hpath
  have pm : ∀ u, path.extend u ∈ Sg := fun u => jr.somePath_mem _
  set T : Sph → ℂ := fun p => toRound (J₀.e.turn p) with hT
  have Tc : ContinuousOn T (closure half) :=
    continuousOn_toRound.comp (turn_cont J₀.e).continuousOn fun p hp => turn_mem_closure_half _ hp
  have Ti : InjOn T (closure half) := by
    intro p hp p' hp' e
    have := injOn_toRound (turn_mem_closure_half J₀.e hp) (turn_mem_closure_half J₀.e hp') e
    have h := congrArg J₀.e.turn this
    rwa [turn_turn', turn_turn'] at h
  set γ : ℝ → ℂ := fun u => T (path.extend u) with hγd
  have cγ : ContinuousOn γ (Icc 0 1) :=
    Tc.comp path.continuous_extend.continuousOn fun u _ => (pm u).2
  have n1γ : ∀ u ∈ Icc (0 : ℝ) 1, ‖γ u‖ ≤ 1 := fun u _ =>
    norm_toRound (turn_mem_closure_half _ (pm u).2)
  have g0 : γ 0 = Complex.exp ((π : ℂ) * Complex.I) := by
    change toRound (J₀.e.turn (path.extend 0)) = _
    rw [path.extend_zero, he0, turn_turn', Complex.exp_pi_mul_I]
    change toRound (((0 : ℝ) : ℂ) : Sph) = _
    rw [Complex.ofReal_zero, round_coe, zero_sub, zero_add, neg_div, div_self Complex.I_ne_zero]
  have g1 : γ 1 = Complex.exp ((θ₁ : ℂ) * Complex.I) := by
    change toRound (J₀.e.turn (path.extend 1)) = _
    rw [path.extend_one]
    exact er
  have inγ : ∀ p ∈ closure half, T p ∈ γ '' Icc 0 1 → p ∈ F := by
    rintro p hp ⟨u, -, e⟩
    have := Ti (pm u).2 hp e
    exact this ▸ (pm u).1
  have Ubh : Ub ⊆ closure half := fun p hp => subset_closure (Uh p hp).1
  set U : Set ℂ := T '' Ub with hUd
  have pU : IsPreconnected U := by
    have : IsPreconnected Ub :=
      (isPreconnected_connectedComponentIn).image _ (dil_cont (-S)).continuousOn
    exact this.image _ (Tc.mono Ubh)
  have Ub1 : U ⊆ ball 0 1 := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨v, hv, e⟩ := turn_mem_half J₀.e (Uh p hp).1
    rw [mem_ball_zero_iff]
    change ‖toRound (J₀.e.turn p)‖ < 1
    rw [← e]
    exact round_lt hv
  have Uγ : Disjoint U (γ '' Icc 0 1) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ k
    exact (Uh p hp).2 (inγ p (Ubh hp) k)
  -- the way from the region to the circle
  set V : Set ℂ := (fun φ => toRound ((dc φ : ℂ) : Sph)) '' Icc 0 θ with hVd
  have dcim : ∀ φ ∈ Icc 0 θ, 0 ≤ (dc φ).im := fun φ hφ => by
    rw [imdc]
    exact mul_nonneg rd0.le (Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (hφ.2.trans θr.le))
  have dc0 : dc 0 = (rd : ℂ) := by
    rw [hdc]
    dsimp only
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  have pV : IsPreconnected V := by
    refine isPreconnected_Icc.image _ (continuousOn_toRound.comp ?_ fun φ hφ => coe_mem_cl (dcim φ hφ))
    refine (OnePoint.continuous_coe.comp ?_).continuousOn
    rw [hdc]
    fun_prop
  have Vγ : Disjoint V (γ '' Icc 0 1) := by
    rw [Set.disjoint_left]
    rintro _ ⟨φ, hφ, rfl⟩ k
    have cl : J₀.e.turn (dc φ : Sph) ∈ closure half := turn_mem_closure_half _ (coe_mem_cl (dcim φ hφ))
    have inF := inγ _ cl (by change toRound (J₀.e.turn (J₀.e.turn (dc φ : Sph))) ∈ _; rwa [turn_turn'])
    have u0 : dc φ ≠ 0 := by
      intro h
      have := ndc φ
      rw [h, norm_zero] at this
      exact rd0.ne this
    have a := ray (dc φ) u0 (by rw [ndc]; exact rdn) inF
    have b : Complex.arg (dc φ) = φ := by
      rw [hdc]
      dsimp only
      rw [Complex.exp_mul_I]
      exact Complex.arg_mul_cos_add_sin_mul_I rd0 ⟨by linarith [hφ.1, Real.pi_pos], hφ.2.trans θr.le⟩
    linarith [a.symm.trans b, hφ.2]
  have Va : Disjoint V (arc θ₁ π '' Icc 0 1) := by
    rw [Set.disjoint_left]
    rintro _ ⟨φ, hφ, rfl⟩ ⟨u, hu, e⟩
    dsimp only at e
    rcases hφ.1.eq_or_lt with h | h
    · rw [← h, dc0] at e
      have im := round_im rd0
      rw [← e] at im
      unfold arc at im
      rw [Complex.exp_ofReal_mul_I_im] at im
      have t1 : θ₁ ≤ π := θ1q.le.trans (ang_pos spos).2.le
      have b1 : 0 ≤ (1 - u) * θ₁ + u * π :=
        add_nonneg (mul_nonneg (by linarith [hu.2]) θ10) (mul_nonneg hu.1 Real.pi_pos.le)
      have b2 : (1 - u) * θ₁ + u * π ≤ π := by
        nlinarith [mul_le_mul_of_nonneg_left t1 (show 0 ≤ 1 - u by linarith [hu.2])]
      exact absurd (Real.sin_nonneg_of_nonneg_of_le_pi b1 b2) (not_le.2 im)
    · have : 0 < (dc φ).im := by
        rw [imdc]
        exact mul_pos rd0 (Real.sin_pos_of_pos_of_lt_pi h (hφ.2.trans_lt θr))
      have := round_lt this
      rw [← e, norm_arc] at this
      exact lt_irrefl _ this
  have UV : (U ∩ V).Nonempty := by
    refine ⟨T qd, mem_image_of_mem _ qdU, θ, ⟨θ0.le, le_rfl⟩, ?_⟩
    change toRound _ = toRound (J₀.e.turn qd)
    rw [tqd]
  have w1 : toRound ((dc 0 : ℂ) : Sph) ∈ V := ⟨0, ⟨le_rfl, θ0.le⟩, rfl⟩
  have nw1 : ‖toRound ((dc 0 : ℂ) : Sph)‖ = 1 := by
    rw [dc0]
    exact norm_real_round rd
  -- the point of the window
  have qcl : q ∈ closure half := by
    have h : J₀.e.turn (J₀.e.turn q) ∈ closure half := by
      refine turn_mem_closure_half _ ?_
      rw [tq]
      exact coe_mem_cl (by rw [Complex.ofReal_im])
    rwa [turn_turn'] at h
  have Tq : T q = Complex.exp ((ang s : ℂ) * Complex.I) := by
    change toRound (J₀.e.turn q) = _
    rw [tq]
    exact round_neg spos
  have qγ : T q ∉ γ '' Icc 0 1 := fun k => qF (inγ q qcl k)
  have qa : T q ∉ arc θ₁ (π - 2 * π) '' Icc 0 1 := by
    rintro ⟨u, hu, e⟩
    rw [Tq] at e
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e.symm
    have hn' : ang s = (1 - u) * θ₁ + u * (π - 2 * π) + n * (2 * π) := by
      have := congrArg Complex.im hn
      simpa using this
    have π0 := Real.pi_pos
    have t1 : (1 - u) * θ₁ + u * (π - 2 * π) ≤ θ₁ := by nlinarith [hu.1, mul_nonneg hu.1 θ10]
    have t2 : -π ≤ (1 - u) * θ₁ + u * (π - 2 * π) := by
      nlinarith [hu.2, mul_nonneg (show 0 ≤ 1 - u by linarith [hu.2]) θ10, mul_le_mul_of_nonneg_right hu.2 π0.le]
    have sπ := (ang_pos spos).2
    have n0 : (0 : ℝ) < n := by
      by_contra k
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 k) (show 0 ≤ 2 * π by linarith)
      linarith
    have n1 : (n : ℝ) < 1 := by
      by_contra k
      have := mul_le_mul_of_nonneg_right (not_lt.1 k) (show 0 ≤ 2 * π by linarith)
      linarith
    have a : 0 < n := by exact_mod_cast n0
    have b : n < 1 := by exact_mod_cast n1
    omega
  have fin := disc_side cγ n1γ g0 g1 pU Ub1 Uγ pV Vγ Va UV w1 nw1
    (show ‖T q‖ = 1 by rw [Tq, Complex.norm_exp_ofReal_mul_I]) qγ qa
  exact fin ((Tc q qcl |>.mono Ubh).mem_closure_image qU)

end Main

/-- **The clause `flankOffRay` in every setting**, from the order of the closing rays and from a point deep at the
first end in the region of the base point. -/
theorem flankOffRay (order : SideOrder .redraw) : Every .redraw fun J₀ J₁ r₀ r₁ ρ N₀ B₀ _ _ _ x₀ =>
    ∀ x : MidChord, x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
    (∃ q, AtDeep J₀ .redraw x₀ x q ∧
      dilation (Real.exp (midS J₁ .redraw (trim J₀ J₁ .redraw x))) q ∈ bare J₀ J₁ x₀ (trim J₀ J₁ .redraw x)) →
    ∀ t : Side, J₀.e.turn '' t.physicalRay = realPt '' Iio 0 → ∀ P ∈ J₀.flank .redraw t,
      (farTail J₀ .redraw (x₀.c t) x₀.D₀ t P).finish ∈ half →
      closure (bare J₀ J₁ x₀ (trim J₀ J₁ .redraw x)) ∩
          dilation (Real.exp (midT J₀ J₁ .redraw (trim J₀ J₁ .redraw x))) ''
            (J₀.e.near (-(5 * J₀.L)) ∩ J₀.e.turn '' (realPt '' Iio 0)) ⊆
        ⋃ t', seenFlank J₀ J₁ x₀ (trim J₀ J₁ .redraw x) t' := by
  intro J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ set_ h0 h1 h2 x ok hs deep t hray P hP hfin
  exact off_ray set_.ends set_.allows₀ set_.allows₁ set_.base set_.simple ok hs
    (order J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ set_ h0 h1 h2) deep t hray P (Option.mem_def.1 hP) hfin

end OffRay
end Choice
end IGBlueprint.Lib.N11_4
