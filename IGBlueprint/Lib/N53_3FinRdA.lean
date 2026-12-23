import IGBlueprint.Lib.N59_2FinBV
import IGBlueprint.Lib.N59_2FinChart
import IGBlueprint.Lib.N59_2FinRead
import IGBlueprint.Lib.N62_8FinDetRdg
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N21_2FinPush

/-!
# Node 53.3: the height of a field at a real point of a chart

`RdAt T f g x b`: in a half disc at the real point `x` the field `T`, read by `f` with the added term `g`, has the boundary value `b`.
`RdAt.germ`: the height after a real change of coordinates, with an added term which is constant on the real line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_3Fin.Rd

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (bv_restrict)
open IGBlueprint.Lib.N59_2Fin (RH Germ points_half)

/-- The half disc at a real point. -/
def hb (x ε : ℝ) : Set ℂ := ball (x : ℂ) ε ∩ H

/-- The window of the half disc. -/
def HB (x ε : ℝ) : Window := win (hb x ε)

theorem HB_pts (x ε : ℝ) : points (HB x ε) = hb x ε := points_half x ε

theorem HB_le {x ε y δ : ℝ} (h : hb x ε ⊆ hb y δ) : HB x ε ≤ HB y δ := fun z hz => by
  have h1 : z ∈ points (HB x ε) := hz
  show z ∈ points (HB y δ)
  rw [HB_pts] at h1 ⊢; exact h h1

theorem hb_mono {x ε δ : ℝ} (h : ε ≤ δ) : hb x ε ⊆ hb x δ := fun _ hz => ⟨ball_subset_ball h hz.1, hz.2⟩

/-- **The height at a real point.** -/
def RdAt {U : Window} (T : Fld U) (f : ℂ → ℂ) (g : ℂ → ℝ) (x b : ℝ) : Prop :=
  ∃ ε > 0, DifferentiableOn ℂ f (hb x ε) ∧ InjOn f (hb x ε) ∧ MapsTo f (hb x ε) (points U) ∧ ContinuousOn g (hb x ε) ∧
    boundaryValue (pullAdd (HB x ε) f g T) (Ioo (x - ε) (x + ε)) b

variable {U : Window} {T : Fld U} {f f' : ℂ → ℂ} {g g' : ℂ → ℝ} {x y b c ε δ : ℝ}

theorem restr {V W : Window} (h : W ≤ V) (h1 : DifferentiableOn ℂ f (points V)) (h2 : InjOn f (points V)) (h3 : MapsTo f (points V) (points U))
    (h4 : ContinuousOn g (points V)) : restrictField W (pullAdd V f g T) = pullAdd W f g T := N21_2.restrictField_pullAdd h h1 h2 h3 h4 T

theorem bv_small (hδ : δ ≤ ε) (h1 : DifferentiableOn ℂ f (hb x ε)) (h2 : InjOn f (hb x ε)) (h3 : MapsTo f (hb x ε) (points U))
    (h4 : ContinuousOn g (hb x ε)) (h5 : boundaryValue (pullAdd (HB x ε) f g T) (Ioo (x - ε) (x + ε)) b) :
    boundaryValue (pullAdd (HB x δ) f g T) (Ioo (x - δ) (x + δ)) b := by
  have hle : HB x δ ≤ HB x ε := HB_le (hb_mono hδ)
  rw [← restr (T := T) hle (by rwa [HB_pts]) (by rwa [HB_pts]) (by rwa [HB_pts]) (by rwa [HB_pts])]
  exact bv_restrict hle (HB_pts x δ) h5 (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩) fun y hy => hy

theorem RdAt.small (h : RdAt T f g x b) (hε : 0 < ε) : ∃ δ ∈ Ioc 0 ε, DifferentiableOn ℂ f (hb x δ) ∧ InjOn f (hb x δ) ∧ MapsTo f (hb x δ) (points U) ∧
    ContinuousOn g (hb x δ) ∧ boundaryValue (pullAdd (HB x δ) f g T) (Ioo (x - δ) (x + δ)) b := by
  obtain ⟨e, he, h1, h2, h3, h4, h5⟩ := h
  have hs : hb x (min e ε) ⊆ hb x e := hb_mono (min_le_left _ _)
  exact ⟨min e ε, ⟨lt_min he hε, min_le_right _ _⟩, h1.mono hs, h2.mono hs, h3.mono_left hs, h4.mono hs, bv_small (min_le_left _ _) h1 h2 h3 h4 h5⟩

theorem RdAt.congr (h : RdAt T f g x b) (hε : 0 < ε) (hf : EqOn f' f (hb x ε)) (hg : EqOn g' g (hb x ε)) : RdAt T f' g' x b := by
  obtain ⟨δ, hδ, h1, h2, h3, h4, h5⟩ := h.small hε
  have hs := hb_mono (x := x) hδ.2
  have hf' := hf.mono hs
  have hg' := hg.mono hs
  refine ⟨δ, hδ.1, h1.congr hf', h2.congr hf'.symm, h3.congr hf'.symm, h4.congr hg', ?_⟩
  rwa [IGBlueprint.Lib.N21_2Fin.pullAdd_congr_window T (by rwa [HB_pts]) (by rwa [HB_pts])]

/-- The point above the real line. -/
def fold (z : ℂ) : ℂ := (z.re : ℂ) + ((|z.im| : ℝ) : ℂ) * Complex.I

theorem fold_cont : Continuous fold := by unfold fold; fun_prop

theorem fold_up {z : ℂ} (hz : 0 ≤ z.im) : fold z = z := by
  unfold fold; rw [abs_of_nonneg hz]; exact Complex.re_add_im z

theorem fold_ball {z : ℂ} {R : ℝ} (hz : z ∈ ball (x : ℂ) R) : fold z ∈ ball (x : ℂ) R ∩ {w | 0 ≤ w.im} := by
  refine ⟨?_, by show 0 ≤ (fold z).im; simp [fold]⟩
  rw [mem_ball, dist_eq_norm] at hz ⊢
  have : ‖fold z - x‖ = ‖z - x‖ := by
    rw [Complex.norm_def, Complex.norm_def]; congr 1
    simp [fold, Complex.normSq_apply]
  rwa [this]

/-- **The height after a real change of coordinates.** -/
theorem RdAt.germ (h : RdAt T f g y b) {κ : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (hκ : RH κ x R) (hup : ∀ z ∈ hb x R, 0 < (κ z).im)
    (hlo : ∀ z ∈ ball (x : ℂ) R, z.im < 0 → (κ z).im < 0) (hd : 0 < (deriv κ x).re) (hy : κ x = y) {γ : ℂ → ℝ}
    (hγ : ContinuousOn γ (ball (x : ℂ) R ∩ {z | 0 ≤ z.im})) (hc : ∀ t : ℝ, (t : ℂ) ∈ ball (x : ℂ) R → γ t = c) :
    RdAt T (f ∘ κ) (fun z => g (κ z) + γ z) x (b + c) := by
  have hx0 : (x : ℂ) ∈ ball (x : ℂ) R := mem_ball_self hR
  obtain ⟨δ, hδ, hδR, hre⟩ : ∃ δ > 0, δ ≤ R ∧ ∀ z ∈ ball (x : ℂ) δ, 0 < (deriv κ z).re := by
    have h1 : ContinuousAt (fun z => (deriv κ z).re) x := Complex.continuous_re.continuousAt.comp
      ((hκ.diff.deriv isOpen_ball).continuousOn.continuousAt (isOpen_ball.mem_nhds hx0))
    obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h1.eventually (lt_mem_nhds hd))
    exact ⟨min δ R, lt_min hδ hR, min_le_right _ _, fun z hz => h3 z (ball_subset_ball (min_le_left _ _) hz)⟩
  have hsub := ball_subset_ball (x := (x : ℂ)) hδR
  obtain ⟨Ψ, r₁, ρ, hr₁, hr₁δ, hg⟩ := N59_2Fin.exists_germ (G := κ) (p := x) hδ ⟨hκ.diff.mono hsub, fun t ht => hκ.real t (hsub ht)⟩
    (fun z hz => hlo z (hsub hz)) hre
  rw [hy, Complex.ofReal_re] at hg
  have hρ : 0 < ρ := dist_nonneg.trans_lt (mem_ball.1 (hg.maps (mem_ball_self hr₁)))
  obtain ⟨ε, ⟨hε, -⟩, f1, f2, f3, f4, f5⟩ := h.small one_pos
  set e := min ρ ε / 4 with he
  have he0 : 0 < e := by have := lt_min hρ hε; positivity
  have heρ : 4 * e ≤ ρ := by have := min_le_left ρ ε; rw [he]; linarith
  have heε : 4 * e ≤ ε := by have := min_le_right ρ ε; rw [he]; linarith
  obtain ⟨η, hη, hηr, hm⟩ : ∃ η > 0, η ≤ r₁ ∧ ∀ z ∈ ball (x : ℂ) η, ‖κ z - y‖ < e := by
    have h1 := (hκ.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hx0)).tendsto
    rw [hy] at h1
    obtain ⟨t, ht, h2⟩ := Metric.eventually_nhds_iff_ball.1 (h1.eventually (ball_mem_nhds _ he0))
    exact ⟨min t r₁, lt_min ht hr₁, min_le_right _ _, fun z hz => by
      have := h2 z (ball_subset_ball (min_le_left _ _) hz); rwa [dist_eq_norm] at this⟩
  set r := η / 4 with hr
  have hr0 : 0 < r := by positivity
  set p : ℝ := x - r with hp
  have hpx : ‖(p : ℂ) - x‖ = r := by rw [hp, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, show x - r - x = -r by ring, abs_neg, abs_of_pos hr0]
  have hpb : ball (p : ℂ) (3 * r) ⊆ ball (x : ℂ) η := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz ⊢
    calc ‖z - x‖ = ‖(z - p) + (p - x)‖ := by congr 1; ring
      _ ≤ ‖z - p‖ + ‖(p : ℂ) - x‖ := norm_add_le _ _
      _ < η := by rw [hpx]; linarith
  have hpp : (p : ℂ) ∈ ball (x : ℂ) η := hpb (mem_ball_self (by linarith))
  have hηR : ball (x : ℂ) η ⊆ ball (x : ℂ) R := (ball_subset_ball (hηr.trans hr₁δ)).trans hsub
  set q : ℝ := (κ p).re with hq
  have hκp : κ p = q := Complex.ext (by simp [hq]) (by simp [hκ.real p (hηR hpp)])
  have hqy : ‖(q : ℂ) - y‖ < e := hκp ▸ hm _ hpp
  have hdist : ∀ z ∈ ball (p : ℂ) (3 * r), ‖κ z - q‖ < 2 * e := fun z hz => by
    calc ‖κ z - q‖ = ‖(κ z - y) - (q - y)‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
      _ < 2 * e := by linarith [hm _ (hpb hz)]
  have hqb : ∀ {t : ℝ}, ball (q : ℂ) t ⊆ ball (y : ℂ) (t + e) := fun {t} z hz => by
    rw [mem_ball, dist_eq_norm] at hz ⊢
    calc ‖z - y‖ = ‖(z - q) + (q - y)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ < _ := by linarith
  have hqρ : ball (q : ℂ) (3 * e) ⊆ ball (y : ℂ) ρ := hqb.trans (ball_subset_ball (by linarith))
  have hpr : ball (p : ℂ) (3 * r) ⊆ ball (x : ℂ) r₁ := hpb.trans (ball_subset_ball hηr)
  have hG : Germ κ Ψ p q (3 * r) (3 * e) := ⟨⟨hκ.diff.mono (hpb.trans hηR), fun t ht => hκ.real t (hηR (hpb ht))⟩,
    ⟨hg.rhΨ.diff.mono hqρ, fun t ht => hg.rhΨ.real t (hqρ ht)⟩, hg.injΨ.mono hqρ, hκp, fun z hz => hg.re z (hpr hz),
    fun z hz => by rw [mem_ball, dist_eq_norm]; linarith [hdist z hz], fun z hz => hg.left z (hpr hz)⟩
  set V := HB q (5 / 2 * e) with hV
  set W := HB p (2 * r) with hW
  have hVy : hb q (5 / 2 * e) ⊆ hb y ε := fun z hz => ⟨ball_subset_ball (by linarith) (hqb hz.1), hz.2⟩
  have hVle : V ≤ HB y ε := HB_le hVy
  have hWR : hb p (2 * r) ⊆ hb x R := fun z hz => ⟨hηR (hpb (ball_subset_ball (by linarith) hz.1)), hz.2⟩
  have hmκ : MapsTo κ (ball (p : ℂ) (2 * r)) (ball (q : ℂ) (5 / 2 * e)) := fun z hz => by
    rw [mem_ball, dist_eq_norm]; linarith [hdist z (ball_subset_ball (by linarith) hz)]
  have hs : ∀ t ∈ {t : ℝ | Side.right.sign * (t - q) ∈ Ioo 0 (5 / 2 * e)}, q < t ∧ t < q + 5 / 2 * e := fun t ht => by
    have h1 : Side.right.sign * (t - q) ∈ Ioo 0 (5 / 2 * e) := ht
    simp only [Side.sign, one_mul] at h1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hqy' : |q - y| < e := by have := hqy; rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at this
  rw [abs_lt] at hqy'
  have k0 := bv_restrict hVle (HB_pts q (5 / 2 * e)) (I := {t : ℝ | Side.right.sign * (t - q) ∈ Ioo 0 (5 / 2 * e)}) f5
    (fun t ht => ⟨by linarith [(hs t ht).1], by linarith [(hs t ht).2]⟩) fun t ht => ⟨by linarith [(hs t ht).1], (hs t ht).2⟩
  rw [restr hVle (by rwa [HB_pts]) (by rwa [HB_pts]) (by rwa [HB_pts]) (by rwa [HB_pts])] at k0
  have hγ1 : ContinuousOn (γ ∘ fold) (ball (x : ℂ) R) := hγ.comp fold_cont.continuousOn fun z hz => fold_ball hz
  have k1 := N59_2Fin.bv_transport hG (ε := 2 * r) (ε' := 5 / 2 * e) (by linarith) (by linarith) hmκ (HB_pts _ _) (HB_pts _ _) (β := γ ∘ fold)
    (β₀ := c) (hγ1.mono (hpb.trans hηR)) (fun t ht => by
      show γ (fold t) = c
      rw [fold_up (by simp)]; exact hc t (hηR (hpb ht))) (s := .right) k0
  have hmW : MapsTo κ (points W) (points V) := by
    rw [HB_pts, HB_pts]; exact fun z hz => ⟨hmκ hz.1, hup z (hWR hz)⟩
  have hiW : InjOn κ (points W) := by
    rw [HB_pts]; exact hg.injG.mono fun z hz => hpr (ball_subset_ball (by linarith) hz.1)
  have hdW : DifferentiableOn ℂ κ (points W) := by rw [HB_pts]; exact hκ.diff.mono fun z hz => (hWR hz).1
  have hγW : ContinuousOn γ (points W) := by rw [HB_pts]; exact hγ.mono fun z hz => ⟨(hWR hz).1, le_of_lt (show 0 < z.im from hz.2)⟩
  have hfV : DifferentiableOn ℂ f (points V) := by rw [HB_pts]; exact f1.mono hVy
  have hfVi : InjOn f (points V) := by rw [HB_pts]; exact f2.mono hVy
  have hfVm : MapsTo f (points V) (points U) := by rw [HB_pts]; exact f3.mono_left hVy
  have hgV : ContinuousOn g (points V) := by rw [HB_pts]; exact f4.mono hVy
  have e1 : pullAdd W κ (γ ∘ fold) (pullAdd V f g T) = pullAdd W (f ∘ κ) (fun z => g (κ z) + γ z) T := by
    rw [IGBlueprint.Lib.N21_2Fin.pullAdd_congr_window (b := γ) _ (fun _ _ => rfl) fun z hz => ?_]
    · exact N4_6FieldCompose.pullAdd_comp hfV hfVi hfVm hgV hdW hiW hmW hγW T
    · rw [HB_pts] at hz
      show γ (fold z) = γ z
      rw [fold_up (le_of_lt (show 0 < z.im from hz.2))]
  rw [e1] at k1
  have hxW : hb x r ⊆ hb p (2 * r) := fun z hz => by
    refine ⟨?_, hz.2⟩
    have h1 := hz.1
    rw [mem_ball, dist_eq_norm] at h1 ⊢
    calc ‖z - p‖ = ‖(z - x) - (p - x)‖ := by congr 1; ring
      _ ≤ ‖z - x‖ + ‖(p : ℂ) - x‖ := norm_sub_le _ _
      _ < 2 * r := by rw [hpx]; linarith
  have c1 := hfV.comp hdW hmW
  have c2 := hfVi.comp hiW hmW
  have c3 := hfVm.comp hmW
  have c4 : ContinuousOn (fun z => g (κ z) + γ z) (points W) := (hgV.comp hdW.continuousOn hmW).add hγW
  have k2 := bv_restrict (HB_le hxW) (HB_pts x r) (I := Ioo (x - r) (x + r)) k1 (fun t ht => by
    show Side.right.sign * (t - p) ∈ Ioo 0 (2 * r)
    simp only [Side.sign, one_mul]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩) fun t ht => ht
  rw [restr (HB_le hxW) c1 c2 c3 c4] at k2
  rw [HB_pts] at c1 c2 c3 c4
  exact ⟨r, hr0, c1.mono hxW, c2.mono hxW, c3.mono_left hxW, c4.mono hxW, k2⟩

end IGBlueprint.Lib.N53_3Fin.Rd
