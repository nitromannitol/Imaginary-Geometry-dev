import IGBlueprint.Lib.N63_3FinCGer

/-!
# Node 63.3: the sample of a cap and a launch

`fld_cap`, **`cap_go`**: as `fld_germ` and `two_go`, but the first field is read only in the half disc of radius `2`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Sample Rigid Reads cap_pts bv_restrict)

variable {G ϑ : ℂ → ℂ} {R k : ℝ}

theorem fld_cap {U : Window} {φ : ℝ} {F₁ F₂ : ℂ → ℂ} {A₁ : ℂ → ℝ} {g₁ g₂ : HField} {h : Fld U} (hA₁ : Lift (halfDisk R) F₁ A₁)
    (e₁ : restrictField (hCap R) g₁ = coordField (hCap R) F₁ A₁ (chi k) (shift h (φ * chi k))) (r₂ : Rdg (chi k) φ F₂ g₂ h)
    (H : Gm G R) (hF : ∀ z ∈ halfDisk R, F₁ z = F₂ (G z)) (hϑ : DifferentiableOn ℂ ϑ (ball 0 R))
    (hϑe : ∀ z ∈ ball (0 : ℂ) R, Complex.exp (ϑ z) = deriv G z) :
    ∃ n : ℤ, restrictField (hCap R) g₁ = coordField (hCap R) G (fun z => (ϑ z).im + n * fullTurn) (chi k) g₂ := by
  obtain ⟨A₂, hA₂, e₂⟩ := r₂.ex
  have ho : IsOpen (halfDisk R) := N26_2.isOpen_halfDisk R
  have hb : halfDisk R ⊆ ball (0 : ℂ) R := fun z hz => hz.2
  have hGd := H.diff.mono hb
  have hdT : ∀ z ∈ halfDisk R, deriv F₁ z = deriv F₂ (G z) * deriv G z := fun z hz => by
    have h1 : F₁ =ᶠ[𝓝 z] F₂ ∘ G := by filter_upwards [ho.mem_nhds hz] with v hv using hF v hv
    rw [h1.deriv_eq]
    exact deriv_comp z (r₂.hol.differentiableAt (N29_7Fin.H_open.mem_nhds (H.up hz))) (hGd.differentiableAt (ho.mem_nhds hz))
  have hD : ContinuousOn (fun z => A₁ z - ((ϑ z).im + A₂ (G z))) (halfDisk R) :=
    hA₁.1.sub ((Complex.continuous_im.comp_continuousOn (hϑ.continuousOn.mono hb)).add (hA₂.1.comp hGd.continuousOn H.up))
  have hDi : ∀ z ∈ halfDisk R, ∃ j : ℤ, A₁ z - ((ϑ z).im + A₂ (G z)) = j * fullTurn := fun z hz => by
    refine N27_3Fin.argOf_diff (hA₁.2 z hz) ?_
    rw [hdT z hz, ← hϑe z (hb hz), add_comm]
    exact N27_3Fin.argOf_mul (hA₂.2 _ (H.up hz)) (N49_1Fin.argOf_exp _)
  have hz₀ : ((R / 2 : ℝ) : ℂ) * Complex.I ∈ halfDisk R := ⟨by show 0 < (((R / 2 : ℝ) : ℂ) * Complex.I).im; simp [H.pos], by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos H.pos)]; linarith [H.pos]⟩
  obtain ⟨n, hn⟩ := hDi _ hz₀
  refine ⟨n, ?_⟩
  have hc : ∀ z ∈ halfDisk R, A₁ z = (ϑ z).im + A₂ (G z) + n * fullTurn := fun z hz => by
    have h1 := N29_1.connected_turn_constant (N62_8Fin.half_convex R).isPreconnected hD hDi hz hz₀
    rw [hn] at h1; linarith
  have hp : points (hCap R) = halfDisk R := cap_pts R
  rw [e₁, e₂]
  unfold coordField
  rw [N4_6FieldCompose.pullAdd_comp (U := U) (V := hWin) (W := hCap R) r₂.hol r₂.inj r₂.maps (c_mul hA₂.1 _) (by rw [hp]; exact hGd)
      (by rw [hp]; exact H.inj.mono hb) (by rw [hp]; exact H.up)
      (by rw [hp]; exact ((Complex.continuous_im.comp_continuousOn (hϑ.continuousOn.mono hb)).add continuousOn_const).const_mul _)]
  exact N14_1.pullAdd_congrOn (fun z hz => hF z (hp ▸ hz)) (fun z hz => by rw [hc z (hp ▸ hz)]; ring) _

/-- **The sample of a cap and a launch.** -/
theorem cap_go (hk : flowing k) {S : Set Sample} (hR : Rigid k S) (hRd : ∀ p ∈ S, Reads k p.1 p.2.2) {U : Window} {φ q : ℝ} {s : Side} {F₁ F₂ : ℂ → ℂ}
    {A₁ : ℂ → ℝ} {w₁ w₂ : Word} {c₁ c₂ : Curve} {g₁ g₂ : HField} {h : Fld U} (h₁ : (w₁, (c₁, g₁)) ∈ S) (h₂ : (w₂, (c₂, g₂)) ∈ S)
    (a₁ : w₁.cum s 0 = q) (b₁ : w₁.cum s.opp 0 = 0) (a₂ : w₂.cum s 0 = q) (b₂ : w₂.cum s.opp 0 = 0)
    (d₁ : DifferentiableOn ℂ F₁ (halfDisk 2)) (i₁ : InjOn F₁ (halfDisk 2)) (m₁' : MapsTo F₁ (halfDisk 2) (points U)) (L₁ : Lift (halfDisk 2) F₁ A₁)
    (f₁ : restrictField (hCap 2) g₁ = coordField (hCap 2) F₁ A₁ (chi k) (shift h (φ * chi k)))
    (r₂ : Rdg (chi k) φ F₂ g₂ h) (H : Gm G R) (hR2 : R ≤ 2) (hF : ∀ z ∈ halfDisk R, F₁ z = F₂ (G z)) :
    ∃ t₁ ∈ Ioo (0 : ℝ) 1, ∃ σ : ℝ → ℝ, σ 0 = 0 ∧ ContinuousOn σ (Icc 0 t₁) ∧ StrictMonoOn σ (Icc 0 t₁) ∧ MapsTo σ (Icc 0 t₁) (Ico 0 1) ∧
      (∀ u ∈ Icc 0 t₁, ∃ z : ℂ, 0 ≤ z.im ∧ ‖z‖ < R ∧ c₁.run u = pt z ∧ c₂.run (σ u) = pt (G z)) ∧ c₁.run t₁ ≠ pt 0 := by
  obtain ⟨e₁, he₁, m₁⟩ := clear_marks w₁
  obtain ⟨e₂, he₂, m₂⟩ := clear_marks w₂
  obtain ⟨e, he, m₃⟩ : ∃ e > 0, ∀ z ∈ ball (0 : ℂ) e, ‖G z‖ < e₂ := by
    have h1 := (H.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self H.pos))).tendsto
    rw [H.zero] at h1
    obtain ⟨e, he, h2⟩ := Metric.eventually_nhds_iff_ball.1 (h1.eventually (ball_mem_nhds 0 he₂))
    exact ⟨e, he, fun z hz => by simpa using h2 z hz⟩
  set r := min R (min e₁ e) with hr
  have hr0 : 0 < r := lt_min H.pos (lt_min he₁ he)
  have H' := H.mono hr0 (min_le_left _ _)
  obtain ⟨ϑ, ϑd, ϑe, ϑr⟩ := H'.log
  have hr2 : r ≤ 2 := (min_le_left _ _).trans hR2
  have hcc : hCap r ≤ hCap 2 := fun z hz => by
    have h1 : z ∈ points (hCap r) := hz
    show z ∈ points (hCap 2)
    rw [cap_pts] at h1 ⊢; exact half_mono hr2 h1
  have e₂' : restrictField (hCap r) g₁ = coordField (hCap r) F₁ A₁ (chi k) (shift h (φ * chi k)) := by
    rw [← N21_2.restrictField_trans hcc (cap_win 2), f₁]
    exact N21_2.restrictField_pullAdd hcc (by rw [cap_pts]; exact d₁) (by rw [cap_pts]; exact i₁) (by rw [cap_pts]; exact m₁')
      (by rw [cap_pts]; exact continuousOn_const.mul L₁.1) _
  obtain ⟨n, hn⟩ := fld_cap ⟨L₁.1.mono (half_mono hr2), fun z hz => L₁.2 z (half_mono hr2 hz)⟩ e₂' r₂ H' (fun z hz => hF z (half_mono (min_le_left _ _) hz)) ϑd ϑe
  have hn0 := turn_zero hk (hRd _ h₁) (hRd _ h₂) a₁ a₂ H' ϑd ϑr hn
  subst hn0
  simp only [Int.cast_zero, zero_mul, add_zero] at hn
  have hop : N62_4.openingWord w₁ = N62_4.openingWord w₂ := by
    unfold N62_4.openingWord
    revert a₁ a₂ b₁ b₂
    cases s <;> intro a₁ b₁ a₂ b₂ <;> simp only [Side.opp] at b₁ b₂ <;> rw [a₁, a₂, b₁, b₂]
  obtain ⟨t₁, ht₁, σ, σ0, σc, σm, σr, σa, z', y1, y2⟩ := hR _ _ _ _ _ _ h₁ h₂ hop G ϑ r hr0 H'.diff H'.inj H'.zero H'.up ϑd ϑe
    (fun x hx => ⟨(H'.real x hx).1, ϑr x hx⟩) (fun s y hy h => m₁ s y hy (h.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
    (fun s y hy u hu e => m₂ s y hy (by
      rw [e]
      refine (Complex.abs_re_le_norm _).trans_lt (m₃ _ ?_)
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hu.trans_le ((min_le_right _ _).trans (min_le_right _ _)))) hn (r / 2) ⟨half_pos hr0, half_lt_self hr0⟩
  exact ⟨t₁, ht₁, σ, σ0, σc, σm, σr, fun u hu => by
    obtain ⟨z, z1, z2, z3⟩ := σa u hu
    exact ⟨z, z1, z2.trans_le (min_le_left _ _), z3⟩, fun e' => by
    rw [y1] at e'
    rw [N62_8Fin.pt_inj e', norm_zero] at y2
    linarith⟩

end IGBlueprint.Lib.N63_3Fin
