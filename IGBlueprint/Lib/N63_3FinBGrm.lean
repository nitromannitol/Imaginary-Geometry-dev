import IGBlueprint.Lib.N63_3FinFld
import IGBlueprint.Lib.N62_8FinDetMid

/-!
# Node 63.3: two launches compared through a real germ

`Gm G R`: a real conformal germ at `0`. `fld_germ`: two fields which are read from one field through `F₁ = F₂ ∘ G` agree through `G` up to a whole
number of turns. `turn_zero`: this number is zero when both samples have the same weight on one side of the root. **`two_go`**: then the paths agree
through `G` for a positive time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Sample Rigid Reads cap_pts bv_restrict)

/-- A real conformal germ at `0`. -/
structure Gm (G : ℂ → ℂ) (R : ℝ) : Prop where
  pos : 0 < R
  diff : DifferentiableOn ℂ G (ball 0 R)
  inj : InjOn G (ball 0 R)
  zero : G 0 = 0
  up : MapsTo G (halfDisk R) H
  real : ∀ x : ℝ, |x| < R → (G x).im = 0 ∧ (deriv G x).im = 0 ∧ 0 < (deriv G x).re
  low : ∀ z ∈ ball (0 : ℂ) R, z.im < 0 → (G z).im < 0

variable {G ϑ : ℂ → ℂ} {R r k : ℝ}

theorem half_mono {r R : ℝ} (h : r ≤ R) : halfDisk r ⊆ halfDisk R := fun _ hz => ⟨hz.1, ball_subset_ball h hz.2⟩

theorem Gm.mono (h : Gm G R) (h0 : 0 < r) (hr : r ≤ R) : Gm G r :=
  ⟨h0, h.diff.mono (ball_subset_ball hr), h.inj.mono (ball_subset_ball hr), h.zero, h.up.mono_left (half_mono hr),
    fun x hx => h.real x (hx.trans_le hr), fun z hz => h.low z (ball_subset_ball hr hz)⟩

theorem Gm.log (h : Gm G R) : ∃ ϑ : ℂ → ℂ, DifferentiableOn ℂ ϑ (ball 0 R) ∧ (∀ z ∈ ball (0 : ℂ) R, Complex.exp (ϑ z) = deriv G z) ∧
    ∀ x : ℝ, |x| < R → (ϑ x).im = 0 := by
  have hR := h.pos
  have hm : MapsTo (fun w : ℂ => ((R / 2 : ℝ) : ℂ) * w) (ball 0 2) (ball 0 R) := fun w hw => by
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hR)]; nlinarith
  have hm' : MapsTo (fun w : ℂ => ((2 / R : ℝ) : ℂ) * w) (ball 0 R) (ball 0 2) := fun w hw => by
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos two_pos hR), div_mul_eq_mul_div, div_lt_iff₀ hR]; linarith
  have hi : ∀ z : ℂ, ((R / 2 : ℝ) : ℂ) * (((2 / R : ℝ) : ℂ) * z) = z := fun z => by
    rw [← mul_assoc, ← Complex.ofReal_mul, show R / 2 * (2 / R) = 1 by field_simp, Complex.ofReal_one, one_mul]
  obtain ⟨L, h1, h2, h3⟩ := N62_8Fin.real_log (h := fun w => deriv G (((R / 2 : ℝ) : ℂ) * w)) ((h.diff.deriv isOpen_ball).comp (by fun_prop) hm)
    (fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball h.diff h.inj (hm hz)) fun x hx => by
      rw [← Complex.ofReal_mul]
      refine (h.real _ ?_).2
      rw [abs_mul, abs_of_pos (half_pos hR)]; nlinarith
  refine ⟨fun z => L (((2 / R : ℝ) : ℂ) * z), h1.comp (by fun_prop) hm', fun z hz => ?_, fun x hx => ?_⟩
  · rw [h2 _ (hm' hz)]; simp only [hi]
  · show (L (((2 / R : ℝ) : ℂ) * (x : ℂ))).im = 0
    rw [← Complex.ofReal_mul]
    refine h3 _ ?_
    rw [abs_mul, abs_of_pos (div_pos two_pos hR), div_mul_eq_mul_div, div_lt_iff₀ hR]; linarith

theorem cap_win (e : ℝ) : hCap e ≤ hWin := fun z h => by
  have h1 : z ∈ points (hCap e) := h
  rw [cap_pts] at h1; exact h1.1

/-- **Two fields read from one field.** -/
theorem fld_germ {U : Window} {φ : ℝ} {F₁ F₂ : ℂ → ℂ} {g₁ g₂ : HField} {h : Fld U} (r₁ : Rdg (chi k) φ F₁ g₁ h) (r₂ : Rdg (chi k) φ F₂ g₂ h)
    (H : Gm G R) (hF : ∀ z ∈ halfDisk R, F₁ z = F₂ (G z)) (hϑ : DifferentiableOn ℂ ϑ (ball 0 R))
    (hϑe : ∀ z ∈ ball (0 : ℂ) R, Complex.exp (ϑ z) = deriv G z) :
    ∃ n : ℤ, restrictField (hCap R) g₁ = coordField (hCap R) G (fun z => (ϑ z).im + n * fullTurn) (chi k) g₂ := by
  obtain ⟨A₁, hA₁, e₁⟩ := r₁.ex
  obtain ⟨A₂, hA₂, e₂⟩ := r₂.ex
  have ho : IsOpen (halfDisk R) := N26_2.isOpen_halfDisk R
  have hb : halfDisk R ⊆ ball (0 : ℂ) R := fun z hz => hz.2
  have hH : halfDisk R ⊆ IGBlueprint.H := fun z hz => hz.1
  have hGd := H.diff.mono hb
  have hdT : ∀ z ∈ halfDisk R, deriv F₁ z = deriv F₂ (G z) * deriv G z := fun z hz => by
    have h1 : F₁ =ᶠ[𝓝 z] F₂ ∘ G := by filter_upwards [ho.mem_nhds hz] with v hv using hF v hv
    rw [h1.deriv_eq]
    exact deriv_comp z (r₂.hol.differentiableAt (N29_7Fin.H_open.mem_nhds (H.up hz))) (hGd.differentiableAt (ho.mem_nhds hz))
  have hD : ContinuousOn (fun z => A₁ z - ((ϑ z).im + A₂ (G z))) (halfDisk R) :=
    (hA₁.1.mono hH).sub ((Complex.continuous_im.comp_continuousOn (hϑ.continuousOn.mono hb)).add (hA₂.1.comp hGd.continuousOn H.up))
  have hDi : ∀ z ∈ halfDisk R, ∃ j : ℤ, A₁ z - ((ϑ z).im + A₂ (G z)) = j * fullTurn := fun z hz => by
    refine N27_3Fin.argOf_diff (hA₁.2 z (hH hz)) ?_
    rw [hdT z hz, ← hϑe z (hb hz), add_comm]
    exact N27_3Fin.argOf_mul (hA₂.2 _ (H.up hz)) (N49_1Fin.argOf_exp _)
  have hz₀ : ((R / 2 : ℝ) : ℂ) * Complex.I ∈ halfDisk R := ⟨by show 0 < (((R / 2 : ℝ) : ℂ) * Complex.I).im; simp [H.pos], by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos H.pos)]; linarith [H.pos]⟩
  obtain ⟨n, hn⟩ := hDi _ hz₀
  refine ⟨n, ?_⟩
  have hc : ∀ z ∈ halfDisk R, A₁ z = (ϑ z).im + A₂ (G z) + n * fullTurn := fun z hz => by
    have h1 := N29_1.connected_turn_constant (N62_8Fin.half_convex R).isPreconnected hD hDi hz hz₀
    rw [hn] at h1; linarith
  have hw := cap_win R
  have hp : points (hCap R) = halfDisk R := cap_pts R
  rw [e₁, e₂]
  unfold coordField
  rw [N21_2.restrictField_pullAdd hw r₁.hol r₁.inj r₁.maps (c_mul hA₁.1 _),
    N4_6FieldCompose.pullAdd_comp (U := U) (V := hWin) (W := hCap R) r₂.hol r₂.inj r₂.maps (c_mul hA₂.1 _) (by rw [hp]; exact hGd)
      (by rw [hp]; exact H.inj.mono hb) (by rw [hp]; exact H.up)
      (by rw [hp]; exact ((Complex.continuous_im.comp_continuousOn (hϑ.continuousOn.mono hb)).add continuousOn_const).const_mul _)]
  exact N14_1.pullAdd_congrOn (fun z hz => hF z (hp ▸ hz)) (fun z hz => by rw [hc z (hp ▸ hz)]; ring) _

/-- The reading next to the root. -/
theorem root_read {s : Side} {q : ℝ} {w : Word} {g : HField} (hr : Reads k w g) (hq : w.cum s 0 = q) :
    ∃ ε > 0, boundaryValue g {y | s.sign * y ∈ Ioo 0 ε} (s.sign * lam k * (1 + q)) := by
  obtain ⟨ε₁, hε₁, hcum⟩ := (mem_nhdsGT_iff_exists_Ioo_subset.1 (N14_1.eventually_cum_zero w s))
  replace hε₁ : 0 < ε₁ := hε₁
  have hsq : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
  refine ⟨ε₁, hε₁, hr _ _ _ ⟨isOpen_Ioo.preimage (by fun_prop), ⟨⟨s.sign * (ε₁ / 2), ?_⟩, ?_⟩, fun y hy => hy.1, fun y hy => ?_⟩⟩
  · show s.sign * (s.sign * (ε₁ / 2)) ∈ Ioo 0 ε₁
    rw [← mul_assoc, hsq, one_mul]; exact ⟨half_pos hε₁, half_lt_self hε₁⟩
  · exact ((convex_Ioo 0 ε₁).is_linear_preimage (IsLinearMap.isLinearMap_smul s.sign)).isPreconnected
  · have h1 : |y| = s.sign * y := by
      have h2 : 0 < s.sign * y := hy.1
      cases s <;> simp only [Side.sign, one_mul, neg_mul, neg_pos] at h2 ⊢
      · exact abs_of_neg h2
      · exact abs_of_pos h2
    rw [h1, ← hq]; exact hcum hy

/-- **No turn**, when both fields have the same value on one side of the root. -/
theorem turn_free (hk : flowing k) {s : Side} {β₀ : ℝ} {g₁ g₂ : HField} {n : ℤ} (hr₁ : ∃ ε > 0, boundaryValue g₁ {y | s.sign * y ∈ Ioo 0 ε} β₀)
    (hr₂ : ∃ ε > 0, boundaryValue g₂ {y | s.sign * y ∈ Ioo 0 ε} β₀) (H : Gm G R) (hϑ : DifferentiableOn ℂ ϑ (ball 0 R)) (hϑr : ∀ x : ℝ, |x| < R → (ϑ x).im = 0)
    (hf : restrictField (hCap R) g₁ = coordField (hCap R) G (fun z => (ϑ z).im + n * fullTurn) (chi k) g₂) : n = 0 := by
  have hz : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
  have hbx : ∀ {r : ℝ} (x : ℝ), (x : ℂ) ∈ ball (0 : ℂ) r ↔ |x| < r := fun x => by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  have hsq : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
  obtain ⟨ε₂, hε₂, hb₂⟩ := hr₂
  obtain ⟨ε₁, hε₁, hb₁⟩ := hr₁
  have h0R : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self H.pos
  obtain ⟨δ, hδ, hδ2, hre⟩ : ∃ δ > 0, δ ≤ R ∧ ∀ z ∈ ball (0 : ℂ) δ, 0 < (deriv G z).re := by
    have h1 : ContinuousAt (fun z => (deriv G z).re) 0 := Complex.continuous_re.continuousAt.comp
      ((H.diff.deriv isOpen_ball).continuousOn.continuousAt (isOpen_ball.mem_nhds h0R))
    have h2 : 0 < (deriv G 0).re := by have := (H.real 0 (by simpa using H.pos)).2.2; rwa [hz] at this
    obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h1.eventually (lt_mem_nhds h2))
    exact ⟨min δ R, lt_min hδ H.pos, min_le_right _ _, fun z hz => h3 z (ball_subset_ball (min_le_left _ _) hz)⟩
  have hsub := ball_subset_ball (x := (0 : ℂ)) hδ2
  obtain ⟨Ψ, r, ρ, hr, hrδ, hg⟩ := N59_2Fin.exists_germ (G := G) (p := 0) hδ
    ⟨by rw [hz]; exact H.diff.mono hsub, fun x hx => (H.real x (((hbx x).1 (by rwa [hz] at hx)).trans_le hδ2)).1⟩
    (by rw [hz]; exact fun z h => H.low z (hsub h)) (by rwa [hz])
  have hG0' : (G ((0 : ℝ) : ℂ)).re = 0 := by rw [hz, H.zero]; rfl
  rw [hG0'] at hg
  have hρ : 0 < ρ := by
    have := hg.maps (mem_ball_self (x := ((0 : ℝ) : ℂ)) hr)
    exact dist_nonneg.trans_lt (mem_ball.1 this)
  set ε' := min (min ε₂ (ρ / 2)) 1 with hε'
  have hε'0 : 0 < ε' := lt_min (lt_min hε₂ (half_pos hρ)) one_pos
  have hε'ρ : ε' < ρ := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hρ)
  obtain ⟨ε, hε, hεr, hεε, hm⟩ : ∃ ε > 0, ε ≤ r ∧ ε ≤ ε₁ ∧ MapsTo G (ball 0 ε) (ball 0 ε') := by
    have h1 := (H.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds h0R)).tendsto
    rw [H.zero] at h1
    obtain ⟨e, he, h2⟩ := Metric.eventually_nhds_iff_ball.1 (h1.eventually (ball_mem_nhds 0 hε'0))
    exact ⟨min e (min r ε₁), lt_min he (lt_min hr hε₁), (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
      fun z hz => h2 z (ball_subset_ball (min_le_left _ _) hz)⟩
  have hε2 : ε ≤ R := hεr.trans (hrδ.trans hδ2)
  have hcp : ∀ e : ℝ, points (hCap e) = ball ((0 : ℝ) : ℂ) e ∩ IGBlueprint.H := fun e => by
    rw [cap_pts, halfDisk, inter_comm, Complex.ofReal_zero]
  have hc2 : hCap ε ≤ hCap R := fun z h => by
    have h1 : z ∈ points (hCap ε) := h
    show z ∈ points (hCap R)
    rw [cap_pts] at h1 ⊢; exact ⟨h1.1, ball_subset_ball hε2 h1.2⟩
  set A : ℂ → ℝ := fun z => (ϑ z).im + n * fullTurn with hA
  have hAc : ContinuousOn A (ball 0 R) :=
    (Complex.continuous_im.comp_continuousOn hϑ.continuousOn).add continuousOn_const
  have hsr : ball (0 : ℂ) r ⊆ ball 0 R := ball_subset_ball (hrδ.trans hδ2)
  have hside : ∀ {e : ℝ}, ∀ y ∈ {y : ℝ | s.sign * (y - 0) ∈ Ioo 0 e}, y ∈ Ioo (0 - e) (0 + e) := fun y hy => by
    have h1 : s.sign * (y - 0) ∈ Ioo 0 _ := hy
    cases s <;> simp only [Side.sign] at h1 <;> constructor <;> linarith [h1.1, h1.2]
  have k2 := N59_2Fin.bv_transport hg hεr hε'ρ (by rwa [hz]) (hcp ε) (hcp ε')
    (β := fun z => -chi k * A z) (β₀ := -chi k * (n * fullTurn))
    (by rw [hz]; exact (hAc.mono hsr).const_mul _)
    (fun x hx => by
      rw [hz] at hx
      simp only [hA, hϑr x ((hbx x).1 (hsr hx)), zero_add]) (s := s)
    (bv_restrict (cap_win ε') (hcp ε') hb₂ (fun y hy => by
      have h1 : s.sign * (y - 0) ∈ Ioo 0 ε' := hy
      rw [sub_zero] at h1
      exact ⟨h1.1, h1.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩) hside)
  have hsε : halfDisk ε ⊆ ball (0 : ℂ) R := fun z h => ball_subset_ball hε2 h.2
  have e1 : pullAdd (hCap ε) G (fun z => -chi k * A z) (restrictField (hCap ε') g₂) = restrictField (hCap ε) g₁ := by
    have h1 := N14_1.coordField_restrict_ambient (V := hCap ε) (M := hCap ε') (cap_win ε') (f := G) (a := A) (chi k)
      (by rw [cap_pts]; exact H.diff.mono hsε) (by rw [cap_pts]; exact H.inj.mono hsε)
      (by rw [cap_pts, cap_pts]; exact fun z h => ⟨H.up ⟨h.1, ball_subset_ball hε2 h.2⟩, hm h.2⟩)
      (by rw [cap_pts]; exact hAc.mono hsε) g₂
    refine Eq.trans h1 ?_
    rw [← N21_2.restrictField_trans hc2 (cap_win R), hf]
    exact (N21_2.restrictField_pullAdd hc2 (by rw [cap_pts]; exact H.diff.mono fun z h => h.2)
      (by rw [cap_pts]; exact H.inj.mono fun z h => h.2)
      (by rw [cap_pts]; exact fun z h => by exact H.up h)
      (by rw [cap_pts]; exact (hAc.mono fun z h => h.2).const_mul _) g₂).symm
  rw [e1] at k2
  have k1 := bv_restrict (cap_win ε) (hcp ε) hb₁ (I := {y | s.sign * (y - 0) ∈ Ioo 0 ε}) (fun y hy => by
    have h1 : s.sign * (y - 0) ∈ Ioo 0 ε := hy
    rw [sub_zero] at h1; exact ⟨h1.1, h1.2.trans_le hεε⟩) hside
  have h1 := N59_2Fin.boundaryValue_unique (isOpen_Ioo.preimage (by fun_prop))
    ⟨s.sign * (ε / 2), by show s.sign * (s.sign * (ε / 2) - 0) ∈ Ioo 0 ε; rw [sub_zero, ← mul_assoc, hsq, one_mul]; exact ⟨half_pos hε, half_lt_self hε⟩⟩ k1 k2
  have h2 : chi k * (n * fullTurn) = 0 := by linarith
  have h3 : (n : ℝ) = 0 := by
    have h4 : 0 < fullTurn := by unfold fullTurn; positivity
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h (N62_8Fin.chi_pos hk).ne'
    · exact (mul_eq_zero.1 h).resolve_right h4.ne'
  exact_mod_cast h3

/-- **No turn at the root.** -/
theorem turn_zero (hk : flowing k) {s : Side} {q : ℝ} {g₁ g₂ : HField} {w₁ w₂ : Word} {n : ℤ} (hr₁ : Reads k w₁ g₁) (hr₂ : Reads k w₂ g₂)
    (hq₁ : w₁.cum s 0 = q) (hq₂ : w₂.cum s 0 = q) (H : Gm G R) (hϑ : DifferentiableOn ℂ ϑ (ball 0 R)) (hϑr : ∀ x : ℝ, |x| < R → (ϑ x).im = 0)
    (hf : restrictField (hCap R) g₁ = coordField (hCap R) G (fun z => (ϑ z).im + n * fullTurn) (chi k) g₂) : n = 0 :=
  turn_free hk (root_read hr₁ hq₁) (root_read hr₂ hq₂) H hϑ hϑr hf

theorem clear_marks (w : Word) : ∃ ε > 0, ∀ s, ∀ y ∈ w.sites s, |y| < ε → y = 0 := by
  have h1 : (w.marks \ {0}).Finite := (N4_1.marks_finite w).subset sdiff_subset
  obtain ⟨ε, hε, h2⟩ := Metric.isOpen_iff.1 h1.isClosed.isOpen_compl (0 : ℝ) (by simp)
  refine ⟨ε, hε, fun s y hy hlt => by_contra fun h0 => ?_⟩
  exact h2 (show y ∈ ball (0 : ℝ) ε by rwa [mem_ball_zero_iff, Real.norm_eq_abs]) ⟨N4_6ReceivingPiece.site_mem_marks hy, h0⟩

/-- **Two launches of one field.** -/
theorem two_go (hk : flowing k) {S : Set Sample} (hR : Rigid k S) (hRd : ∀ p ∈ S, Reads k p.1 p.2.2) {U : Window} {φ q : ℝ} {s : Side} {F₁ F₂ : ℂ → ℂ}
    {w₁ w₂ : Word} {c₁ c₂ : Curve} {g₁ g₂ : HField} {h : Fld U} (h₁ : (w₁, (c₁, g₁)) ∈ S) (h₂ : (w₂, (c₂, g₂)) ∈ S)
    (a₁ : w₁.cum s 0 = q) (b₁ : w₁.cum s.opp 0 = 0) (a₂ : w₂.cum s 0 = q) (b₂ : w₂.cum s.opp 0 = 0)
    (r₁ : Rdg (chi k) φ F₁ g₁ h) (r₂ : Rdg (chi k) φ F₂ g₂ h) (H : Gm G R) (hF : ∀ z ∈ halfDisk R, F₁ z = F₂ (G z)) :
    ∃ t₁ ∈ Ioo (0 : ℝ) 1, ∃ σ : ℝ → ℝ, σ 0 = 0 ∧ ContinuousOn σ (Icc 0 t₁) ∧ StrictMonoOn σ (Icc 0 t₁) ∧ MapsTo σ (Icc 0 t₁) (Ico 0 1) ∧
      ∀ u ∈ Icc 0 t₁, ∃ z : ℂ, 0 ≤ z.im ∧ ‖z‖ < R ∧ c₁.run u = pt z ∧ c₂.run (σ u) = pt (G z) := by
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
  obtain ⟨n, hn⟩ := fld_germ r₁ r₂ H' (fun z hz => hF z (half_mono (min_le_left _ _) hz)) ϑd ϑe
  have hn0 := turn_zero hk (hRd _ h₁) (hRd _ h₂) a₁ a₂ H' ϑd ϑr hn
  subst hn0
  simp only [Int.cast_zero, zero_mul, add_zero] at hn
  have hop : N62_4.openingWord w₁ = N62_4.openingWord w₂ := by
    unfold N62_4.openingWord
    revert a₁ a₂ b₁ b₂
    cases s <;> intro a₁ b₁ a₂ b₂ <;> simp only [Side.opp] at b₁ b₂ <;> rw [a₁, a₂, b₁, b₂]
  obtain ⟨t₁, ht₁, σ, σ0, σc, σm, σr, σa, -⟩ := hR _ _ _ _ _ _ h₁ h₂ hop G ϑ r hr0 H'.diff H'.inj H'.zero H'.up ϑd ϑe
    (fun x hx => ⟨(H'.real x hx).1, ϑr x hx⟩) (fun s y hy h => m₁ s y hy (h.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
    (fun s y hy u hu e => m₂ s y hy (by
      rw [e]
      refine (Complex.abs_re_le_norm _).trans_lt (m₃ _ ?_)
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hu.trans_le ((min_le_right _ _).trans (min_le_right _ _)))) hn (r / 2) ⟨half_pos hr0, half_lt_self hr0⟩
  exact ⟨t₁, ht₁, σ, σ0, σc, σm, σr, fun u hu => by
    obtain ⟨z, z1, z2, z3⟩ := σa u hu
    exact ⟨z, z1, z2.trans_le (min_le_left _ _), z3⟩⟩

end IGBlueprint.Lib.N63_3Fin
