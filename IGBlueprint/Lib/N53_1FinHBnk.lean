import IGBlueprint.Lib.N63_3FinBGrm
import IGBlueprint.Lib.N62_8FinDetRdg
import IGBlueprint.Lib.N46_2FinLocE

/-!
# Node 53.1, `HitStep`: bank marks from boundary values

`bank_of_bv`: a boundary value of the slit field is the bank mark. `bv_pull`: a boundary value on the positive half line passes through a real germ.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N46_2Fin (Ready slitField bankSeq bankMark_eq)
open IGBlueprint.Lib.N62_8Fin (cap_pts bv_restrict bv_mono)
open IGBlueprint.Lib.N63_3Fin (Gm cap_win)

/-- The product test of the bank tests. -/
theorem exists_flat {ψ : ℝ → ℝ} (h : N28_2P1.Bump ψ) {I : Set ℝ} (hI : tsupport ψ ⊆ I) : ∃ Φ : PlaneTest, ∃ K : Set ℂ, IsCompact K ∧ K ⊆ H ∧
    Complex.re '' K ⊆ I ∧ tsupport Φ ⊆ K ∧ (∫ w, Φ w) = 1 ∧ ∀ (U : Window) (n : ℕ), bankTest U ψ n = asTest U (thinTest Φ n) := by
  have hz : ∀ z : ℂ, ψ z.re * bumpIn (Ioo (1 / 2) 1) z.im = BankTest.bankFun ψ 0 z := fun z => by
    simp [BankTest.bankFun]
  have hs := N28_2P1.smooth_bankFun h 0
  have hc := N28_2P1.compact_bankFun h 0
  let Φ : PlaneTest := ⟨BankTest.bankFun ψ 0, hs, hc, subset_univ _⟩
  have hΦ : ∀ z, Φ z = ψ z.re * bumpIn (Ioo (1 / 2) 1) z.im := fun z => (hz z).symm
  have ht : ∀ z ∈ tsupport Φ, z.re ∈ tsupport ψ ∧ z.im ∈ Ioo (1 / 2 : ℝ) 1 := fun z h1 => by
    obtain ⟨h2, h3⟩ := BankTest.tsupport_bankFun ψ 0 h1
    refine ⟨h2, ?_⟩
    have := N26_6.bumpIn_spec.2.2.1 h3
    simpa using this
  refine ⟨Φ, tsupport Φ, hc, fun z h1 => ?_, ?_, Subset.rfl, BankTest.integral_bankFun h.one 0, fun U n => ?_⟩
  · show 0 < z.im
    linarith [(ht z h1).2.1]
  · rintro _ ⟨z, h1, rfl⟩; exact hI (ht z h1).1
  · show asTest U _ = asTest U _
    congr 1
    funext z
    show _ = (2 : ℝ) ^ n * Φ _
    rw [hΦ]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.mul_im]
    simp only [mul_zero, mul_one, sub_zero, add_zero, zero_add]
    ring

/-- **A boundary value of the slit field is the bank mark.** -/
theorem bank_of_bv {c : Curve} {x r : ℚ} {p : Seed} {h : PlaneField} {v : ℝ} (hR : Ready c x r)
    (hb : boundaryValue (slitField p c x r h) (Ioo (-(r : ℝ)) r) v) : c.bankMark p h x r = some v := by
  classical
  have hr := hR.pos'
  obtain ⟨hB, hBs⟩ := N28_2P1.bump_Ioo (show -(r : ℝ) / 2 < r / 2 by linarith)
  obtain ⟨Φ, K, h1, h2, h3, h4, h5, h6⟩ := exists_flat hB hBs
  have h7 := (hb K h1 h2 (h3.trans (Ioo_subset_Ioo (by linarith) (by linarith))) (fun _ => Φ) (fun _ => h4) ⟨_, fun _ => le_rfl⟩).2
  have h8 : Tendsto (bankSeq p c x r h) atTop (𝓝 v) := by
    have := h7.add_const v
    simp only [h5, mul_one, sub_add_cancel, zero_add] at this
    exact this.congr fun n => by unfold bankSeq; rw [h6]
  rw [bankMark_eq, ite_eq_left hR, ite_eq_left ⟨v, h8⟩, h8.limUnder_eq]

theorem hdo (r : ℝ) : IsOpen (halfDisk r) := N62_8Fin.half_open r

theorem mem_hdcl {r : ℝ} {z : ℂ} (h : 0 ≤ z.im) (hr : ‖z‖ < r) : z ∈ closure (halfDisk r) := by
  have h1 := isOpen_ball.inter_closure (s := ball (0 : ℂ) r) (t := H) ⟨mem_ball_zero_iff.2 hr, N59_2Fin.mem_closure_uh h⟩
  rwa [inter_comm] at h1

/-- **The reflected map** (as in `Lib/N53_1FinLatGeo`, repeated here to keep the imports small). -/
theorem real_germ {Φ : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hc : ContinuousOn Φ (ball 0 r ∩ {z | 0 ≤ z.im})) (hd : DifferentiableOn ℂ Φ (halfDisk r)) (hi : InjOn Φ (halfDisk r))
    (hu : MapsTo Φ (halfDisk r) H) (hre : ∀ z ∈ ball (0 : ℂ) r, z.im = 0 → (Φ z).im = 0) (h0 : Φ 0 = 0) :
    ∃ G δ, δ ≤ r ∧ Gm G δ ∧ ∀ z ∈ ball (0 : ℂ) δ, 0 ≤ z.im → G z = Φ z := by
  have hz : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
  obtain ⟨G, hGd, hGu, hGl⟩ := N4_1.reflection_conj Φ 0 r hr (by rwa [hz]) (by rw [hz]; exact hd.mono fun z h => ⟨h.2, h.1⟩) (by rwa [hz])
  rw [hz] at hGd hGu hGl
  have hm : ∀ z ∈ ball (0 : ℂ) r, 0 < z.im → z ∈ halfDisk r := fun z h h' => ⟨h', h⟩
  have hGr : ∀ z ∈ ball (0 : ℂ) r, z.im = 0 → (G z).im = 0 := fun z h h' => by rw [hGu z h h'.ge]; exact hre z h h'
  have hup : ∀ z ∈ ball (0 : ℂ) r, 0 < z.im → 0 < (Φ z).im := fun z h h' => hu (hm z h h')
  have hlow : ∀ z ∈ ball (0 : ℂ) r, z.im < 0 → (G z).im < 0 := fun z h h' =>
    N4_1.im_neg_of_lower (x := 0) (δ := r) (by rwa [hz]) (by rwa [hz]) (by rwa [hz]) h'
  have key : ∀ x : ℝ, |x| < r → ∃ d : ℝ, 0 < d ∧ deriv G x = d := fun x hx => by
    have hb : ball (x : ℂ) (r - |x|) ⊆ ball 0 r := fun z h => by
      rw [mem_ball_zero_iff]
      rw [mem_ball, dist_eq_norm] at h
      calc ‖z‖ = ‖(z - x) + x‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - x‖ + ‖(x : ℂ)‖ := norm_add_le _ _
        _ < r := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
    refine N4_6PositiveReal.reflected_deriv_positive (sub_pos.2 hx) (hGd.mono hb) (fun z h => hGr z (hb h)) (fun z h => ?_) fun z h w h' e => ?_
    · show 0 < (G z).im
      rw [hGu z (hb h.1) (le_of_lt h.2)]; exact hup z (hb h.1) h.2
    · rw [hGu z (hb h.1) (le_of_lt h.2), hGu w (hb h'.1) (le_of_lt h'.2)] at e
      exact hi (hm z (hb h.1) h.2) (hm w (hb h'.1) h'.2) e
  have hdc : ContinuousAt (deriv G) 0 := ((hGd.deriv isOpen_ball).continuousOn).continuousAt (ball_mem_nhds _ hr)
  obtain ⟨d, hd0, hdG⟩ := key 0 (by simpa using hr)
  rw [hz] at hdG
  obtain ⟨η, hη, hηd⟩ := Metric.eventually_nhds_iff_ball.1 ((Complex.continuous_re.continuousAt.comp hdc).eventually (Ioi_mem_nhds (by
    show 0 < (deriv G 0).re; rw [hdG]; simpa using hd0)))
  have hs : ball (0 : ℂ) (min r η) ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have hp : 0 < min r η := lt_min hr hη
  obtain ⟨Ψ, r', ρ, hr', hrδ, hg⟩ := N59_2Fin.exists_germ (G := G) (p := 0) hp
    ⟨by rw [hz]; exact hGd.mono hs, fun x h => hGr _ (hs (by rwa [hz] at h)) (by simp)⟩ (by rw [hz]; exact fun z h => hlow z (hs h))
    (by rw [hz]; exact fun z h => hηd z (ball_subset_ball (min_le_right _ _) h))
  have h2 : r' ≤ r := hrδ.trans (min_le_left _ _)
  have h3 := ball_subset_ball (x := (0 : ℂ)) h2
  refine ⟨G, r', h2, ⟨hr', hGd.mono h3, by have := hg.injG; rwa [hz] at this, (hGu 0 (mem_ball_self hr) le_rfl).trans h0, fun z h => ?_, fun x hx => ?_,
    fun z h => hlow z (h3 h)⟩, fun z h => hGu z (h3 h)⟩
  · show 0 < (G z).im
    rw [hGu z (h3 h.2) (le_of_lt h.1)]; exact hup z (h3 h.2) h.1
  · obtain ⟨d, h4, h5⟩ := key x (hx.trans_le h2)
    refine ⟨hGr _ (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hx.trans_le h2) (by simp), ?_⟩
    rw [h5]; simpa using h4

variable {G : ℂ → ℂ} {R : ℝ}

/-- **A boundary value on the positive half line passes through a real germ.** -/
theorem bv_pull {g : HField} {b y₀ : ℝ} (hb : boundaryValue g (Ioi 0) b) (hy : 0 < y₀) (hG : Gm G R) :
    ∃ r₀ > 0, r₀ ≤ R ∧ (∀ z ∈ ball (0 : ℂ) r₀, 0 < (deriv G z).re) ∧
      ∀ r : ℝ, 0 < r → 4 * r ≤ r₀ → ∀ β : ℂ → ℝ, ContinuousOn β (ball 0 r₀) → ∀ β₀ : ℝ, (∀ x : ℝ, |x| < r₀ → β x = β₀) →
        boundaryValue (pullAdd (hCap r) (fun z => (y₀ : ℂ) + G z) β g) (Ioo (-r) r) (b + β₀) := by
  have hz : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
  have hbx : ∀ {r : ℝ} (x : ℝ), (x : ℂ) ∈ ball (0 : ℂ) r ↔ |x| < r := fun x => by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  have h0R : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hG.pos
  obtain ⟨δ, hδ, hδ2, hre⟩ : ∃ δ > 0, δ ≤ R ∧ ∀ z ∈ ball (0 : ℂ) δ, 0 < (deriv G z).re := by
    have h1 : ContinuousAt (fun z => (deriv G z).re) 0 := Complex.continuous_re.continuousAt.comp
      ((hG.diff.deriv isOpen_ball).continuousOn.continuousAt (isOpen_ball.mem_nhds h0R))
    have h2 : 0 < (deriv G 0).re := by have := (hG.real 0 (by simpa using hG.pos)).2.2; rwa [hz] at this
    obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h1.eventually (lt_mem_nhds h2))
    exact ⟨min δ R, lt_min hδ hG.pos, min_le_right _ _, fun z hz => h3 z (ball_subset_ball (min_le_left _ _) hz)⟩
  have hsub := ball_subset_ball (x := (0 : ℂ)) hδ2
  obtain ⟨Ψ, r₁, ρ, hr₁, hr₁δ, hg⟩ := N59_2Fin.exists_germ (G := G) (p := 0) hδ
    ⟨by rw [hz]; exact hG.diff.mono hsub, fun x hx => (hG.real x (((hbx x).1 (by rwa [hz] at hx)).trans_le hδ2)).1⟩
    (by rw [hz]; exact fun z h => hG.low z (hsub h)) (by rwa [hz])
  have hG0' : (G ((0 : ℝ) : ℂ)).re = 0 := by rw [hz, hG.zero]; rfl
  rw [hG0'] at hg
  have hρ : 0 < ρ := by
    have := hg.maps (mem_ball_self (x := ((0 : ℝ) : ℂ)) hr₁)
    exact dist_nonneg.trans_lt (mem_ball.1 this)
  obtain ⟨η, hη, hηr, hm⟩ : ∃ η > 0, η ≤ r₁ ∧ ∀ z ∈ ball (0 : ℂ) η, ‖G z‖ < min (ρ / 8) (y₀ / 8) := by
    have h1 := (hG.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds h0R)).tendsto
    rw [hG.zero] at h1
    obtain ⟨e, he, h2⟩ := Metric.eventually_nhds_iff_ball.1 (h1.eventually (ball_mem_nhds 0 (lt_min (by positivity : 0 < ρ / 8) (by positivity : 0 < y₀ / 8))))
    exact ⟨min e r₁, lt_min he hr₁, min_le_right _ _, fun z hz => by simpa using h2 z (ball_subset_ball (min_le_left _ _) hz)⟩
  have hηδ : ball (0 : ℂ) η ⊆ ball 0 δ := ball_subset_ball (hηr.trans hr₁δ)
  refine ⟨η, hη, hηr.trans (hr₁δ.trans hδ2), fun z h => hre z (hηδ h), fun r hr h4 β hβ β₀ hβ₀ => ?_⟩
  set p : ℝ := -r with hp
  set T : ℂ → ℂ := fun z => (y₀ : ℂ) + G z with hT
  have hpb : ball (p : ℂ) (3 * r) ⊆ ball 0 η := fun z h => by
    rw [mem_ball, dist_eq_norm] at h
    rw [mem_ball_zero_iff]
    calc ‖z‖ = ‖(z - p) + p‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - p‖ + ‖(p : ℂ)‖ := norm_add_le _ _
      _ < η := by rw [Complex.norm_real, Real.norm_eq_abs, hp, abs_neg, abs_of_pos hr]; linarith
  have hpp : (p : ℂ) ∈ ball (0 : ℂ) η := hpb (mem_ball_self (by linarith))
  have hpG : (G p).im = 0 := (hG.real p (((hbx p).1 hpp).trans_le (hηr.trans (hr₁δ.trans hδ2)))).1
  set q : ℝ := y₀ + (G p).re with hq
  have hGp : G p = ((G p).re : ℂ) := Complex.ext (by simp) (by simp [hpG])
  have hTp : T p = q := by simp only [hT, hq]; rw [hGp]; push_cast; simp
  have hGp8 := lt_min_iff.1 (hm _ hpp)
  have hq0 : 0 < q := by
    have := (abs_le.1 (Complex.abs_re_le_norm (G p))).1
    rw [hq]; linarith [hGp8.2]
  have hdist : ∀ z ∈ ball (p : ℂ) (3 * r), ‖T z - q‖ < ρ / 4 := fun z h => by
    rw [← hTp]
    have h1 : T z - T p = G z - G p := by simp only [hT]; ring
    rw [h1]
    calc ‖G z - G p‖ ≤ ‖G z‖ + ‖G p‖ := norm_sub_le _ _
      _ < ρ / 4 := by linarith [(lt_min_iff.1 (hm _ (hpb h))).1, hGp8.1]
  have hwb : ∀ w ∈ ball (q : ℂ) (ρ / 2), w - y₀ ∈ ball ((0 : ℝ) : ℂ) ρ := fun w h => by
    rw [mem_ball, dist_eq_norm] at h
    rw [hz, mem_ball_zero_iff]
    calc ‖w - y₀‖ = ‖(w - q) + G p‖ := by rw [← hTp]; simp only [hT]; congr 1; ring
      _ ≤ ‖w - q‖ + ‖G p‖ := norm_add_le _ _
      _ < ρ := by linarith [hGp8.1]
  have hdT : ∀ z ∈ ball (0 : ℂ) η, deriv T z = deriv G z := fun z _ => by simp only [hT, deriv_const_add]
  have hg' : N59_2Fin.Germ T (fun w => Ψ (w - y₀)) p q (3 * r) (ρ / 2) := by
    refine ⟨⟨(hG.diff.mono ((hpb.trans hηδ).trans hsub)).const_add _, fun x hx => ?_⟩, ⟨?_, fun x hx => ?_⟩, ?_, hTp, fun z h => ?_, fun z h => ?_, fun z h => ?_⟩
    · have := (hG.real x (((hbx x).1 (hpb hx)).trans_le (hηr.trans (hr₁δ.trans hδ2)))).1
      simp only [hT, Complex.add_im, Complex.ofReal_im, zero_add]; exact this
    · exact hg.rhΨ.diff.comp (by fun_prop) hwb
    · have h1 := hg.rhΨ.real (x - y₀) (by have := hwb _ hx; push_cast; exact this)
      push_cast at h1; exact h1
    · intro w h w' h' e
      exact sub_left_injective (hg.injΨ (hwb w h) (hwb w' h') e)
    · rw [hdT z (hpb h)]; exact hre z (hηδ (hpb h))
    · rw [mem_ball, dist_eq_norm]; linarith [hdist z h]
    · show Ψ (y₀ + G z - y₀) = z
      rw [add_sub_cancel_left]
      exact hg.left z (by rw [hz]; exact ball_subset_ball hηr (hpb h))
  set V := win (ball (q : ℂ) (ρ / 3) ∩ H) with hV
  set U := win (ball (p : ℂ) (2 * r) ∩ H) with hU
  have hVp : points V = ball (q : ℂ) (ρ / 3) ∩ H := N59_2Fin.points_half _ _
  have hUp : points U = ball (p : ℂ) (2 * r) ∩ H := N59_2Fin.points_half _ _
  have hVH : V ≤ hWin := fun z h => by
    have h1 : z ∈ points V := h
    rw [hVp] at h1; exact h1.2
  have hmT : MapsTo T (ball (p : ℂ) (2 * r)) (ball (q : ℂ) (ρ / 3)) := fun z h => by
    rw [mem_ball, dist_eq_norm]; linarith [hdist z (ball_subset_ball (by linarith) h)]
  have hs : ∀ y ∈ {y : ℝ | Side.right.sign * (y - q) ∈ Ioo 0 (ρ / 3)}, q < y ∧ y < q + ρ / 3 := fun y h => by
    have h1 : Side.right.sign * (y - q) ∈ Ioo 0 (ρ / 3) := h
    simp only [Side.sign, one_mul] at h1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have k1 := N59_2Fin.bv_transport hg' (ε := 2 * r) (ε' := ρ / 3) (by linarith) (by linarith) hmT hUp hVp (β := β) (β₀ := β₀)
    (hβ.mono hpb) (fun x hx => hβ₀ x ((hbx x).1 (hpb hx))) (s := .right)
    (bv_restrict hVH hVp hb (fun y h => hq0.trans (hs y h).1) fun y h => ⟨by linarith [(hs y h).1], (hs y h).2⟩)
  have hrU : hCap r ≤ U := fun z h => by
    have h1 : z ∈ points (hCap r) := h
    show z ∈ points U
    rw [cap_pts] at h1
    rw [hUp]
    refine ⟨?_, h1.1⟩
    rw [mem_ball, dist_eq_norm]
    calc ‖z - p‖ ≤ ‖z‖ + ‖(p : ℂ)‖ := norm_sub_le _ _
      _ < 2 * r := by rw [Complex.norm_real, Real.norm_eq_abs, hp, abs_neg, abs_of_pos hr]; linarith [mem_ball_zero_iff.1 h1.2]
  have k2 := bv_restrict hrU (q := 0) (ε := r) (I := Ioo (-r) r) (by rw [cap_pts, halfDisk, inter_comm, hz]) k1
    (fun y h => by
      show Side.right.sign * (y - p) ∈ Ioo 0 (2 * r)
      simp only [Side.sign, one_mul]
      exact ⟨by rw [hp]; linarith [h.1], by rw [hp]; linarith [h.2]⟩) (fun y h => by simpa using h)
  have hU3 : points U ⊆ ball (0 : ℂ) η := by
    rw [hUp]; exact fun z h => hpb (ball_subset_ball (by linarith) h.1)
  have hUd : DifferentiableOn ℂ T (points U) := (hG.diff.mono (hU3.trans (hηδ.trans hsub))).const_add _
  have hUi : InjOn T (points U) := fun z h w h' e => hG.inj (hsub (hηδ (hU3 h))) (hsub (hηδ (hU3 h'))) (add_left_cancel e)
  have hUm : MapsTo T (points U) (points V) := fun z h => by
    have h2 := hU3 h
    rw [hUp] at h
    rw [hVp]
    refine ⟨hmT h.1, ?_⟩
    show 0 < (T z).im
    simp only [hT, Complex.add_im, Complex.ofReal_im, zero_add]
    exact hG.up ⟨h.2, hsub (hηδ h2)⟩
  have e1 : pullAdd U T β (restrictField V g) = pullAdd U T β g := by
    have h1 := N14_1.coordField_restrict_ambient hVH (f := T) (a := β) (-1) hUd hUi hUm (hβ.mono hU3) g
    unfold coordField at h1
    simpa using h1
  rw [e1, N21_2.restrictField_pullAdd hrU hUd hUi (hUm.mono_right hVH) (hβ.mono hU3)] at k2
  exact k2

end IGBlueprint.Lib.N53_1Fin
