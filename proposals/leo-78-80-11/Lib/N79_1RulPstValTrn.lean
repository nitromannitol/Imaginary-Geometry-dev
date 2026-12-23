import IGBlueprint.Lib.N79_1RulPstValPts
import IGBlueprint.Lib.N29_8FinTurn

/-!
# `ValueStep`, part 8: the turn of the path

`pathTurn : PathTurn`. `exists_pathSec`: the argument of the secants, principal from the start on. The formula is `N29_8Fin.sec_tip` at the earlier point,
with the second point let down to the real line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N79_1RulPstVal

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin IGBlueprint.Lib.N29_8Fin IGBlueprint.Lib.N29_7Fin

variable {X : HalfPath}

/-- A continuous argument of a function without zeros on an open convex set. -/
theorem exists_arg_convex {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} (hC : Convex ℝ C) (ho : IsOpen C) (hn : C.Nonempty) {f : E → ℂ}
    (hf : ContinuousOn f C) (h0 : ∀ x ∈ C, f x ≠ 0) : ∃ θ : E → ℝ, ContinuousOn θ C ∧ ∀ x ∈ C, ArgOf (θ x) (f x) := by
  obtain ⟨ℓ, h1, h2⟩ := N29_5Fin.exists_log_convex hC ho hn hf h0
  refine ⟨fun x => (ℓ x).im, Complex.continuous_im.comp_continuousOn h1, fun x hx => ?_⟩
  rw [← h2 x hx]
  refine ⟨Complex.exp_ne_zero _, ?_⟩
  rw [cis, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]

/-- The path with a straight line below the start. -/
def longPath (X : HalfPath) (r : ℝ) : ℂ := X.η r.toNNReal + (min r 0 : ℝ) * Complex.I

theorem longPath_cont (hX : X.valid) : Continuous (longPath X) :=
  (hX.1.comp continuous_real_toNNReal).add ((Complex.continuous_ofReal.comp (continuous_id.min continuous_const)).mul continuous_const)

theorem longPath_nn (s : ℝ≥0) : longPath X s = X.η s := by
  unfold longPath; rw [Real.toNNReal_coe, min_eq_right (NNReal.coe_nonneg s)]; simp

theorem longPath_inj (hX : X.valid) (hi : Function.Injective X.η) : Function.Injective (longPath X) := by
  have neg : ∀ r : ℝ, r < 0 → (longPath X r).im = r := fun r h => by
    unfold longPath; rw [Real.toNNReal_of_nonpos h.le, hX.2.1, min_eq_left h.le]; simp
  have pos : ∀ r : ℝ, 0 ≤ r → longPath X r = X.η r.toNNReal := fun r h => by unfold longPath; rw [min_eq_right h]; simp
  have pim : ∀ r : ℝ, 0 ≤ r → 0 ≤ (longPath X r).im := fun r h => by rw [pos r h]; exact hX.2.2.1 _
  intro r r' h
  rcases lt_or_ge r 0 with a | a <;> rcases lt_or_ge r' 0 with b | b
  · rw [← neg r a, ← neg r' b, h]
  · have h1 := pim r' b
    rw [← h, neg r a] at h1; exact absurd h1 (not_le.2 a)
  · have h1 := pim r a
    rw [h, neg r' b] at h1; exact absurd h1 (not_le.2 b)
  · rw [pos r a, pos r' b] at h
    exact (Real.toNNReal_eq_toNNReal_iff a b).1 (hi h)

theorem eta_ne (hX : X.valid) (hi : Function.Injective X.η) {u : ℝ≥0} (hu : 0 < u) : X.η u ≠ 0 := fun h =>
  hu.ne (hi (hX.2.1.trans h.symm))

/-- **The argument of the secants of the path.** -/
theorem exists_pathSec (hX : X.valid) (hi : Function.Injective X.η) (t : ℝ≥0) : ∃ S, PathSec X t S := by
  set C : Set (ℝ × ℝ) := {q | q.1 < q.2} with hC
  have hCo : IsOpen C := isOpen_lt continuous_fst continuous_snd
  have hCc : Convex ℝ C := by
    intro a ha b hb x y hx hy hxy
    have ha : a.1 < a.2 := ha
    have hb : b.1 < b.2 := hb
    show x * a.1 + y * b.1 < x * a.2 + y * b.2
    rcases hx.eq_or_lt with h | h
    · have : 0 < y := by linarith
      nlinarith
    · nlinarith
  have hL := longPath_cont hX
  obtain ⟨θ, h1, h2⟩ := exists_arg_convex hCc hCo ⟨(0, 1), show (0 : ℝ) < 1 from one_pos⟩ (f := fun q => longPath X q.2 - longPath X q.1)
    ((hL.comp continuous_snd).sub (hL.comp continuous_fst)).continuousOn fun q hq h => (show q.1 < q.2 from hq).ne' (longPath_inj hX hi (sub_eq_zero.1 h))
  obtain ⟨j, hj⟩ := arg_const (S := Ioi (0 : ℝ)) isPreconnected_Ioi (x := fun u => θ (0, u)) (y := fun u => (longPath X u).arg)
    (h1.comp (by fun_prop) fun u hu => hu)
    (contOn_arg.comp hL.continuousOn fun u hu => by
      have hu : (0 : ℝ) < u := hu
      have h3 : longPath X u = X.η u.toNNReal := by rw [← longPath_nn, Real.coe_toNNReal u hu.le]
      rw [h3]
      exact ⟨hX.2.2.1 _, eta_ne hX hi (Real.toNNReal_pos.2 hu)⟩)
    (z := fun u => longPath X u) (fun u hu => by
      have h3 := h2 (0, u) hu
      have h4 : longPath X 0 = 0 := by have := longPath_nn (X := X) 0; rw [NNReal.coe_zero] at this; rw [this, hX.2.1]
      simp only [h4, sub_zero] at h3; exact h3)
    fun u hu => argOf_principal (by
      have hu : (0 : ℝ) < u := hu
      have h3 : longPath X u = X.η u.toNNReal := by rw [← longPath_nn, Real.coe_toNNReal u hu.le]
      rw [h3]; exact eta_ne hX hi (Real.toNNReal_pos.2 hu))
  refine ⟨fun s u => θ (s, u) - j * (2 * π), ?_, fun s u hsu _ => ?_, fun u hu _ => ?_⟩
  · have h3 : ContinuousOn (fun q : ℝ≥0 × ℝ≥0 => θ ((q.1 : ℝ), (q.2 : ℝ))) {q | q.1 < q.2 ∧ q.2 ≤ t} :=
      h1.comp (by fun_prop) fun q hq => NNReal.coe_lt_coe.2 hq.1
    exact h3.sub continuousOn_const
  · have h3 := N27_3Fin.argOf_add_turn (h2 ((s : ℝ), (u : ℝ)) (NNReal.coe_lt_coe.2 hsu)) (-j)
    simp only [longPath_nn] at h3
    convert h3 using 1
    unfold fullTurn; push_cast; ring
  · have h3 := hj u (NNReal.coe_pos.2 hu)
    simp only [longPath_nn] at h3
    show θ (((0 : ℝ≥0) : ℝ), (u : ℝ)) - j * (2 * π) = _
    rw [NNReal.coe_zero, h3]; ring

/-- **Part 8.** -/
theorem pathTurn : PathTurn := by
  intro X t hX hi
  obtain ⟨S, hS⟩ := exists_pathSec hX hi t
  refine ⟨S, hS, fun Λ hΛ y y' s u hsu hut hy hy' => ?_⟩
  have hu0 : 0 < u := lt_of_le_of_lt zero_le hsu
  have hF := Fi_nearId hX t
  have hFc := Fi_conf hX t
  have hst : s ≤ t := hsu.le.trans hut
  have hs0 : (0 : ℝ) ≤ s := s.2
  -- the vertical line above `y'`
  set c : ℝ → ℂ := fun τ => (y' : ℂ) + (max τ 0 : ℝ) * Complex.I with hc
  have hci : ∀ τ, (c τ).im = max τ 0 := fun τ => by simp [hc]
  have hcc : Continuous c := by fun_prop
  have hc0 : c 0 = y' := by simp [hc]
  have hcH : ∀ τ, 0 < τ → c τ ∈ H := fun τ h => by
    show 0 < (c τ).im
    rw [hci]; exact lt_max_of_lt_left h
  have hFcc : Continuous fun τ => Fi X t (c τ) := hF.cont.comp_continuous hcc fun τ => by show 0 ≤ (c τ).im; rw [hci]; exact le_max_right _ _
  have him : ∀ τ, 0 ≤ (Fi X t (c τ)).im := fun τ => by
    rcases lt_or_ge 0 τ with h | h
    · exact le_of_lt (show 0 < (Fi X t (c τ)).im from (hFc.2.mapsTo (hcH τ h)).1)
    · have : c τ = y' := by simp [hc, max_eq_right h]
      rw [this, hy']; exact hX.2.2.1 _
  have track : ∀ r : ℝ, r ∈ Icc (0 : ℝ) s → X.η r.toNNReal ∈ X.track t := fun r hr =>
    ⟨_, ⟨zero_le, (Real.toNNReal_le_iff_le_coe.2 hr.2).trans hst⟩, rfl⟩
  have hav : ∀ r ∈ Icc (0 : ℝ) s, ∀ z ∈ H, Fi X t z ≠ X.η r.toNNReal := fun r hr z hz h => by
    have h1 := hFc.2.mapsTo hz
    rw [h] at h1
    exact h1.2 ⟨h1.1, Or.inl (subset_closure (track r hr))⟩
  have hne : ∀ r ∈ Icc (0 : ℝ) s, ∀ τ, Fi X t (c τ) - X.η r.toNNReal ≠ 0 := fun r hr τ h => by
    rcases lt_or_ge 0 τ with h1 | h1
    · exact hav r hr _ (hcH τ h1) (sub_eq_zero.1 h)
    · have h2 : c τ = y' := by simp [hc, max_eq_right h1]
      rw [h2, hy'] at h
      have h3 := hi (sub_eq_zero.1 h)
      have h4 : u ≤ s := by rw [h3]; exact Real.toNNReal_le_iff_le_coe.2 hr.2
      exact absurd hsu (not_lt.2 h4)
  have hpr : ∀ r : ℝ, ((projIcc (0 : ℝ) s hs0 r : Icc (0 : ℝ) s) : ℝ) ∈ Icc (0 : ℝ) s := fun r => (projIcc _ _ _ r).2
  obtain ⟨θ, h1, h2⟩ := exists_arg_convex (convex_univ (𝕜 := ℝ) (E := ℝ × ℝ)) isOpen_univ ⟨0, mem_univ _⟩
    (f := fun q => Fi X t (c q.2) - X.η ((projIcc (0 : ℝ) s hs0 q.1 : Icc (0 : ℝ) s) : ℝ).toNNReal)
    ((hFcc.comp continuous_snd).sub (hX.1.comp (continuous_real_toNNReal.comp (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst))))).continuousOn
    fun q _ => hne _ (hpr _) _
  have hθc : Continuous θ := continuousOn_univ.1 h1
  have hθ : ∀ r ∈ Icc (0 : ℝ) s, ∀ τ, ArgOf (θ (r, τ)) (Fi X t (c τ) - X.η r.toNNReal) := fun r hr τ => by
    have h3 := h2 (r, τ) (mem_univ _)
    rwa [projIcc_of_mem hs0 hr] at h3
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) s := ⟨le_rfl, hs0⟩
  have ms : (s : ℝ) ∈ Icc (0 : ℝ) s := ⟨hs0, le_rfl⟩
  have e0 : X.η (0 : ℝ).toNNReal = 0 := by rw [Real.toNNReal_zero, hX.2.1]
  -- the side of the start
  obtain ⟨j, hj⟩ := arg_const (S := (univ : Set ℝ)) isPreconnected_univ (x := fun τ => θ (0, τ)) (y := fun τ => (Fi X t (c τ)).arg)
    (hθc.comp (by fun_prop)).continuousOn
    (contOn_arg.comp hFcc.continuousOn fun τ _ => ⟨him τ, by have := hne 0 m0 τ; rwa [e0, sub_zero] at this⟩)
    (z := fun τ => Fi X t (c τ)) (fun τ _ => by have := hθ 0 m0 τ; rwa [e0, sub_zero] at this)
    fun τ _ => argOf_principal (by have := hne 0 m0 τ; rwa [e0, sub_zero] at this)
  -- the side of `y'`
  obtain ⟨i, hi'⟩ := arg_const (S := Icc (0 : ℝ) s) isPreconnected_Icc (x := fun r => θ (r, 0)) (y := fun r => S r.toNNReal u)
    (hθc.comp (by fun_prop)).continuousOn
    (hS.1.comp (f := fun r : ℝ => (r.toNNReal, u)) (by fun_prop) fun r hr => ⟨(Real.toNNReal_le_iff_le_coe.2 hr.2).trans_lt hsu, hut⟩)
    (z := fun r => X.η u - X.η r.toNNReal) (fun r hr => by have := hθ r hr 0; rwa [hc0, hy'] at this)
    fun r hr => hS.2.1 _ _ ((Real.toNNReal_le_iff_le_coe.2 hr.2).trans_lt hsu) hut
  have key : θ (s, 0) - j * (2 * π) = S s u := by
    have a1 := hi' 0 m0
    have a2 := hj 0 (mem_univ _)
    have a3 := hi' s ms
    simp only [Real.toNNReal_zero, Real.toNNReal_coe, hc0, hy'] at a1 a2 a3
    rw [hS.2.2 u hu0 hut] at a1
    linarith
  -- the formula above the real line
  have up : ∀ τ : ℝ, 0 < τ → Λ ((y : ℂ), c τ) = θ (s, τ) - j * (2 * π) - (c τ - y).arg := fun τ hτ => by
    refine sec_tip hF hΛ (η := fun r => X.η r.toNNReal) hs0 (hX.1.comp continuous_real_toNNReal).continuousOn (by simp only [e0]; rfl)
      (fun z hz => (hFc.2.mapsTo hz).1) hav (W := y) (by simp only [Real.toNNReal_coe]; exact hy) (hcH τ hτ) (R := fun r => θ (r, τ) - j * (2 * π))
      ((hθc.comp (by fun_prop)).sub continuous_const).continuousOn (fun r hr => ?_) ?_
    · have h3 := N27_3Fin.argOf_add_turn (hθ r hr τ) (-j)
      convert h3 using 1
      unfold fullTurn; push_cast; ring
    · have a2 := hj τ (mem_univ _)
      simp only [e0, sub_zero] at a2 ⊢
      rw [a2]; ring
  have hyy : y' ≠ y := fun h => by
    rw [h, hy] at hy'; exact hsu.ne (hi hy')
  have hT : Tendsto (fun τ => ((y : ℂ), c τ)) (𝓝[>] (0 : ℝ)) (𝓝[Tq (Fi X t)] ((y : ℂ), (y' : ℂ))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h3 : Tendsto (fun τ => ((y : ℂ), c τ)) (𝓝 (0 : ℝ)) (𝓝 ((y : ℂ), c 0)) := (continuous_const.prodMk hcc).tendsto _
      rw [hc0] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      refine Or.inr ⟨by simp, le_of_lt (hcH τ hτ), fun h3 => ?_⟩
      have h3 : Fi X t y = Fi X t (c τ) := h3
      have h4 := hav s ms _ (hcH τ hτ)
      rw [← h3, Real.toNNReal_coe] at h4
      exact h4 hy
  have l1 : Tendsto (fun τ => Λ ((y : ℂ), c τ)) (𝓝[>] (0 : ℝ)) (𝓝 (Λ ((y : ℂ), (y' : ℂ)))) := by
    refine (hΛ.cont _ (Or.inr ⟨by simp, by simp, ?_⟩)).tendsto.comp hT
    show Fi X t y ≠ Fi X t y'
    rw [hy, hy']; exact fun h => hsu.ne (hi h)
  have l2 : Tendsto (fun τ => θ (s, τ) - j * (2 * π) - (c τ - y).arg) (𝓝[>] (0 : ℝ)) (𝓝 (θ (s, 0) - j * (2 * π) - (c 0 - y).arg)) := by
    have h3 : Continuous fun τ => θ (s, τ) - j * (2 * π) := (hθc.comp (by fun_prop)).sub continuous_const
    have h4 : Continuous fun τ => (c τ - y).arg := contOn_arg.comp_continuous (hcc.sub continuous_const) fun τ => by
      refine ⟨by rw [Complex.sub_im, hci, Complex.ofReal_im, sub_zero]; exact le_max_right _ _, fun h => hyy ?_⟩
      have h5 := congrArg Complex.re h
      simp [hc] at h5
      linarith
    exact ((h3.sub h4).tendsto _).mono_left nhdsWithin_le_nhds
  have l3 := tendsto_nhds_unique (l1.congr' (by filter_upwards [self_mem_nhdsWithin] with τ hτ using up τ hτ)) l2
  rw [l3, key, hc0]

end IGBlueprint.Lib.N79_1RulPstVal
