import IGBlueprint.Lib.N18_1FinType
import IGBlueprint.Lib.N18_1FinAng
import InteractingSLE.Spec.Sec5.MarkovFlow

/-!
# Node 18.1: the late estimate

If the point is on the left of simple approximations, then from a time `q` close to its closing time on
the angle of the flows of all late approximations stays close to `π` and the argument of the derivative
changes little, for ever.
-/

set_option autoImplicit false

noncomputable section

open Complex Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal
open QuantumZipper (H Hbar fwdHull fwdMap fwdMapInv IsForwardSol logDerivFwd)
open QuantumZipper.RS (shiftDrive)
open InteractingSLE InteractingSLE.YuanCharacterisation
open IGBlueprint.Lib.N5_4Fin (Alive)

namespace IGBlueprint.Lib.N18_1Fin

namespace Appr

variable {W : ℝ → ℝ} {η : ℝ → ℂ} {Wn : ℕ → ℝ → ℝ} {ηn : ℕ → ℝ → ℂ} (A : Appr W η Wn ηn)
include A

/-- From an angle bound at all times, seen from a negative reference point, to the bounds on the flow. -/
theorem from_angle (n : ℕ) {q ξ e : ℝ} (hq : 0 ≤ q) (hξ : ξ < 0) {y : ℂ} (hy : y ∈ H \ fwdHull (Wn n) q)
    (he : e ≤ 1)
    (hout : ∀ t, 0 ≤ t → fwdMap (Wn n) q y ∈ H \ fwdHull (shiftDrive (Wn n) q) t)
    (hang : ∀ t, 0 ≤ t → π - e ≤ arg (fwdMap (shiftDrive (Wn n) q) t (fwdMap (Wn n) q y) -
      (fwdMap (shiftDrive (Wn n) q) t ξ).re)) {t : ℝ} (ht : 0 ≤ t) :
    y ∈ H \ fwdHull (Wn n) (q + t) ∧ π - e ≤ arg (fwdMap (Wn n) (q + t) y) ∧
      |(logDerivFwd (Wn n) (q + t) y).im - (logDerivFwd (Wn n) q y).im| ≤ 2 * e := by
  set V := shiftDrive (Wn n) q with hV
  have hVc : Continuous V := A.shift_cont n q
  have hV0 : V 0 = 0 := shiftDrive_zero _ _
  have hyt := (A.map_out n hq ht hy).2 (hout t ht)
  set b := fwdMap (Wn n) q y with hb
  obtain ⟨u, hu⟩ := QuantumZipper.exists_isForwardSol_of_not_mem_fwdHull ht (hout t ht).1 (hout t ht).2
  obtain ⟨v, hv⟩ := A.shift_alive n hq ht hξ.ne
  have hue : ∀ s ∈ Icc (0 : ℝ) t, fwdMap V s b = u s := fun s hs =>
    InteractingSLE.fwdMap_eq_of_isForwardSol hVc hu hs
  have hve : ∀ s ∈ Icc (0 : ℝ) t, fwdMap V s ξ = v s := fun s hs =>
    InteractingSLE.fwdMap_eq_of_isForwardSol hVc hv hs
  have hvim : ∀ s ∈ Icc (0 : ℝ) t, (v s).im = 0 := fun s hs => im_eq_zero_of_isForwardSol_real hVc hv hs
  have hvneg : ∀ s ∈ Icc (0 : ℝ) t, (v s).re < 0 := InteractingSLE.re_neg_of_isForwardSol hVc hV0 hξ hv
  have huH : ∀ s ∈ Icc (0 : ℝ) t, 0 < (u s).im := fun s hs => by
    rw [← hue s hs]; exact QuantumZipper.FwdHolo.mapsTo_fwdMap hVc hs.1 (hout s hs.1)
  have hv' : IsForwardSol V (ξ : ℂ) t (fun s => (((v s).re : ℝ) : ℂ)) := by
    have e : ∀ s ∈ Icc (0 : ℝ) t, v s = (((v s).re : ℝ) : ℂ) := fun s hs =>
      Complex.ext (by simp) (by simp [hvim s hs])
    refine ⟨hv.1.congr fun s hs => (e s hs).symm, fun s hs => ?_⟩
    have h1 := hv.2 s hs
    refine ⟨show (((v s).re : ℝ) : ℂ) ≠ 0 by rw [← e s hs]; exact h1.1, ?_⟩
    show (((v s).re : ℝ) : ℂ) = ξ - V s + ∫ r in (0 : ℝ)..s, 2 / (((v r).re : ℝ) : ℂ)
    rw [← e s hs]
    refine h1.2.trans ?_
    congr 1
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hs.1] at hr
    show 2 / v r = 2 / (((v r).re : ℝ) : ℂ)
    rw [← e r ⟨hr.1, hr.2.trans hs.2⟩]
  have hang' : ∀ s ∈ Icc (0 : ℝ) t, π - e ≤ arg (u s - ((v s).re : ℂ)) := fun s hs => by
    have := hang s hs.1; rwa [hue s hs, hve s hs] at this
  refine ⟨hyt, ?_, ?_⟩
  · rw [A.map_add n hq ht hyt, ← hV, ← hb]
    refine (hang t ht).trans ?_
    have h1 := arg_mono (QuantumZipper.FwdHolo.mapsTo_fwdMap hVc ht (hout t ht)) (x := (fwdMap V t ξ).re) (y := 0) (by
      rw [hve t ⟨ht, le_rfl⟩]; exact (hvneg t ⟨ht, le_rfl⟩).le)
    simpa using h1
  · have h1 := InteractingSLE.Sec5.Markov.logDerivFwd_add (A.hW n) hq ht hyt
    have h2 : logDerivFwd (Wn n) (q + t) y - logDerivFwd (Wn n) q y = -∫ s in (0 : ℝ)..t, 2 / u s ^ 2 := by
      rw [h1, add_sub_cancel_left]
      show -∫ s in (0 : ℝ)..t, 2 / fwdMap V s b ^ 2 = _
      congr 1
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le ht] at hr
      show 2 / fwdMap V r b ^ 2 = 2 / u r ^ 2
      rw [hue r hr]
    rw [← sub_im, h2, neg_im, abs_neg]
    have h3 := lift_le hu hv' huH hvneg le_rfl ht le_rfl (fun s hs => by
      -- an angle larger than a right angle
      by_contra hc
      rw [not_le] at hc
      have h4 : |arg (u s - ((v s).re : ℂ))| ≤ π / 2 :=
        Complex.abs_arg_le_pi_div_two_iff.2 (by simp only [sub_re, ofReal_re]; linarith)
      have h5 := hang' s hs
      have h6 := le_abs_self (arg (u s - ((v s).re : ℂ)))
      linarith [Real.pi_gt_three])
    have h7 := hang' t ⟨ht, le_rfl⟩
    have h8 := arg_le_pi (u 0 - ((v 0).re : ℂ))
    linarith

/-- **The late estimate.** -/
theorem late {T : ℝ} {z : ℂ} (P : Pkt W η T z)
    (hleft : ∀ n, Tendsto (fun t => arg (fwdMap (Wn n) t z)) atTop (𝓝 π)) {ε : ℝ} (hε : 0 < ε) :
    ∃ q₀, 0 ≤ q₀ ∧ q₀ < T ∧ ∀ q, q₀ ≤ q → q < T →
      (∀ᵐ x : ℝ, x ∈ Ioo (lEnd W q) (rEnd W q) → ∀ u, 0 ≤ u → tail W q u ≠ x) →
      ∃ r₀, 0 < r₀ ∧ ∀ᶠ n in atTop, ∀ y, dist y z < r₀ → ∀ t, 0 ≤ t →
        y ∈ H \ fwdHull (Wn n) (q + t) ∧ π - ε ≤ arg (fwdMap (Wn n) (q + t) y) ∧
          |(logDerivFwd (Wn n) (q + t) y).im - (logDerivFwd (Wn n) q y).im| ≤ ε := by
  classical
  have hp := Real.pi_pos
  set e := min ε 1 / 100 with he
  have hm0 : 0 < min ε 1 := lt_min hε one_pos
  have he0 : 0 < e := by positivity
  have hπ4 := Real.pi_lt_four
  have heε : 24 * e * π ≤ min ε 1 := by rw [he]; nlinarith
  obtain ⟨q₀, h0, hT, hgap⟩ := P.gap he0
  refine ⟨q₀, h0, hT, fun q hq hqT hmiss => ?_⟩
  have hq0 : 0 ≤ q := h0.trans hq
  obtain ⟨β, hβ, hβ0, hβz, hβb⟩ := hgap q hq hqT
  set G := chart W η T z q with hG
  have hGo := P.chart_open hq0 hqT
  have hGH := P.chart_sub hq0 hqT
  set w := fwdMap W q z with hw
  have hwG : w ∈ G := P.chart_self hq0 hqT
  -- radii at the missed points of the left half-line
  have hrad : ∀ x : ℝ, ∃ ρ ρ₀ : ℝ, (x < 0 → (∀ u, 0 ≤ u → tail W q u ≠ x) → 0 < ρ) ∧
      (0 < ρ → 0 < ρ₀ ∧ ρ < ρ₀ ∧ x + ρ₀ < 0 ∧
        (∀ᶠ n in atTop, ∀ u, 0 ≤ u → tail (Wn n) q u ∉ closedBall (x : ℂ) ρ₀) ∧
        ∀ ζ ∈ closedBall (x : ℂ) ρ ∩ H, 2 * (1 - hmIoo (x - ρ₀) (x + ρ₀) ζ) ≤ e) := by
    intro x
    by_cases h : x < 0 ∧ ∀ u, 0 ≤ u → tail W q u ≠ x
    · obtain ⟨ρ₁, hρ₁, hcl⟩ := A.clear P.tr P.hW P.hW0 hq0 h.2
      have hρ0 : 0 < min ρ₁ (-x / 2) := lt_min hρ₁ (by linarith [h.1])
      obtain ⟨r, hr, hrρ, hsm⟩ := half_disc_small (x := x) hρ0 he0
      refine ⟨r, min ρ₁ (-x / 2), fun _ _ => hr, fun _ => ⟨hρ0, hrρ, ?_, ?_, hsm⟩⟩
      · have := min_le_right ρ₁ (-x / 2); linarith [h.1]
      · exact hcl.mono fun n hn u hu hm => hn u hu (closedBall_subset_closedBall (min_le_left _ _) hm)
    · exact ⟨0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ h, fun h1 => absurd h1 (lt_irrefl 0)⟩
  choose ρ ρ₀ hρ1 hρ2 using hrad
  set N : Set ℝ := {x | ¬ (x ∈ Ioo (lEnd W q) (rEnd W q) → ∀ u, 0 ≤ u → tail W q u ≠ x)} ∪
    {lEnd W q, rEnd W q} with hN
  have hN0 : volume N = 0 := measure_union_null (ae_iff.1 hmiss) ((Set.toFinite _).measure_zero _)
  have hbd : ∀ p ∈ closure G, p ∉ G → (∀ ε : ℝ, 0 < ε → ∀ᶠ ζ in 𝓝[G] p, 1 - ε ≤ β ζ) ∨
      ∃ x : ℝ, p = x ∧ (x ∈ N ∨ 0 < ρ x) := by
    intro p hp' hpG
    have hgood : bext W q p ∈ η '' Ioc q T → ∀ ε : ℝ, 0 < ε → ∀ᶠ ζ in 𝓝[G] p, 1 - ε ≤ β ζ :=
      fun h ε' hε' => by filter_upwards [hβb p hp' h] with ζ hζ; linarith
    have hpi : 0 ≤ p.im := P.closure_chart hq0 hqT hp'
    rcases hpi.eq_or_lt with h | h
    · have e1 : p = (p.re : ℂ) := Complex.ext (by simp) (by simp [← h])
      rw [e1] at hp' hgood ⊢
      rcases P.chart_bdry_real hq0 hqT hp' with h1 | h1
      · exact Or.inl (hgood h1)
      · refine Or.inr ⟨p.re, rfl, ?_⟩
        by_cases hN' : p.re ∈ N
        · exact Or.inl hN'
        · right
          rw [hN, mem_union, not_or] at hN'
          obtain ⟨h2, h3⟩ := hN'
          simp only [mem_insert_iff, mem_singleton_iff, not_or] at h3
          simp only [mem_ofPred_eq, not_not] at h2
          have h4 := h2 ⟨lt_of_le_of_ne h1.1 (Ne.symm h3.1), lt_of_le_of_ne h1.2 h3.2⟩
          have h5 : p.re ≠ 0 := fun h => by
            refine h4 0 le_rfl ?_
            rw [tail_zero W P.hW, h, ofReal_zero]
          rcases lt_or_gt_of_ne h5 with h6 | h6
          · exact hρ1 _ h6 h4
          · exact (A.no_right P hleft hq0 hqT h6 h4 hp').elim
    · exact Or.inl (hgood (P.chart_bdry_H hq0 hqT hp' hpG h))
  obtain ⟨F, hF, K, hKG, hK, hmax⟩ := max_compact hGo hGH (P.chart_bounded hq0 hqT) hβ hβ0 hN0 hbd hwG he0
  -- the reference point
  obtain ⟨ξ, hξ, hξ0⟩ : ∃ ξ : ℝ, (∀ x ∈ F, x + ρ₀ x ≤ ξ) ∧ ξ < 0 := by
    have h1 : ∀ᶠ ξ in 𝓝[<] (0 : ℝ), ∀ x ∈ F, x + ρ₀ x ≤ ξ := (eventually_all_finset F).2 fun x hx =>
      nhdsWithin_le_nhds ((lt_mem_nhds (hρ2 x (hF x hx).1).2.2.1).mono fun ξ h => h.le)
    exact (h1.and self_mem_nhdsWithin).exists
  obtain ⟨r, hr, hrG⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hGo.mem_nhds hwG)
  have hK'c : IsCompact (K ∪ closedBall w r) := hK.union (isCompact_closedBall _ _)
  have hK'G : K ∪ closedBall w r ⊆ G := union_subset hKG hrG
  have hK'miss : ∀ ζ ∈ K ∪ closedBall w r, ∀ u, 0 ≤ u → tail W q u ≠ ζ := by
    intro ζ hζ u hu he'
    have h1 := ((P.mem_chart hq0 hqT).1 (hK'G hζ)).2
    rw [← he', tail_bext P.tr P.hW P.hW0 hq0 hu] at h1
    exact P.after (add_nonneg hq0 hu) h1
  obtain ⟨r₀, hr₀, hnear⟩ := map_near P.hW hq0 (P.out_hull hq0 hqT P.self) (show 0 < r / 4 by positivity)
  refine ⟨r₀, hr₀, ?_⟩
  filter_upwards [A.avoid P.tr P.hW P.hW0 hq0 hK'c (hK'G.trans hGH) hK'miss, A.close hq0 hr₀,
    (eventually_all_finset F).2 fun x hx => (hρ2 x (hF x hx).1).2.2.2.1] with n hn1 hn2 hn3 y hy
  obtain ⟨hyn, hyd⟩ := hnear (Wn n) (A.hW n) hn2 y hy
  set b := fwdMap (Wn n) q y with hb
  have hVc : Continuous (shiftDrive (Wn n) q) := A.shift_cont n q
  have hout : ∀ t, 0 ≤ t → ∀ ζ ∈ K ∪ closedBall w r, ζ ∈ H \ fwdHull (shiftDrive (Wn n) q) t := fun t ht ζ hζ =>
    A.shift_out n hq0 ht (hGH (hK'G hζ)) fun u hu he' => hn1 u hu (he' ▸ hζ)
  have hbr : b ∈ closedBall w r := by rw [mem_closedBall]; linarith
  have hang : ∀ t, 0 ≤ t → π - 12 * e * π ≤ arg (fwdMap (shiftDrive (Wn n) q) t b -
      (fwdMap (shiftDrive (Wn n) q) t ξ).re) := by
    intro t ht
    set c := (fwdMap (shiftDrive (Wn n) q) t ξ).re with hc
    have hmap : ∀ ζ ∈ K ∪ closedBall w r, fwdMap (shiftDrive (Wn n) q) t ζ - c ∈ H := fun ζ hζ =>
      sub_mem_H (QuantumZipper.FwdHolo.mapsTo_fwdMap hVc ht (hout t ht ζ hζ)) c
    have h1 := hmax (fun ζ => 1 - arg (fwdMap (shiftDrive (Wn n) q) t ζ - c) / π) ?_ ?_ ?_
    · -- Harnack from `w` to the image of `y`
      have h2 := N25_6Fin.harnack_im (G := fun ζ => I - Complex.log (fwdMap (shiftDrive (Wn n) q) t ζ - c) / π)
        (w := b) (r := r / 2) (by positivity) ?_ ?_ (v := w) (by rw [dist_comm]; linarith)
      · have e2 : ∀ ζ, (I - Complex.log (fwdMap (shiftDrive (Wn n) q) t ζ - c) / π).im =
            1 - arg (fwdMap (shiftDrive (Wn n) q) t ζ - c) / π := fun ζ => by
          rw [sub_im, I_im, div_ofReal_im, log_im]
        rw [e2, e2] at h2
        have h3 : 1 - arg (fwdMap (shiftDrive (Wn n) q) t b - c) / π ≤ 12 * e := by
          have h1' : 1 - arg (fwdMap (shiftDrive (Wn n) q) t w - c) / π ≤ β w + 3 * e := h1
          linarith
        have h4 : 1 - 12 * e ≤ arg (fwdMap (shiftDrive (Wn n) q) t b - c) / π := by linarith
        rw [le_div_iff₀ hp] at h4
        linarith
      · have hsub : ball b (r / 2) ⊆ K ∪ closedBall w r := fun ζ hζ => Or.inr (by
          rw [mem_closedBall]; rw [mem_ball] at hζ; have := dist_triangle ζ b w; linarith)
        refine (differentiableOn_const _).sub (DifferentiableOn.div_const (DifferentiableOn.clog ?_ fun ζ hζ => ?_) _)
        · exact ((QuantumZipper.FwdHolo.differentiableOn_fwdMap hVc ht).mono fun ζ hζ =>
            hout t ht ζ (hsub hζ)).sub_const _
        · exact Or.inr (ne_of_gt (hmap ζ (hsub hζ)))
      · intro ζ hζ
        show 0 ≤ (I - Complex.log (fwdMap (shiftDrive (Wn n) q) t ζ - c) / π).im
        rw [sub_im, I_im, div_ofReal_im, log_im, sub_nonneg, div_le_one hp]
        exact arg_le_pi _
    · intro ζ hζ
      have := (InnerProductSpace.harmonicAt_const (1 : ℝ)).sub
        ((flow_harm hVc ht c (hout t ht ζ (Or.inl hζ))).const_smul (c := π⁻¹))
      refine (InnerProductSpace.harmonicAt_congr_nhds (Eventually.of_forall fun v => ?_)).1 this
      simp [div_eq_inv_mul]
    · intro ζ hζ
      have := div_nonneg (arg_mem (hmap ζ (Or.inl hζ))).1.le hp.le
      show 1 - arg (fwdMap (shiftDrive (Wn n) q) t ζ - c) / π ≤ 1
      linarith
    · intro ζ hζ x hx hζx
      obtain ⟨g1, g2, g3, -, g5⟩ := hρ2 x (hF x hx).1
      have hζH : ζ ∈ H := hGH (hKG hζ)
      exact (A.half_left n hq0 ht g1 (hn3 x hx) (hξ x hx) hξ0
        ⟨closedBall_subset_ball g2 hζx, hζH⟩).trans (g5 ζ ⟨hζx, hζH⟩)
  intro t ht
  have hle1 := min_le_left ε 1
  have hle2 := min_le_right ε 1
  obtain ⟨k1, k2, k3⟩ := A.from_angle n (e := 12 * e * π) hq0 hξ0 hyn (by nlinarith)
    (fun t ht => hout t ht b (Or.inr hbr)) hang ht
  have : 0 < 12 * e * π := by positivity
  exact ⟨k1, by linarith, by linarith⟩

end Appr

end IGBlueprint.Lib.N18_1Fin
