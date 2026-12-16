import IGBlueprint.Lib.N20_2ColE
import IGBlueprint.Lib.N20_2GapG
import IGBlueprint.Lib.LbMeanD
import IGBlueprint.Lib.ChartFinC

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

/-! # Lemma force above the critical weight (IG.tex 8678-8733)

`force_of_crit_lt`: for `q > 0`, `ρ > -2` and `ρ > crit q = q/2 - 4`, almost surely under the
one-point radial law with the force point opposite to the driver, there is a neighbourhood `N`
of the force point `cis (w + π)` with

* `r.tip t ∉ N` for all large `t`;
* `Disjoint N (range r.tip)` when `ρ ≥ avoid q`;
* `Disjoint N (closure (r.dom t))` for some `t` when `ρ < avoid q`.

Route (as printed): on the gap path, the collar clock bound `inf_t s_t e^{E A_t} > 0` for some
`E < 1` (`LbHyp.ae_collar`, from the supermartingale `e^{-λ E A} s^{-λ}`; this is where
`ρ > crit q` enters), no collision for `ρ ≥ avoid q` (`LbHyp.ae_noCollision`), the first hitting
time of an endpoint is finite for `ρ < avoid q` (`LbHyp.ae_hit`, from the bounded mean delay of
`LevelBounds`), transfer to the radial law (`RadTransfer.ae_radial_of_ae`), validity
(`ChartInst.ae_valid_radial`), and the deterministic collar (`GapData.force_det`). This file
does not import the statement files of section 20. -/

namespace IGBlueprint.Lib.LbHit.LbHyp

open InteractingSLE IGBlueprint.Lib.LbMean

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {κ m e x : ℝ} {X B : ℝ≥0 → Ω → ℝ} {G : Set Ω}

/-- **The gap reaches `0` almost surely** for `ρ < avoid q`. -/
theorem ae_hit (hH : LbHyp 𝓗 P κ m e x X B G) [IsProbabilityMeasure P] {q μ : ℝ} (hq : 0 < q)
    (hm : m = q * μ)
    (he2 : e ^ 2 = q) (hav : 4 * κ < q) (hx : 0 < x) :
    ∀ᵐ ω ∂P, ω ∈ G → ∃ t, X t ω = 0 := by
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = -4 * κ / q := ⟨_, rfl⟩
  have hκ : 0 ≤ κ := hH.hκ
  have hβq : q * β = -4 * κ := by rw [hβdef]; field_simp
  have hβ0 : -1 < β := by
    rw [hβdef, lt_div_iff₀ hq]; linarith
  have hβ1 : β ≤ 1 := by
    by_contra hc; push_neg at hc; nlinarith
  have hl : q * (2 * μ) = 2 * m := by rw [hm]; ring
  have hg0 := g0C_pos hq (2 * μ)
  set bN : ℕ → ℝ := fun N => min x (max 0 (1 / ((N : ℝ) + 1))) with hbN
  have hbN0 : ∀ N, 0 < bN N := fun N => by
    have h1 : 0 < 1 / ((N : ℝ) + 1) := by positivity
    simp only [hbN]
    exact lt_min hx (lt_of_lt_of_le h1 (le_max_right _ _))
  have hside : ∀ N, ∀ y ∈ Icc (0 : ℝ) (2 * π), -1 * (y - bN N) ≤ 0 →
      y ∈ Icc (bN N) (2 * π) := fun N y hy h => ⟨by linarith, hy.2⟩
  have hxs : ∀ N, -1 * (x - bN N) ≤ 0 := fun N => by
    have := min_le_left x (max 0 (1 / ((N : ℝ) + 1)))
    simp only [hbN]
    linarith
  have hint : ∀ N : ℕ, ∫⁻ ω, (sigL X B G (-1) (bN N) N (N : ℝ≥0) ω : ℝ≥0∞) ∂P ≤
      ENNReal.ofReal (oscC (2 * μ) β / g0C q (2 * μ)) := fun N =>
    hH.lintegral_sigL_le he2 (downLy hq hκ hl hβq hβ0 hβ1 (hbN0 N)) hg0 (hside N) (hxs N)
      (Nat.cast_nonneg N) N
  have hbev : ∀ y, -1 * (y - 0) < 0 → ∀ᶠ N in atTop, -1 * (y - bN N) < 0 := by
    intro y hy
    have hyb : 0 < y := by linarith
    filter_upwards [IGBlueprint.Lib.LbFin.eventually_one_div_lt hyb] with N hN
    have : max 0 (1 / ((N : ℝ) + 1)) < y := max_lt hyb hN
    have := lt_of_le_of_lt (min_le_right x _) this
    simp only [hbN]
    linarith
  set F : Ω → ℝ≥0∞ := fun ω => liminf (fun N : ℕ =>
    (sigL X B G (-1) (bN N) N (N : ℝ≥0) ω : ℝ≥0∞)) atTop with hF
  have hFm : Measurable F := Measurable.liminf fun N => hH.measurable_sigL _ _ _ _
  have hFint : ∫⁻ ω, F ω ∂P ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := oscC (2 * μ) β / g0C q (2 * μ))) ?_
    calc ∫⁻ ω, F ω ∂P ≤ liminf (fun N : ℕ => ∫⁻ ω, (sigL X B G (-1) (bN N) N
          (N : ℝ≥0) ω : ℝ≥0∞) ∂P) atTop :=
          lintegral_liminf_le fun N => hH.measurable_sigL _ _ _ _
      _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall hint)
  filter_upwards [ae_lt_top hFm hFint] with ω hω hG
  have hd := hH.delay_le_liminf (Or.inr rfl) bN hbev hG (by linarith)
  have hlt : delay (fun t => X t ω) 0 < ⊤ := lt_of_le_of_lt hd hω
  by_contra hne
  push Not at hne
  have hempty : {t : ℝ≥0∞ | ∃ u, X u ω = 0 ∧ (u : ℝ≥0∞) = t} = ∅ := by
    ext t; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
    rintro ⟨u, hu, -⟩; exact hne u hu
  simp only [delay, hempty, sInf_empty, lt_self_iff_false] at hlt

end IGBlueprint.Lib.LbHit.LbHyp

namespace IGBlueprint.Lib.N20_2

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.LbHit IGBlueprint.Lib.OneRad
  IGBlueprint.Lib.OneLaw IGBlueprint.Lib.LbFin InteractingSLE
open QuantumZipper.RS (CPath)

/-- The collar exponent: `max (q/4 - a) 0 < E < 1` with `a = (ρ + 2)/2`. -/
def Ef (q ρ : ℝ) : ℝ := (1 + max (q / 4 - (ρ + 2) / 2) 0) / 2

theorem Ef_pos (q ρ : ℝ) : 0 < Ef q ρ := by
  unfold Ef; have := le_max_right (q / 4 - (ρ + 2) / 2) 0; linarith

theorem Ef_lt_one {q ρ : ℝ} (hr : crit q < ρ) : Ef q ρ < 1 := by
  unfold Ef crit at *
  have : max (q / 4 - (ρ + 2) / 2) 0 < 1 := max_lt (by linarith) one_pos
  linarith

theorem Ef_gap {q ρ : ℝ} (hq : 0 < q) (hr : crit q < ρ) :
    0 < (ρ + 2) / 2 - (-Real.sqrt q) ^ 2 / 4 + Ef q ρ := by
  rw [neg_sq, Real.sq_sqrt hq.le]
  unfold Ef crit at *
  have h1 := le_max_left (q / 4 - (ρ + 2) / 2) 0
  have : max (q / 4 - (ρ + 2) / 2) 0 < 1 := max_lt (by linarith) one_pos
  linarith

/-- **The gap data hold almost surely under the radial law.** -/
theorem ae_gapData {q ρ μ w : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (hr : crit q < ρ) :
    ∀ᵐ r ∂radial q μ (CircleWord.one w (w + π) ρ), GapData r w (Ef q ρ) ∧
      (avoid q ≤ ρ → ∀ t, r.oneGap t ∈ Ioo 0 (2 * π)) ∧
      (ρ < avoid q → ∃ t, r.oneGap t ∉ Ioo 0 (2 * π)) := by
  have hx : π ∈ Icc 0 (2 * π) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  have hxI : π ∈ Ioo 0 (2 * π) := ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  obtain ⟨P, hP, hB, hP0⟩ := RadTransfer.exists_wiener
  haveI := hP
  have hBm := RadTransfer.measurable_canonBM0
  have hBc := RadTransfer.continuous_canonBM0
  have hB0 := RadTransfer.canonBM0_zero
  refine RadTransfer.ae_radial_of_ae hq hρ hx hB hP0 ?_
  have hH := lbHyp (q := q) (μ := μ) hB hBm hBc hB0 hρ hx
  have hnull := measure_compl_Gd (q := q) (μ := μ) hB hBm hBc hρ hx
  have hae : ∀ᵐ f ∂P, f ∈ Gd q ρ μ π RadTransfer.canonBM0 P := by
    rw [ae_iff]; exact hnull
  have hcol := hH.ae_collar hxI (Ef_pos q ρ) (Ef_gap hq hr)
  have hnc : avoid q ≤ ρ → ∀ᵐ f ∂P, f ∈ Gd q ρ μ π RadTransfer.canonBM0 P →
      ∀ t, Xg q ρ μ π RadTransfer.canonBM0 P t f ∈ Ioo 0 (2 * π) := by
    intro hav
    refine hH.ae_noCollision (by linarith) ?_ hxI
    rw [neg_sq, Real.sq_sqrt hq.le]
    unfold avoid at hav
    linarith
  have hhit : ρ < avoid q → ∀ᵐ f ∂P, f ∈ Gd q ρ μ π RadTransfer.canonBM0 P →
      ∃ t, Xg q ρ μ π RadTransfer.canonBM0 P t f = 0 := by
    intro hav
    refine hH.ae_hit (μ := μ) hq rfl (by rw [neg_sq, Real.sq_sqrt hq.le]) ?_
      Real.pi_pos
    unfold avoid at hav
    linarith
  have hnc' : ∀ᵐ f ∂P, avoid q ≤ ρ → f ∈ Gd q ρ μ π RadTransfer.canonBM0 P →
      ∀ t, Xg q ρ μ π RadTransfer.canonBM0 P t f ∈ Ioo 0 (2 * π) := by
    by_cases h : avoid q ≤ ρ
    · filter_upwards [hnc h] with f hf _ using hf
    · exact Eventually.of_forall fun f h' => absurd h' h
  have hhit' : ∀ᵐ f ∂P, ρ < avoid q → f ∈ Gd q ρ μ π RadTransfer.canonBM0 P →
      ∃ t, Xg q ρ μ π RadTransfer.canonBM0 P t f = 0 := by
    by_cases h : ρ < avoid q
    · filter_upwards [hhit h] with f hf _ using hf
    · exact Eventually.of_forall fun f h' => absurd h' h
  filter_upwards [hae, hcol, hnc', hhit'] with f hf hcf hncf hhf
  have hgg := goodGap_of_mem (P := P) (μ := μ) hBc hρ hf
  have hgap : (radProc q ρ μ w π RadTransfer.canonBM0 f).oneGap =
      fun t => Xg q ρ μ π RadTransfer.canonBM0 P t f := by
    funext t
    rw [radProc_of_mem hf, oneGap_build, Xg_of_mem hf]
  have hcb := continuous_build (w := w) (x := π) hgg.1 hgg.2.2.1
  rw [radProc_of_mem hf] at hgap ⊢
  refine ⟨⟨hcb.1, hcb.2 0, fun t => ?_, fun t => ?_, ?_, ?_⟩, fun hav t => ?_, fun hav => ?_⟩
  · rw [hgap]
    have e : (fun t => Xg q ρ μ π RadTransfer.canonBM0 P t f) = gapPath q ρ μ π
        RadTransfer.canonBM0 f := by funext u; rw [Xg_of_mem hf]
    rw [e]
    simp [build]
  · rw [hgap]; exact hH.hXI f t
  · rw [hgap]
    show Xg q ρ μ π RadTransfer.canonBM0 P 0 f ∈ Ioo 0 (2 * π)
    rw [hH.X_zero hf]; exact hxI
  · obtain ⟨c, hc0, hc⟩ := hcf hf
    refine ⟨c, hc0, fun t ht => ?_⟩
    rw [hgap] at ht ⊢
    exact hc t ht
  · rw [hgap]; exact hncf hav hf t
  · obtain ⟨t, ht⟩ := hhf hav hf
    refine ⟨t, ?_⟩
    rw [hgap]
    show Xg q ρ μ π RadTransfer.canonBM0 P t f ∉ Ioo 0 (2 * π)
    rw [ht]
    exact fun h => lt_irrefl _ h.1

/-- **Lemma force above the critical weight.** -/
theorem force_of_crit_lt {q ρ μ w : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (hr : crit q < ρ) :
    ∀ᵐ r ∂OneRadial q ρ μ w π, ∃ N ∈ 𝓝 (cis (w + π)),
      (∀ᶠ t in atTop, r.tip t ∉ N) ∧
      (avoid q ≤ ρ → Disjoint N (range r.tip)) ∧
      (ρ < avoid q → ∃ t, Disjoint N (closure (r.dom t))) := by
  have hx : π ∈ Icc 0 (2 * π) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  unfold OneRadial
  filter_upwards [ChartInst.ae_valid_radial (μ := μ) (w := w) hq hρ hx,
    ae_gapData (μ := μ) (w := w) hq hρ hr] with r hv ⟨hD, h1, h2⟩
  have hg : ∀ t, diskGenerated r.W t := fun t => hv.2.2 t (by rw [hv.1]; exact ENNReal.coe_lt_top)
  obtain ⟨N, hN, hA, hB⟩ := hD.force_det hg (Ef_pos q ρ) (Ef_lt_one hr)
  refine ⟨N, hN, ?_, fun h => hA (h1 h), fun h => ?_⟩
  · by_cases h : avoid q ≤ ρ
    · refine Eventually.of_forall fun t ht => ?_
      exact Set.disjoint_right.1 (hA (h1 h)) ⟨t, rfl⟩ ht
    · obtain ⟨τ, -, hτ⟩ := hB (h2 (lt_of_not_ge h))
      exact eventually_atTop.2 ⟨τ, hτ⟩
  · obtain ⟨τ, hτ, -⟩ := hB (h2 h)
    exact ⟨τ, hτ⟩

end IGBlueprint.Lib.N20_2
