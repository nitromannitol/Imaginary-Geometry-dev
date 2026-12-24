import IGBlueprint.Lib.N72_6FinCarTrn
import IGBlueprint.Lib.N66_1FinRMix
import IGBlueprint.Lib.N66_1FinRGen
import IGBlueprint.Lib.N66_1FinRInt
import IGBlueprint.Lib.N72_6FinReaDefs

/-!
# Node 72.6, `CarryStep`: the half discs of a cell along the walk

`Hdc`: a half disc along the walk `R` at the time `v`, on the side of the cell, which the chart `f` sends to the half disc of the cell at the real point `y`. `exists_hdc`: it
exists, as small as one likes, when the walk is carried to the bank without extra turn. `Hdc.disc`: it is a half disc off the whole walk.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_6Fin.Car

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N66_1Fin (cp reoff offs Clk Sec tm ray_abs ray_add ray_mem base_cl half_up sec_tm colour cell_chart side_carry chart_small)
open IGBlueprint.Lib.N50_2Fin (Gst wk)
open IGBlueprint.Lib.N57_2Fin (Arc0)

variable {f : SphereMap} {a : ℂ → ℝ} {R : Curve} {Z : BankPair} {X : Curve} {C : Chamber} {d : RoundCell} {s : Side} {α β : ℝ → ℝ → ℝ} {q w K v y ρ : ℝ}
  {κ φ τ : ℝ → ℝ} {Ξ : ℂ → ℂ} {L : ℂ → ℂ → ℝ} {A : ℂ → ℝ} {O' : Set Sph}

/-- The height in the side chart of a cell. -/
theorem cell_height (hK : 4 < K) (hT : PairLift (closure H) (localCoord d.f) d.turn) (Q : Clk Z d s φ) (hS : Sec Z d s α) (hy : y ∈ s.ray) {t : ℝ} (ht : t ∈ Ioo 0 |y|) :
    bankHeight (dual K) (reoff (cp (Z s) α) (offs (dual K) s 0)) s.opp (fun z w => d.turn (y + z) (y + w)) (tm φ s y) 0 t = -s.sign * lam K := by
  have h0 : (0 : ℝ) ∈ Ioo (-|y|) |y| := ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
  have h1 : t ∈ Ioo (-|y|) |y| := ⟨by linarith [ht.1, ht.2], ht.2⟩
  have h2 := Q.tmm hy h0 h1 ht.1
  have hsy := (hT.2 _ (base_cl (x := y) (mem_base h0)) _ (base_cl (x := y) (mem_base h1)) fun e => by
    have := Complex.ofReal_injective (add_left_cancel e); linarith [ht.1]).2
  rw [← colour hK s]
  show s.opp.sign * lam (dual K) + offs (dual K) s 0 + chi (dual K) * (α (min (tm φ s y 0) (tm φ s y t)) (max (tm φ s y 0) (tm φ s y t)) -
    d.turn ((y : ℂ) + (0 : ℝ)) ((y : ℂ) + (t : ℝ)) - s.opp.select 0 π) = _
  have h3 : α (min (tm φ s y 0) (tm φ s y t)) (max (tm φ s y 0) (tm φ s y t)) = d.turn ((y : ℂ) + (0 : ℝ)) ((y : ℂ) + (t : ℝ)) + s.select π 0 := by
    cases s with
    | left =>
      have h4 : tm φ .left y t < tm φ .left y 0 := by simp only [Side.sign] at h2; linarith
      rw [min_eq_right h4.le, max_eq_left h4.le, sec_tm Q hS hy h1 h0 h4, hsy]
    | right =>
      have h4 : tm φ .right y 0 < tm φ .right y t := by simp only [Side.sign] at h2; linarith
      rw [min_eq_left h4.le, max_eq_right h4.le, sec_tm Q hS hy h0 h1 h4]
  rw [h3]; ring

/-- **A half disc along the walk, sent by the chart to the half disc of the cell.** -/
structure Hdc (K : ℝ) (f : SphereMap) (a : ℂ → ℝ) (R : Curve) (d : RoundCell) (s : Side) (β : ℝ → ℝ → ℝ) (q w : ℝ) (κ φ : ℝ → ℝ) (O' : Set Sph) (v y ρ : ℝ)
    (Ξ : ℂ → ℂ) (L : ℂ → ℂ → ℝ) (A : ℂ → ℝ) (τ : ℝ → ℝ) : Prop where
  chart : SideChart (reoff (cp R β) (-s.θ * chi (dual K))) s.opp v ρ Ξ L A τ
  le : ρ ≤ |y|
  up : MapsTo Ξ (halfDisk ρ) H
  img : ∀ z ∈ halfDisk ρ, localCoord f (Ξ z) = localCoord d.f (y + z)
  arg : ∀ z ∈ halfDisk ρ, A z = d.arg (y + z) - a (Ξ z)
  time : ∀ x ∈ Ioo (-ρ) ρ, τ x ∈ Ioo q w ∧ κ (τ x) = tm φ s y x
  height : ∀ t ∈ Ioo 0 ρ, bankHeight (dual K) (reoff (cp R β) (-s.θ * chi (dual K))) s.opp L τ 0 t = -s.sign * lam K
  off : ∀ z ∈ halfDisk ρ, pt (Ξ z) ∈ O'

theorem exists_hdc (hK : 4 < K) (hW : Wd (dual K) (-s.θ * chi (dual K)) f a R (Z s) α β q w κ 0 v)
    (G : Gst Z X C d.f) (hT : PairLift (closure H) (localCoord d.f) d.turn) (Q : Clk Z d s φ) (hS : Sec Z d s α) (hy : y ∈ s.ray) (e : κ v = φ |y|)
    (hO : IsOpen O') (hvO : R.run v ∈ O') (hvp : R.run v ≠ pole) : ∃ ρ Ξ L A τ, Hdc K f a R d s β q w κ φ O' v y ρ Ξ L A τ := by
  obtain ⟨V, ψ, T, b, N, I, hI, hIs, c⟩ := hW
  obtain ⟨S, hm⟩ := cell_chart (a := α) G hT Q hy (offs (dual K) s 0)
  obtain ⟨r₀, hr₀, g, S', hin, hg⟩ := side_carry N.op N.diff N.inj N.pair N.diag c hI e S
  have h0 : (0 : ℝ) ∈ Ioo (-r₀) r₀ := ⟨by linarith [hr₀.1], hr₀.1⟩
  have hb0 : (0 : ℂ) ∈ base r₀ := by simpa using mem_base h0
  have hΞ0 : ψ (localCoord d.f (y + 0)) = value (R.run v) := by
    have := (S'.mem 0 h0).2
    rw [S'.at_] at this
    have h2 : ψ (localCoord d.f (y + ((0 : ℝ) : ℂ))) = value (R.run v) := this
    rwa [Complex.ofReal_zero] at h2
  -- a small half disc goes into `O'`
  have hc : ContinuousWithinAt (fun z : ℂ => pt (ψ (localCoord d.f (y + z)))) (base r₀) 0 :=
    OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt (S'.cont 0 hb0)
  have h1 : ∀ᶠ z in 𝓝[base r₀] (0 : ℂ), pt (ψ (localCoord d.f (y + z))) ∈ O' := by
    refine hc (hO.mem_nhds ?_)
    show pt (ψ (localCoord d.f (y + 0))) ∈ O'
    rw [hΞ0, N57_2Fin.pt_value hvp]; exact hvO
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 h1)
  have hρ : 0 < min r₀ δ := lt_min hr₀.1 hδ
  have hle : min r₀ δ ≤ r₀ := min_le_left _ _
  have hsub : ∀ x ∈ Ioo (-min r₀ δ) (min r₀ δ), x ∈ Ioo (-r₀) r₀ := fun x hx => ⟨by linarith [hx.1], hx.2.trans_le hle⟩
  have hup : ∀ z ∈ halfDisk (min r₀ δ), ψ (localCoord d.f (y + z)) ∈ H ∧ localCoord f (ψ (localCoord d.f (y + z))) = localCoord d.f (y + z) ∧
      b (localCoord d.f (y + z)) = -a (ψ (localCoord d.f (y + z))) := fun z hz =>
    N.up _ (hin (half_base (half_mono hle hz))) (hm (half_mono (hle.trans hr₀.2) hz))
  refine ⟨min r₀ δ, _, _, _, _, chart_small S' hρ hle, hle.trans hr₀.2, fun z hz => (hup z hz).1, fun z hz => (hup z hz).2.1, fun z hz => ?_, fun x hx => ?_, fun t ht => ?_, fun z hz => ?_⟩
  · rw [(hup z hz).2.2]; exact (sub_eq_add_neg _ _).symm
  · obtain ⟨g1, g2⟩ := hg x (hsub x hx); exact ⟨hIs g1, g2⟩
  · have ht0 : (0 : ℝ) ∈ Ioo (-r₀) r₀ := h0
    have ht1 : t ∈ Ioo (-r₀) r₀ := hsub t ⟨by linarith [ht.1, ht.2], ht.2⟩
    have hty : t ∈ Ioo 0 |y| := ⟨ht.1, ht.2.trans_le (hle.trans hr₀.2)⟩
    have k0 := hg 0 ht0
    have k1 := hg t ht1
    have hne : tm φ s y 0 ≠ tm φ s y t := fun h => by
      have := Q.tmm hy (⟨by linarith [hty.1, hty.2], by linarith [hty.1, hty.2]⟩ : (0 : ℝ) ∈ Ioo (-|y|) |y|) (⟨by linarith [hty.1, hty.2], hty.2⟩ : t ∈ Ioo (-|y|) |y|) ht.1
      dsimp only at this; rw [h] at this; exact lt_irrefl _ this
    have k2 := c.height N.pair (σ := s.opp) (L := fun z w => d.turn (y + z) (y + w) + T (localCoord d.f (y + z)) (localCoord d.f (y + w))) (ρ := fun x => g (tm φ s y x))
      (ψ := fun z => localCoord d.f (y + z)) (x := 0) (y := t) k0.1 k1.1 (fun h => hne (by rw [← k0.2, ← k1.2, h]))
      (by rw [k0.2]; exact (S.mem 0 ⟨by linarith [hty.1, hty.2], by linarith [hty.1, hty.2]⟩).2) (by rw [k1.2]; exact (S.mem t ⟨by linarith [hty.1, hty.2], hty.2⟩).2)
      fun h => by
        have := add_left_cancel (G.inj (base_cl (x := y) (mem_base h0)) (base_cl (x := y) (mem_base ht1)) h)
        exact ht.1.ne (Complex.ofReal_injective this)
    rw [sub_zero] at k2
    rw [← cell_height hK hT Q hS hy hty]
    refine k2.symm.trans ?_
    unfold bankHeight
    dsimp only
    rw [k0.2, k1.2, add_sub_cancel_right]; rfl
  · exact h2 z (by rw [mem_ball_zero_iff]; exact (half_base hz).2.trans_le (min_le_right _ _)) (half_base (half_mono hle hz))

/-- **The half disc is off the whole walk**, when `O'` is off the other parts of the walk. -/
theorem Hdc.disc (D : Hdc K f a R d s β q w κ φ O' v y ρ Ξ L A τ) (G : Gst Z X C d.f) (hg : Lift H (localCoord d.f) d.arg) (hd : DifferentiableOn ℂ (localCoord f) H)
    (ha : Lift H (localCoord f) a) (hκ : MapsTo κ (Ioo q w) (Ioo 0 1)) (hrun : ∀ o ∈ Ioo q w, (Z s).run (κ o) = f (R.run o))
    (hO : ∀ o ∈ Icc (0 : ℝ) 1, o ∉ Ioo q w → R.run o ∉ O') : N66_1Fin.Disc (crv R) v Ξ A ρ s τ := by
  have hsh : MapsTo (fun z : ℂ => (y : ℂ) + z) (halfDisk ρ) H := fun z hz => half_up hz
  have hop := half_open ρ
  refine ⟨D.chart.pos, D.chart.cont, D.chart.diff, D.chart.inj.mono half_base, D.up, ⟨?_, fun z hz => ?_⟩, D.chart.time, ?_, D.chart.at_, fun x hx => (D.chart.mem x hx).2,
    fun z hz o ho h => ?_⟩
  · refine ContinuousOn.congr ((hg.1.comp (by fun_prop) hsh).sub (ha.1.comp D.chart.diff.continuousOn D.up)) fun z hz => D.arg z hz
  · rw [D.arg z hz]
    have h1 : deriv (fun z => localCoord d.f (y + z)) z = deriv (localCoord d.f) (y + z) := deriv_comp_const_add (localCoord d.f) (y : ℂ) z
    have h2 := (hd.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (D.up hz))).hasDerivAt.comp z (D.chart.diff.differentiableAt (hop.mem_nhds hz)).hasDerivAt
    have h3 : deriv (localCoord f) (Ξ z) * deriv Ξ z = deriv (localCoord d.f) (y + z) := by
      rw [← h1, ← h2.deriv]
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [hop.mem_nhds hz] with u hu using D.img u hu
    refine argOf_cancel (z := deriv (localCoord f) (Ξ z)) ?_ (ha.2 _ (D.up hz))
    rw [h3]; exact hg.2 _ (hsh hz)
  · have := D.chart.mono
    rwa [show s.opp.opp = s by cases s <;> rfl] at this
  · have h1 : Ξ z ∈ H := D.up hz
    have h' : Ξ z = value (R.run o) := h
    have hp : R.run o ≠ pole := fun e => by
      rw [h', e] at h1; exact absurd (show (0 : ℝ) < (value pole).im from h1) (by simp [value, pole])
    have h2 : pt (Ξ z) = R.run o := by rw [h', N57_2Fin.pt_value hp]
    by_cases hoq : o ∈ Ioo q w
    · refine G.off s (hsh hz) (Ioo_subset_Ico_self (hκ hoq)) ?_
      refine OnePoint.coe_injective ((G.pt_wk s (Ioo_subset_Ico_self (hκ hoq))).trans ?_)
      rw [hrun o hoq, ← h2]
      have h4 := D.img z hz
      have h5 : f (pt (Ξ z)) ≠ pole := fun e => by
        have h6 : localCoord d.f (y + z) ∈ H := G.mapsH (hsh hz)
        rw [← h4, show localCoord f (Ξ z) = value (f (pt (Ξ z))) from rfl, e] at h6
        exact absurd (show (0 : ℝ) < (value pole).im from h6) (by simp [value, pole])
      rw [← h4]; exact (N57_2Fin.pt_value h5).symm
    · exact hO o ho hoq (h2 ▸ D.off z hz)

end IGBlueprint.Lib.N72_6Fin.Car
