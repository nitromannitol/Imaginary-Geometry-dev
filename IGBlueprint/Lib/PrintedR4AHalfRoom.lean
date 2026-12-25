import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N6_3FinNull
import IGBlueprint.Lib.N11_1FinStaSep
import IGBlueprint.Lib.N11_3FinStpB
import IGBlueprint.Lib.N15_3Access
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N62_6FinTwo
import IGBlueprint.Lib.PrintedR4AHalfDefs
import IGBlueprint.Lib.PrintedR4AHalfScales

/-!
# The room at a real point

A line from a real point `x < p` hits the real line at `y > p`, and until then it stays in a ball about `p`. The
part of the half-plane which it cuts off at `p` contains a half disc about `p` and lies in the ball
(`room_ball`). The planar part is `room_sub`, for a closed connected set in the ball which contains `x` and `y`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Classical NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.PrintedIV.HalfDisc

open IGBlueprint.Lib

/-- The point `p` is a limit of points of the half disc. -/
theorem half_near (p : ℝ) {δ : ℝ} (hδ : 0 < δ) : (p : ℂ) ∈ closure (ball (p : ℂ) δ ∩ points hWin) := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  have hs : 0 < min ε δ / 2 := half_pos (lt_min hε hδ)
  have hd : dist ((p : ℂ) + ((min ε δ / 2 : ℝ) : ℂ) * Complex.I) (p : ℂ) = min ε δ / 2 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hs.le]
  have hlt : min ε δ / 2 < min ε δ := half_lt_self (lt_min hε hδ)
  refine ⟨(p : ℂ) + ((min ε δ / 2 : ℝ) : ℂ) * Complex.I, ⟨?_, ?_⟩, ?_⟩
  · rw [mem_ball, hd]
    exact hlt.trans_le (min_le_right _ _)
  · have him : ∀ s : ℝ, ((p : ℂ) + (s : ℂ) * Complex.I).im = s := fun s => by simp
    show 0 < ((p : ℂ) + ((min ε δ / 2 : ℝ) : ℂ) * Complex.I).im
    rw [him]
    exact hs
  · rw [dist_comm, hd]
    exact hlt.trans_le (min_le_left _ _)

/-- **The planar part.** -/
theorem room_sub {J : Set ℂ} (hJ : IsClosed J) (hJc : IsPreconnected J) (hJi : ∀ z ∈ J, 0 ≤ z.im) {x p y ρ : ℝ}
    (hJρ : J ⊆ ball (p : ℂ) ρ) (hx : x < p) (hy : p < y) (hxJ : (x : ℂ) ∈ J) (hyJ : (y : ℂ) ∈ J)
    (hp : (p : ℂ) ∉ J) :
    (∃ δ > 0, ball (p : ℂ) δ ∩ points hWin ⊆ room J p) ∧ room J p ⊆ ball (p : ℂ) ρ := by
  constructor
  · obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hJ.isOpen_compl (p : ℂ) hp
    have hcv : IsPreconnected (ball (p : ℂ) δ ∩ points hWin) :=
      ((convex_ball (p : ℂ) δ).inter (convex_halfSpace_im_gt 0)).isPreconnected
    have hsub : ball (p : ℂ) δ ∩ points hWin ⊆ points hWin \ J := fun w hw => ⟨hw.2, hb hw.1⟩
    exact ⟨δ, hδ, fun w hw => ⟨hsub hw,
      closure_mono (hcv.subset_connectedComponentIn hw hsub) (half_near p hδ)⟩⟩
  · intro w hw
    by_contra hfar
    have hfar' : ρ ≤ dist w (p : ℂ) := not_lt.1 hfar
    have hwC : w ∈ connectedComponentIn (points hWin \ J) w := mem_connectedComponentIn hw.1
    have hCH : connectedComponentIn (points hWin \ J) w ⊆ points hWin \ J := connectedComponentIn_subset _ _
    have hwi : 0 < w.im := hw.1.1
    have hd0 : 0 < dist w (p : ℂ) := dist_pos.2 fun e => by
      rw [e, Complex.ofReal_im] at hwi
      exact lt_irrefl _ hwi
    -- the ray from `w` away from `p`
    obtain ⟨R, hR⟩ : ∃ R : Set ℂ, R = (fun s : ℝ => (p : ℂ) + (s : ℂ) * (w - p)) '' Ici 1 := ⟨_, rfl⟩
    have hRp : IsPreconnected R := by
      rw [hR]
      exact isPreconnected_Ici.image _ (Continuous.continuousOn (by fun_prop))
    have hwR : w ∈ R := by
      rw [hR]
      exact ⟨1, self_mem_Ici, by simp⟩
    have hRd : ∀ s : ℝ, 0 ≤ s → dist ((p : ℂ) + (s : ℂ) * (w - p)) (p : ℂ) = s * dist w (p : ℂ) := fun s hs => by
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs, dist_eq_norm]
    have hRH : ∀ z ∈ R, 0 < z.im ∧ z ∉ J := by
      rw [hR]
      rintro _ ⟨s, hs, rfl⟩
      have hs1 : (1 : ℝ) ≤ s := hs
      constructor
      · have h1 : ((p : ℂ) + (s : ℂ) * (w - p)).im = s * w.im := by simp
        show 0 < ((p : ℂ) + (s : ℂ) * (w - p)).im
        rw [h1]
        exact mul_pos (by linarith) hwi
      · intro h
        have h1 : dist ((p : ℂ) + (s : ℂ) * (w - p)) (p : ℂ) < ρ := hJρ h
        rw [hRd s (by linarith)] at h1
        nlinarith
    have hRpole : pole ∈ closure (pt '' R) := by
      refine N15_3Acc.pole_mem_closure fun M => ?_
      obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1 + (|M| + |p|) / dist w (p : ℂ) := ⟨_, rfl⟩
      have hs1 : 1 ≤ s := by
        rw [hs]
        have : 0 ≤ (|M| + |p|) / dist w (p : ℂ) := by positivity
        linarith
      refine ⟨(p : ℂ) + (s : ℂ) * (w - p), by rw [hR]; exact ⟨s, hs1, rfl⟩, ?_⟩
      have h1 : dist ((p : ℂ) + (s : ℂ) * (w - p)) (p : ℂ) = dist w (p : ℂ) + (|M| + |p|) := by
        rw [hRd s (by linarith), hs, add_mul, one_mul, div_mul_cancel₀ _ hd0.ne']
      have h2 := dist_le_norm_add_norm ((p : ℂ) + (s : ℂ) * (w - p)) (p : ℂ)
      rw [h1, Complex.norm_real, Real.norm_eq_abs] at h2
      linarith [le_abs_self M]
    -- a connected set from `p` to the pole
    have h1 : IsPreconnected (insert (realPt p) (pt '' connectedComponentIn (points hWin \ J) w)) := by
      refine (isPreconnected_connectedComponentIn.image pt OnePoint.continuous_coe.continuousOn).subset_closure
        (subset_insert _ _) (insert_subset ?_ subset_closure)
      exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨(p : ℂ), hw.2, rfl⟩
    have h2 : IsPreconnected (insert pole (pt '' R)) :=
      (hRp.image pt OnePoint.continuous_coe.continuousOn).subset_closure
        (subset_insert _ _) (insert_subset hRpole subset_closure)
    have h3 := IsPreconnected.union (pt w) (Or.inr ⟨w, hwC, rfl⟩) (Or.inr ⟨w, hwR, rfl⟩) h1 h2
    refine N11_1FinSta.sep (Metric.isCompact_of_isClosed_isBounded hJ (isBounded_ball.subset hJρ)) hJc hJi hx hy
      hxJ hyJ h3 ?_ ?_ (Or.inl (Or.inl rfl)) (Or.inr (Or.inl rfl))
    · rintro q ((rfl | ⟨z, hz, rfl⟩) | (rfl | ⟨z, hz, rfl⟩))
      · exact N11_1FinSta.real_mem p
      · exact subset_closure ⟨z, (hCH hz).1, rfl⟩
      · exact N11_1FinSta.pole_mem
      · exact subset_closure ⟨z, (hRH z hz).1, rfl⟩
    · rintro z hz ((h | ⟨v, hv, h⟩) | (h | ⟨v, hv, h⟩))
      · have e : z = (p : ℂ) := OnePoint.coe_injective h
        exact hp (e ▸ hz)
      · have e : v = z := OnePoint.coe_injective h
        exact (hCH hv).2 (by rw [e]; exact hz)
      · exact OnePoint.coe_ne_infty _ h
      · have e : v = z := OnePoint.coe_injective h
        exact (hRH v hv).2 (by rw [e]; exact hz)

/-- **The room at `p`.** The line starts at the real point `x < p` and hits the real line at `y > p` at the time
`t`, and until then it stays in a ball about `p`. The room which it cuts off at `p` contains a half disc about `p`
and lies in the ball. In particular the line does not pass through `p`. -/
theorem room_ball (k c θ' : ℝ) (hk : flowing k) (hv : c + θ' * chi k ∈ Ioo (-lam k) (lam k - π * chi k))
    (x p : ℝ) (hx : x < p) :
    ∀ᵐ g ∂(flat c).law, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ y ρ : ℝ, p < y →
      ((flat c).line k x θ' g).run t = realPt y →
      ((flat c).line k x θ' g).run '' Icc 0 t ⊆ pt '' ball (p : ℂ) ρ →
        (∃ δ > 0, ball (p : ℂ) δ ∩ points hWin ⊆ room (wall k c θ' x t g) p) ∧
          room (wall k c θ' x t g) p ⊆ ball (p : ℂ) ρ := by
  have hl := flat_legal hk hv x
  have hT : ∀ᵐ q ∂paired k ((flat c).word k x θ'), q.1.trace ⊆ closure half := by
    have h := N11_3Fin.ae_trace_half ⟨hk.1, hk.2.le⟩ (N5_2.ready_of_legal hl)
    rw [← N15_6.paired_fst hk.1 hl.1] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  filter_upwards [line_ends hk hv x, N62_6Fin.ae_miss hk (flat_valid c) hl (y := p - x) (sub_pos.2 hx).ne',
    N62_6Fin.line_ae hk (flat_valid c) (Q := fun q => q.1.trace ⊆ closure half) hT]
    with g h0 h1 h2 t ht y ρ hy hrun himg
  have htr : ∀ s ∈ Icc (0 : ℝ) 1, ∃ q ∈ (N62_6Fin.chd (flat c) k x θ' g).trace,
      translate (x : ℂ) q = ((flat c).line k x θ' g).run s := by
    intro s hs
    have h3 : ((flat c).line k x θ' g).trace = translate (x : ℂ) '' (N62_6Fin.chd (flat c) k x θ' g).trace :=
      N6_3Fin.map_trace_of (N5_2.continuous_translate _) _
    have h4 : ((flat c).line k x θ' g).run s ∈ ((flat c).line k x θ' g).trace := ⟨s, hs, rfl⟩
    rw [h3] at h4
    exact h4
  -- every point of the wall, seen from the root of the line
  have hroot : ∀ w ∈ wall k c θ' x t g, ∃ v : ℂ, pt v ∈ (N62_6Fin.chd (flat c) k x θ' g).trace ∧ v + x = w := by
    rintro w ⟨s, hs, he⟩
    obtain ⟨q, hq, hqs⟩ := htr s ⟨hs.1, hs.2.trans ht.2.le⟩
    have h3 := hqs.trans he
    rcases q with _ | v
    · exact (OnePoint.infty_ne_coe _ h3).elim
    · exact ⟨v, hq, OnePoint.coe_injective h3⟩
  have hcont : Continuous ((flat c).line k x θ' g).run := N17_2Window.continuous_run _
  have himg' : pt '' wall k c θ' x t g = ((flat c).line k x θ' g).run '' Icc 0 t := by
    refine Subset.antisymm (by rintro _ ⟨w, hw, rfl⟩; exact hw) fun q hq => ?_
    obtain ⟨w, -, rfl⟩ := himg hq
    exact ⟨w, hq, rfl⟩
  refine room_sub (J := wall k c θ' x t g) ?_ ?_ ?_ ?_ hx hy ?_ ?_ ?_
  · exact (isCompact_Icc.image hcont).isClosed.preimage OnePoint.continuous_coe
  · have h3 : IsPreconnected (pt '' wall k c θ' x t g) := by
      rw [himg']
      exact isPreconnected_Icc.image _ hcont.continuousOn
    exact (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.isPreconnected_image.1 h3
  · intro w hw
    obtain ⟨v, hv1, rfl⟩ := hroot w hw
    have h3 : 0 ≤ v.im := N10_8Fin.mem_closed.1 (h2 hv1)
    rw [Complex.add_im, Complex.ofReal_im, add_zero]
    exact h3
  · intro w hw
    obtain ⟨v, hv1, he⟩ := himg hw
    have e : v = w := OnePoint.coe_injective he
    rw [← e]
    exact hv1
  · exact ⟨0, ⟨le_rfl, ht.1.le⟩, h0.1⟩
  · exact ⟨t, ⟨ht.1.le, le_rfl⟩, hrun⟩
  · intro hw
    obtain ⟨v, hv1, he⟩ := hroot _ hw
    refine h1 ?_
    have e : v = ((p - x : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, ← he, add_sub_cancel_right]
    show pt ((p - x : ℝ) : ℂ) ∈ _
    rw [← e]
    exact hv1

end IGBlueprint.PrintedIV.HalfDisc
