import IGBlueprint.Lib.N72_8FinGmxGo
import IGBlueprint.Lib.N72_8FinGmxLin
import IGBlueprint.Lib.N72_8FinGorHelCor

/-!
# Node 72.8: `GoMixed`

`goMixed`: a left bank at a corner at the critical weight, and a bank with the same past which is seen there, go on together.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (Ahead arc_run exists_loaded)
open IGBlueprint.Lib.N72_7Fin

/-- **`GoMixed`.** -/
theorem goMixed : GoMixed := by
  intro p hp _
  have hk := N47_2Fin.dual_flowing hp.1
  obtain ⟨C, hC, GG, Q, F, hL⟩ := exists_loaded hk.1
  refine ⟨MovedTests (hitWalk C (dual p.K)) (dual p.K), movedTests_full hk (hitStep p.K hp.1 C hC), ?_⟩
  rintro x y s X Y hX hXh hY hYh U e t ht v hv ⟨rfl, -, t₀, Φ, U', a, h, G, hc⟩ hYt e1 ⟨z, hz, hzt⟩ hU
  have hz : z ≠ 0 := hz
  have et : X.run t = realPt t₀ := by
    obtain ⟨l, hl, hd⟩ := hc.down
    have h1 : (X.part l t).finish = realPt t₀ := by
      rw [← hd, N63_6Fin.finish_mapK (hc.cont.mono (by
        rw [N62_7Fin.Slit.line_trace]; rintro _ ⟨y, -, rfl⟩; exact N57_2Fin.clH_half (N47_2FinLaw.cl_iff.2 (by simp)))), line_finish]
      exact hc.at_zero
    rwa [N60_4Fin.part_finish] at h1
  obtain rfl : z = t₀ := real_inj (hzt.trans et)
  have ev : Y.run v = realPt z := (arc_run e1).2 ▸ et
  -- the common plane
  rw [et, show realPt z = pt (z : ℂ) from rfl, cone_val (Complex.ofReal_ne_zero.2 hz)] at hU
  obtain ⟨w', hw', e2⟩ := hU
  obtain rfl : w' = Complex.exp (coverTurn (z : ℂ)) := OnePoint.coe_injective e2
  obtain ⟨δ, hδ, hi, hb⟩ := exists_ball hz U.isOpen hw'
  have hD : ∀ w ∈ H, Complex.exp (coverTurn w) ∈ points dWin := fun w hw => by
    show _ ∈ interior D
    have hD : IsOpen D := isOpen_ball
    rw [hD.interior_eq]
    refine mem_ball_zero_iff.2 ?_
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    unfold coverTurn
    rw [Complex.div_re]
    have h1 : 0 < w.im := hw
    have h2 : 0 < Complex.normSq w := Complex.normSq_pos.2 fun e => by rw [e] at h1; exact lt_irrefl _ h1
    simp only [Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im, neg_zero, zero_mul, zero_div, zero_add]
    rw [neg_one_mul, neg_div]
    exact neg_neg_of_pos (div_pos h1 h2)
  have hbase := base_eq (p := p) (U := U ⊓ dWin) inf_le_right e hi fun w hw => ⟨(hb w hw.2).2, hD w hw.1⟩
  -- the walk of the corner
  obtain ⟨G', R, v₀, w, κ, E⟩ := Gmx.edge_of hc hX ht
  have h0 : z < 0 := E.left hc hX hXh ht et hz
  have hH := E.hit
  -- the walk of the second bank
  have hYt' := (seenP_iff hY mvs_hit).1 (hYt.mono (S' := hitWalk C (dual p.K)) fun _ _ _ hG => hG.1)
  obtain ⟨A', b', G₂, φ', a', o', y', ρ', ε', κ', L'⟩ := look_at hp hY hYh hYt' ev .left (by simp only [Side.sign]; linarith) hδ hi
  rw [← hbase, show Side.left.θ = π / 2 by simp only [Side.θ, Side.sign]; ring] at L'
  have hl' : N59_1Fin.LandsAt A' o' := (L'.lands hY ⟨by linarith [L'.tpos], by linarith [L'.tpos]⟩).2 (by
    rw [L'.mid]; exact Gmx.corner_lands hc hX hXh ht et hY hv e1)
  -- the readings
  have e0 : {x : ℝ | 0 < Side.left.sign * (x - z)} = Iio z := by
    ext x; simp only [Side.sign, mem_ofPred_eq, mem_Iio]; constructor <;> intro h <;> linarith
  have rd : ∀ {P : ℝ → Prop}, N59_1Fin.Near b' (dual p.K) (π / 2) .left y' P → P (-1 + Side.left.sign * (h + π / 2 * chi (dual p.K)) / lam (dual p.K)) := fun hP => by
    have h1 := L'.near hP
    rw [e0] at h1
    obtain ⟨q, h2, h3⟩ := (h1.and (Gmx.corner_height hc)).exists
    rwa [h3] at h2
  rcases hH.go with ⟨n1, y₁, hy₁, g1⟩ | ⟨n1, q, hq, g1, -⟩ <;> rcases L'.hit.go with ⟨m1, y₂, hy₂, f1⟩ | ⟨m1, q', hq', f1, -⟩
  · -- along the line
    obtain ⟨r, hr, e3⟩ := g1 y₁ hy₁ (by simp)
    obtain ⟨r', hr', e4⟩ := f1 y₂ hy₂ (by simp)
    obtain ⟨x₁, h1, h2⟩ := E.along hc hX et (by simp only [Side.sign] at hy₁; linarith) hr e3
    obtain ⟨x₂, h3, h4⟩ := L'.line hY hy₂ hr' e4
    simp only [Side.sign] at h3 h4
    obtain ⟨u, hu, e5⟩ := h2 (max x₁ x₂) ⟨le_max_left _ _, max_lt h1 (by linarith)⟩
    obtain ⟨u', hu', e6⟩ := h4 (max x₁ x₂) (by linarith [max_lt h1 (show x₂ < z by linarith)]) (by linarith [le_max_right x₁ x₂])
    exact ⟨u, hu, u', hu', e5.trans e6.symm⟩
  · exact absurd (Gmx.edge_near n1) (not_le.2 (rd m1))
  · exact absurd (rd m1) (not_le.2 (Gmx.edge_near n1))
  · exact Gmx.mix_go hk.1 hL hc E hX hXh hY ht et h0 e1 hi L' hH hq hq' (g1 (Or.inr E.lineAt)) (f1 (Or.inl hl'))

end IGBlueprint.Lib.N72_8Fin
