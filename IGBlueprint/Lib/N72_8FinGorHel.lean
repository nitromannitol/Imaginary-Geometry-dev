import IGBlueprint.Lib.N72_8FinGorHelDefs
import IGBlueprint.Lib.N72_8FinGorHelRed
import IGBlueprint.Lib.N72_8FinGorHelLk
import IGBlueprint.Lib.N72_8FinGorFin

/-!
# Node 72.8: `GoReal'`

`goReal_at`: two simple chords which are `SeenP` at the end of a common start, a real point `z ≠ 0`, go on together. Nothing is asked at other times. `goReal'`: **`GoReal'`**.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N72_5Fin (WalkTests Full)
open IGBlueprint.Lib.N62_4 (DiskRadii diskRadiiNest)

/-- The walks of `hitWalk` stay in the closed half-plane and are simple if they move. -/
theorem mvs_hit {C : Set Sample} {k : ℝ} : Mvs k (hitWalk C k) := by
  intro b u G hG n hn θ hθ
  obtain ⟨A, T, c, hT, -, e, -, hA, -, -, hAs, -⟩ := hG n hn θ hθ
  rw [e]
  refine ⟨?_, fun ⟨v, _, h⟩ => ?_⟩
  · rw [N15_1.trace_part A le_rfl hT.1 hT.2]
    rintro _ ⟨v, hv, rfl⟩; exact hAs ⟨v, ⟨hv.1, hv.2.trans hT.2⟩, rfl⟩
  · refine N43_4Fin.part_simple hA (lt_of_le_of_ne hT.1 fun h0 => h ?_) hT.2
    subst h0
    have h1 : ∀ v ∈ Icc (0 : ℝ) 1, (A.part 0 0).run v = A.run 0 := fun v hv => by
      have h2 : (A.part 0 0).run v ∈ (A.part 0 0).trace := ⟨v, hv, rfl⟩
      rw [N15_1.trace_part A le_rfl le_rfl zero_le_one, Icc_self, image_singleton] at h2
      exact h2
    rw [h1 v ‹_›, h1 0 ⟨le_rfl, zero_le_one⟩]

/-- **Two chords go on together at a real point**, if they are `SeenP` there. -/
theorem goReal_at {p : ConeProfile} (hp : p.good) : ∃ S : WalkTests, Full (dual p.K) S ∧ ∀ (x y : DiskPair) (s : Side) (X Y : Curve),
    X.Simple → halfChord X → Y.Simple → halfChord Y →
    ∀ U : Window, restrictField (U ⊓ dWin) (p.signed x) = restrictField (U ⊓ dWin) (p.signed y) →
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, SeenP p S x s X t → SeenP p S y s Y v → X.part 0 t = Y.part 0 v →
        X.run t ∈ realPt '' {y | y ≠ 0} → coneProjection (X.run t) ∈ onSphere U → Ahead X Y t v := by
  have hk := N47_2Fin.dual_flowing hp.1
  obtain ⟨C, hC, GG, Q, E, hL⟩ := exists_loaded hk.1
  refine ⟨hitWalk C (dual p.K), hitStep p.K hp.1 C hC, ?_⟩
  rintro x y s X Y hX hXh hY hYh U e t ht v hv hXt hYt e1 ⟨z, hz, hzt⟩ hU
  have hz : z ≠ 0 := hz
  have hzt : X.run t = realPt z := hzt.symm
  have hzv : Y.run v = realPt z := (arc_run e1).2 ▸ hzt
  rw [hzt, show realPt z = pt (z : ℂ) from rfl, cone_val (Complex.ofReal_ne_zero.2 hz)] at hU
  obtain ⟨w, hw, e2⟩ := hU
  obtain rfl : w = Complex.exp (coverTurn (z : ℂ)) := OnePoint.coe_injective e2
  obtain ⟨δ, hδ, hi, hb⟩ := exists_ball hz U.isOpen hw
  obtain ⟨σ, hσ⟩ := N9_3Fin.sign_pos_or hz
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
  obtain ⟨A, b, G, φ, a, o, y₀, ρ, ε, κ, L⟩ := look_at hp hX hXh ((seenP_iff hX mvs_hit).1 hXt) hzt σ hσ hδ hi
  obtain ⟨A', b', G', φ', a', o', y₀', ρ', ε', κ', L'⟩ := look_at hp hY hYh ((seenP_iff hY mvs_hit).1 hYt) hzv σ hσ hδ hi
  rw [← hbase] at L'
  exact look_go twinStep hk hL hX hY e1 L L'

/-- **`GoReal'`.** -/
theorem goReal' : GoReal' := by
  intro p hp _
  obtain ⟨S, hS, h⟩ := goReal_at hp
  refine ⟨S, hS, univ, Filter.univ_mem, ?_⟩
  rintro C x - y - s X Y hX hY U e t ht v hv e1 ⟨z, hz, hzt⟩ hU
  exact h x y s X Y hX.simple hX.half hY.simple hY.half U e t ht v hv (hX.real t ht z hzt.symm) (hY.real v hv z ((arc_run e1).2 ▸ hzt.symm)) e1 ⟨z, hz, hzt⟩ hU

end IGBlueprint.Lib.N72_8Fin
