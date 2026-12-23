import IGBlueprint.Lib.N65_1FinStp
import IGBlueprint.Lib.N65_2Fin
import IGBlueprint.Lib.N59_1FinTrk

/-!
# Node 65.1: the strong form from the steps
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_4Fin (zipMap)
open IGBlueprint.Lib.N42_1Fin (Reg StrandOK)
open IGBlueprint.Lib.N47_3Fin (hitTurn)
open IGBlueprint.Lib.N63_6Fin (Sym lft hd)

/-- The two projections of the intrinsic cover to the parent. -/
theorem seen_out {d : Fusion} (h : Good d) {x : Sph} (hx : x ∈ closure half) : coverOut d.u (upp d x) = outChart d (seen d x) := by
  have h1 := N63_6Fin.toRight_cl (Fusion.side d) hx
  show exchange (coverIn d.u (inclusion d ((Fusion.side d).toRight x))) = exchange (Fusion.chart d (coverOut Complex.I ((Fusion.side d).toRight x)))
  rw [h.incl h1, h.over h1]

/-- A small interval around `p₀` is covered by the chart. -/
theorem sym_covers {E θ : ℂ → ℂ} (S : Sym E θ) (p : ℝ) : ∃ r > 0, Ioo (p - r) (p + r) ⊆ (fun s : ℝ => p + (E s).re) '' Ioo (-1) 1 := by
  have hh : (-(1/2):ℝ) ∈ Ioo (-1:ℝ) 1 ∧ (1/2:ℝ) ∈ Ioo (-1:ℝ) 1 ∧ (0:ℝ) ∈ Ioo (-1:ℝ) 1 := by norm_num
  have m1 := S.mono hh.1 hh.2.2 (by norm_num : (-(1/2):ℝ) < 0)
  have m2 := S.mono hh.2.2 hh.2.1 (by norm_num : (0:ℝ) < 1/2)
  simp only [S.zero_re] at m1 m2
  have hc : ContinuousOn (fun u : ℝ => p + (E u).re) (Ioo (-1) 1) := fun u hu =>
    (continuousAt_const.add (Complex.continuous_re.continuousAt.comp ((S.deriv_at (N63_6Fin.real_ball hu)).continuousAt.comp
      Complex.continuous_ofReal.continuousAt))).continuousWithinAt
  refine ⟨min (-(E ((-(1/2):ℝ):ℂ)).re) (E ((1/2:ℝ):ℂ)).re, lt_min (by linarith) m2, fun y hy => ?_⟩
  have k1 := min_le_left (-(E ((-(1/2):ℝ):ℂ)).re) (E ((1/2:ℝ):ℂ)).re
  have k2 := min_le_right (-(E ((-(1/2):ℝ):ℂ)).re) (E ((1/2:ℝ):ℂ)).re
  exact isPreconnected_Ioo.intermediate_value hh.1 hh.2.1 hc ⟨by linarith [hy.1], by linarith [hy.2]⟩

theorem Over.mono {a : Stage} {t : ℝ≥0} {I J : Set ℝ} (h : Over a t J) (hI : I ⊆ J) : Over a t I := ⟨h.inj.mono hI, fun x hx => h.into x (hI hx)⟩

theorem gap_mul (d : Fusion) (e : Side) (w : ℝ) : ∃ n : ℤ, forwardGap d e w = n * (period (dual d.K)/2) := by
  cases e with
  | left => exact ⟨2*(1+⌊w⌋) - 1, by show ((1:ℝ) + ⌊w⌋ - 1/2) * _ = _; push_cast; ring⟩
  | right => exact ⟨2*(1+⌊w⌋), by show ((1:ℝ) + ⌊w⌋ - 0) * _ = _; push_cast; ring⟩

theorem cuts_countable {K : ℝ} {w : Word} {u : ℂ} (h : (radialComparisons K w u).Countable) : (cuts K w u).Countable := by
  have : Countable Side := ⟨⟨fun s => if s = .left then 0 else 1, fun a b h => by cases a <;> cases b <;> simp_all⟩⟩
  refine (h.biUnion (t := fun c _ => range fun p : Side × (ℚ × ℚ × ℚ) => cutT c p.1 p.2) fun c _ => countable_range _).mono ?_
  rintro _ ⟨c, hc, s, m, rfl⟩
  exact mem_iUnion₂.2 ⟨c, hc, (s, m), rfl⟩

theorem cut_valid {c : Candidate} {K : ℝ} {w : Word} (hc : c.valid K w) (s : Side) (m : ℚ × ℚ × ℚ) :
    (cutT c s m).valid ∧ ∃ s' : Side, (cutT c s m).θ = s'.θ ∧ (cutT c s m).atTie = s' := by
  refine ⟨N47_3Fin.hitTurn_valid ?_ _ _, s, rfl, ?_⟩
  · rw [N59_1Fin.outward_eq hc.1 hc.2.1]
    exact (N5_2.continuous_translate _).continuousOn
  · cases s with
    | left => exact ite_eq_right (by show ¬ (-(-1:ℝ) * π / 2 ≤ 0); have := Real.pi_pos; push Not; linarith)
    | right => exact ite_eq_left (by show -(1:ℝ) * π / 2 ≤ 0; have := Real.pi_pos; linarith)

/-- Regular restarts right before each time. -/
theorem Fit.dense {d : Fusion} {c : Candidate} (hF : Fit d c) {t₂ T : ℝ≥0} (h : t₂ < T) (hT : (T : ℝ≥0∞) < (str d c).life) :
    ∃ t', t₂ < t' ∧ t' < T ∧ N43_1Fin.Rst (str d c) (N62_8Fin.later (str d c) (strW d c) t') t' ∧
      N42_1Fin.Reg ((str d c).reword (strW d c) t') (N62_8Fin.later (str d c) (strW d c) t') := by
  obtain ⟨j, h1, h2⟩ := exists_rat_btwn (show (t₂ : ℝ) < T from h)
  have h3 : (0 : ℝ) < j := t₂.2.trans_lt h1
  have h4 : (((j : ℝ).toNNReal : ℝ≥0) : ℝ) = j := Real.coe_toNNReal _ h3.le
  have h5 : (j : ℝ).toNNReal < T := by rw [← NNReal.coe_lt_coe, h4]; exact h2
  refine ⟨(j : ℝ).toNNReal, by rw [← NNReal.coe_lt_coe, h4]; exact h1, h5, hF.rat j (Real.toNNReal_pos.2 h3) ((ENNReal.coe_lt_coe.2 h5).trans hT)⟩

/-- **The strong form from the steps.** -/
theorem strong_of (s0 : FitStep) (s1 : ShoreStep) (s1' : SideStep) (s2 : ArmStep) (s3 : GeoStep) (s4 : GlueStep) (h35 : Open35_3)
    (h47 : N47_2Fin.Statement) (h57 : N57_2Fin.Statement) (h60 : N60_4Fin.Statement) (h63 : N63_7Fin.Goal) (h64 : Open64_4) : Strong := by
  intro K w u hK hw hu
  obtain ⟨hfam, -⟩ := N60_1Fin.family_ae h47 hK hw hu
  have hk : flowing (dual K) := N47_2Fin.dual_flowing hK.1
  obtain ⟨U, hU⟩ := exists_markSet hk
  refine ⟨cuts K w u, cuts_countable hfam.1, ?_, ?_⟩
  · rintro _ ⟨c, hc, s, m, rfl⟩
    exact cut_valid (hfam.2.1 c hc) s m
  filter_upwards [s0 h35 h47 K w u hK hw hu, s1 h35 h47 K w u hK hw hu U hU, s2 h35 h57 h63 h64 K w u hK hw hu U hU, s3 h35 h47 h60 K w u hK hw hu,
    N65_2Fin.good_ae h35 hK hw hu, h60 K w u ∅ hK hw hu countable_empty (fun _ h => absurd h (notMem_empty _))]
    with g f0 f1 f2 f3 ⟨_, _, hgood⟩ ⟨⟨s, I, T, hlap⟩, _⟩
  intro d e t ht hx
  have hG : Good d := hgood hlap.2.1.2.2.1
  obtain ⟨hA, hB⟩ := f2 e
  have hcl : (rootedArm d e).run t ∈ closure half := hA.sub ⟨t, ⟨ht.1.1.1.le, ht.1.1.2.le⟩, rfl⟩
  have hx' : outChart d (seen d ((rootedArm d e).run t)) ∈ range realPt := by
    have h1 := seen_out hG hcl
    rw [← h1]; exact hx
  obtain ⟨hb, hb2, y₀, hy, hacc, hline⟩ := hB t ht hx'
  rw [show seen d ((rootedArm d e).run t) = realPt y₀ from hy] at hx'
  obtain ⟨c, hc, hbef, T, hT, hTl, hTi, hchart⟩ := f3 y₀ hx'
  obtain ⟨n, hn⟩ := gap_mul d e ((rootedArm d e).number t)
  obtain ⟨t₃, ht₃, hsh⟩ := f1 c hc hbef T hT hTl hTi n (by show 0 < (n:ℝ) * (period (dual d.K)/2); rw [← hn]; exact hb)
    (by show (n:ℝ) * (period (dual d.K)/2) < _; rw [← hn]; exact hb2)
  obtain ⟨t₁, ht₁, p₀, ρ₀, e₀, E₀, θ₀, hC, δ, hδ, hcut⟩ := hchart t₃ ht₃
  obtain ⟨ε, hε, hran⟩ := hsh t₁ ht₁ y₀ p₀ ρ₀ e₀ E₀ θ₀ hC hacc
  obtain ⟨α, β, hαβ, hsub, hJ⟩ := hline (min ε (min δ ρ₀)) (lt_min hε (lt_min hδ hC.rho))
  have hP : Ioo α β ⊆ Prior d y₀ δ := fun y hy => ⟨(hsub hy).1, (hsub hy).2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  obtain ⟨ξ, hξ, m, t', ht', hcutm, hzip⟩ := hcut α β hαβ hP
  obtain ⟨ρ, hρ, D, hD, hL, hH⟩ := hJ ξ hξ
  have hF := f0 c hc hbef
  have hR := hran ξ ⟨(hsub hξ.1).1, (hsub hξ.1).2.trans_le (min_le_left _ _)⟩ m t' ht' hcutm hzip ρ hρ (hD.trans_le (min_le_left _ _)) D (by
    have h1 : Line U d (forwardGap d e ((rootedArm d e).number t)) ξ ρ D := hL
    rw [hn] at h1; exact h1)
  obtain ⟨r, hr, hrs⟩ := sym_covers hC.sym p₀
  have hside := s1' _ _ _ T t₁ p₀ r hF.ok.reg (fun t₂ h => hF.dense h ((ENNReal.coe_lt_coe.2 hC.lt).trans hC.life)) hT hC.lt hC.life hTi hC.hit hC.ray hr (hC.traced.mono hrs)
  obtain ⟨v, hv⟩ := s4 d e t c m T t₁ t' y₀ p₀ ρ₀ e₀ ξ E₀ θ₀ (spread ξ ρ D) hK hG hF hA ht hb hb2 hy hx' hC hside ht' hcutm hzip
    ((hsub hξ.1).2.trans_le ((min_le_right _ _).trans (min_le_right _ _))) (by rw [hn]; exact hR) hH
  exact ⟨hb, hb2, c, hc, hbef, _, ⟨c, hc, Fusion.side d, m, rfl⟩, v, hv⟩

end IGBlueprint.Lib.N65_1Fin
