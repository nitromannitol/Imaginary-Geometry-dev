import IGBlueprint.Lib.N72_4FinCst
import IGBlueprint.Lib.N56_1FinRst

/-!
# Node 72.4, `SeenStep`: from the fields up to constants

`SeenW`: the contacts of the walls of a band are seen by gate pairs, with the field up to a constant. This property does not see a turn of the disk.
`seenStep_of`: by the heights of the field in turns the constant is right.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace IGBlueprint.Lib.N72_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit Root hK0)
open IGBlueprint.Lib.N53_3Fin.Rd (RdAt HB HB_pts)
open IGBlueprint.Lib.N27_5Fin (GoodLine)
open IGBlueprint.Lib.N62_8Fin (BankGates)

/-- **The contacts of the walls, with the field up to a constant.** -/
def SeenW (p : ConeProfile) (T : GatePair → Set HField) (u : DiskPair) : Prop :=
  ∀ (Y : Curve) (Z : BankPair) (q : ℝ) (V : Chamber), Root p.K (p.r = p.a₀) u.1 Y Z q V → ∀ (s : Side) (j : ℕ), 1 ≤ j → 0 < gap p s j →
    ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ioo ((j : ℝ) - 1) (j + q), (Z s).run t = realPt x → gap p s j < 2 * lam p.K ∧ ∀ ε > 0, ∃ g G r c φ α m n ρ τ, r < ε ∧
      g.ordered (dual p.K) .right ∧ g.height (dual p.K) = gap p s j ∧ G ∈ T g ∧ GoodLine (g.first (dual p.K) G) g.x ∧
      Match (dual p.K) g G x r (shift (dfl p (u.1.W 0) u.2 s _) c) (Z s) t φ α m n ρ τ

/-- `SeenStep` up to constants. -/
def SeenCStep : Prop := ∀ p, Fit p → ∀ w, ∀ T : GatePair → Set HField, Typical (dual p.K) T → ∀ᵐ u ∂one p w, SeenW p T u

theorem flow_dual {K : ℝ} (h : 4 < K) : flowing (dual K) := by
  unfold dual flowing
  have : 0 < K := by linarith
  exact ⟨by positivity, (div_lt_iff₀ this).2 (by linarith)⟩

theorem lam_dual' {K : ℝ} (hK : 0 < K) : lam (dual K) = lam K + π * chi (dual K) / 2 := by
  have h1 := N17_1Fin.lam_eq hK
  have h2 := N17_1Fin.chi_eq hK
  show InteractingSLE.sleLambda (dual K) = InteractingSLE.sleLambda K + π * QuantumZipper.chiC (dual K) / 2
  rw [h2, h1]; ring

theorem hgt_gap {p : ConeProfile} (hp : Fit p) (s : Side) (j : ℕ) :
    hgt p s j = lam (dual p.K) - gap p s j + 2 * π * chi (dual p.K) * ((-1 : ℤ) : ℝ) := by
  have h := lam_dual' (hK0 hp)
  unfold hgt gap ConeProfile.a₀ period Side.θ
  rw [h]
  cases s <;> simp [Side.sign, Side.select] <;> ring

theorem seenStep_of (h : SeenCStep) : SeenStep := by
  intro p hp w T hT
  have hk := flow_dual hp.1.1
  have hT' : Typical (dual p.K) fun g => T g ∩ BankGates (dual p.K) g := fun g hg => (hT g hg).and (N62_8Fin.typical_banked hk g hg)
  filter_upwards [h p hp w _ hT', dfl_height hp w, one_ae_path hp (N56_1Fin.ae_W_zero (hK0 hp) (N72_3Fin.low hp) (x := 0) ⟨le_rfl, by positivity⟩)] with u h1 h2 h3 d hd s j t hj hg ht ε hε
  obtain ⟨ht0, x, hx, hxt⟩ := ht
  have hq : d.foot < 0 := hd.recs.1.2
  have hrd : d.reading s t = x := by
    show (value ((d.walls s).run t)).re = x
    rw [← hxt]; show (value (pt (x : ℂ))).re = x; rw [N59_2Fin.value_pt]; simp
  rw [hrd]
  obtain ⟨g, G, r, c, φ, α, m, n, ρ, τ, a1, a2, a3, a4, a5, a6⟩ := (h1 _ _ _ _ (root_u hd) s j hj hg t ht0 x hx hxt.symm).2 (min ε (1/2)) (lt_min hε (by norm_num))
  have hr := a6.pos
  have hr2 : r < 1/2 := a1.trans_le (min_le_right _ _)
  have hx' : x ∈ Ioo (((j : ℤ) : ℝ) - 1) ((j : ℤ) : ℝ) := ⟨by push_cast; exact hx.1, by push_cast; linarith [hx.2]⟩
  obtain ⟨δ, hδ, -, -, -, -, b5⟩ := (h2 s j x hx').small hr
  have hle : HB x δ ≤ hb x r := by rw [hb_eq]; exact N53_3Fin.Rd.HB_le (N53_3Fin.Rd.hb_mono hδ.2)
  have c2 : InjOn (crc w) (points (hb x r)) := (crc_inj_ball w x).mono fun z hz => by
    rw [mem_ball, dist_eq_norm]; exact (mem_hb.1 hz).2.trans hr2
  have c3 : MapsTo (crc w) (points (hb x r)) (points dWin) := fun z hz => by rw [N46_1Noise.dpts]; exact crc_H (mem_hb.1 hz).1
  rw [h3] at a6
  rw [← N53_3Fin.Rd.restr (T := -u.2) hle (crc_diff w).differentiableOn c2 c3 (aff_cont p w s).continuousOn, hgt_gap hp, ← a3] at b5
  obtain ⟨α', a7⟩ := a6.const a5 a4.2 hδ.1 hle b5
  exact ⟨g, G, r, φ, α', m, n, ρ, τ, a1.trans_le (min_le_left _ _), a2, a3, a4.1, by rw [h3]; exact a7⟩

end IGBlueprint.Lib.N72_4Fin
