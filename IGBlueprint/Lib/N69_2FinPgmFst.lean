import IGBlueprint.Lib.N69_2FinPgmEx

/-!
# Node 69.2, `PortGerm`: the joint without a gap, the step

**`port_first`** (deterministic): the bank, which lands at the port with the stem, goes on as the walk of the next copy.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (turnW ready_iff)
open IGBlueprint.Lib.N59_1Fin (clean LandsAt Tested Ahead part_param arc_simple)
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N62_8Fin (Sample Rigid Reads)
open IGBlueprint.Lib.N65_4Fin (Spot)
open IGBlueprint.Lib.N69_3Fin (toO toO_cont jS jB jG)

variable {a : Arrival} {C : Set Sample} {W A S' B : Curve} {t q r α : ℝ} {j m : ℕ} {s : Side}

/-- A common start of a piece of a simple curve is a common outgoing piece. -/
theorem agree_ahead (hA : A.Simple) (ht : t ∈ Ico (0:ℝ) 1) (hq : q ∈ Ioc t 1) (h : (A.part t q).initialAgreement B) : Ahead A B t 0 := by
  obtain ⟨b, hb, ⟨x, hx, e1⟩, ⟨y, hy, e2⟩⟩ := h
  have pos : ∀ {D : Curve} {x : ℝ}, x ∈ Icc (0:ℝ) 1 → D.part 0 x = b → 0 < x := fun {D x} hx e => hx.1.lt_of_ne fun h => by
    obtain ⟨p, hp, p', hp', hne⟩ := hb
    rw [← e, ← h, N15_1.trace_part _ le_rfl le_rfl zero_le_one, Icc_self, image_singleton] at hp hp'
    exact hne (hp.trans hp'.symm)
  have hx0 := pos hx e1
  obtain ⟨φ, hφ⟩ := part_param hA ht.1 hq.1 hq.2
  have h1 := hφ.part hA (arc_simple hA ht.1 hq.1 hq.2) ht.1 hq.2 le_rfl hx0 hx.2
  rw [hφ.zero] at h1
  have h2 : t < φ x := hφ.zero ▸ hφ.mono ⟨le_rfl, zero_le_one⟩ hx hx0
  have h3 : φ x ≤ 1 := (hφ.one ▸ hφ.mono.monotoneOn hx ⟨zero_le_one, le_rfl⟩ hx.2).trans hq.2
  exact ⟨φ x, ⟨h2, h3⟩, y, ⟨pos hy e2, hy.2⟩, h1.symm.trans (e1.trans e2.symm)⟩

/-- **The joint without a gap.** -/
theorem port_first (S : Slit a.stem a.z a.x a.port a.seam) (hk : flowing a.k) (hb : a.b.valid) (hx : a.x ∉ a.b.changes) (hθ : a.θ = Side.right.θ) (hch : a.chosen = jS a)
    (hR : Rigid a.k C) (hC : ∀ p ∈ C, Reads a.k p.1 p.2.2) (hB : jB a j s.θ = 0)
    (ht : (turnV a (j+1) : ℝ) = -((jS a).sign * m)) (hα : α = s.θ + (jS a).sign * (2 * π * m))
    (hst : let W := turnW a.k ((sngD a).word a.k 0 0) 0
      W.ready → Tested a.k (bothOf C) W (sampleStage (a.k, W, sngU a a.unzipped)) (sngU a a.unzipped))
    (htie : (jS a).opp.sign * lam a.k - α * chi a.k = arriveHeight a.k a.index (jS a) - a.θ * chi a.k)
    {τ b c : ℝ} (hSp : Spot (bothOf C) a.k α (clean a.b) (shift a.h (α * chi a.k)) r S' A (jS a) τ a.x) (hlan : LandsAt A τ)
    (hbI : b ∈ Ico (0 : ℝ) τ) (hcI : c ∈ Ico (0 : ℝ) 1) (hbc : A.part b τ = a.stem.part c 1)
    (hWc : W.trace ⊆ closure half)
    (hsmp : (turnW a.k ((stp a (j+1)).word a.k 0 0) s.θ).ready → ∃ c : Curve, (turnW a.k ((stp a (j+1)).word a.k 0 0) s.θ, (c, shift (ofV a (j+1)) (s.θ * chi a.k))) ∈ C ∧
      c.trace ⊆ closure half ∧ c.start = pt 0 ∧ ∃ p ∈ Ioc (0:ℝ) 1, ∃ q ∈ Ioc (0:ℝ) 1, W.part 0 p = c.part 0 q)
    (hln : jG a j s.θ ≤ -2 → ∃ r ∈ Ioo (0:ℝ) 1, ∃ z, 0 < (jS a).sign * (z - a.x) ∧ (W.map (toO a (j+1))).part 0 r = linePiece a.x z)
    (hWp : ∀ p ∈ Ioc (0:ℝ) 1, ((W.part 0 p).map (toO a (j+1))).Nontrivial) : Ahead A (W.map (toO a (j+1))) τ 0 := by
  have hl : 0 < lam a.k := N4_3.lam_pos hk.1
  have hτ : τ ∈ Ico (0:ℝ) 1 := ⟨hSp.time.1.le, hSp.time.2⟩
  have hGf : jG a j s.θ = a.forwardWeight (jS a) := by unfold jG; rw [hB, zero_div, sub_zero]
  have hcT := toO_cont S (gap_ne (i := j+1) S.mid)
  rcases hSp.go with ⟨hN, y', hy', hgo⟩ | ⟨hN, q, hq, hgo, -⟩
  · -- both run along the line
    have h1 := near_weight hk.1 hb hx htie hN
    obtain ⟨r₁, hr₁, z, hz, e⟩ := hln (hGf.trans_le h1)
    obtain ⟨x, g1, g2, q, hq, g3⟩ := line_both hz hy'
    obtain ⟨q', hq', g4⟩ := hgo x g1 g2
    refine ⟨q', hq', r₁ * q, ⟨mul_pos hr₁.1 hq.1, by nlinarith [hr₁.1, hr₁.2, hq.1, hq.2]⟩, ?_⟩
    rw [g4, ← g3, ← e, N35_3Zer.part_part _ ⟨hr₁.1.le, hr₁.2.le⟩ ⟨hq.1.le, hq.2⟩]
  · -- both are flow lines
    have h1 := near_weight hk.1 hb hx htie hN
    have hwt : -2 < a.forwardWeight a.chosen := by rw [hch]; exact h1
    -- the walk
    obtain ⟨c1, c2⟩ := start_cums hk S hb hx hθ j s.θ
    have hrW : (turnW a.k ((stp a (j+1)).word a.k 0 0) s.θ).ready := ready_iff.2 ⟨N42_1Fin.turnW_ordered (N5_2.word_ordered _ _ 0 0) _, fun e => by
      by_cases he : e = (jS a).opp
      · rw [he, c2, hB, zero_div]; norm_num
      · rw [N69_3Fin.side_eq he, c1, hGf]; exact h1⟩
    obtain ⟨cW, k1, k2, k3, p, hp, p', hp', e⟩ := hsmp hrW
    -- the continuation at the corner
    obtain ⟨d1, d2⟩ := single_near S hk hb hx
    have d1 : ((sngD a).word a.k 0 0).cum .left 0 = 0 := d1
    have d2 : ((sngD a).word a.k 0 0).cum .right 0 = a.forwardWeight a.chosen := d2
    have hr : (turnW a.k ((sngD a).word a.k 0 0) 0).ready := ready_iff.2 ⟨N42_1Fin.turnW_ordered (N5_2.word_ordered (sngD a) a.k 0 0) 0, fun s => by
      cases s
      · rw [N63_4Fin.turn_cum]; show -2 < ((sngD a).word a.k 0 0).cum .left 0; rw [d1]; norm_num
      · rw [N63_4Fin.turn_cum]; show -2 < ((sngD a).word a.k 0 0).cum .right 0; rw [d2]; exact hwt⟩
    have hTs := hst hr
    have hT2 := N4_1.trace_path_subset hTs.reg.gen
    obtain ⟨f, θ, w₁, c₁, h', F, tA, m1, rfl, m3, m4, m5, m6, m7, m8, -⟩ := hgo (Or.inl hlan)
    obtain ⟨ρ, hρ, hρ1, hd⟩ := land_disc S hSp.simple hSp.time hbI hcI hbc hSp.real hSp.off a.chosen
    have g1 := flow_go S hk.1 hR hC (hch.symm ▸ htie) (hch.symm ▸ tA) hρ hρ1 hd m1 hTs.self m3 m4 hT2 m5 m6 m7
    obtain ⟨w₃, c₃, n1, n2, n3, n4⟩ := corner_smp S (hch.symm ▸ htie) hTs.self hT2 ((N4_3Start.path_start hTs.reg.gen).trans N7_3Fin.realPt_zero)
    rw [m8, ← n4] at g1
    rw [hch] at g1 n1
    have g2 := corner_flow S hk.1 hR hC ht hα n1 k1 n3 n2 k2
    have g3 := agree_trans g1 g2
    -- the walk and its sample
    have h3 : ((W.part 0 p).map (toO a (j+1))).Prefix (W.map (toO a (j+1))) := N69_4Fin.map_prefix (hcT.mono hWc) ⟨hp.1.le, hp.2⟩
    have h4 : ((W.part 0 p).map (toO a (j+1))).Prefix (cW.map (toO a (j+1))) := by
      rw [e]; exact N69_4Fin.map_prefix (hcT.mono k2) ⟨hp'.1.le, hp'.2⟩
    exact agree_ahead hSp.simple hτ hq (agree_trans g3 ⟨_, hWp p hp, h4, h3⟩)

end IGBlueprint.Lib.N69_2Fin
