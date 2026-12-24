import IGBlueprint.Lib.N11_4TfaSep
import IGBlueprint.Lib.N11_4TfaFat
import IGBlueprint.Lib.N11_4TfaCpt

/-! # Node 11.4, the third gate: the fixed set and the distance

`Fixed J N Q ε`: what the labels give before a chord is chosen. `exists_fixed`: such `N`, `ε` exist, with `Q = arcQ J`. `exists_plain`: for labels which no chord
uses there is a set which is only `Fat`. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfa
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

local notation "I" => unitInterval

/-- What the labels give before a chord is chosen. -/
structure Fixed (J : Junction) (N : Set Sph) (ε : ℝ) : Prop where
  fat : Fat J N (arcQ J)
  pos : 0 < ε
  room : Room J N (arcQ J) ε
  open' : ∃ O : Set Sph, IsOpen O ∧ core0 J ⊆ O ∧ O ∩ closure half ⊆ N
  arc : ∀ t, J.e.wallValue (J.p.wall t) ≠ 0 → ∀ y ∈ J.edgeK J.h t, ∀ a b c : ℝ, a ∈ I → c ∈ I → a ≤ b → b ≤ c → y.run a ∈ cap J 8 →
    y.run b ∉ lev J 11 → y.run c ∈ cap J 20 → 2 * ε ≤ rdist J (y.run c) (y.run a)
  wall : ∀ p ∈ cap J 20 \ lev J 11, ∀ q ∈ cap J 8, 2 * ε ≤ rdist J p q
  mid : ∀ p ∈ midM J, p ∉ N ∧ (∀ t, p ∉ arcQ J t) ∧ ∀ q ∈ N ∪ ⋃ t, arcQ J t, 2 * ε ≤ rdist J p q

theorem far_off_half (J : Junction) : farPt J ∉ half := fun h => by
  unfold farPt at h
  have h1 := (N11_4F.turn_mem_half J.e _).1 h
  exact N17_2Comp.pole_not_mem_half h1

variable {J : Junction}

theorem exists_fixed (hJ : J.OK) (hG : ∀ t, J.e.wallValue (J.p.wall t) ≠ 0 → Go J t ∧ (J.edgeK J.h t).Nonempty) : ∃ N ε, Fixed J N ε := by
  have hL := hJ.pos
  have hM := midM_closed hJ
  have hMC := mid_core hJ fun t h => (hG t h).2
  obtain ⟨N, O, n1, n2, n3, n4, n5, n6, o1, o2, o3⟩ := exists_fat (core0_closed hJ) (core0_sub hJ) (core0_conn hJ fun t h => (hG t h).1) ⟨_, end_core0⟩
    ((lev_open J 5).inter hM.isOpen_compl) (subset_inter (core0_lev hJ) fun p hp hm => disjoint_left.1 hMC hm hp)
  have fN : farPt J ∉ N := fun h => ((mem_lev J).1 (n5 h).1).1 rfl
  have fQ : ∀ t, farPt J ∉ arcQ J t := fun t h => (arcQ_sub J t h).2.1 rfl
  have fM : farPt J ∉ midM J := fun h => far_off_half J (midM_half hJ h)
  have hMN : Disjoint (midM J) N := disjoint_left.2 fun p hp h => (n5 h).2 hp
  have cS := fun a b : ℝ => (cap_closed J a).sdiff (lev_open J b)
  obtain ⟨δ₁, p1, k1⟩ := gap_prod J (cS 20 6) n1 (fun h => h.1.1 rfl) fN
    (disjoint_left.2 fun p hp h => hp.2 (lev_mono hL (by norm_num) (n5 h).1))
  obtain ⟨δ₂, p2, k2⟩ := gap_prod J (arcQ_closed hJ .left) (arcQ_closed hJ .right) (fQ _) (fQ _) (arcQ_disj hJ (by decide))
  obtain ⟨δ₃, p3, k3⟩ := gap_prod J (arcQ_closed hJ .right) (arcQ_closed hJ .left) (fQ _) (fQ _) (arcQ_disj hJ (by decide))
  obtain ⟨δ₄, p4, k4⟩ := gap_prod J (cS 20 11) (cap_closed J 8) (fun h => h.1.1 rfl) (fun h => h.1 rfl)
    (disjoint_left.2 fun p hp h => hp.2 (cap_lev hL (by norm_num) h))
  obtain ⟨δ₅, p5, k5⟩ := gap_prod J hM n1 fM fN hMN
  have h6 : ∀ t, ∃ δ > 0, ∀ p ∈ midM J, ∀ q ∈ arcQ J t, δ ≤ rdist J p q := fun t => gap_prod J hM (arcQ_closed hJ t) fM (fQ t) (mid_arcQ hJ t)
  choose δ₆ p6 k6 using h6
  have h7 : ∀ t, ∃ δ > 0, J.e.wallValue (J.p.wall t) ≠ 0 → ∀ y ∈ J.edgeK J.h t, ∀ a b c : ℝ, a ∈ I → c ∈ I → a ≤ b → b ≤ c → y.run a ∈ cap J 8 →
      y.run b ∉ lev J 11 → y.run c ∈ cap J 20 → δ ≤ rdist J (y.run c) (y.run a) := fun t => by
    by_cases h : J.e.wallValue (J.p.wall t) = 0
    · exact ⟨1, one_pos, fun k => absurd h k⟩
    · obtain ⟨hc, hs⟩ := hJ.central.edgeCompact J.h t h
      obtain ⟨δ, hδ, k⟩ := gap_simple J hL hc fun y hy => (hs y hy).1
      exact ⟨δ, hδ, fun _ => k⟩
  choose δ₇ p7 k7 using h7
  obtain ⟨ε, hε, l1, l2, l3, l4, l5, l6, l7⟩ : ∃ ε > 0, 2 * ε ≤ δ₁ ∧ 2 * ε ≤ δ₂ ∧ 2 * ε ≤ δ₃ ∧ 2 * ε ≤ δ₄ ∧ 2 * ε ≤ δ₅ ∧ (∀ t, 2 * ε ≤ δ₆ t) ∧
      ∀ t, 2 * ε ≤ δ₇ t := by
    refine ⟨min δ₁ (min δ₂ (min δ₃ (min δ₄ (min δ₅ (min (min (δ₆ .left) (δ₆ .right)) (min (δ₇ .left) (δ₇ .right))))))) / 2, ?_, ?_⟩
    · have := p6 .left; have := p6 .right; have := p7 .left; have := p7 .right
      positivity
    · rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)]
      refine ⟨?_, ?_, ?_, ?_, ?_, fun t => ?_, fun t => ?_⟩
      · simp
      · simp
      · simp
      · simp
      · simp
      · cases t <;> simp
      · cases t <;> simp
  refine ⟨N, ε, ⟨⟨n1, n2, n3, n4, fun p hp => (n5 hp).1, n6 end_core0, arcQ_closed hJ, fun t p hp => (arcQ_sub J t hp).1, arcQ_disj hJ (by decide)⟩, hε,
    ⟨hL, fun p hp h q hq => l1.trans (k1 p ⟨hp, h⟩ q hq), fun t t' ht p hp q hq => ?_, fun t t' ht => arcQ_disj hJ ht⟩, ⟨O, o1, o2, o3⟩,
    fun t h y hy a b c ha hc hab hbc h1 h2 h3 => (l7 t).trans (k7 t h y hy a b c ha hc hab hbc h1 h2 h3), fun p hp q hq => l4.trans (k4 p hp q hq),
    fun p hp => ⟨disjoint_left.1 hMN hp, fun t => disjoint_left.1 (mid_arcQ hJ t) hp, ?_⟩⟩⟩
  · cases t <;> cases t'
    · exact absurd rfl ht
    · exact l2.trans (k2 p hp q hq)
    · exact l3.trans (k3 p hp q hq)
    · exact absurd rfl ht
  · rintro q (hq | hq)
    · exact l5.trans (k5 p hp q hq)
    · obtain ⟨t, hq⟩ := mem_iUnion.1 hq
      exact (l6 t).trans (k6 t p hp q hq)

/-- For labels which no chord uses. -/
theorem exists_plain (J : Junction) : ∃ N, Fat J N fun _ => ∅ := by
  obtain ⟨N, O, n1, n2, n3, n4, n5, n6, -⟩ := exists_fat (H := {endPt J}) (U := lev J 5) isClosed_singleton (singleton_subset_iff.2 (end_cl _))
    isPreconnected_singleton ⟨_, rfl⟩ (lev_open J 5) (singleton_subset_iff.2 (N11_4Rfl.end_near _ _))
  exact ⟨N, n1, n2, n3, n4, n5, n6 rfl, fun _ => isClosed_empty, fun _ => empty_subset _, disjoint_empty _⟩

end IGBlueprint.Lib.N11_4Tfa
