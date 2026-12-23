import IGBlueprint.Lib.N53_1FinKBet
import IGBlueprint.Lib.N53_1FinGenStp

/-!
# Node 53.1, `HostStep`: the path of a label is a flow path

`flow_of`: the path `β` of `Bet` satisfies all clauses of `Flow`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (ang)
open IGBlueprint.Lib.N47_2Fin.Pie (cds Ix)
open IGBlueprint.Lib.N28_4Fin (Ridge Mat crv)
open IGBlueprint.Lib.N62_8Fin (Sample Rigid Reads)

local notation "I" => unitInterval

variable {ι : Type} {K : ℝ} {S₀ : Set Sample} {q : ℕ → ℂ} {w : ι → Window × Window} {h : HField} {x : ℂ} {s : Side} {V : Set ℂ} {c : Curve}
  {ζ : ℝ → ℂ} {T : ℝ} {β : ℝ → ℂ} {κ : ℝ → ℝ} {r₀ r₁ ρ₁ : ℝ}

/-- The end of the path. -/
def fin (T r₁ ρ₁ : ℝ) : ℝ := T - (ρ₁ - r₁)

theorem Lnc.nonconst (L : Lnc K q w h x s V c) : ∃ r ∈ I, c.run r ≠ c.run 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨d, hd, hi⟩ := L.loc (1 / 2) ⟨by norm_num, by norm_num⟩
  have h1 : (1 / 2 : ℝ) < min d 1 := lt_min hd (by norm_num)
  exact h1.ne (hi ⟨le_rfl, hd.le⟩ ⟨h1.le, min_le_left _ _⟩ ((hcon _ ⟨by norm_num, by norm_num⟩).trans (hcon _ ⟨by linarith, min_le_right _ _⟩).symm))

namespace Bet
variable (b : Bet ζ T V c β κ r₀ r₁ ρ₁)
include b

theorem end_gt : r₁ < fin T r₁ ρ₁ := by unfold fin; linarith [b.lt]
theorem k_end : κ (fin T r₁ ρ₁) = T := by rw [b.lin _ b.end_gt.le]; unfold fin; ring
theorem r1_pos : 0 < r₁ := b.r0.trans b.r01

theorem k_lt {t : ℝ} (h0 : r₀ ≤ t) (ht : t < fin T r₁ ρ₁) : κ t < T := by
  have := b.km h0 (b.r01.le.trans b.end_gt.le) ht
  rwa [b.k_end] at this

theorem k_le {t : ℝ} (h0 : r₀ ≤ t) (ht : t ≤ fin T r₁ ρ₁) : κ t ≤ T := by
  have := b.km.monotoneOn h0 (b.r01.le.trans b.end_gt.le) ht
  rwa [b.k_end] at this

theorem cont' {T₁ : ℝ} (hT : T < T₁) (hζ : ContinuousOn ζ (Iic T₁)) : ContinuousOn β (Icc 0 (fin T₁ r₁ ρ₁)) := by
  have h1 : ContinuousOn β (Icc 0 r₁) := fun r hr => OnePoint.isOpenEmbedding_coe.isInducing.continuousWithinAt_iff.2
    (((N17_2Window.continuous_run c).continuousOn.congr b.one) r hr)
  have h2 : ContinuousOn β (Icc r₁ (fin T₁ r₁ ρ₁)) := by
    have : ContinuousOn (fun t => ζ (t + (ρ₁ - r₁))) (Icc r₁ (fin T₁ r₁ ρ₁)) := hζ.comp (by fun_prop) fun t ht => by
      have := ht.2; unfold fin at this; show t + (ρ₁ - r₁) ≤ T₁; linarith
    exact this.congr fun t ht => by rw [b.two t (b.r01.le.trans ht.1), b.lin t ht.1]
  have h3 : r₁ ≤ fin T₁ r₁ ρ₁ := by unfold fin; linarith [b.lt]
  rw [← Icc_union_Icc_eq_Icc b.r1_pos.le h3]
  exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc

theorem init (L : Lnc K q w h x s V c) (p : Ix q w) (hp : q p.1.1 = x) :
    ∃ t ∈ Ioo 0 (fin T r₁ ρ₁), ∃ σ, σ 0 = 0 ∧ Along (cds (dual K) (ang s) q w h p) β 0 t σ := by
  obtain ⟨c₀, h1, h2, h3⟩ := L.ini p hp
  obtain ⟨σ₁, a1, a2, a3, a4, a5⟩ := pre_clk h1 h3
  obtain ⟨σ₂, b1, b2, b3, b4, b5⟩ := pre_clk h2 h3
  obtain ⟨R, d1, d2, d3, d4⟩ := inv_clk zero_le_one a1 a2
  have hz : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have ho : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have hs1 : 0 < σ₁ 1 := a4 ▸ a2 hz ho one_pos
  rw [a4] at d1 d2 d3
  set t := min (σ₁ 1) r₁ / 2 with ht
  have ht0 : 0 < t := half_pos (lt_min hs1 b.r1_pos)
  have ht1 : t < σ₁ 1 := by rw [ht]; linarith [min_le_left (σ₁ 1) r₁, lt_min hs1 b.r1_pos]
  have ht2 : t < r₁ := by rw [ht]; linarith [min_le_right (σ₁ 1) r₁, lt_min hs1 b.r1_pos]
  have hsub : Icc 0 t ⊆ Icc 0 (σ₁ 1) := Icc_subset_Icc_right ht1.le
  have hR : ∀ r ∈ Icc 0 t, R r ∈ I := fun r hr => (d3 r (hsub hr)).1
  refine ⟨t, ⟨ht0, ht2.trans b.end_gt⟩, fun r => σ₂ (R r), ?_, b1.comp (d1.mono hsub) hR, fun r hr r' hr' hrr => b2 (hR r hr) (hR r' hr') (d2 (hsub hr) (hsub hr') hrr), fun r hr => ⟨⟨(b3 (hR r hr)).1, ?_⟩, ?_⟩⟩
  · have := d4 0 hz
    rw [a4] at this
    show σ₂ (R 0) = 0
    rw [this, b4]
  · refine lt_of_lt_of_le (b2 (hR r hr) ho (lt_of_le_of_ne (hR r hr).2 fun e => ?_)) (b3 ho).2
    have := (d3 r (hsub hr)).2
    rw [e] at this; linarith [hr.2]
  · rw [b.one r ⟨hr.1, hr.2.trans ht2.le⟩, b5 _ (hR r hr), ← a5 _ (hR r hr), (d3 r (hsub hr)).2]

/-- The time before the ray: the path runs along the curve of the list. -/
theorem cov_one (L : Lnc K q w h x s V c) {t : ℝ} (ht : t ∈ Ioo 0 r₁) :
    ∃ u ∈ Ioo 0 t, ∃ v ∈ Ioo t (fin T r₁ ρ₁), ∃ p : Ix q w, ∃ σ, 0 < σ u ∧ Along (cds (dual K) (ang s) q w h p) β u v σ := by
  obtain ⟨p, hp⟩ := L.code
  obtain ⟨σ, a1, a2, a3, a4, a5⟩ := pre_clk hp L.nonconst
  have hv : (t + r₁) / 2 < r₁ := by linarith [ht.2]
  have hsub : Icc (t / 2) ((t + r₁) / 2) ⊆ I := fun r hr => ⟨by linarith [hr.1, ht.1], by linarith [hr.2, b.r1]⟩
  have hz : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have ho : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have m0 : t / 2 ∈ Icc (t / 2) ((t + r₁) / 2) := ⟨le_rfl, by linarith [b.r1_pos]⟩
  refine ⟨t / 2, ⟨by linarith [ht.1], by linarith [ht.1]⟩, (t + r₁) / 2, ⟨by linarith [ht.2], hv.trans b.end_gt⟩, p, σ, ?_, a1.mono hsub, a2.mono hsub, fun r hr => ⟨⟨(a3 (hsub hr)).1, ?_⟩, ?_⟩⟩
  · exact a4 ▸ a2 hz (hsub m0) (by linarith [ht.1])
  · exact (a2 (hsub hr) ho (by linarith [hr.2, b.r1])).trans_le (a3 ho).2
  · rw [b.one r ⟨(hsub hr).1, by linarith [hr.2]⟩, a5 r (hsub hr)]

end Bet
end IGBlueprint.Lib.N53_1Fin
