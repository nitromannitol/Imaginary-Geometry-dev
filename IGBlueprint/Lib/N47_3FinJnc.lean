import IGBlueprint.Lib.N47_3FinTai
import IGBlueprint.Lib.N43_4FinSbp
import IGBlueprint.Lib.N61_4FinGer
import IGBlueprint.Lib.N47_2FinPasClk

/-!
# Node 47.3, `JoinStep`: the curves

`join_core`: a simple curve `E` from a point close to `0` leaves a compact set; each of its pieces is a piece of a curve of a family, and the curves of
the family which pass close to `0` join `O`. Then `E` follows `O` from a small time to the time `a`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib.N43_4Fin
open IGBlueprint.Lib.N47_2Fin (Seen)

local notation "𝕀" => unitInterval

variable {c d A B : Curve} {a b a' b' : ℝ}

/-- **The beginning of the piece** up to a common point. -/
theorem same_cut (h : Same c a b d a' b') (hc : c.Simple) (hd : d.Simple) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (ha' : 0 ≤ a') (hab' : a' ≤ b') (hb' : b' ≤ 1) {t : ℝ} (ht : t ∈ Icc a b) :
    ∃ t' ∈ Icc a' b', Same c a t d a' t' ∧ Same c t b d t' b' ∧ (a < t → a' < t') ∧ (t < b → t' < b') := by
  obtain ⟨φ, -, hm, h0, h1, hB, hd'⟩ := h.clock hc hd ha hab hb ha' hab' hb'
  have h2 := h.sub hc hd ha hab hb ha' hab' hb' ht
  obtain ⟨t', ht', h3, h4, h5⟩ := h2
  have e : t' = φ t := (hd.mono (Icc_subset_Icc ha' hb') : InjOn d.run (Icc a' b')) ht' (hB.mapsTo ht) (h3.1.symm.trans (hd' t ht).symm)
  refine ⟨t', ht', ⟨h.1, ?_⟩, h3, h4, h5⟩
  subst e
  ext p
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hr' : r ∈ Icc a b := ⟨hr.1, hr.2.trans ht.2⟩
    exact ⟨φ r, ⟨(hB.mapsTo hr').1, hm.monotoneOn hr' ht hr.2⟩, hd' r hr'⟩
  · rintro ⟨r', hr', rfl⟩
    obtain ⟨r, hr, rfl⟩ := hB.surjOn ⟨hr'.1, hr'.2.trans ht'.2⟩
    exact ⟨r, ⟨hr.1, (hm.le_iff_le hr ht).1 hr'.2⟩, (hd' r hr).symm⟩

theorem same_of_part (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (ha' : 0 ≤ a') (hab' : a' ≤ b') (hb' : b' ≤ 1) (h : c.part a b = d.part a' b') :
    Same c a b d a' b' := by
  refine ⟨?_, ?_⟩
  · rw [← run_part_zero c a b, h, run_part_zero]
  · rw [← trace_part c ha hab hb, h, trace_part d ha' hab' hb']

/-- A stretch of a beginning is a stretch of the curve. -/
theorem pre_same (h : A.Prefix B) {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ 1) :
    ∃ r' t', 0 ≤ r' ∧ r' ≤ t' ∧ t' ≤ 1 ∧ Same A r t B r' t' := by
  obtain ⟨τ, hτ, rfl⟩ := h
  obtain ⟨χ, hχ⟩ := N61_4Fin.part_clock B le_rfl hτ.1 hτ.2
  obtain ⟨x, hx, ex⟩ := hχ.surj (y := r) ⟨hr, hrt.trans ht⟩
  obtain ⟨y, hy, ey⟩ := hχ.surj (y := t) ⟨hr.trans hrt, ht⟩
  -- the two times in the right order
  obtain ⟨x, y, hx, hxy, hy, rfl, rfl⟩ : ∃ x y, x ∈ 𝕀 ∧ x ≤ y ∧ y ∈ 𝕀 ∧ χ x = r ∧ χ y = t := by
    rcases le_total x y with h | h
    · exact ⟨x, y, hx, h, hy, ex, ey⟩
    · have h1 : r = t := le_antisymm hrt (by rw [← ex, ← ey]; exact hχ.mono h)
      exact ⟨x, x, hx, le_rfl, hx, ex, ex.trans h1⟩
  refine ⟨τ * x, τ * y, mul_nonneg hτ.1 hx.1, mul_le_mul_of_nonneg_left hxy hτ.1, (mul_le_of_le_one_right hτ.1 hy.2).trans hτ.2, ?_, ?_⟩
  · have := hχ.run x hx; simpa only [zero_add, sub_zero] using this
  · rw [hχ.image hx.1 hxy hy.2]
    ext p
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨τ * s, ⟨mul_le_mul_of_nonneg_left hs.1 hτ.1, mul_le_mul_of_nonneg_left hs.2 hτ.1⟩, by simp only [zero_add, sub_zero]⟩
    · rintro ⟨s, hs, rfl⟩
      rcases hτ.1.eq_or_lt with h | h
      · refine ⟨x, ⟨le_rfl, hxy⟩, ?_⟩
        have : s = 0 := le_antisymm (by have := hs.2; rwa [← h, zero_mul] at this) (by have := hs.1; rwa [← h, zero_mul] at this)
        simp only [← h, this, zero_add, sub_zero, zero_mul]
      · refine ⟨s / τ, ⟨(le_div_iff₀' h).2 hs.1, (div_le_iff₀' h).2 hs.2⟩, ?_⟩
        simp only [zero_add, sub_zero, mul_div_cancel₀ s h.ne']

/-- Joints go over to the images. -/
theorem joins_map {X Y X' Y' : Curve} {Φ : SphereMap} {σ τ : ℝ → ℝ} (hX : Seen X X' Φ σ) (hY : Seen Y Y' Φ τ) {s t : ℝ} (hs : s ∈ 𝕀) (ht : t ∈ 𝕀)
    (h : Joins X s Y t) : Joins X' (σ s) Y' (τ t) := by
  have key : ∀ {Z Z' : Curve} {ρ : ℝ → ℝ}, Seen Z Z' Φ ρ → ∀ r ∈ 𝕀, Z'.run '' Icc (ρ r) 1 = Φ '' (Z.run '' Icc r 1) := fun {Z Z' ρ} hZ r hr => by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hy, rfl⟩ := hZ.surj (y := x) ⟨(hZ.mem hr).1.trans hx.1, hx.2⟩
      exact ⟨_, ⟨y, ⟨(hZ.mono.le_iff_le hr hy).1 hx.1, hy.2⟩, rfl⟩, (hZ.run y hy).symm⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have hy' : y ∈ 𝕀 := ⟨hr.1.trans hy.1, hy.2⟩
      exact ⟨ρ y, ⟨hZ.mono.monotoneOn hr hy' hy.1, (hZ.mem hy').2⟩, hZ.run y hy'⟩
  exact ⟨by rw [hX.run s hs, hY.run t ht, h.1], by rw [key hX s hs, key hY t ht, h.2]⟩

/-- **From the family to `O`.** -/
theorem join_core {ι : Type} {E O : Curve} {R : ι → Curve} {N V' : Set Sph} {a : ℝ} (hE : E.Simple) (hO : O.Simple) (hR : ∀ i, (R i).Simple)
    (tail : ∀ i, ∀ r ∈ Ico (0 : ℝ) 1, (R i).run r ∈ N → ∃ t ∈ Icc r 1, ∃ s ∈ 𝕀, Joins O s (R i) t ∧ (R i).run '' Icc r t ⊆ V' ∧
      O.run '' Icc 0 s ⊆ V')
    (pc : ∀ p q, 0 < p → p < q → q < 1 → ∃ i r t, 0 ≤ r ∧ r ≤ t ∧ t ≤ 1 ∧ Same (R i) r t E p q)
    (hN : IsOpen N) (h0 : E.run 0 ∈ N) (h1 : E.run 1 ∉ V') (h1' : E.run 1 ∉ O.run '' Icc 0 a) (hV : IsClosed V')
    (ha : a ∈ Ioo (0 : ℝ) 1) (haV : O.run a ∉ V') (hNV : N ⊆ V') (hO0 : O.run 0 ∉ E.trace) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ s' ∈ Ioo s 1, ∃ t ∈ Ioo 0 a, E.run '' Icc 0 s ⊆ V' ∧ O.run '' Icc 0 t ⊆ V' ∧ E.part s s' = O.part t a := by
  -- a small and a large time
  obtain ⟨p, hp, hpN⟩ : ∃ p ∈ Ioo (0 : ℝ) 1, E.run '' Icc 0 p ⊆ N := by
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 ((N43_4Fin.cont E).continuousAt.preimage_mem_nhds (hN.mem_nhds h0))
    refine ⟨min (ε / 2) (1 / 2), ⟨lt_min (by linarith) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact h (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2.trans (min_le_left _ _)])
  have hcl : IsClosed (V' ∪ O.run '' Icc 0 a) := hV.union (isCompact_Icc.image (N43_4Fin.cont O)).isClosed
  obtain ⟨q, hq, hqC⟩ : ∃ q ∈ Ioo p 1, E.run q ∉ V' ∪ O.run '' Icc 0 a := by
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 ((N43_4Fin.cont E).continuousAt.preimage_mem_nhds
      (hcl.isOpen_compl.mem_nhds (show E.run 1 ∈ (V' ∪ O.run '' Icc 0 a)ᶜ from fun h => h.elim h1 h1')))
    have h2 : max p (1 - ε) < 1 := max_lt hp.2 (by linarith)
    refine ⟨(max p (1 - ε) + 1) / 2, ⟨by linarith [le_max_left p (1 - ε)], by linarith⟩, h ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [le_max_right p (1 - ε)]
  obtain ⟨i, r, t₂, hr0, hrt, ht₂, S₁⟩ := pc p q hp.1 hq.1 hq.2
  have hq1 : q ≤ 1 := hq.2.le
  have hEq : E.run q = (R i).run t₂ := (S₁.finish (hR i) hE hr0 hrt ht₂ hp.1.le hq.1.le hq1).symm
  have hr1 : r < 1 := by
    refine (hrt.trans ht₂).lt_of_ne fun h => ?_
    have h2 : t₂ = r := le_antisymm (ht₂.trans h.ge) hrt
    have h3 : E.run p = E.run q := by rw [hEq, h2]; exact S₁.1.symm
    exact hq.1.ne (hE ⟨hp.1.le, hp.2.le⟩ ⟨hp.1.le.trans hq.1.le, hq1⟩ h3)
  obtain ⟨t', ht', s₀, hs₀, J, hR1, hO1⟩ := tail i r ⟨hr0, hr1⟩ (S₁.1 ▸ hpN ⟨p, ⟨hp.1.le, le_rfl⟩, rfl⟩)
  have ht'' : t' < t₂ := by
    by_contra hcon
    exact hqC (Or.inl (hEq ▸ hR1 ⟨t₂, ⟨hrt, not_lt.1 hcon⟩, rfl⟩))
  obtain ⟨y₀, hy₀, S₂, S₃, -, -⟩ := same_cut S₁ (hR i) hE hr0 hrt ht₂ hp.1.le hq.1.le hq1 (t := t') ⟨ht'.1, ht''.le⟩
  obtain ⟨s₂, hs₂, S₄, -, -, -⟩ := same_cut (Same.symm J) (hR i) hO (hr0.trans ht'.1) ht'.2 le_rfl hs₀.1 hs₀.2 le_rfl (t := t₂) ⟨ht''.le, ht₂⟩
  have S₅ : Same O s₀ s₂ E y₀ q := (Same.symm S₄).trans S₃
  have hOq : O.run s₂ = E.run q := S₅.finish hO hE hs₀.1 hs₂.1 hs₂.2 (hp.1.le.trans hy₀.1) hy₀.2 hq1
  have ha₂ : a < s₂ := by
    by_contra hcon
    exact hqC (Or.inr ⟨s₂, ⟨hs₀.1.trans hs₂.1, not_lt.1 hcon⟩, hOq⟩)
  have ha₀ : s₀ < a := by
    by_contra hcon
    exact haV (hO1 ⟨a, ⟨ha.1.le, not_lt.1 hcon⟩, rfl⟩)
  have hy₀1 : y₀ ≤ 1 := hy₀.2.trans hq1
  have hs0 : 0 < s₀ := hs₀.1.lt_of_ne fun h => hO0 (by rw [h, S₅.1]; exact ⟨y₀, ⟨hp.1.le.trans hy₀.1, hy₀1⟩, rfl⟩)
  obtain ⟨y₁, hy₁, S₆, -, h3, h4⟩ := same_cut S₅ hO hE hs₀.1 hs₂.1 hs₂.2 (hp.1.le.trans hy₀.1) hy₀.2 hq1 (t := a) ⟨ha₀.le, ha₂.le⟩
  refine ⟨y₀, ⟨hp.1.trans_le hy₀.1, (h3 ha₀).trans_le (hy₁.2.trans hq1)⟩, y₁, ⟨h3 ha₀, hy₁.2.trans_lt hq.2⟩, s₀, ⟨hs0, ha₀⟩, ?_, hO1, ?_⟩
  · rw [← Icc_union_Icc_eq_Icc hp.1.le hy₀.1, image_union, ← S₂.2]
    exact union_subset (hpN.trans hNV) hR1
  · exact (S₆.part_eq hO hE hs₀.1 ha₀.le ha.2.le (hp.1.le.trans hy₀.1) hy₁.1 (hy₁.2.trans hq1)).symm

end IGBlueprint.Lib.N47_3Fin
