import MoT.S04B3BA
import MoT.LevRegenDef

/-!
# B3b, part C: the first gap which reaches a level (deterministic)

`x ≥ 0` is continuous with zero set `F`, `l` a clock of `F`. The label of the gap which contains the first hit `τ` of `r` is `l τ`; it is the first label whose
mark visits `r`; and this mark, seen from its first hit of `r`, is `x` from `τ` on until its first zero.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MoT.Lev
open scoped NNReal

namespace MoT.S04B3B

variable {x : ℝ≥0 → ℝ} {l : ℝ≥0 → ℝ≥0} {v : ℝ≥0}

theorem invL_spec {F : Set ℝ≥0} (h : IsClock F l) (v : ℝ≥0) : l (invL l v) = v ∧ ∀ t, v ≤ l t → invL l v ≤ t := by
  have hle : ∀ t, v ≤ l t → invL l v ≤ t := fun t ht => csInf_le (OrderBot.bddBelow _) ht
  obtain ⟨T, hT⟩ := (h.top.eventually_ge_atTop v).exists
  have hm : v ≤ l (invL l v) := (isClosed_le continuous_const h.cont : IsClosed {t | v ≤ l t}).csInf_mem ⟨T, hT⟩ (OrderBot.bddBelow _)
  obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc (zero_le (a := invL l v)) h.cont.continuousOn (show v ∈ Icc (l 0) _ from ⟨by rw [h.zero]; exact zero_le, hm⟩)
  have : t = invL l v := le_antisymm ht.2 (hle t ht'.ge)
  exact ⟨this ▸ ht', hle⟩

theorem invR_spec {F : Set ℝ≥0} (h : IsClock F l) (v : ℝ≥0) : l (invR l v) = v ∧ (∀ t, v < l t → invR l v ≤ t) ∧ ∀ t, invR l v < t → v < l t := by
  have hle : ∀ t, v < l t → invR l v ≤ t := fun t ht => csInf_le (OrderBot.bddBelow _) ht
  obtain ⟨T, hT⟩ := (h.top.eventually_gt_atTop v).exists
  have hgt : ∀ t, invR l v < t → v < l t := fun t ht => by
    obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt ⟨T, hT⟩ ht
    exact (show v < l s from hs).trans_le (h.mono hst.le)
  refine ⟨le_antisymm ?_ ?_, hle, hgt⟩
  · by_contra hc
    obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc (zero_le (a := invR l v)) h.cont.continuousOn
      (show (v + l (invR l v)) / 2 ∈ Icc (l 0) _ from ⟨by rw [h.zero]; exact zero_le, by
        rw [← NNReal.coe_le_coe]; push_cast; have := NNReal.coe_lt_coe.2 (not_le.1 hc); linarith⟩)
    have h1 : v < l t := by rw [ht', ← NNReal.coe_lt_coe]; push_cast; have := NNReal.coe_lt_coe.2 (not_le.1 hc); linarith
    have h2 : l t < l (invR l v) := by rw [ht', ← NNReal.coe_lt_coe]; push_cast; have := NNReal.coe_lt_coe.2 (not_le.1 hc); linarith
    exact absurd (hle t h1) (not_le.2 (h.mono.reflect_lt h2))
  · refine ge_of_tendsto (h.cont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (invR l v)))) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht using (hgt t ht).le

/-- The gap of the label `v`. -/
structure Gap (x : ℝ≥0 → ℝ) (l : ℝ≥0 → ℝ≥0) (v : ℝ≥0) : Prop where
  lt : invL l v < invR l v
  left : x (invL l v) = 0
  right : x (invR l v) = 0
  mid : ∀ t, invL l v < t → t < invR l v → 0 < x t
  flat : ∀ t, invL l v ≤ t → t ≤ invR l v → l t = v

theorem gap_of_label (h : IsClock {t | x t = 0} l) (h0 : x 0 = 0) (hx : ∀ t, 0 ≤ x t) (hv : v ∈ gapLabels l) : Gap x l v := by
  obtain ⟨a1, a2⟩ := invL_spec h v
  obtain ⟨b1, b2, b3⟩ := invR_spec h v
  have hlt : invL l v < invR l v := hv
  have hflat : ∀ t, invL l v ≤ t → t ≤ invR l v → l t = v := fun t h1 h2 => le_antisymm ((h.mono h2).trans_eq b1) (a1.symm.trans_le (h.mono h1))
  refine ⟨hlt, ?_, ?_, fun t h1 h2 => ?_, hflat⟩
  · rcases eq_or_ne (invL l v) 0 with h1 | h1
    · rw [h1, h0]
    · refine (h.supp _).2 fun ε hε => ?_
      refine lt_of_lt_of_le (not_le.1 fun hc => ?_) (a1.symm.trans_le (h.mono le_self_add))
      exact absurd (a2 _ hc) (not_le.2 (tsub_lt_self (pos_iff_ne_zero.2 h1) hε))
  · refine (h.supp _).2 fun ε hε => ?_
    exact (h.mono tsub_le_self).trans_lt (b1.trans_lt (b3 _ (lt_add_of_pos_right _ hε)))
  · refine lt_of_le_of_ne (hx t) fun hc => ?_
    have h3 := (h.supp t).1 hc.symm (min (t - invL l v) (invR l v - t)) (lt_min (tsub_pos_of_lt h1) (tsub_pos_of_lt h2))
    rw [hflat _ (le_tsub_of_add_le_left (by
        rw [add_comm]; exact (add_le_add_right (min_le_left _ _) _).trans_eq (add_tsub_cancel_of_le h1.le))) (tsub_le_self.trans h2.le),
      hflat _ (h1.le.trans le_self_add) ((add_le_add_right (min_le_right _ _) _).trans_eq (add_tsub_cancel_of_le h2.le))] at h3
    exact lt_irrefl _ h3

theorem label_of_pos (h : IsClock {t | x t = 0} l) {t : ℝ≥0} (ht : x t ≠ 0) : l t ∈ gapLabels l := by
  have h1 : ¬ ∀ ε, 0 < ε → l (t - ε) < l (t + ε) := fun hc => ht ((h.supp t).2 hc)
  push Not at h1
  obtain ⟨ε, hε, hle⟩ := h1
  have h2 : invL l (l t) ≤ t - ε := (invL_spec h _).2 _ ((h.mono le_self_add).trans hle)
  refine (h2.trans tsub_le_self).trans_lt ((lt_add_of_pos_right t hε).trans_le ?_)
  by_contra hc
  exact absurd ((invR_spec h (l t)).2.2 _ (not_le.1 hc)) (not_lt.2 (hle.trans (h.mono tsub_le_self)))

theorem Gap.mark (hc : Continuous x) (g : Gap x l v) (u : ℝ≥0) : (gapMark l x v).1 u = x (invL l v + min u (invR l v - invL l v)) := by
  have h1 : Continuous (piece x (invL l v) (invR l v)) := by unfold piece; fun_prop
  show toC _ u = _
  rw [S04L2.toC_apply h1, piece, g.left, sub_zero]

theorem Gap.good (hc : Continuous x) (g : Gap x l v) : Good (gapMark l x v).1 (gapMark l x v).2 := by
  have h2 : (gapMark l x v).2 = invR l v - invL l v := rfl
  have h3 : invL l v + (invR l v - invL l v) = invR l v := add_tsub_cancel_of_le g.lt.le
  refine ⟨by rw [g.mark hc]; simp [g.left], tsub_pos_of_lt g.lt, fun t h0 ht => ?_, fun t ht => ?_⟩
  · rw [h2] at ht
    rw [g.mark hc, min_eq_left ht.le]
    refine g.mid _ (lt_add_of_pos_right _ h0) (lt_of_lt_of_eq (by gcongr) h3)
  · rw [h2] at ht
    rw [g.mark hc, min_eq_right ht, h3, g.right]

/-- The path from the time `τ` on. -/
def from' (x : ℝ≥0 → ℝ) (τ : ℝ≥0) : HalfPath := toC fun u => x (τ + u)

/-- **The first gap which reaches `r`.** -/
theorem first_gap (h : IsClock {t | x t = 0} l) (h0 : x 0 = 0) (hx : ∀ t, 0 ≤ x t) (hc : Continuous x) {r : ℝ} (hr : 0 < r) {τ : ℝ≥0}
    (hτ : IsLeast {t | x t = r} τ) (hv : v ∈ gapLabels l) (hvA : (gapMark l x v).1 ∈ Hit r)
    (hf : ∀ v' ∈ gapLabels l, v' < v → (gapMark l x v').1 ∉ Hit r) :
    kl (from' x τ) = sh1 r (gapMark l x v).1 ∧ ∃ z, τ < z ∧ x z = 0 := by
  have hτr : x τ = r := hτ.1
  have hv0 : l τ ∈ gapLabels l := label_of_pos h (by rw [hτr]; exact hr.ne')
  have g0 := gap_of_label h h0 hx hv0
  have g := gap_of_label h h0 hx hv
  have ha0 : invL l (l τ) ≤ τ := (invL_spec h _).2 _ le_rfl
  have hb0 : τ ≤ invR l (l τ) := not_lt.1 fun hc => lt_irrefl _ ((invR_spec h _).2.2 _ hc)
  have hA0 : (gapMark l x (l τ)).1 ∈ Hit r :=
    ⟨τ - invL l (l τ), by rw [g0.mark hc, min_eq_left (tsub_le_tsub_right hb0 _), add_tsub_cancel_of_le ha0, hτr]⟩
  have hle : v ≤ l τ := not_lt.1 fun hlt => hf _ hv0 hlt hA0
  have hge : l τ ≤ v := by
    obtain ⟨u, hu⟩ := hvA
    rw [g.mark hc] at hu
    refine (h.mono (hτ.2 hu)).trans_eq (g.flat _ le_self_add ?_)
    exact (add_le_add_right (min_le_right _ _) _).trans_eq (add_tsub_cancel_of_le g.lt.le)
  have hvτ : v = l τ := le_antisymm hle hge
  subst hvτ
  have hbτ : τ < invR l (l τ) := lt_of_le_of_ne hb0 fun hc => by
    have h1 := g0.right
    rw [← hc, hτr] at h1; exact hr.ne' h1
  refine ⟨?_, _, hbτ, g0.right⟩
  set a := invL l (l τ)
  set b := invR l (l τ)
  set e := (gapMark l x (l τ)).1 with he
  have hsg : sg r e = τ - a := by
    refine sg_eq ⟨?_, fun t ht => ?_⟩
    · show e _ = r
      rw [he, g0.mark hc, min_eq_left (tsub_le_tsub_right hb0 _), add_tsub_cancel_of_le ha0, hτr]
    · have h1 : e t = r := ht
      rw [he, g0.mark hc] at h1
      exact tsub_le_iff_left.2 ((hτ.2 h1).trans (add_le_add_right (min_le_left _ _) _))
  have hfa : ∀ u, S04L2.fwdT 0 (sg r e, e) u = x (τ + min u (b - τ)) := fun u => by
    rw [fwd_apply, hsg, he, g0.mark hc]
    congr 1
    have h1 : b - a = τ - a + (b - τ) := by rw [add_comm]; exact (tsub_add_tsub_cancel hb0 ha0).symm
    show a + min _ (b - a) = _
    rw [h1, min_add_add_left, ← add_assoc, add_tsub_cancel_of_le ha0]
  have hy : ∀ u, from' x τ u = x (τ + u) := fun u => S04L2.toC_apply (by fun_prop) u
  have hbb : τ + (b - τ) = b := add_tsub_cancel_of_le hb0
  have hz : Lev.hitZero (from' x τ) = b - τ := by
    refine hitZero_eq ⟨?_, fun t ht => not_lt.1 fun hlt => ?_⟩
    · show from' x τ _ = 0
      rw [hy, hbb]; exact g0.right
    · have h1 : from' x τ t = 0 := ht
      rw [hy] at h1
      refine (g0.mid (τ + t) (lt_of_le_of_ne (ha0.trans le_self_add) fun h2 => ?_) (by rw [add_comm]; exact lt_tsub_iff_right.1 hlt)).ne' h1
      have h3 : a = τ := le_antisymm ha0 (le_self_add.trans_eq h2.symm)
      have h4 := g0.left
      rw [show invL l (l τ) = τ from h3, hτr] at h4
      exact hr.ne' h4
  have hz' : kl (S04L2.fwdT 0 (sg r e, e)) = S04L2.fwdT 0 (sg r e, e) := by
    refine (kl_self (z := b - τ) (fun t ht => ?_) fun t ht => ?_).2
    · rw [hfa, min_eq_left ht.le, ← hy]
      intro h1
      exact absurd (hz ▸ csInf_le (OrderBot.bddBelow _) h1 : b - τ ≤ t) (not_le.2 ht)
    · rw [hfa, min_eq_right ht, hbb]; exact g0.right
  rw [sh1, hz']
  ext u
  rw [kl_apply, hz, hy, hfa]

end MoT.S04B3B
