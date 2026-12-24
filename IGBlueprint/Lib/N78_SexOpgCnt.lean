import IGBlueprint.Lib.N78_SexDblLaw
import IGBlueprint.Lib.N77_2FinCor

/-!
# 78.1, `OpenPointStep` without 77.1: the numbers of visits of the two paths

`idx f w` is the set of the numbers of turns `n` such that the line `f` passes `w + 2πin`; it has as many elements as there are visits of the path to
`exp w` (`encard_times`). Two ordered lines: if the upper or lower one meets the walls of the other only in common points of both, it has fewer visits
(`fewer`); if the last visit is at a common point of both walls, it has not more visits than the other path (`not_fewer`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_SexOpg

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_2Fin
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N78_SexDbl (clock_lift deck_eq)

/-- The numbers of turns. -/
def idx (f : ℝ → ℂ) (w : ℂ) : Set ℤ := {n | deck n w ∈ range f}

variable {f h : ℝ → ℂ} {w : ℂ}

theorem deck_deck (i j : ℤ) (w : ℂ) : deck i (deck j w) = deck (j + i) w := N78_SexDbl.deck_add i j w

theorem mem_idx_deck {j n : ℤ} : deck n w ∈ range (deck j ∘ f) ↔ n - j ∈ idx f w := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have h1 : deck (-j) (deck j (f t)) = deck (-j) (deck n w) := congrArg _ ht
    rw [deck_cancel, deck_deck] at h1
    rw [h1]; congr 1
  · rintro ⟨t, ht⟩
    exact ⟨t, by show deck j (f t) = _; rw [ht, deck_deck, sub_add_cancel]⟩

theorem exp_eq_deck' {v : ℂ} (h : Complex.exp v = Complex.exp w) : ∃ n : ℤ, v = deck n w := N78_SexDbl.exp_eq_deck h

/-- **The number of visits is the number of turns.** -/
theorem encard_times {a : Passage} (ha : N34_3.ProperLine a) {A : Curve} (hA : a.packedLine.map expPacked = A) :
    (A.times (pt (Complex.exp w))).encard = (idx a.pos w).encard := by
  obtain ⟨τ, hτ, hτz⟩ := clock_lift ha hA
  rw [hτz _ (Complex.exp_ne_zero w), hτ.encard_image, ← ha.inj.encard_image]
  have hd : Function.Injective fun n : ℤ => deck n w := fun m n h => deck_eq h
  rw [← hd.encard_image (idx a.pos w)]
  congr 1
  ext v
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨n, hn⟩ := exp_eq_deck' (w := w) hs
    exact ⟨n, ⟨s, hn⟩, hn.symm⟩
  · rintro ⟨n, ⟨s, hs⟩, rfl⟩
    refine ⟨s, ?_, hs⟩
    show Complex.exp (a.pos s) = _
    rw [hs, N77_5Tips.exp_deck]

/-- The times of the visits are bounded, and there are finitely many visits. -/
theorem compact_visits (hf : ProperLine f) (w : ℂ) : IsCompact {t | Complex.exp (f t) = Complex.exp w} := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq (Complex.continuous_exp.comp hf.cont) continuous_const) ?_
  obtain ⟨b, hb⟩ := eventually_atTop.1 (hf.hi.eventually_gt_atTop w.re)
  obtain ⟨a, ha⟩ := eventually_atBot.1 (hf.lo.eventually_lt_atBot w.re)
  refine (Metric.isBounded_Icc a b).subset fun t ht => ?_
  have hre : (f t).re = w.re := by
    have h1 := congrArg norm (show Complex.exp (f t) = Complex.exp w from ht)
    rwa [Complex.norm_exp, Complex.norm_exp, Real.exp_eq_exp] at h1
  constructor
  · by_contra! hlt
    exact (ha t hlt.le).ne hre
  · by_contra! hlt
    exact (hb t hlt.le).ne' hre

theorem finite_idx (hf : ProperLine f) (w : ℂ) : (idx f w).Finite := by
  have hK := (compact_visits hf w).image (Complex.continuous_im.comp hf.cont)
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨N, hN⟩ := exists_nat_ge ((R + |w.im|) / fullTurn)
  have hT : (0 : ℝ) < fullTurn := Real.two_pi_pos
  refine (finite_Icc (-(N : ℤ)) N).subset fun n hn => ?_
  obtain ⟨t, ht⟩ := hn
  have h1 := hR _ ⟨t, by show Complex.exp (f t) = _; rw [ht, N77_5Tips.exp_deck], rfl⟩
  have h2 : (f t).im = w.im + n * fullTurn := by rw [ht]; simp [deck, mul_comm]
  change ‖(f t).im‖ ≤ R at h1
  rw [h2, Real.norm_eq_abs] at h1
  have h3 : |(n : ℝ)| * fullTurn ≤ R + |w.im| := by
    rw [show |(n : ℝ)| * fullTurn = |(n : ℝ) * fullTurn| by rw [abs_mul, abs_of_pos hT]]
    calc |(n : ℝ) * fullTurn| = |(w.im + n * fullTurn) - w.im| := by ring_nf
      _ ≤ _ := (abs_sub _ _).trans (by linarith)
  have h4 : |(n : ℝ)| ≤ N := ((le_div_iff₀ hT).2 h3).trans hN
  have h5 := abs_le.1 h4
  exact ⟨by exact_mod_cast h5.1, by exact_mod_cast h5.2⟩

/-- **Fewer visits**: the second line passes the point only where both walls pass it. -/
theorem fewer (hh : (idx h w).Nonempty) (hfin : (idx h w).Finite) (hs : ∀ n ∈ idx f w, n ∈ idx h w ∧ n - 1 ∈ idx h w) :
    (idx f w).encard < (idx h w).encard := by
  obtain ⟨m, hm, hmin⟩ := exists_min_image (idx h w) id hfin hh
  refine (hfin.subset fun n hn => (hs n hn).1).encard_lt_encard ⟨fun n hn => (hs n hn).1, fun hsub => ?_⟩
  have : m ≤ m - 1 := hmin _ (hs m (hsub hm)).2
  omega

/-- The numbers of turns of a cut line have no gap. -/
theorem idx_pred (hf : Cuts f) {m n : ℤ} (hm : m ∈ idx f w) (hn : n ∈ idx f w) (hmn : m < n) : n - 1 ∈ idx f w := by
  obtain ⟨u, hu⟩ := hm
  obtain ⟨t, ht⟩ := hn
  obtain ⟨u₁, h1⟩ := hf.next (n := n - m) (t := t) (u := u) (by omega) (by rw [ht, hu, deck_deck]; congr 1; omega)
  exact (mem_idx_deck (f := f)).1 ⟨u₁, h1.symm.trans ht⟩

theorem idx_conv (hf : Cuts f) {m : ℤ} (hm : m ∈ idx f w) : ∀ (k : ℕ) {n : ℤ}, n ∈ idx f w → m ≤ n - k → n - k ∈ idx f w := by
  intro k
  induction k with
  | zero => intro n hn _; simpa using hn
  | succ k ih =>
    intro n hn hle
    push_cast at hle ⊢
    have h1 := ih hn (by omega)
    have h2 := idx_pred hf hm h1 (by omega)
    rwa [show n - (k + 1) = n - k - 1 by ring]

/-- **The last visit has the largest or the smallest number of turns.** -/
theorem last_extreme (hf : Cuts f) {t : ℝ} {n : ℤ} (ht : f t = deck n w) (hlast : ∀ r, Complex.exp (f r) = Complex.exp w → r ≤ t) :
    (∀ m ∈ idx f w, m ≤ n) ∨ ∀ m ∈ idx f w, n ≤ m := by
  by_contra! hno
  obtain ⟨⟨m, hm, hm'⟩, ⟨k, hk, hk'⟩⟩ := hno
  have hn : n ∈ idx f w := ⟨t, ht⟩
  obtain ⟨u, hu⟩ := idx_pred hf hk hn hk'
  obtain ⟨v, hv⟩ : n + 1 ∈ idx f w := by
    have := idx_conv hf hn (m - n - 1).toNat hm (by omega)
    rwa [show m - ((m - n - 1).toNat : ℤ) = n + 1 by omega] at this
  have hvt : v ≤ t := hlast v (by rw [hv, N77_5Tips.exp_deck])
  have hne : v ≠ t := by
    rintro rfl
    have := deck_eq (hv.symm.trans ht); omega
  have c1 : f v = (deck 1 ∘ f) t := by show _ = deck 1 (f t); rw [hv, ht, deck_deck]
  have c2 : f t = (deck 1 ∘ f) u := by show _ = deck 1 (f u); rw [hu, ht, deck_deck, sub_add_cancel]
  have h1 := contact_order hf.line (proper_deck hf.line 1) hf.below c1 c2 (lt_of_le_of_ne hvt hne)
  exact absurd (hlast u (by rw [hu, N77_5Tips.exp_deck])) (not_le.2 h1)

/-- **Not more visits**: the last visit of the upper line is at a common point of both walls. -/
theorem not_fewer (hc : Core h f) (hf : Cuts f) {t : ℝ} (ht : Complex.exp (f t) = Complex.exp w)
    (hlast : ∀ r, Complex.exp (f r) = Complex.exp w → r ≤ t) (h0 : f t ∈ range h) (h1 : f t ∈ range (deck 1 ∘ h)) :
    (idx f w).encard ≤ (idx h w).encard := by
  obtain ⟨n, hn⟩ := exp_eq_deck' ht
  have hnf : n ∈ idx f w := ⟨t, hn⟩
  rw [hn] at h0 h1
  have h0' : n ∈ idx h w := h0
  have h1' : n - 1 ∈ idx h w := mem_idx_deck.1 h1
  -- between two neighbouring translates of the upper line
  have mid : ∀ m, m ∈ idx f w → m - 1 ∈ idx f w → m - 1 ∈ idx h w := by
    intro m hm hm'
    obtain ⟨s, hs⟩ := hm
    obtain ⟨s', hs'⟩ := mem_idx_deck.2 hm'
    refine mem_idx_deck.1 (N29_5Fin.mem_range_of_notMem (proper_deck hc.lf 1) ?_ ?_)
    · rw [← hs]; exact hc.hi.down hc.lg s
    · have h2 : N29_5Fin.Below (deck 1 ∘ h) (deck 1 ∘ f) := (hc.trans 1).lo
      rw [← hs']; exact h2.up (proper_deck hc.lg 1) s'
  rcases last_extreme hf hn hlast with he | he
  · refine encard_le_encard fun m hm => ?_
    rcases (he m hm).lt_or_eq with h2 | rfl
    · have h3 : m + 1 ∈ idx f w := by
        have := idx_conv hf hm (n - m - 1).toNat hnf (by omega)
        rwa [show n - ((n - m - 1).toNat : ℤ) = m + 1 by omega] at this
      have := mid (m + 1) h3 (by rwa [add_sub_cancel_right])
      rwa [add_sub_cancel_right] at this
    · exact h0'
  · have hinj : Function.Injective fun m : ℤ => m - 1 := fun a b h => by simpa using h
    rw [← hinj.encard_image (idx f w)]
    refine encard_le_encard ?_
    rintro _ ⟨m, hm, rfl⟩
    rcases (he m hm).lt_or_eq with h2 | rfl
    · exact mid m hm (idx_pred hf hnf hm h2)
    · exact h1'

end IGBlueprint.Lib.N78_SexOpg
