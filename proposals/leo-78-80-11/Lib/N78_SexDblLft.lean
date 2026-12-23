import IGBlueprint.Lib.N77_5Tips
import IGBlueprint.Lib.N78_LshFinCrv

/-!
# 78.1, `DoublePointStep`: the lifts of a double point

`clock_lift`: the visits of a path to a point `z ≠ 0` are the visits of its lift to the logarithms of `z`.
`two_lifts`: if the first path visits `z` exactly two times, the logarithms of `z` are the translates of one point `w`, and `w + 2πin` is on the
translates `n` and `n + 1` of the lift and on no other one (between two translates further apart there would be a third visit).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N78_SexDbl

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5Tips

/-! ### Visits of a path and of its lift -/

theorem clock_lift {a : Passage} (ha : N34_3.ProperLine a) {A : Curve} (hA : a.packedLine.map expPacked = A) :
    ∃ τ : ℝ → ℝ, Function.Injective τ ∧ ∀ z : ℂ, z ≠ 0 → A.times (pt z) = τ '' {s | Complex.exp (a.pos s) = z} := by
  obtain ⟨g, hg, hgv⟩ := lift_raw ha hA
  set F : ℝ → Sph := fun u => expPacked (N34_3.lineFun a u) with hF
  have hAF : Curve.ofFun F = A := by rw [hg]; exact N1_2.ofFun_eq_ofRaw (q := g) hgv
  have hFc : ContinuousOn F (Icc 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (Icc (0:ℝ) 1).domRestrict F = g := funext fun u => (hgv u).symm
    rw [this]; exact g.continuous
  have mid : ∀ u ∈ Ioo (0:ℝ) 1, F u = pt (Complex.exp (a.pos (N34_3.logit u))) := fun u hu => by
    show expPacked (N34_3.lineFun a u) = _
    rw [N34_3.lineFun_mid a hu, N34_3.expPacked_packed_gap]
  have hm : N78_LshFin.Moves F := by
    intro s t hs hst ht hc
    have hsub : Ioo s t ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo hs ht
    obtain ⟨r, hr⟩ := nonempty_Ioo.2 hst
    have hcount : (Ioo s t).Countable := by
      refine MapsTo.countable_of_injOn (f := fun t => a.pos (N34_3.logit t))
        (t := {w | Complex.exp w = Complex.exp (a.pos (N34_3.logit r))}) (fun u hu => ?_) ?_ (countable_log (Complex.exp_ne_zero _))
      · have h1 := (hc u (Ioo_subset_Icc_self hu)).trans (hc r (Ioo_subset_Icc_self hr)).symm
        rw [mid u (hsub hu), mid r (hsub hr)] at h1
        exact OnePoint.coe_injective h1
      · exact fun u hu v hv h => N34_3.logit_injOn (hsub hu) (hsub hv) (ha.inj h)
    exact absurd (Cardinal.Real.Ioo_countable_iff.1 hcount) (not_le.2 hst)
  obtain ⟨φ, h1, h2, -, -, h5, h6⟩ := N78_LshFin.clock_strict hFc hm
  rw [hAF] at h6
  choose κ hκ hκl using N34_3.logit_surj
  refine ⟨fun s => φ (κ s), fun s t h => ?_, fun z hz => ?_⟩
  · have := h1.injOn (Ioo_subset_Icc_self (hκ s)) (Ioo_subset_Icc_self (hκ t)) h
    rw [← hκl s, ← hκl t, this]
  · ext t
    constructor
    · rintro ⟨ht, h⟩
      obtain ⟨u, hu, rfl⟩ := h5 t ht
      rw [h6 u hu] at h
      obtain ⟨k1, k2⟩ := raw_value (a := a) (u := ⟨u, hu⟩) hz h
      refine ⟨N34_3.logit u, k2, ?_⟩
      show φ (κ (N34_3.logit u)) = φ u
      rw [N34_3.logit_injOn (hκ _) k1 (hκl _)]
    · rintro ⟨s, hs, rfl⟩
      have hI := Ioo_subset_Icc_self (hκ s)
      refine ⟨h2 hI, ?_⟩
      show A.run (φ (κ s)) = _
      rw [h6 _ hI, mid _ (hκ s), hκl s, hs]

/-! ### Translates -/

theorem deck_add (i j : ℤ) (w : ℂ) : deck i (deck j w) = deck (j + i) w := by
  unfold deck; push_cast; ring

theorem deck_eq {i j : ℤ} {w : ℂ} (h : deck i w = deck j w) : i = j := by
  unfold deck at h
  have hT : (fullTurn : ℂ) ≠ 0 := by unfold fullTurn; exact_mod_cast Real.two_pi_pos.ne'
  have h1 := mul_left_cancel₀ hT (mul_right_cancel₀ Complex.I_ne_zero (add_left_cancel h))
  exact_mod_cast h1

theorem exp_eq_deck {w v : ℂ} (h : Complex.exp w = Complex.exp v) : ∃ n : ℤ, w = deck n v := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  exact ⟨n, by rw [hn]; unfold deck fullTurn; push_cast; ring⟩

/-- A point in the closure of both sides is on the line. -/
theorem on_line {a : Passage} (ha : N34_3.ProperLine a) {w : ℂ} (h1 : w ∈ closure a.above) (h2 : w ∈ closure a.below) : w ∈ range a.pos := by
  by_contra h
  exact disjoint_left.1 (sides ha).2.2.1 (mem_above_of_closure ha h1 h) (mem_below_of_closure ha h2 h)

section
variable {a b : Passage} (ha : N34_3.ProperLine a) (h : Ordered a b)
include ha h

theorem below_later {i j : ℤ} (hij : i ≤ j) : range (a.translate i).pos ⊆ closure (a.translate j).below := by
  have mb : Monotone fun i : ℤ => (a.translate i).below := monotone_int_of_le_succ fun i => (h i).1.1.trans (h i).2.1
  exact fun y hy => closure_mono (mb hij) ((sides (translate_line ha i)).2.2.2.2 hy).2

theorem above_earlier {i j : ℤ} (hij : j ≤ i) : range (a.translate i).pos ⊆ closure (a.translate j).above := by
  have ma : Antitone fun i : ℤ => (a.translate i).above := antitone_int_of_succ_le fun i => (h i).2.2.1.trans (h i).1.2.1
  exact fun y hy => closure_mono (ma hij) ((sides (translate_line ha i)).2.2.2.2 hy).1

omit ha in
/-- The second line passes each common point of the translates 0 and 1. -/
theorem pinched (hb : N34_3.ProperLine b) {w : ℂ} (h0 : w ∈ range a.pos) (h1 : w ∈ range (a.translate 1).pos) : w ∈ range b.pos := by
  have k := h 0
  simp only [translate_zero, zero_add] at k
  exact on_line hb (k.2.2.2.2 h1) (k.1.2.2.1 h0)

/-- The second line is off the translates which are not neighbours. -/
theorem far {w : ℂ} (hwb : w ∈ range b.pos) {n : ℤ} (hwn : w ∈ range (a.translate n).pos) :
    (1 ≤ n → w ∈ range (a.translate 1).pos) ∧ (n ≤ 0 → w ∈ range a.pos) := by
  have k := h 0
  simp only [translate_zero, zero_add] at k
  refine ⟨fun hn => on_line (translate_line ha 1) (above_earlier ha h hn hwn) (k.2.2.2.1 hwb), fun hn => on_line ha (k.1.2.2.2 hwb) ?_⟩
  have := below_later ha h hn hwn
  rwa [translate_zero] at this

theorem two_lifts_aux {z : ℂ} {s₁ s₂ : ℝ} (hS : {s | Complex.exp (a.pos s) = z} = {s₁, s₂}) {m : ℤ} (hm : 0 < m)
    (e : a.pos s₂ = deck m (a.pos s₁)) :
    ∃ w : ℂ, Complex.exp w = z ∧ ∀ n j : ℤ, deck n w ∈ range (a.translate j).pos ↔ j = n ∨ j = n + 1 := by
  have m1 : m = 1 := by
    by_contra hne
    have k0 : a.pos s₂ ∈ range (a.translate 0).pos := by rw [translate_zero]; exact mem_range_self _
    have km : a.pos s₂ ∈ range (a.translate m).pos := ⟨s₁, e.symm⟩
    obtain ⟨s, hs⟩ := on_line (translate_line ha 1) (above_earlier ha h (by omega : (1:ℤ) ≤ m) km) (below_later ha h zero_le_one k0)
    change deck 1 (a.pos s) = _ at hs
    have hz : Complex.exp (a.pos s₂) = z := by
      have : s₂ ∈ {s | Complex.exp (a.pos s) = z} := by rw [hS]; exact Or.inr rfl
      exact this
    have hsS : s ∈ {s | Complex.exp (a.pos s) = z} := by
      show Complex.exp (a.pos s) = z
      rw [← exp_deck 1, hs, hz]
    rw [hS] at hsS
    rcases hsS with rfl | rfl
    · rw [e] at hs; exact hne (deck_eq hs).symm
    · have h2 : deck 1 (a.pos s) = deck 0 (a.pos s) := by rw [hs]; simp [deck]
      exact absurd (deck_eq h2) one_ne_zero
  subst m1
  refine ⟨a.pos s₂, ?_, fun n j => ⟨?_, ?_⟩⟩
  · have : s₂ ∈ {s | Complex.exp (a.pos s) = z} := by rw [hS]; exact Or.inr rfl
    exact this
  · rintro ⟨s, hs⟩
    change deck j (a.pos s) = _ at hs
    have hz : Complex.exp (a.pos s₂) = z := by
      have : s₂ ∈ {s | Complex.exp (a.pos s) = z} := by rw [hS]; exact Or.inr rfl
      exact this
    have hsS : s ∈ {s | Complex.exp (a.pos s) = z} := by
      show Complex.exp (a.pos s) = z
      rw [← exp_deck j, hs, exp_deck, hz]
    rw [hS] at hsS
    rcases hsS with rfl | rfl
    · rw [e, deck_add] at hs
      right; have := deck_eq hs; omega
    · exact Or.inl (deck_eq hs)
  · rintro (rfl | rfl)
    · exact ⟨s₂, rfl⟩
    · exact ⟨s₁, by rw [e, deck_add, add_comm]; rfl⟩

/-- **The lifts of a double point.** -/
theorem two_lifts {z : ℂ} {s₁ s₂ : ℝ} (hne : s₁ ≠ s₂) (hS : {s | Complex.exp (a.pos s) = z} = {s₁, s₂}) :
    ∃ w : ℂ, Complex.exp w = z ∧ ∀ n j : ℤ, deck n w ∈ range (a.translate j).pos ↔ j = n ∨ j = n + 1 := by
  have h1 : Complex.exp (a.pos s₁) = z := (hS ▸ Or.inl rfl : s₁ ∈ {s | Complex.exp (a.pos s) = z})
  have h2 : Complex.exp (a.pos s₂) = z := (hS ▸ Or.inr rfl : s₂ ∈ {s | Complex.exp (a.pos s) = z})
  obtain ⟨m, hm⟩ := exp_eq_deck (h2.trans h1.symm)
  rcases lt_trichotomy m 0 with h0 | h0 | h0
  · refine two_lifts_aux ha h (s₁ := s₂) (s₂ := s₁) (m := -m) (by rw [hS, pair_comm]) (by omega) ?_
    rw [hm, deck_add, add_neg_cancel]; simp [deck]
  · refine absurd (ha.inj ?_) hne.symm
    rw [hm, h0]; simp [deck]
  · exact two_lifts_aux ha h hS h0 hm
end

end IGBlueprint.Lib.N78_SexDbl
