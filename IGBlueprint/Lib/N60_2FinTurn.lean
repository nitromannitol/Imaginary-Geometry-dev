import IGBlueprint.Lib.N60_2FinChord
import IGBlueprint.Lib.N49_3FinTop

/-!
# Node 60.2: one turn at the first separation (`TurnStep`)

`log_of_far`: a set of the unit disc which does not separate `0` from `2` has a continuous logarithm; `far_of_log` is the converse. Before
the end the logarithm `θ` along the path is a function of the point (`same_of_far`). If this were so up to the end, the whole path would
not separate. So the end was visited before with another value, and by `ChordStep` the values differ by exactly one turn.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N60_2Fin

open QuantumZipper.CA.Topo
open IGBlueprint.Lib.N49_3Fin (lift_const descend log_far)

theorem two_far {Q : Set ℂ} (h : ∀ z ∈ Q, ‖z‖ ≤ 1) : HasLogOn (fun z => z - 2) Q :=
  log_far fun z hz => (h z hz).trans_lt (by norm_num)

theorem two_notMem {Q : Set ℂ} (h : ∀ z ∈ Q, ‖z‖ ≤ 1) : (2 : ℂ) ∉ Q := fun h2 => absurd (h 2 h2) (by norm_num)

theorem log_of_far {Q : Set ℂ} (hQ : IsCompact Q) (h : ∀ z ∈ Q, ‖z‖ ≤ 1) (h2 : (2 : ℂ) ∈ connectedComponentIn Qᶜ 0) :
    HasLogOn (fun z => z) Q := by
  obtain ⟨L, hL, hL'⟩ := hasLogOn_of_not_separates hQ h2
  obtain ⟨M, hM, hM'⟩ := two_far h
  refine ⟨fun z => L z + M z, hL.add hM, fun z hz => ?_⟩
  have h3 : z - 2 ≠ 0 := sub_ne_zero.2 fun e => two_notMem h (e ▸ hz)
  rw [Complex.exp_add, hL' z hz, hM' z hz]
  show (z - 0) / (z - 2) * (z - 2) = z
  rw [div_mul_cancel₀ _ h3, sub_zero]

theorem far_of_log {Q : Set ℂ} (hQ : IsCompact Q) (h : ∀ z ∈ Q, ‖z‖ ≤ 1) (h0 : (0 : ℂ) ∉ Q) (hl : HasLogOn (fun z => z) Q) :
    (2 : ℂ) ∈ connectedComponentIn Qᶜ 0 := by
  obtain ⟨L, hL, hL'⟩ := hl
  obtain ⟨M, hM, hM'⟩ := two_far h
  refine not_separates_of_hasLogOn hQ h0 (two_notMem h) ⟨fun z => L z - M z, hL.sub hM, fun z hz => ?_⟩
  rw [Complex.exp_sub, hL' z hz, hM' z hz]
  show z / (z - 2) = (z - 0) / (z - 2)
  rw [sub_zero]

variable {γ θ : ℝ → ℂ}

/-- While the path does not separate, its logarithm is a function of the point. -/
theorem same_of_far (hθ : ContinuousOn θ (Icc 0 1)) (hγ : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (θ t) = γ t)
    (hc : ContinuousOn γ (Icc 0 1)) (hn : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : (2 : ℂ) ∈ connectedComponentIn (γ '' Icc 0 s)ᶜ 0) {t t' : ℝ} (ht : t ∈ Icc 0 s) (ht' : t' ∈ Icc 0 s) (e : γ t = γ t') :
    θ t = θ t' := by
  have hsub : Icc 0 s ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hs.2
  obtain ⟨L, hL, hL'⟩ := log_of_far (isCompact_Icc.image_of_continuousOn (hc.mono hsub))
    (by rintro _ ⟨r, hr, rfl⟩; exact hn r (hsub hr)) h
  have h1 : ∀ r ∈ Icc 0 s, L (γ r) - θ r = L (γ 0) - θ 0 := fun r hr =>
    lift_const (θ := θ) (θ' := fun r => L (γ r)) hs.1 (hθ.mono hsub) (hL.comp (hc.mono hsub) (mapsTo_image _ _))
      (fun r hr => by rw [hγ r (hsub hr)]; exact (hL' _ (mem_image_of_mem γ hr)).symm) hr
  have h2 := h1 t ht
  have h3 := h1 t' ht'
  rw [e] at h2
  linear_combination h3 - h2

theorem turnStep_of (hC : ChordStep) : TurnStep := by
  intro γ θ hθ hγ hn hpre hend
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hc : ContinuousOn γ (Icc 0 1) := (Complex.continuous_exp.comp_continuousOn hθ).congr fun t ht => (hγ t ht).symm
  have hsame : ∀ s ∈ Ico (0 : ℝ) 1, ∀ s' ∈ Ico (0 : ℝ) 1, γ s = γ s' → θ s = θ s' := fun s hs s' hs' e => by
    have hm : max s s' ∈ Ico (0 : ℝ) 1 := ⟨hs.1.trans (le_max_left _ _), max_lt hs.2 hs'.2⟩
    exact same_of_far hθ hγ hc hn ⟨hm.1, hm.2.le⟩ (hpre _ hm) ⟨hs.1, le_max_left _ _⟩ ⟨hs'.1, le_max_right _ _⟩ e
  refine ⟨hsame, ?_⟩
  -- the end was visited before, with another value
  obtain ⟨p, hp, hpe, hpn⟩ : ∃ p ∈ Ico (0 : ℝ) 1, γ p = γ 1 ∧ θ p ≠ θ 1 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨g, hg, hgγ⟩ := descend hc hθ fun t ht t' ht' e => by
      rcases ht.2.lt_or_eq with h1 | h1 <;> rcases ht'.2.lt_or_eq with h2 | h2
      · exact hsame t ⟨ht.1, h1⟩ t' ⟨ht'.1, h2⟩ e
      · subst h2; exact hcon t ⟨ht.1, h1⟩ e
      · subst h1; exact (hcon t' ⟨ht'.1, h2⟩ e.symm).symm
      · rw [h1, h2]
    refine hend (far_of_log (isCompact_Icc.image_of_continuousOn hc) (by rintro _ ⟨r, hr, rfl⟩; exact hn r hr) ?_ ⟨g, hg, ?_⟩)
    · rintro ⟨r, hr, e⟩; exact Complex.exp_ne_zero _ ((hγ r hr).trans e)
    · rintro _ ⟨t, ht, rfl⟩; show Complex.exp (g (γ t)) = γ t; rw [hgγ t ht, hγ t ht]
  have hpI : p ∈ Icc (0 : ℝ) 1 := ⟨hp.1, hp.2.le⟩
  obtain ⟨n, hθn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (((hγ 1 h1I).trans hpe.symm).trans (hγ p hpI).symm)
  have hT := Complex.two_pi_I_ne_zero
  have hn0 : n ≠ 0 := by rintro rfl; exact hpn (by rw [hθn]; simp)
  refine ⟨p, hp, hpe, ?_⟩
  -- chords of `θ` of the lengths `k` with `k ≠ 0`, `|k| < |n|`
  have hch : ∀ k : ℤ, k ≠ 0 → k ≠ n → k ≠ -n → ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, θ s + k * (2 * π * Complex.I) ≠ θ s' := by
    intro k hk hkn hkn' s hs s' hs' e
    have hg : γ s = γ s' := by rw [← hγ s hs, ← hγ s' hs', ← e, Complex.exp_periodic.int_mul k (θ s)]
    have hz : ∀ j : ℤ, (j : ℂ) * (2 * π * Complex.I) = 0 → j = 0 := fun j h => by
      exact_mod_cast (mul_eq_zero.1 h).resolve_right hT
    rcases hs.2.lt_or_eq with h1 | h1 <;> rcases hs'.2.lt_or_eq with h2 | h2
    · have h3 := hsame s ⟨hs.1, h1⟩ s' ⟨hs'.1, h2⟩ hg
      exact hk (hz k (by linear_combination e - h3))
    · subst h2
      have h3 := hsame s ⟨hs.1, h1⟩ p hp (hg.trans hpe.symm)
      exact hkn (sub_eq_zero.1 (hz (k - n) (by push_cast; linear_combination e + hθn - h3)))
    · subst h1
      have h3 := hsame s' ⟨hs'.1, h2⟩ p hp (hg.symm.trans hpe.symm)
      exact hkn' (eq_neg_of_add_eq_zero_left (hz (k + n) (by push_cast; linear_combination e - hθn + h3)))
    · subst h1; subst h2
      exact hk (hz k (by linear_combination e))
  -- a longer chord is impossible
  have key : ∀ m : ℤ, 0 < m → (n = m + 1 ∨ n = -(m + 1)) → False := by
    intro m hm hnm
    have hL : ContinuousOn (fun s => θ s / (2 * π * Complex.I)) (Icc 0 1) := hθ.div_const _
    have hconv : ∀ k : ℤ, k ≠ 0 → k ≠ n → k ≠ -n → ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
        θ s / (2 * π * Complex.I) + k ≠ θ s' / (2 * π * Complex.I) := fun k h1 h2 h3 s hs s' hs' e => by
      refine hch k h1 h2 h3 s hs s' hs' ?_
      have e' := congrArg (fun z => z * (2 * π * Complex.I)) e
      simp only [add_mul, div_mul_cancel₀ _ hT] at e'
      exact e'
    have h1 := hC _ m hL hm (by simpa using hconv 1 one_ne_zero (by omega) (by omega)) (hconv m hm.ne' (by omega) (by omega))
    rcases hnm with h | h
    · refine h1 p hpI 1 h1I ?_
      rw [hθn, h, add_div, mul_div_assoc, div_self hT]; push_cast; ring
    · refine h1 1 h1I p hpI ?_
      rw [hθn, h, add_div, mul_div_assoc, div_self hT]; push_cast; ring
  rcases lt_trichotomy n 0 with h | h | h
  · by_cases h1 : n = -1
    · right; rw [hθn, h1]; push_cast; ring
    · exact (key (-n - 1) (by omega) (Or.inr (by ring))).elim
  · exact absurd h hn0
  · by_cases h1 : n = 1
    · left; rw [hθn, h1]; push_cast; ring
    · exact (key (n - 1) (by omega) (Or.inl (by ring))).elim

theorem turnStep : TurnStep := turnStep_of chordStep

end IGBlueprint.Lib.N60_2Fin
