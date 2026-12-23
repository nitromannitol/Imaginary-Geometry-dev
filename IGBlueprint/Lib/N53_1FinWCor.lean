import IGBlueprint.Lib.N53_1FinWDlt
import IGBlueprint.Lib.N53_1FinWLoc

/-!
# Node 53.1, landing of the arms: the corner

`corner`: at a common point of the two walls a path between them with the offset of one of the walls follows this wall. The exact rule holds
with both walls for the same strand; the two height differences are tied by `dlt`, and the two windows leave only the value zero.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N29_13Fin
open IGBlueprint.Lib.N40_4Fin (LineP)

theorem LineP.isPath {a : Passage} (h : LineP a) : IsPath (a.project 0) :=
  N52_1Fin.line_path ⟨h.I, h.line.cont, h.line.inj, h.line.lo, h.line.hi⟩ (by rw [h.arg, h.I])

theorem proj_pos (a : Passage) : (a.project 0).pos = ex a.pos := funext fun _ => add_zero _

/-- A matched arc of the line goes over to the path. -/
theorem co_of_matched {k : ℝ} {a c : Passage} {z : ℝ → ℂ} {s t v : ℝ} (hg : Germ (ex z) c.pos t v) (pa : IsPath (a.project 0)) (pc : IsPath c)
    (hs : s ∈ (a.project 0).I) (hv : v ∈ c.I) (h : (a.project 0).matchedOut c k s v) : Co (ex a.pos) (ex z) s t := by
  obtain ⟨u, hu, w, hw, h1, h2, h3⟩ := h
  have h4 := (sameOut_iff pa pc hs hv).1 ⟨u, hu, w, hw, h1, h2, h3.1⟩
  rw [proj_pos] at h4
  exact h4.trans (Germ.symm hg).co

/-- **The corner.** -/
theorem corner {k : ℝ} (hk : flowing k) {a b c : Passage} (ha : LineP a) (hb : LineP b) {z : ℝ → ℂ} (hz : Continuous z) {s s' t v : ℝ}
    (h0 : a.pos s = z t) (h0' : b.pos s' = z t) {e : Side} (hB : Bdp a.pos b.pos e)
    (hside : ∀ᶠ u in 𝓝[<] t, z u ∈ closure (sd1 a.pos e) ∧ z u ∈ closure (sd1 b.pos e.opp) ∧ z u ≠ z t)
    (hg : Germ (ex z) c.pos t v) (pc : IsPath c) (hv : v ∈ c.I) (ho : c.offset = a.offset)
    (ho' : c.offset - b.offset = -e.sign * (period k / 2))
    (ra : ∃ (O : Window) (T : Fld O), LocalRule k (fun _ => univ) T (a.project 0) c s v)
    (rb : ∃ (O : Window) (T : Fld O), LocalRule k (fun _ => univ) T (b.project 0) c s' v) : Co (ex a.pos) (ex z) s t := by
  obtain ⟨O, T, ra⟩ := ra
  obtain ⟨O', T', rb⟩ := rb
  have pa := LineP.isPath ha
  have pb := LineP.isPath hb
  have hs : s ∈ (a.project 0).I := by show s ∈ a.I; rw [ha.I]; trivial
  have hs' : s' ∈ (b.project 0).I := by show s' ∈ b.I; rw [hb.I]; trivial
  have hP : 0 < period k := by
    have := chi_pos' hk
    show 0 < fullTurn * chi k
    unfold fullTurn; positivity
  have hχ : π * chi k = period k / 2 := by show _ = fullTurn * chi k / 2; unfold fullTurn; ring
  have hE := sign_sq e
  by_cases hin : (a.project 0).sameIn c s v
  · exact co_of_matched hg pa pc hs hv (ra.1 hin).2
  by_cases hin' : (b.project 0).sameIn c s' v
  · exfalso
    obtain ⟨j, hj⟩ := raises_of_out (pb.arc s' hs') (pc.arc v hv) ((matchedOut_iff pb pc hs' hv).1 (rb.1 hin').2)
    have hj : 0 = c.offset - b.offset + j * period k := hj
    rw [ho'] at hj
    have h1 : period k * (2 * (j : ℝ) - e.sign) = 0 := by linarith
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact hP.ne' h2
    · rcases sign_cases e with h3 | h3 <;> rw [h3] at h2
      · have : 2 * j = 1 := by have : (2 * (j : ℝ)) = 1 := by linarith
                               exact_mod_cast this
        omega
      · have : 2 * j = -1 := by have : (2 * (j : ℝ)) = -1 := by linarith
                                exact_mod_cast this
        omega
  obtain ⟨-, ⟨e₁, d₁, hd₁⟩, hr₁, -⟩ := ra.2.1 hin
  obtain ⟨-, ⟨e₂, d₂, hd₂⟩, hr₂, -⟩ := rb.2.1 hin'
  obtain ⟨Λ, hΛ⟩ := exists_sl ha.line s e
  obtain ⟨Λ', hΛ'⟩ := exists_sl hb.line s' e.opp
  obtain ⟨σ, hσ, hσ'⟩ := germ_clock hg
  obtain ⟨rfl, k1⟩ := loc_d ha hz h0 (by filter_upwards [hside] with u hu using ⟨hu.1, by rw [h0]; exact hu.2.2⟩) hg hσ hσ' hΛ hd₁
  obtain ⟨rfl, k2⟩ := loc_d hb hz h0' (by filter_upwards [hside] with u hu using ⟨hu.2.1, by rw [h0']; exact hu.2.2⟩) hg hσ hσ' hΛ' hd₂
  obtain ⟨u, k1, k2, hu⟩ := (k1.and (k2.and hside)).exists
  obtain ⟨⟨w1, -⟩, ⟨j, hj⟩, -, hz0, -⟩ := hr₁ _ _ hd₁
  obtain ⟨⟨w2, -⟩, -⟩ := hr₂ _ _ hd₂
  have hj : d₁ = c.offset - a.offset + j * period k := hj
  refine co_of_matched hg pa pc hs hv (hz0.1 ?_)
  rw [opp_sign, ho'] at *
  rw [ho, sub_self, zero_add] at hj k1
  have hχ' : -π * chi k = -(period k / 2) := by rw [← hχ]; ring
  rw [hχ'] at w1 w2
  have hD := dlt hB (h0.trans h0'.symm) hΛ hΛ' hu.1 hu.2.1 (by rw [h0]; exact hu.2.2)
  -- the difference of the two heights
  obtain ⟨i, hi0, hi⟩ : ∃ i : ℤ, 0 ≤ i ∧ d₂ = -e₁.sign * (period k / 2) + d₁ + e₁.sign * i * period k := by
    rcases hD with h1 | h1
    · refine ⟨0, le_rfl, ?_⟩
      rw [k2, k1, h1]; push_cast; ring
    · refine ⟨1, by norm_num, ?_⟩
      rw [k2, k1, h1]
      show _ = _ + _ * (fullTurn * chi k)
      push_cast; ring
  have h1 : -(1 : ℝ) < e₁.sign * j := by
    rw [hj] at w1
    have : e₁.sign * (j * period k) = (e₁.sign * j) * period k := by ring
    rw [this] at w1
    by_contra h2
    nlinarith [not_lt.1 h2]
  have h2 : e₁.sign * j + i < 1 := by
    rw [hi, hj] at w2
    have : -e₁.sign * (-e₁.sign * (period k / 2) + j * period k + e₁.sign * i * period k) =
        period k / 2 - (e₁.sign * j + i) * period k := by linear_combination (period k / 2 - i * period k) * hE
    rw [this] at w2
    by_contra h3
    nlinarith [not_lt.1 h3]
  have h3 : (0 : ℝ) ≤ i := by exact_mod_cast hi0
  have h4 : j = 0 := by
    rcases sign_cases e₁ with h5 | h5 <;> rw [h5] at h1 h2
    · have a1 : -1 < j := by have : (-1 : ℝ) < j := by linarith
                             exact_mod_cast this
      have a2 : j < 1 := by have : (j : ℝ) < 1 := by linarith
                            exact_mod_cast this
      omega
    · have a1 : j < 1 := by have : (j : ℝ) < 1 := by linarith
                            exact_mod_cast this
      have a2 : -1 < j := by have : (-1 : ℝ) < j := by linarith
                             exact_mod_cast this
      omega
  rw [hj, h4]; simp

end IGBlueprint.Lib.N53_1Fin
