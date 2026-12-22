import IGBlueprint.Lib.ExtMillerWuGi
import InteractingSLE.Spec.Restart.FCK2BdryVisit

/-!
# Miller–Wu, intersection dimension: legal data which agree with given data where the lines can go
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory Metric
open InteractingSLE
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N5_2Fin

variable {k θ θ₁ θ₂ ρ : ℝ} {b : Steps}

theorem finset_out (J : Finset ℝ) (r : ℝ) {F : Filter ℝ} (hF : F ≤ 𝓝[≠] r) : ∀ᶠ y in F, y ∉ J := by
  have h1 : ((J : Set ℝ) \ {r})ᶜ ∈ 𝓝 r := (J.finite_toSet.sdiff.isClosed.isOpen_compl).mem_nhds (by simp)
  have h2 : ∀ᶠ y in 𝓝[≠] r, y ∉ J := by
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with y h3 h4 h5
    exact h3 ⟨h5, h4⟩
  exact hF h2

/-- Admissible heights on the two half-lines give a legal word. -/
theorem legal_of_heights (hk : 0 < k) (hb : b.valid) (hR : ∀ y, 0 < y → y ∉ b.changes → -lam k < b.value y + θ * chi k)
    (hL : ∀ y, y < 0 → y ∉ b.changes → b.value y + θ * chi k < lam k) : (b.word k 0 θ).legal := by
  have hl : 0 < lam k := Sec4.sleLambda_pos hk
  refine ⟨word_ordered b k 0 θ, fun s r hr => ?_⟩
  have h := cum_out hk hb 0 θ s hr
  cases s
  · have hF : 𝓝[<] (-r) ≤ 𝓝[≠] (-r) := nhdsWithin_mono _ fun y hy => ne_of_lt hy
    obtain ⟨y, h1, h2, h3⟩ := (((eventually_limL hb (-r)).mono fun _ h => h.2).and ((finset_out b.changes (-r) hF).and self_mem_nhdsWithin)).exists
    have h4 := hL y (by have : y < -r := h3; linarith) h2
    have h5 : -1 * lam k * (1 + (b.word k 0 θ).cum .left r) = limL b.value (-1 * r + 0) + θ * chi k := h
    rw [show -1 * r + 0 = -r by ring, ← h1] at h5
    by_contra h6
    nlinarith [not_lt.1 h6]
  · have hF : 𝓝[>] r ≤ 𝓝[≠] r := nhdsWithin_mono _ fun y hy => ne_of_gt hy
    obtain ⟨y, h1, h2, h3⟩ := (((eventually_limR hb r).mono fun _ h => h.2).and ((finset_out b.changes r hF).and self_mem_nhdsWithin)).exists
    have h4 := hR y (lt_of_le_of_lt hr h3) h2
    have h5 : 1 * lam k * (1 + (b.word k 0 θ).cum .right r) = limR b.value (1 * r + 0) + θ * chi k := h
    rw [show 1 * r + 0 = r by ring, ← h1] at h5
    by_contra h6
    nlinarith [not_lt.1 h6]

/-- The four seed inequalities. -/
structure Seeds (k : ℝ) (b : Steps) (θ₁ θ₂ : ℝ) : Prop where
  r1 : -lam k < limR b.value 0 + θ₁ * chi k
  r2 : -lam k < limR b.value 0 + θ₂ * chi k
  l1 : limL b.value 0 + θ₁ * chi k < lam k
  l2 : limL b.value 0 + θ₂ * chi k < lam k

/-- Two-valued data with the heights at the seed. -/
theorem Seeds.leg (S : Seeds k b θ₁ θ₂) (hk : flowing k) (h1 : -2 < ρ) (h2 : ρ < k / 2 - 2)
    (ha : (θ₂ - θ₁) * QuantumZipper.chiC k = lam k * (ρ + 2)) :
    Leg k (two (b.value 0) (limL b.value 0) (limR b.value 0)) θ₁ θ₂ ρ := by
  have e1 : ∀ y : ℝ, 0 < y → (two (b.value 0) (limL b.value 0) (limR b.value 0)).value y = limR b.value 0 := fun y hy =>
    (ite_eq_right (not_lt.2 hy.le)).trans (ite_eq_left hy)
  have e2 : ∀ y : ℝ, y < 0 → (two (b.value 0) (limL b.value 0) (limR b.value 0)).value y = limL b.value 0 := fun y hy => ite_eq_left hy
  exact ⟨hk, two_valid _ _ _, h1, h2, ha,
    legal_of_heights hk.1 (two_valid _ _ _) (fun y hy _ => by rw [e1 y hy]; exact S.r1) fun y hy _ => by rw [e2 y hy]; exact S.l1,
    legal_of_heights hk.1 (two_valid _ _ _) (fun y hy _ => by rw [e1 y hy]; exact S.r2) fun y hy _ => by rw [e2 y hy]; exact S.l2⟩

/-- Near the origin the data are two-valued. -/
theorem two_near (hb : b.valid) : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Ioo (-δ) δ, b.value x =
    (two (b.value 0) (limL b.value 0) (limR b.value 0)).value x := by
  have h1 : ∀ᶠ x in 𝓝 (0 : ℝ), b.value x = (two (b.value 0) (limL b.value 0) (limR b.value 0)).value x := by
    have h2 := eventually_nhdsWithin_iff.1 (eventually_limL hb 0)
    have h3 := eventually_nhdsWithin_iff.1 (eventually_limR hb 0)
    filter_upwards [h2, h3] with x h4 h5
    show _ = if x < 0 then _ else if 0 < x then _ else _
    split_ifs with h6 h7
    · exact (h4 h6).2
    · exact (h5 h7).2
    · rw [le_antisymm (not_lt.1 h7) (not_lt.1 h6)]
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 h1
  exact ⟨δ, hδ, fun x hx => h (by rw [Real.dist_eq, sub_zero]; exact abs_lt.2 hx)⟩

open Classical in
/-- The data with the bad intervals removed. -/
def adj (k : ℝ) (b : Steps) (θ₁ θ₂ : ℝ) : Steps :=
  ⟨fun x => if x < 0 ∧ lam k ≤ b.value x + θ₂ * chi k then -(θ₂ * chi k)
    else if 0 < x ∧ b.value x + θ₁ * chi k ≤ -lam k then -(θ₁ * chi k) else b.value x, insert 0 b.changes⟩

theorem adj_valid (hb : b.valid) : (adj k b θ₁ θ₂).valid := by
  intro y hy
  have h0 : y ≠ 0 := fun h => hy (by rw [h]; exact Finset.mem_insert_self _ _)
  have h1 := hb y fun h => hy (Finset.mem_insert_of_mem h)
  have h2 : ∀ᶠ z in 𝓝 y, (z < 0 ↔ y < 0) ∧ (0 < z ↔ 0 < y) := by
    rcases lt_or_gt_of_ne h0 with h | h
    · filter_upwards [gt_mem_nhds h] with z hz
      have hz : z < 0 := hz
      exact ⟨iff_of_true hz h, iff_of_false hz.not_gt h.not_gt⟩
    · filter_upwards [lt_mem_nhds h] with z hz
      have hz : 0 < z := hz
      exact ⟨iff_of_false hz.not_gt h.not_gt, iff_of_true hz h⟩
  filter_upwards [h1, h2] with z h3 h4
  simp only [adj, h3, h4.1, h4.2]

theorem adj_leg (hk : flowing k) (hb : b.valid) (h12 : θ₁ < θ₂) (h1 : -2 < ρ) (h2 : ρ < k / 2 - 2)
    (ha : (θ₂ - θ₁) * QuantumZipper.chiC k = lam k * (ρ + 2)) : Leg k (adj k b θ₁ θ₂) θ₁ θ₂ ρ := by
  have hl : 0 < lam k := Sec4.sleLambda_pos hk.1
  have hc : 0 < chi k := Sec4.chiC_pos hk.1 hk.2
  have hθ : θ₁ * chi k < θ₂ * chi k := mul_lt_mul_of_pos_right h12 hc
  have hR : ∀ y, 0 < y → -lam k < (adj k b θ₁ θ₂).value y + θ₁ * chi k := fun y hy => by
    show _ < (if y < 0 ∧ _ then _ else if 0 < y ∧ _ then _ else _) + _
    split_ifs with h3 h4
    · exact absurd h3.1 hy.not_gt
    · linarith
    · exact not_le.1 fun h5 => h4 ⟨hy, h5⟩
  have hL : ∀ y, y < 0 → (adj k b θ₁ θ₂).value y + θ₂ * chi k < lam k := fun y hy => by
    show (if y < 0 ∧ _ then _ else if 0 < y ∧ _ then _ else _) + _ < _
    split_ifs with h3 h4
    · linarith
    · exact absurd h4.1 hy.not_gt
    · exact not_le.1 fun h5 => h3 ⟨hy, h5⟩
  exact ⟨hk, adj_valid hb, h1, h2, ha,
    legal_of_heights hk.1 (adj_valid hb) (fun y hy _ => hR y hy) fun y hy _ => by linarith [hL y hy],
    legal_of_heights hk.1 (adj_valid hb) (fun y hy _ => by linarith [hR y hy]) fun y hy _ => hL y hy⟩

/-- Where the data are unchanged. -/
def same (k : ℝ) (b : Steps) (θ₁ θ₂ : ℝ) : Set ℝ := interior {x | b.value x = (adj k b θ₁ θ₂).value x}

theorem same_zero (S : Seeds k b θ₁ θ₂) (hb : b.valid) : (0 : ℝ) ∈ same k b θ₁ θ₂ := by
  refine mem_interior_iff_mem_nhds.2 ?_
  have h2 := eventually_nhdsWithin_iff.1 (eventually_limL hb 0)
  have h3 := eventually_nhdsWithin_iff.1 (eventually_limR hb 0)
  filter_upwards [h2, h3] with x h4 h5
  show _ = if x < 0 ∧ _ then _ else if 0 < x ∧ _ then _ else _
  rw [ite_eq_right, ite_eq_right]
  · rintro ⟨h6, h7⟩; rw [(h5 h6).2] at h7; exact absurd S.r1 (not_lt.2 h7)
  · rintro ⟨h6, h7⟩; rw [(h4 h6).2] at h7; exact absurd S.l2 (not_lt.2 h7)

theorem same_right (hb : b.valid) {x : ℝ} (hx : 0 < x) (hJ : x ∉ b.changes) (h : -lam k < limR b.value x + θ₁ * chi k) :
    x ∈ same k b θ₁ θ₂ := by
  rw [(lim_eq_of_notMem hb hJ).2] at h
  refine mem_interior_iff_mem_nhds.2 ?_
  filter_upwards [hb x hJ, lt_mem_nhds hx] with y h1 h2
  show _ = if y < 0 ∧ _ then _ else if 0 < y ∧ _ then _ else _
  rw [ite_eq_right, ite_eq_right]
  · rintro ⟨-, h7⟩; rw [h1] at h7; exact absurd h (not_lt.2 h7)
  · rintro ⟨h6, -⟩; exact h6.not_gt h2

theorem same_left (hb : b.valid) {x : ℝ} (hx : x < 0) (hJ : x ∉ b.changes) (h : limL b.value x + θ₂ * chi k < lam k) :
    x ∈ same k b θ₁ θ₂ := by
  rw [(lim_eq_of_notMem hb hJ).1] at h
  refine mem_interior_iff_mem_nhds.2 ?_
  filter_upwards [hb x hJ, gt_mem_nhds hx] with y h1 h2
  show _ = if y < 0 ∧ _ then _ else if 0 < y ∧ _ then _ else _
  rw [ite_eq_right, ite_eq_right]
  · rintro ⟨h6, -⟩; exact h6.not_gt h2
  · rintro ⟨-, h7⟩; rw [h1] at h7; exact absurd h (not_lt.2 h7)

end IGBlueprint.Lib.ExtMillerWu
