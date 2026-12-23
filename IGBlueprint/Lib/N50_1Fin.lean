import IGBlueprint.Lib.N50_1FinDefs
import IGBlueprint.Lib.N49_5FinPrU
import IGBlueprint.Lib.N49_5FinAsm

/-!
# Node 50.1: paired frontiers in a proper domain

`n50_1_of`: 50.1 from their 66.3. `n50_1_iff`: 50.1 is equivalent to 66.3 for the word `(d;d)`.
`critical_of_valid`: every valid cell of a branch with the word `(d;d)` is critical; no input.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N50_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2FinLaw (sign_sq outer_of_cum outer_valid)

theorem outerStep : OuterStep := by
  intro K hK s y hy hn
  have hK0 : 0 < K := by linarith
  have hl : 0 < lam K := N17_1Fin.lam_pos hK0
  refine outer_of_cum hK0 (N3_2.ordered_adj (crit K) (crit K)) hy hn ?_
  show (Word.adjacent (crit K) (crit K)).cum s.opp |y|⁻¹ = _
  rw [N3_2.cum_adjacent_side _ _ _ (inv_nonneg.2 (abs_nonneg _))]
  have h2 : s.sign * (-s.sign * lam K) / lam K = -1 := by rw [← mul_assoc, mul_neg, sign_sq]; field_simp
  rw [h2]
  cases s <;> simp [Side.select, Side.opp]

theorem wallStep : WallStep := by
  intro K u d hK hcl h s x hx hn
  have hK0 : 0 < K := by linarith
  have hl : 0 < lam K := N17_1Fin.lam_pos hK0
  -- the wall data, as steps
  have hs : ∀ (t : Side) (z : ℝ), z ∈ t.ray → z ∉ d.b.changes → d.chart u (realPt z) ≠ pole → d.b.value z = -t.sign * lam K := by
    intro t z hz hzn hp
    by_cases hj : z ∈ d.genuine u
    · have h3 : d.chart u (realPt z) ∈ frontier half := interior_subset (s := {x : ℝ | d.chart u (realPt x) ∈ frontier half}) hj
      obtain ⟨y, hy⟩ : ∃ y : ℝ, d.chart u (realPt z) = realPt y := by
        rcases N17_2Far.frontier_half_cases h3 with e | ⟨a, e⟩
        · exact absurd e hp
        · exact ⟨a, e⟩
      obtain ⟨k1, k2⟩ := h.2.2.2.2.1 z hj y hy
      have hyn : y ∉ ((criticalPair K).outerSteps K).changes := fun hh => hzn (k1 hh)
      have hy0 : y ≠ 0 := fun e => hyn (e ▸ Finset.mem_insert_self _ _)
      obtain ⟨r, hr⟩ : ∃ r : Side, y ∈ r.ray := N9_3Fin.sign_pos_or hy0
      have e1 : d.b.value z = -r.sign * lam K := (k2 hzn).trans (outerStep K hK r y hr hyn)
      have b1 := (N49_5Fin.value_bd hK0 h.1 h.2.1 h.2.2.1 hz hzn).2
      rw [e1] at b1 ⊢
      cases t <;> cases r <;> simp only [Side.sign] at b1 ⊢ <;> linarith
    · exact (h.2.2.2.2.2.1 t z hz hzn hj).1
  by_cases hp : d.chart u (realPt x) = pole
  · -- move to a point near `x`
    have ho : IsOpen (s.ray ∩ (d.b.changes : Set ℝ)ᶜ) := by
      refine IsOpen.inter ?_ d.b.changes.finite_toSet.isClosed.isOpen_compl
      exact isOpen_lt continuous_const (continuous_const.mul continuous_id)
    obtain ⟨ε, he, hball⟩ := Metric.isOpen_iff.1 ho x ⟨hx, hn⟩
    obtain ⟨y, hyN, hy⟩ := (hcl.dense_compl ℝ).exists_mem_open Metric.isOpen_ball ⟨x, Metric.mem_ball_self he⟩
    rw [N47_2FinLaw.valid_const h.1 (convex_ball x ε).isPreconnected (disjoint_left.2 fun z hz => (hball hz).2) x (Metric.mem_ball_self he) y hy]
    exact hs s y (hball hy).1 (hball hy).2 hyN
  · exact hs s x hx hn hp

theorem critStep : CritStep := by
  intro K d hK hb h
  have hK0 : 0 < K := by linarith
  have hcum : ∀ s r, 0 ≤ r → (d.b.innerWord K).cum s r = crit K := by
    intro s r hr
    obtain ⟨q, hq, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (N42_1Fin.cum_right (d.b.innerWord K) s r)
    have hinj : Function.Injective fun t : ℝ => s.opp.sign * t⁻¹ := fun a b e => by
      have h0 : s.opp.sign ≠ 0 := by cases s <;> simp [Side.opp, Side.sign]
      exact inv_injective (mul_left_cancel₀ h0 e)
    have hF : ((fun t : ℝ => s.opp.sign * t⁻¹) ⁻¹' (d.b.changes : Set ℝ)).Finite := d.b.changes.finite_toSet.preimage hinj.injOn
    obtain ⟨t, ht, htn⟩ := ((Ioo_infinite hq).sdiff hF).nonempty
    have ht0 : 0 < t := lt_of_le_of_lt hr ht.1
    have hray : s.opp.sign * t⁻¹ ∈ s.opp.ray := by
      show 0 < s.opp.sign * (s.opp.sign * t⁻¹)
      rw [← mul_assoc, sign_sq, one_mul]; exact inv_pos.2 ht0
    have h1 := N49_5Fin.cum_wall hK0 hb hray htn (h _ _ hray htn)
    have h2 : |(s.opp.sign * t⁻¹)⁻¹| = t := by
      cases s <;> simp [Side.opp, Side.sign, abs_of_pos ht0]
    have h3 : s.opp.opp = s := by cases s <;> rfl
    rw [h2, h3] at h1
    exact (hsub ht).symm.trans h1
  refine ⟨hcum, ?_⟩
  have ho := N47_2Fin.Wal.inner_ordered (K := K) d.b
  have ha := N3_2.ordered_adj (crit K) (crit K)
  refine N33_1FinBd.paired_eq_of_heights hK0 ho ha (S := {0} ∪ (d.b.innerWord K).marks ∪ (Word.adjacent (crit K) (crit K)).marks)
    (((finite_singleton _).union (N47_2FinLaw.marks_finite _)).union (N47_2FinLaw.marks_finite _)) fun y hy => ?_
  simp only [mem_union, not_or, mem_singleton_iff] at hy
  obtain ⟨⟨y0, y1⟩, y2⟩ := hy
  obtain ⟨s, hs⟩ : ∃ s : Side, y ∈ s.ray := N9_3Fin.sign_pos_or y0
  show (d.b.innerWord K).heights K y = (Word.adjacent (crit K) (crit K)).heights K y
  rw [N42_1Fin.heights_cum ho hs y1, N42_1Fin.heights_cum ha hs y2, hcum s _ (abs_nonneg _), N3_2.cum_adjacent_side _ _ _ (abs_nonneg _)]
  cases s <;> rfl

/-- **Every valid cell of a branch with the word `(d;d)` is critical**, also if it carries an interval of the original line. -/
theorem critical_of_valid {K : ℝ} {u : ℂ} {Z : BankPair} {C : Chamber} {d : RoundCell} (hK : 4 < K) (hu : u ∈ H)
    (h : d.coverValid K (criticalPair K) u Z C) : criticalDisk K d :=
  critStep K d hK h.2.2.2.1.1
    (wallStep K u (d.projected u) hK (N57_2Fin.chart_count hu h.1.1.2 pole) h.2.2.2.1)

/-- **The product law of the word `(d;d)` is the critical one.** -/
theorem criticalProduct_of {K : ℝ} {u : ℂ} (hK : 4 < K) (hu : u ∈ H) (h : properProduct K (criticalPair K) u) :
    criticalProduct K (criticalPair K) u := by
  obtain ⟨J, h1, h2⟩ := h
  refine ⟨J, h1, h2.mono fun Z hZ => ?_⟩
  obtain ⟨D, hD⟩ := hZ
  exact ⟨D, hD, fun C hC => critical_of_valid hK hu (hD.1.1 C hC).1⟩

/-- **50.1 is 66.3 for the word `(d;d)`.** -/
theorem n50_1_iff : Statement ↔ Used66_3 :=
  ⟨fun h K u hK hu => (h K u hK hu).1, fun h K u hK hu => ⟨h K u hK hu, criticalProduct_of hK.1 hu (h K u hK hu).2.1⟩⟩

theorem used_of (h : Open66_3) : Used66_3 := fun K u hK hu =>
  h K _ u hK (N49_5Fin.branching_of hK (.inr rfl)) hu

/-- **Node 50.1** from 66.3, both. -/
theorem n50_1_of (h66 : Open66_3) : Statement := n50_1_iff.2 (used_of h66)

/-- **50.1 from the parts of 66.3**: the shape of the banks, the match with the glued banks, 65.4, the product law, and the backward crossing. -/
theorem n50_1_of_parts
    (hShape : ∀ (K : ℝ) (u : ℂ), narrow K → u ∈ H → liftedGeometry K (criticalPair K) u)
    (hMatch : ∀ (K : ℝ) (u : ℂ), narrow K → u ∈ H → ∀ᵐ g ∂(criticalPair K).field K, ∀ s : Side,
      (geometricBanks K (criticalPair K) u g s).map (coverOut u) = parentArm (fusedAt K (criticalPair K) g u) s)
    (h654 : N65_4Fin.Statement)
    (hProd : ∀ (K : ℝ) (u : ℂ), narrow K → u ∈ H → properProduct K (criticalPair K) u)
    (hBack : ∀ (K : ℝ) (u : ℂ), narrow K → u ∈ H → ∀ᵐ g ∂(criticalPair K).field K,
      let Z := geometricBanks K (criticalPair K) u g
      ∀ C ∈ Z.disks, ∀ s, BackwardsOn (fullLift K (criticalPair K) u g) (Z.across C s)) : Statement := by
  refine n50_1_iff.2 fun K u hK hu => ⟨hShape K u hK hu, hProd K u hK hu, ?_⟩
  obtain ⟨⟨G, hG, hG', -⟩, -⟩ := h654 K _ u hK (N49_5Fin.branching_of hK (.inr rfl)) hu
  filter_upwards [(hShape K u hK hu).2.2, hMatch K u hK hu, hG, hBack K u hK hu] with g a b c e
  exact ⟨⟨hG' g c, b⟩, a.1.2.2.2.2.1.1, e⟩

end IGBlueprint.Lib.N50_1Fin
