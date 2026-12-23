import IGBlueprint.Lib.N47_2FinLawInh
import IGBlueprint.Lib.N57_2FinDefs

/-!
# Node 49.5, `ProdStep`: the data of a cell under a dilation

`dilS ρ b`: the dilated data. `inh_dil`: if the chart of `d` is the dilated chart of `d'`, the dilated data are inherited. `inh_same`: two data which are
inherited for one chart agree off finitely many points.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N49_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2FinLaw (inner_cum outer_valid sign_sq marks_finite)

variable {K ρ : ℝ} {b : Steps}

/-- The dilated data. -/
def dilS (ρ : ℝ) (b : Steps) : Steps := ⟨fun x => b.value (ρ * x), b.changes.image fun x => ρ⁻¹ * x⟩

theorem mem_dilS (hρ : 0 < ρ) {x : ℝ} : x ∈ (dilS ρ b).changes ↔ ρ * x ∈ b.changes := by
  unfold dilS
  constructor
  · intro h
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
    rwa [mul_inv_cancel_left₀ hρ.ne']
  · intro h
    exact Finset.mem_image.2 ⟨_, h, inv_mul_cancel_left₀ hρ.ne' x⟩

theorem dilS_valid (hρ : 0 < ρ) (h : b.valid) : (dilS ρ b).valid := fun x hx => by
  have h1 := h (ρ * x) fun h => hx ((mem_dilS hρ).2 h)
  exact (((continuous_const.mul continuous_id).tendsto x).eventually h1 :)

theorem ray_dil (hρ : 0 < ρ) {s : Side} {x : ℝ} : ρ * x ∈ s.ray ↔ x ∈ s.ray := by
  show 0 < s.sign * (ρ * x) ↔ 0 < s.sign * x
  rw [mul_left_comm]; exact mul_pos_iff_of_pos_left hρ

theorem ret_off {x : ℝ} (h0 : x ≠ 0) (hx : x ∉ b.changes) : -x⁻¹ ∉ (N19_1Cor.retS K b).changes := fun h2 => by
  rcases Finset.mem_insert.1 h2 with h3 | h3
  · exact neg_ne_zero.2 (inv_ne_zero h0) h3
  · obtain ⟨y, hy, e⟩ := Finset.mem_image.1 h3
    exact hx (inv_injective (neg_injective e) ▸ hy)

theorem ray_ne {s : Side} {x : ℝ} (h : x ∈ s.ray) : x ≠ 0 := fun e => by
  have h1 : 0 < s.sign * x := h
  rw [e, mul_zero] at h1; exact lt_irrefl _ h1

/-- The bounds of the data of a word which fills. -/
theorem value_bd (hK : 0 < K) (hb : b.valid) (hl : (b.innerWord K).legal) (hc : ∀ s r, 0 ≤ r → (b.innerWord K).cum s r ≤ crit K) {s : Side} {x : ℝ}
    (hx : x ∈ s.ray) (hn : x ∉ b.changes) : -(lam K * (crit K + 3)) < s.sign * b.value x ∧ s.sign * b.value x ≤ -lam K := by
  have h0 : 0 < lam K := N17_1Fin.lam_pos hK
  have h1 := inner_cum (K := K) hK hb hx (ret_off (ray_ne hx) hn)
  have h2 := hl.2 s.opp |x|⁻¹ (inv_nonneg.2 (abs_nonneg _))
  have h3 := hc s.opp |x|⁻¹ (inv_nonneg.2 (abs_nonneg _))
  rw [h1] at h2 h3
  have h4 : s.sign * b.value x / lam K ≤ -1 := by linarith
  have h5 : -(crit K + 3) < s.sign * b.value x / lam K := by linarith
  rw [div_le_iff₀ h0] at h4
  rw [lt_div_iff₀ h0] at h5
  exact ⟨by linarith, by linarith⟩

theorem fill_of_bd (hK : 0 < K) (hb : b.valid)
    (h : ∀ (s : Side) (x : ℝ), x ∈ s.ray → x ∉ b.changes → -(lam K * (crit K + 3)) < s.sign * b.value x ∧ s.sign * b.value x ≤ -lam K) :
    (b.innerWord K).legal ∧ ∀ s r, 0 ≤ r → (b.innerWord K).cum s r ≤ crit K := by
  have hfill : (b.innerWord K).filling K := by
    rw [N47_2Fin.Wal.inner_eq]
    refine N19_1Cor.fill_of_bounds hK hb b.changes.finite_toSet (fun ξ hξ hn => ?_) fun ξ hξ hn => ?_
    · have h1 := h .left ξ (by show 0 < (-1 : ℝ) * ξ; linarith) hn
      have h2 : Side.left.sign = -1 := rfl
      rw [h2] at h1
      exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
    · have h1 := h .right ξ (by show 0 < (1 : ℝ) * ξ; linarith) hn
      have h2 : Side.right.sign = 1 := rfl
      rw [h2, one_mul] at h1
      exact h1
  exact ⟨hfill.1, hfill.2⟩

theorem cum_wall (hK : 0 < K) (hb : b.valid) {s : Side} {x : ℝ} (hx : x ∈ s.ray) (hn : x ∉ b.changes) (hv : b.value x = -s.sign * lam K) :
    (b.innerWord K).cum s.opp |x⁻¹| = crit K := by
  have hl : 0 < lam K := N17_1Fin.lam_pos hK
  have h1 := inner_cum (K := K) hK hb hx (ret_off (ray_ne hx) hn)
  rw [abs_inv, h1, hv]
  have h2 : s.sign * (-s.sign * lam K) / lam K = -1 := by rw [← mul_assoc, mul_neg, sign_sq]; field_simp
  rw [h2]; ring

/-- If all sides are walks, the law of the path is the critical one. -/
theorem chordal_wall (hK : 0 < K) (hb : b.valid) (h : ∀ (s : Side) (x : ℝ), x ∈ s.ray → x ∉ b.changes → b.value x = -s.sign * lam K) :
    chordal K (b.innerWord K) = adjLaw K (crit K) (crit K) := by
  have ho := N47_2Fin.Wal.inner_ordered (K := K) b
  have ha := N3_2.ordered_adj (crit K) (crit K)
  show chordal K (b.innerWord K) = chordal K (.adjacent (crit K) (crit K))
  rw [← N15_6.paired_fst hK ho, ← N15_6.paired_fst hK ha]
  congr 1
  have hinv : Function.Injective fun y : ℝ => -y⁻¹ := fun a b h => inv_injective (neg_injective h)
  refine N33_1FinBd.paired_eq_of_heights hK ho ha (S := {0} ∪ (b.innerWord K).marks ∪ (Word.adjacent (crit K) (crit K)).marks ∪
    (fun y : ℝ => -y⁻¹) ⁻¹' (b.changes : Set ℝ)) ((((finite_singleton _).union (marks_finite _)).union (marks_finite _)).union
      ((Finset.finite_toSet _).preimage hinv.injOn)) fun y hy => ?_
  simp only [mem_union, not_or, mem_singleton_iff, mem_preimage, Finset.mem_coe] at hy
  obtain ⟨⟨⟨y0, y1⟩, y2⟩, y3⟩ := hy
  obtain ⟨s, hs⟩ : ∃ s : Side, -y⁻¹ ∈ s.ray := N9_3Fin.sign_pos_or (neg_ne_zero.2 (inv_ne_zero y0))
  have hy' : y ∈ s.opp.ray := by
    have h1 : 0 < s.sign * -y⁻¹ := hs
    show 0 < s.opp.sign * y
    have h2 : s.opp.sign = -s.sign := by cases s <;> simp [Side.opp, Side.sign]
    have h3 : s.opp.sign * y = s.sign * -y⁻¹ * y ^ 2 := by rw [h2]; field_simp
    rw [h3]; positivity
  have h4 : (b.innerWord K).cum s.opp |y| = crit K := by
    have := cum_wall hK hb hs y3 (h s _ hs y3)
    rwa [inv_neg, inv_inv, abs_neg] at this
  rw [N42_1Fin.heights_cum ho hy' y1, N42_1Fin.heights_cum ha hy' y2, h4, N3_2.cum_adjacent_side _ _ _ (abs_nonneg _)]
  cases s <;> rfl

variable {d d' : RoundCell} {w : Word} {u v : ℂ}

/-- **The dilated data are inherited.** -/
theorem inh_dil (hK : 0 < K) (hρ : 0 < ρ) (hf : ∀ x : ℝ, d.chart u (realPt x) = d'.chart v (realPt (ρ * x))) (hb : d.b = dilS ρ d'.b)
    (h : d'.inherits K w v) : d.inherits K w u := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hg : d.genuine u = (fun x => ρ * x) ⁻¹' d'.genuine v := by
    have hh : IsOpenMap fun x : ℝ => ρ * x := (Homeomorph.mulLeft₀ ρ hρ.ne').isOpenMap
    unfold RoundCell.genuine
    rw [hh.preimage_interior_eq_interior_preimage (continuous_const.mul continuous_id)]
    congr 1; ext x; show d.chart u (realPt x) ∈ frontier half ↔ d'.chart v (realPt (ρ * x)) ∈ frontier half; rw [hf]
  have hfr : ∀ x, x ∈ frontier (d.genuine u) → ρ * x ∈ frontier (d'.genuine v) := fun x hx => by
    have hh : IsOpenMap fun x : ℝ => ρ * x := (Homeomorph.mulLeft₀ ρ hρ.ne').isOpenMap
    rw [hg, ← hh.preimage_frontier_eq_frontier_preimage (continuous_const.mul continuous_id)] at hx
    exact hx
  have hv := dilS_valid hρ h1
  have hbd : ∀ (s : Side) (x : ℝ), x ∈ s.ray → x ∉ (dilS ρ d'.b).changes →
      -(lam K * (crit K + 3)) < s.sign * (dilS ρ d'.b).value x ∧ s.sign * (dilS ρ d'.b).value x ≤ -lam K := fun s x hx hn =>
    value_bd hK h1 h2 h3 ((ray_dil hρ).2 hx) fun hh => hn ((mem_dilS hρ).2 hh)
  obtain ⟨k1, k2⟩ := fill_of_bd hK hv hbd
  have hwall : ∀ (s : Side) (x : ℝ), x ∈ s.ray → x ∉ (dilS ρ d'.b).changes → x ∉ d.genuine u → (dilS ρ d'.b).value x = -s.sign * lam K := fun s x hx hn hj =>
    (h6 s (ρ * x) ((ray_dil hρ).2 hx) (fun hh => hn ((mem_dilS hρ).2 hh)) fun hh => hj (by rw [hg]; exact hh)).1
  unfold RoundCell.inherits
  rw [hb]
  refine ⟨hv, k1, k2, fun x hx => (mem_dilS hρ).2 (h4 (hfr x hx)), fun x hx y hy => ?_, fun s x hx hn hj => ?_, fun hj => ?_⟩
  · rw [hf] at hy
    rw [hg] at hx
    obtain ⟨a1, a2⟩ := h5 (ρ * x) hx y hy
    exact ⟨fun hh => (mem_dilS hρ).2 (a1 hh), fun hn => a2 fun hh => hn ((mem_dilS hρ).2 hh)⟩
  · exact ⟨hwall s x hx hn hj, cum_wall hK hv hx hn (hwall s x hx hn hj)⟩
  · refine chordal_wall hK hv fun s x hx hn => hwall s x hx hn ?_
    have hj' : d.genuine u = ∅ := hj
    rw [hj']; exact notMem_empty x

/-- **Two inherited data agree.** -/
theorem inh_same (hf : ∀ x : ℝ, d.chart u (realPt x) = d'.chart v (realPt x)) (hcl : ∀ x : ℝ, d.chart u (realPt x) ∈ frontier half → d.chart u (realPt x) ≠ pole)
    (h : d.inherits K w u) (h' : d'.inherits K w v) : ∀ x, x ≠ 0 → x ∉ d.b.changes → x ∉ d'.b.changes → d.b.value x = d'.b.value x := by
  intro x h0 h1 h2
  have hg : d.genuine u = d'.genuine v := by unfold RoundCell.genuine; simp only [hf]
  by_cases hx : x ∈ d.genuine u
  · have h3 : d.chart u (realPt x) ∈ frontier half := interior_subset (s := {x : ℝ | d.chart u (realPt x) ∈ frontier half}) hx
    obtain ⟨y, hy⟩ : ∃ y : ℝ, d.chart u (realPt x) = realPt y := by
      rcases N17_2Far.frontier_half_cases h3 with e | ⟨t, e⟩
      · exact absurd e (hcl x h3)
      · exact ⟨t, e⟩
    rw [(h.2.2.2.2.1 x hx y hy).2 h1, (h'.2.2.2.2.1 x (hg ▸ hx) y ((hf x).symm.trans hy)).2 h2]
  · obtain ⟨s, hs⟩ : ∃ s : Side, x ∈ s.ray := N9_3Fin.sign_pos_or h0
    rw [(h.2.2.2.2.2.1 s x hs h1 hx).1, (h'.2.2.2.2.2.1 s x hs h2 fun hh => hx (hg ▸ hh)).1]

end IGBlueprint.Lib.N49_5Fin
