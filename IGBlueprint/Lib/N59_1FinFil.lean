import IGBlueprint.Lib.N59_1FinCol
import IGBlueprint.Lib.N74_1Cross

/-!
# Node 59.1: filled neighbourhoods of a piece of a path

`compl_component`: the complement of a component of the complement of a connected closed set is connected. `exists_fill`: a compact
connected set `Y` in the closed half-plane, which meets the real line in an interval `[0, m]` on one side, lies in a compact
connected set `K`, symmetric and without holes, on which the chart is as close to a point as on `Y` and `[0, m]`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N59_1Fin

open QuantumZipper (Hbar)

/-- The reflection of the lower half-plane. -/
def fold (z : ℂ) : ℂ := ⟨z.re, |z.im|⟩

theorem fold_mem (z : ℂ) : fold z ∈ Hbar := abs_nonneg z.im

theorem fold_of {z : ℂ} (h : 0 ≤ z.im) : fold z = z := Complex.ext rfl (abs_of_nonneg h)

theorem fold_neg {z : ℂ} (h : z.im ≤ 0) : fold z = conj z := Complex.ext rfl (by simp [fold, abs_of_nonpos h])

theorem fold_conj (z : ℂ) : fold (conj z) = fold z := Complex.ext rfl (by simp [fold])

theorem fold_real (x : ℝ) : fold x = x := fold_of (by simp)

theorem fold_eq (z : ℂ) : fold z = (z.re : ℂ) + ((|z.im| : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [fold]

theorem continuous_fold : Continuous fold := by
  have : fold = fun z : ℂ => (z.re : ℂ) + ((|z.im| : ℝ) : ℂ) * Complex.I := funext fold_eq
  rw [this]
  exact (Complex.continuous_ofReal.comp Complex.continuous_re).add
    ((Complex.continuous_ofReal.comp (continuous_abs.comp Complex.continuous_im)).mul continuous_const)

theorem fold_dist (z w : ℂ) : dist (fold z) (fold w) ≤ dist z w := by
  rw [Complex.dist_eq_re_im, Complex.dist_eq_re_im]
  refine Real.sqrt_le_sqrt (add_le_add le_rfl ?_)
  exact sq_le_sq.2 (abs_abs_sub_abs_le _ _)

/-- The boundary of a component of the complement of a closed set lies in this set. -/
theorem frontier_component {X : Set ℂ} (hX : IsClosed X) {p q : ℂ} (hq : q ∈ frontier (connectedComponentIn Xᶜ p)) : q ∈ X := by
  by_contra hn
  have ho : IsOpen (connectedComponentIn Xᶜ p) := hX.isOpen_compl.connectedComponentIn
  have ho' : IsOpen (connectedComponentIn Xᶜ q) := hX.isOpen_compl.connectedComponentIn
  rw [ho.frontier_eq] at hq
  obtain ⟨v, hv1, hv2⟩ := mem_closure_iff.1 hq.1 _ ho' (mem_connectedComponentIn hn)
  have h1 := connectedComponentIn_eq hv1
  have h2 := connectedComponentIn_eq hv2
  exact hq.2 (h2 ▸ h1 ▸ mem_connectedComponentIn hn)

/-- **The complement of a component of the complement of a connected closed set is connected.** -/
theorem compl_component {X : Set ℂ} (hX : IsClosed X) (hc : IsPreconnected X) (hne : X.Nonempty) (p : ℂ) :
    IsPreconnected (connectedComponentIn Xᶜ p)ᶜ := by
  obtain ⟨x, hx⟩ := hne
  have hXW : X ⊆ (connectedComponentIn Xᶜ p)ᶜ := fun z hz h => (connectedComponentIn_subset _ _ h) hz
  refine isPreconnected_of_forall x fun z hz => ?_
  by_cases hzX : z ∈ X
  · exact ⟨X, hXW, hx, hzX, hc⟩
  set O := connectedComponentIn Xᶜ z with hO
  have hzO : z ∈ O := mem_connectedComponentIn hzX
  have hOo : IsOpen O := hX.isOpen_compl.connectedComponentIn
  have hOX : O ⊆ Xᶜ := connectedComponentIn_subset _ _
  have hOW : O ⊆ (connectedComponentIn Xᶜ p)ᶜ := fun v hv h => by
    have h1 := connectedComponentIn_eq hv
    have h2 := connectedComponentIn_eq h
    exact hz (h2 ▸ h1 ▸ hzO)
  obtain ⟨q, hq⟩ : (frontier O).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    have h1 : IsClopen O := isClopen_iff_frontier_eq_empty.2 h
    rcases isClopen_iff.1 h1 with h2 | h2
    · rw [h2] at hzO; exact hzO
    · exact (hOX (h2 ▸ mem_univ x)) hx
  have hqX : q ∈ X := frontier_component hX hq
  have h1 : IsPreconnected (insert q O) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset (frontier_subset_closure hq) subset_closure)
  refine ⟨X ∪ insert q O, union_subset hXW (insert_subset (hXW hqX) hOW), Or.inl hx, Or.inr (Or.inr hzO),
    hc.union q hqX (mem_insert _ _) h1⟩

variable {f : ℂ → ℂ}

/-- **A set without holes around a piece of a path.** -/
theorem exists_fill (hf : ContinuousOn f Hbar) (hd : DifferentiableOn ℂ f H) {Y : Set ℂ} (hY : IsCompact Y) (hYc : IsPreconnected Y)
    (hY0 : (0 : ℂ) ∈ Y) (hYH : Y ⊆ Hbar) {c m : ℝ} (hc : c * c = 1) (hm : 0 ≤ m)
    (hYr : ∀ x : ℝ, (x : ℂ) ∈ Y → c * x ∈ Icc 0 m) {a : ℂ} {ρ : ℝ} (h1 : ∀ z ∈ Y, ‖f z - a‖ ≤ ρ)
    (h2 : ∀ x : ℝ, c * x ∈ Icc 0 m → ‖f x - a‖ ≤ ρ) :
    ∃ K : Set ℂ, IsCompact K ∧ IsPreconnected K ∧ (0 : ℂ) ∈ K ∧ IsPreconnected Kᶜ ∧ MapsTo conj K K ∧ Y ⊆ K ∧
      (∀ z ∈ K, ‖f (fold z) - a‖ ≤ ρ) ∧ ∀ x : ℝ, (x : ℂ) ∈ K → c * x ∈ Icc 0 m := by
  set L : Set ℂ := (fun s : ℝ => ((c * s : ℝ) : ℂ)) '' Icc 0 m with hL
  have hLc : Continuous fun s : ℝ => ((c * s : ℝ) : ℂ) := by fun_prop
  have memL : ∀ x : ℝ, (x : ℂ) ∈ L ↔ c * x ∈ Icc 0 m := fun x => by
    constructor
    · rintro ⟨s, hs, e⟩
      have e' : c * s = x := Complex.ofReal_injective e
      rwa [← e', ← mul_assoc, hc, one_mul]
    · intro h
      exact ⟨c * x, h, by show ((c * (c * x) : ℝ) : ℂ) = x; rw [← mul_assoc, hc, one_mul]⟩
  have h0L : (0 : ℂ) ∈ L := ⟨0, ⟨le_rfl, hm⟩, by simp⟩
  set X : Set ℂ := (Y ∪ conj '' Y) ∪ L with hX
  have hconj0 : (0 : ℂ) ∈ conj '' Y := ⟨0, hY0, map_zero _⟩
  have hXk : IsCompact X := (hY.union (hY.image Complex.continuous_conj)).union (isCompact_Icc.image hLc)
  have hXc : IsPreconnected X := by
    refine IsPreconnected.union 0 (Or.inl hY0) h0L ?_ (isPreconnected_Icc.image _ hLc.continuousOn)
    exact IsPreconnected.union 0 hY0 hconj0 hYc (hYc.image _ Complex.continuous_conj.continuousOn)
  have hXr : ∀ x : ℝ, (x : ℂ) ∈ X → c * x ∈ Icc 0 m := by
    rintro x ((h | ⟨z, hz, e⟩) | h)
    · exact hYr x h
    · refine hYr x ?_
      have : z = x := by rw [← Complex.conj_conj z, e, Complex.conj_ofReal]
      rwa [← this]
    · exact (memL x).1 h
  have hLs : ∀ z ∈ L, conj z = z := by rintro _ ⟨s, -, rfl⟩; exact Complex.conj_ofReal _
  have hXs : ∀ z ∈ X, conj z ∈ X := by
    rintro z ((h | ⟨w, hw, rfl⟩) | h)
    · exact Or.inl (Or.inr ⟨z, h, rfl⟩)
    · exact Or.inl (Or.inl (by rwa [Complex.conj_conj]))
    · exact Or.inr ((hLs z h).symm ▸ h)
  have hXb : ∀ z ∈ X, ‖f (fold z) - a‖ ≤ ρ := by
    rintro z ((h | ⟨w, hw, rfl⟩) | h)
    · rw [fold_of (hYH h)]; exact h1 z h
    · rw [fold_conj, fold_of (hYH hw)]; exact h1 w hw
    · obtain ⟨s, hs, rfl⟩ := h
      rw [fold_real]
      exact h2 _ (by rwa [← mul_assoc, hc, one_mul])
  obtain ⟨R, hR⟩ := hXk.isBounded.exists_norm_le
  set R' := |R| + 1 with hR'
  have hR0 : 0 < R' := by positivity
  set Far : Set ℂ := (closedBall 0 (|R| + 1 / 2))ᶜ with hFar
  have hFX : Far ⊆ Xᶜ := fun z hz h => hz (by
    rw [mem_closedBall_zero_iff]; linarith [hR z h, le_abs_self R])
  have hFc : IsPreconnected Far := N74_1Cross.isPreconnected_compl_closedBall _ (by positivity)
  have hp : ((R' : ℝ) : ℂ) ∈ Far := by
    rw [hFar, mem_compl_iff, mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0, not_le]; linarith
  set W := connectedComponentIn Xᶜ ((R' : ℝ) : ℂ) with hW
  have hFW : Far ⊆ W := hFc.subset_connectedComponentIn hp hFX
  have hWo : IsOpen W := hXk.isClosed.isOpen_compl.connectedComponentIn
  -- the real points off the interval
  have hreal : ∀ x : ℝ, c * x ∉ Icc 0 m → (x : ℂ) ∈ W := by
    intro x hx
    have key : ∀ J : Set ℝ, IsPreconnected J → x ∈ J → (∀ y ∈ J, c * y ∉ Icc 0 m) → (∃ y ∈ J, R' ≤ |y|) → (x : ℂ) ∈ W := by
      intro J hJ hxJ hJ1 hJ2
      obtain ⟨y, hy, hy2⟩ := hJ2
      have h3 : IsPreconnected ((fun t : ℝ => (t : ℂ)) '' J) := hJ.image _ Complex.continuous_ofReal.continuousOn
      have h4 : (fun t : ℝ => (t : ℂ)) '' J ⊆ Xᶜ := by
        rintro _ ⟨t, ht, rfl⟩ h
        exact hJ1 t ht (hXr t h)
      have h5 : (y : ℂ) ∈ W := hFW (by
        rw [hFar, mem_compl_iff, mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, not_le]; linarith)
      have h6 := h3.subset_connectedComponentIn (mem_image_of_mem _ hy) h4
      rw [← connectedComponentIn_eq h5] at h6
      exact h6 (mem_image_of_mem _ hxJ)
    have hcc : c = 1 ∨ c = -1 := mul_self_eq_one_iff.1 hc
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hcc with rfl | rfl <;> rcases hx with hx | hx
    · refine key (Iio 0) isPreconnected_Iio (by simpa using hx) (fun y hy h => ?_) ⟨-R', by simpa using hR0, by simp [abs_of_pos hR0]⟩
      have := h.1; have h7 : y < 0 := hy; linarith
    · refine key (Ioi m) isPreconnected_Ioi (by simpa using hx) (fun y hy h => ?_) ⟨m + R', by simpa using hR0, by
        rw [abs_of_nonneg (by linarith)]; linarith⟩
      have := h.2; have h7 : m < y := hy; linarith
    · refine key (Ioi 0) isPreconnected_Ioi (by show 0 < x; linarith) (fun y hy h => ?_) ⟨R', hR0, le_abs_self _⟩
      have := h.1; have h7 : 0 < y := hy; linarith
    · refine key (Iio (-m)) isPreconnected_Iio (by show x < -m; linarith) (fun y hy h => ?_) ⟨-m - R', by rw [mem_Iio]; linarith, by
        rw [abs_of_nonpos (by linarith)]; linarith⟩
      have := h.2; have h7 : y < -m := hy; linarith
  have hXK : X ⊆ Wᶜ := fun z hz h => (connectedComponentIn_subset _ _ h) hz
  have hKb : Wᶜ ⊆ closedBall 0 (|R| + 1 / 2) := fun z hz => by by_contra h; exact hz (hFW h)
  have hWs : ∀ z ∈ W, conj z ∈ W := by
    intro z hz
    have h3 : IsPreconnected (conj '' W) := isPreconnected_connectedComponentIn.image _ Complex.continuous_conj.continuousOn
    have h4 : conj '' W ⊆ Xᶜ := by
      rintro _ ⟨w, hw, rfl⟩ h
      have := hXs _ h
      rw [Complex.conj_conj] at this
      exact (connectedComponentIn_subset _ _ hw) this
    have h5 : ((R' : ℝ) : ℂ) ∈ conj '' W := ⟨_, hFW hp, Complex.conj_ofReal _⟩
    exact h3.subset_connectedComponentIn h5 h4 (mem_image_of_mem _ hz)
  -- the upper holes
  have hup : ∀ z, z ∈ Wᶜ → z ∉ X → 0 < z.im → ‖f z - a‖ ≤ ρ := by
    intro z hz hzX hzi
    set O := connectedComponentIn Xᶜ z with hO
    have hzO : z ∈ O := mem_connectedComponentIn hzX
    have hOo : IsOpen O := hXk.isClosed.isOpen_compl.connectedComponentIn
    have hOW : Disjoint O W := by
      rw [disjoint_left]
      intro v hv h
      have e1 := connectedComponentIn_eq hv
      have e2 := connectedComponentIn_eq h
      exact hz (by rw [hW, e2, ← e1]; exact hzO)
    have hOb : O ⊆ closedBall 0 (|R| + 1 / 2) := fun v hv => hKb fun h => disjoint_left.1 hOW hv h
    have hOH : O ⊆ H := by
      have hs : O ⊆ {v : ℂ | 0 < v.im} ∪ {v : ℂ | v.im < 0} := fun v hv => by
        rcases lt_trichotomy v.im 0 with h | h | h
        · exact Or.inr h
        · exfalso
          have hv' : v = (v.re : ℂ) := Complex.ext (by simp) (by simp [h])
          by_cases h3 : c * v.re ∈ Icc 0 m
          · exact connectedComponentIn_subset _ _ hv (hv' ▸ Or.inr ((memL _).2 h3))
          · exact disjoint_left.1 hOW hv (hv' ▸ hreal _ h3)
        · exact Or.inl h
      exact isPreconnected_connectedComponentIn.subset_left_of_subset_union (isOpen_lt continuous_const Complex.continuous_im)
        (isOpen_lt Complex.continuous_im continuous_const) (disjoint_left.2 fun v (h3 : 0 < v.im) (h4 : v.im < 0) => by linarith) hs
        ⟨z, hzO, hzi⟩
    have hcl : closure O ⊆ Hbar := (closure_mono (hOH.trans H_sub)).trans isClosed_Hbar.closure_eq.subset
    have hdc : DiffContOnCl ℂ (fun v => f v - a) O :=
      ⟨(hd.mono hOH).sub_const a, (hf.mono hcl).sub continuousOn_const⟩
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_closedBall.subset hOb) hdc (fun v hv => ?_) (subset_closure hzO)
    have h3 := hXb v (frontier_component hXk.isClosed hv)
    rwa [fold_of (hcl (frontier_subset_closure hv))] at h3
  refine ⟨Wᶜ, Metric.isCompact_of_isClosed_isBounded hWo.isClosed_compl (isBounded_closedBall.subset hKb),
    compl_component hXk.isClosed hXc ⟨0, Or.inr h0L⟩ _, hXK (Or.inr h0L), ?_, fun z hz h => hz ?_, fun z hz => hXK (Or.inl (Or.inl hz)),
    fun z hz => ?_, fun x hx => ?_⟩
  · rw [compl_compl]; exact isPreconnected_connectedComponentIn
  · have := hWs _ h
    rwa [Complex.conj_conj] at this
  · by_cases hzX : z ∈ X
    · exact hXb z hzX
    rcases lt_trichotomy z.im 0 with h | h | h
    · rw [fold_neg h.le]
      refine hup _ (fun h3 => hz (by have := hWs _ h3; rwa [Complex.conj_conj] at this)) (fun h3 => hzX (by
        have := hXs _ h3; rwa [Complex.conj_conj] at this)) (by rw [Complex.conj_im]; linarith)
    · have hz' : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h])
      by_cases h3 : c * z.re ∈ Icc 0 m
      · exact absurd (hz' ▸ Or.inr ((memL _).2 h3)) hzX
      · exact absurd (hz' ▸ hreal _ h3) hz
    · rw [fold_of h.le]; exact hup z hz hzX h
  · by_contra h
    exact hx (hreal x h)

end IGBlueprint.Lib.N59_1Fin
