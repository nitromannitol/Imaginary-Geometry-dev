import IGBlueprint.Lib.N60_1FinEnd

/-!
# Node 72.3: the filled lift and its translates

`fl J`: the points which `J` separates from the lower half-plane. `Loop γ q`: a path in the closed upper half-plane from `0` which meets its translates by
`2π n` only at the end, `γ 1 = γ q + 2π`. `Loop.twice`: the filled path meets its translates only in the point `γ q`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_3Fin.Lap

open QuantumZipper.CA.Topo

/-- The points which `J` separates from the lower half-plane. -/
def fl (J : Set ℂ) : Set ℂ := (connectedComponentIn Jᶜ (-Complex.I))ᶜ

variable {J J' : Set ℂ} {z : ℂ}

theorem sub_fl : J ⊆ fl J := fun _ hz h => connectedComponentIn_subset _ _ h hz

theorem fl_mono (h : J ⊆ J') : fl J ⊆ fl J' := compl_subset_compl.2 (connectedComponentIn_mono _ (compl_subset_compl.2 h))

theorem low_pre : IsPreconnected {z : ℂ | z.im < 0} := ((convex_Iio (0 : ℝ)).is_linear_preimage Complex.imLm.isLinear).isPreconnected

theorem low_I : (-Complex.I) ∈ {z : ℂ | z.im < 0} := by show (-Complex.I).im < 0; simp

theorem low_out (h : ∀ z ∈ J, 0 ≤ z.im) : {z : ℂ | z.im < 0} ⊆ connectedComponentIn Jᶜ (-Complex.I) :=
  low_pre.subset_connectedComponentIn low_I fun z hz h1 => absurd (h z h1) (not_le.2 hz)

theorem fl_im (h : ∀ z ∈ J, 0 ≤ z.im) (hz : z ∈ fl J) : 0 ≤ z.im := not_lt.1 fun h1 => hz (low_out h h1)

theorem low_adh {x : ℝ} : (x : ℂ) ∈ closure {z : ℂ | z.im < 0} := by
  refine Metric.mem_closure_iff.2 fun ε hε => ⟨x - (ε/2 : ℝ) * Complex.I, ?_, ?_⟩
  · show ((x : ℂ) - (ε/2 : ℝ) * Complex.I).im < 0
    simp; exact hε
  · rw [dist_eq_norm, sub_sub_cancel, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith

theorem real_out (h : ∀ z ∈ J, 0 ≤ z.im) {x : ℝ} (hx : (x : ℂ) ∉ J) : (x : ℂ) ∈ connectedComponentIn Jᶜ (-Complex.I) := by
  have h1 : IsPreconnected (insert (x : ℂ) {z : ℂ | z.im < 0}) :=
    low_pre.subset_closure (subset_insert _ _) (insert_subset low_adh subset_closure)
  have h2 : {z : ℂ | z.im < 0} ⊆ Jᶜ := fun z hz h1 => absurd (h z h1) (not_le.2 hz)
  exact h1.subset_connectedComponentIn (Or.inr low_I) (insert_subset hx h2) (Or.inl rfl)

/-- Two disjoint connected sets, each of which has a point outside the other, have disjoint fillings. -/
theorem fl_disj (hJ : IsClosed J) (hJ' : IsClosed J') (hc : IsPreconnected J) (hc' : IsPreconnected J') (hd : Disjoint J J')
    {a a' : ℂ} (ha : a ∈ J) (ha' : a' ∈ J') (h : a ∈ connectedComponentIn J'ᶜ (-Complex.I)) (h' : a' ∈ connectedComponentIn Jᶜ (-Complex.I)) :
    Disjoint (fl J) (fl J') := by
  have s1 : J ⊆ connectedComponentIn J'ᶜ (-Complex.I) := by
    rw [connectedComponentIn_eq h]
    exact hc.subset_connectedComponentIn ha fun x hx hx' => disjoint_left.1 hd hx hx'
  have s2 : J' ⊆ connectedComponentIn Jᶜ (-Complex.I) := by
    rw [connectedComponentIn_eq h']
    exact hc'.subset_connectedComponentIn ha' fun x hx hx' => disjoint_left.1 hd hx' hx
  refine disjoint_left.2 fun z hz hz' => ?_
  have z1 : z ∉ J := fun h1 => hz' (s1 h1)
  have z2 : z ∉ J' := fun h1 => hz (s2 h1)
  set C := connectedComponentIn Jᶜ z
  set C' := connectedComponentIn J'ᶜ z
  have m1 : z ∈ C := mem_connectedComponentIn z1
  have m2 : z ∈ C' := mem_connectedComponentIn z2
  have t1 : C ⊆ C' := isPreconnected_connectedComponentIn.subset_connectedComponentIn m1 fun x hx hx' => hz (by
    rw [connectedComponentIn_eq (s2 hx'), ← connectedComponentIn_eq hx]; exact m1)
  have t2 : C' ⊆ C := isPreconnected_connectedComponentIn.subset_connectedComponentIn m2 fun x hx hx' => hz' (by
    rw [connectedComponentIn_eq (s1 hx'), ← connectedComponentIn_eq hx]; exact m2)
  have e : C = C' := t1.antisymm t2
  have hf : frontier C = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    have x1 := frontier_connectedComponentIn_compl_subset hJ z hx
    have x2 : x ∈ frontier C' := e ▸ hx
    exact disjoint_left.1 hd x1 (frontier_connectedComponentIn_compl_subset hJ' z x2)
  have hu : C = univ := (isClopen_iff_frontier_eq_empty.2 hf).eq_univ ⟨z, m1⟩
  exact (connectedComponentIn_subset _ _ (hu ▸ mem_univ a : a ∈ C)) ha

/-- The filling of a translate. -/
theorem fl_add (h : ∀ z ∈ J, 0 ≤ z.im) (x : ℝ) : z + x ∈ fl ((· + (x : ℂ)) '' J) ↔ z ∈ fl J := by
  have h2 : ∀ z ∈ (· + (x : ℂ)) '' J, 0 ≤ z.im := by rintro _ ⟨w, hw, rfl⟩; simpa using h w hw
  have h1 := (Homeomorph.addRight (x : ℂ)).image_connectedComponentIn (s := Jᶜ) (x := -Complex.I) fun h1 => absurd (h _ h1) (by simp)
  have h3 : (-Complex.I + x) ∈ connectedComponentIn ((· + (x : ℂ)) '' J)ᶜ (-Complex.I) := low_out h2 (by show (-Complex.I + (x : ℂ)).im < 0; simp)
  have h4 : (Homeomorph.addRight (x : ℂ)) '' Jᶜ = ((· + (x : ℂ)) '' J)ᶜ := image_compl_eq (Homeomorph.addRight (x : ℂ)).bijective
  rw [h4] at h1
  unfold fl
  rw [mem_compl_iff, mem_compl_iff, not_iff_not, connectedComponentIn_eq h3]
  constructor
  · intro h5
    have h6 : z + x ∈ (Homeomorph.addRight (x : ℂ)) '' connectedComponentIn Jᶜ (-Complex.I) := by rw [h1]; exact h5
    obtain ⟨w, hw, e⟩ := h6
    rwa [← add_right_cancel (show w + (x : ℂ) = z + x from e)]
  · intro h5
    have h6 : z + x ∈ (Homeomorph.addRight (x : ℂ)) '' connectedComponentIn Jᶜ (-Complex.I) := ⟨z, h5, rfl⟩
    rw [h1] at h6; exact h6

/-- A path in the closed upper half-plane from `0` which meets its translates only at the end. -/
structure Loop (γ : ℝ → ℂ) (q : ℝ) : Prop where
  cont : Continuous γ
  zero : γ 0 = 0
  im : ∀ s, 0 ≤ (γ s).im
  same : ∀ s ∈ Ico (0 : ℝ) 1, ∀ s' ∈ Ico (0 : ℝ) 1, ∀ n : ℤ, γ s = γ s' + 2 * π * n → n = 0
  mem : q ∈ Ico (0 : ℝ) 1
  fin : γ 1 = γ q + 2 * π

namespace Loop

variable {γ : ℝ → ℂ} {q : ℝ} (L : Loop γ q)
include L

theorem new {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : γ t ≠ γ 1 := fun e => by
  have := L.same t ht q L.mem 1 (by rw [e, L.fin]; push_cast; ring)
  exact one_ne_zero this

theorem im_ge {A : Set ℝ} : ∀ z ∈ γ '' A, 0 ≤ z.im := by rintro _ ⟨s, -, rfl⟩; exact L.im s

/-- Before the end the filled path does not meet its translates. -/
theorem early {σ : ℝ} (hσ : σ ∈ Ico (0 : ℝ) 1) {n : ℤ} (hn : n ≠ 0) (h : z ∈ fl (γ '' Icc 0 σ)) (h' : z + 2 * π * n ∈ fl (γ '' Icc 0 σ)) : False := by
  set J := γ '' Icc 0 σ with hJ
  set x : ℝ := 2 * π * n with hx
  have hxc : (2 * π * n : ℂ) = (x : ℂ) := by rw [hx]; push_cast; ring
  have hK : IsCompact J := isCompact_Icc.image L.cont
  have hP : IsPreconnected J := isPreconnected_Icc.image _ L.cont.continuousOn
  have hc : Continuous (· + (x : ℂ)) := continuous_id.add continuous_const
  have hcm : Continuous (· + ((-x : ℝ) : ℂ)) := continuous_id.add continuous_const
  have h0 : (0 : ℂ) ∈ J := ⟨0, ⟨le_rfl, hσ.1⟩, L.zero⟩
  have hsub : Icc 0 σ ⊆ Ico (0 : ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans_lt hσ.2⟩
  have hd : Disjoint ((· + (x : ℂ)) '' J) J := by
    refine disjoint_left.2 ?_
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩ ⟨s', hs', e⟩
    exact hn (L.same s' (hsub hs') s (hsub hs) n (by rw [hxc]; exact e))
  have him := L.im_ge (A := Icc 0 σ)
  have him' : ∀ z ∈ (· + (x : ℂ)) '' J, 0 ≤ z.im := by rintro _ ⟨w, hw, rfl⟩; simpa using him w hw
  have hx1 : (x : ℂ) ∈ (· + (x : ℂ)) '' J := ⟨0, h0, zero_add _⟩
  refine disjoint_left.1 (fl_disj (hK.image hc).isClosed hK.isClosed (hP.image _ hc.continuousOn) hP hd hx1 h0
    (real_out him (disjoint_left.1 hd hx1)) ?_) ((fl_add him x).2 h) (by rw [← hxc]; exact h')
  have := real_out him' (x := 0) (by rw [Complex.ofReal_zero]; exact disjoint_right.1 hd h0)
  rwa [Complex.ofReal_zero] at this

/-- A point of the filled path is its end, or it is in the filling of an earlier path. -/
theorem part (h : z ∈ fl (γ '' Icc 0 1)) : z = γ 1 ∨ ∃ σ ∈ Ico (0 : ℝ) 1, z ∈ fl (γ '' Icc 0 σ) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have h3 : z ∉ γ '' Icc 0 1 := by
    rintro ⟨t, ht, rfl⟩
    rcases ht.2.eq_or_lt with e | e
    · exact h1 (by rw [e])
    · exact h2 t ⟨ht.1, e⟩ (sub_fl ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩)
  have h4 : (-Complex.I) ∉ γ '' Icc 0 1 := fun h => absurd (L.im_ge _ h) (by simp)
  have h5 : z ∈ connectedComponentIn (γ '' Icc 0 1)ᶜ (-Complex.I) := N60_1Fin.end_log L.cont.continuousOn h4 h3 (fun t ht => L.new ht) fun t ht =>
    hasLogOn_of_not_separates (isCompact_Icc.image L.cont) (not_not.1 (h2 t ht))
  exact h h5

/-- **The filled path meets its translates only in one point.** -/
theorem twice {n : ℤ} (hn : 1 ≤ n) (h : z ∈ fl (γ '' Icc 0 1)) (h' : z + 2 * π * n ∈ fl (γ '' Icc 0 1)) : n = 1 ∧ z = γ q := by
  have hq : γ q ∈ fl (γ '' Icc 0 q) := sub_fl ⟨q, ⟨L.mem.1, le_rfl⟩, rfl⟩
  have key : ∀ {σ σ' : ℝ} {w w' : ℂ} {m : ℤ}, σ ∈ Ico (0 : ℝ) 1 → σ' ∈ Ico (0 : ℝ) 1 → w ∈ fl (γ '' Icc 0 σ) → w' ∈ fl (γ '' Icc 0 σ') →
      w' = w + 2 * π * m → m = 0 := fun {σ σ' w w' m} hσ hσ' hw hw' e => by
    by_contra hm
    exact L.early (σ := max σ σ') ⟨hσ.1.trans (le_max_left _ _), max_lt hσ.2 hσ'.2⟩ hm
      (fl_mono (image_mono (Icc_subset_Icc_right (le_max_left _ _))) hw) (e ▸ fl_mono (image_mono (Icc_subset_Icc_right (le_max_right _ _))) hw')
  rcases L.part h with e | ⟨σ, hσ, h1⟩ <;> rcases L.part h' with e' | ⟨σ', hσ', h1'⟩
  · exfalso
    rw [e, add_eq_left, mul_eq_zero] at e'
    rcases e' with e' | e'
    · exact absurd e' (by exact_mod_cast Real.two_pi_pos.ne')
    · have : n = 0 := by exact_mod_cast e'
      omega
  · have := key L.mem hσ' hq h1' (m := n + 1) (by rw [e, L.fin]; push_cast; ring)
    omega
  · have h2 : z = γ q + 2 * π * ((1 - n : ℤ) : ℂ) := by rw [L.fin] at e'; push_cast; linear_combination e'
    have := key L.mem hσ hq h1 h2
    refine ⟨by omega, ?_⟩
    rw [h2, this]; simp
  · have := key hσ hσ' h1 h1' rfl
    omega

end Loop

end IGBlueprint.Lib.N72_3Fin.Lap
