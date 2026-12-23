import IGBlueprint.Lib.N78_SideLoc

/-! One-sided local connectedness of the free part of a lifted line near a point where it touches its
own old stub or the stubs of its translates (lem:singlestub). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N78_SideFree

open IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5

variable {f : ℝ → ℂ}

/-- Every point of a proper line is a limit of its lower side. -/
lemma mem_closure_downSet (hf : ProperLine f) (s : ℝ) : f s ∈ closure (downSet f) := by
  have h : dia (f s) ∈ frontier (dia '' downSet f) := by
    rw [frontier_lower hf]
    exact Or.inl ⟨logistic s, Ioo_subset_Icc_self (logistic_mem s), phi_logistic f s⟩
  have ho : IsOpenMap dia := fun W hW => isOpen_image_dia hW
  have := frontier_subset_closure h
  rw [← mem_preimage, ho.preimage_closure_eq_closure_preimage continuous_dia,
    preimage_image_eq _ dia_injective] at this
  exact this

/-- The turns of an initial part of a proper line which miss a point of the plane miss a
neighbourhood of it. -/
lemma turns_far (hf : ProperLine f) (T : ℝ) (z : ℂ) (K : Set ℤ)
    (h : ∀ k ∈ K, ∀ σ ≤ T, z ≠ f σ + (k : ℂ) * (2 * Real.pi * I)) :
    ∀ᶠ w in 𝓝 z, ∀ k ∈ K, ∀ σ ≤ T, w ≠ f σ + (k : ℂ) * (2 * Real.pi * I) := by
  obtain ⟨L, hL⟩ := eventually_atBot.1 (hf.lo.eventually_lt_atBot (z.re - 1))
  obtain ⟨B, hB⟩ := (isCompact_Icc.image hf.cont : IsCompact (f '' Icc L T)).isBounded.exists_norm_le
  obtain ⟨n, hn⟩ := exists_nat_gt ((B + ‖z‖ + 1) / (2 * Real.pi))
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  set F : Set ℂ := ⋃ k ∈ (Finset.Icc (-(n : ℤ)) n : Set ℤ) ∩ K,
    (fun w => w + (k : ℂ) * (2 * Real.pi * I)) '' (f '' Icc L T) with hF
  have hFc : IsClosed F := by
    refine Set.Finite.isClosed_biUnion ((Finset.Icc (-(n : ℤ)) n).finite_toSet.inter_of_left K)
      fun k _ => ?_
    exact ((isCompact_Icc.image hf.cont).image (continuous_id.add continuous_const)).isClosed
  have hzF : z ∉ F := by
    rw [hF, mem_iUnion₂]
    rintro ⟨k, hk, w, ⟨σ, hσ, rfl⟩, e⟩
    exact h k hk.2 σ hσ.2 e.symm
  filter_upwards [ball_mem_nhds z one_pos, hFc.isOpen_compl.mem_nhds hzF] with w hw hwF k hk σ hσ e
  have hwz : ‖w - z‖ < 1 := by rwa [mem_ball, dist_eq_norm] at hw
  have hre : (f σ).re = w.re := by rw [e]; simp
  have hσL : L ≤ σ := by
    by_contra hlt
    have h1 : (f σ).re < z.re - 1 := hL σ (le_of_lt (not_le.1 hlt))
    have h2 := (abs_lt.1 ((abs_re_le_norm (w - z)).trans_lt hwz)).1
    rw [sub_re] at h2
    linarith
  have hmem : f σ ∈ f '' Icc L T := ⟨σ, ⟨hσL, hσ⟩, rfl⟩
  have hk' : |(k : ℝ)| < n := by
    have h1 : ‖(k : ℂ) * (2 * Real.pi * I)‖ = |(k : ℝ)| * (2 * Real.pi) := by
      simp [abs_of_pos Real.pi_pos]
    have h2 : (k : ℂ) * (2 * Real.pi * I) = (w - z) + z - f σ := by rw [e]; ring
    have h3 : ‖(w - z) + z - f σ‖ ≤ 1 + ‖z‖ + B :=
      (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add hwz.le le_rfl)) (hB _ hmem))
    rw [← h2, h1] at h3
    refine lt_of_le_of_lt ((le_div_iff₀ h2π).2 ?_) hn
    linarith
  refine hwF (mem_iUnion₂.2 ⟨k, ⟨?_, hk⟩, f σ, hmem, e.symm⟩)
  have := abs_lt.1 hk'
  rw [Finset.coe_Icc]
  exact ⟨by exact_mod_cast this.1.le, by exact_mod_cast this.2.le⟩

/-- `D` is a side of the line: locally connected at the points of the line, clustering at all of
them, and off the line. If every turn of the old stub either misses `D` or misses the point `f τ`,
then near `exp (f τ)` the points of the line off the stub lie in one connected set off the stub. -/
theorem free_loc (hf : ProperLine f) {D : Set ℂ}
    (loc : ∀ s, ∀ N ∈ 𝓝 (f s), ∃ M ∈ 𝓝 (f s), ∃ V : Set ℂ,
      IsPreconnected V ∧ D ∩ M ⊆ V ∧ V ⊆ D ∩ N)
    (cl : ∀ s, f s ∈ closure D) (off : ∀ s, f s ∉ D) (T τ : ℝ)
    (hk : ∀ k : ℤ, k ≠ 0 → (∀ σ ≤ T, f σ + (k : ℂ) * (2 * Real.pi * I) ∉ D) ∨
      ∀ σ ≤ T, f τ ≠ f σ + (k : ℂ) * (2 * Real.pi * I))
    {N : Set ℂ} (hN : N ∈ 𝓝 (exp (f τ))) :
    ∃ C ⊆ N, IsPreconnected C ∧ Disjoint C (exp '' (f '' Iic T)) ∧
      ∀ᶠ t in 𝓝 τ, exp (f t) ∉ exp '' (f '' Iic T) → exp (f t) ∈ C := by
  set K : Set ℤ := {k | k ≠ 0 ∧ ∀ σ ≤ T, f τ ≠ f σ + (k : ℂ) * (2 * Real.pi * I)} with hK
  have far := turns_far hf T (f τ) K fun k hk' => hk'.2
  have hN1 : exp ⁻¹' N ∩ {w | ∀ k ∈ K, ∀ σ ≤ T, w ≠ f σ + (k : ℂ) * (2 * Real.pi * I)} ∈ 𝓝 (f τ) :=
    inter_mem (continuous_exp.continuousAt.preimage_mem_nhds hN) far
  obtain ⟨M, hM, V, hV, h1, h2⟩ := loc τ _ hN1
  set S : Set ℂ := {w | w ∈ range f ∧ w ∈ interior M ∧ w ∈ interior (exp ⁻¹' N) ∧
    exp w ∉ exp '' (f '' Iic T)} with hS
  have hScl : S ⊆ closure V := by
    rintro w ⟨⟨s, rfl⟩, hwM, -, -⟩
    refine closure_mono (?_ : interior M ∩ D ⊆ V) (isOpen_interior.inter_closure ⟨hwM, cl s⟩)
    exact fun z hz => h1 ⟨hz.2, interior_subset hz.1⟩
  refine ⟨exp '' (V ∪ S), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨w, hw | hw, rfl⟩
    · exact (h2 hw).2.1
    · exact (interior_subset hw.2.2.1 : w ∈ exp ⁻¹' N)
  · exact (hV.subset_closure subset_union_left (union_subset subset_closure hScl)).image _
      continuous_exp.continuousOn
  · rw [disjoint_left]
    rintro _ ⟨w, hw | hw, rfl⟩ hstub
    swap
    · exact hw.2.2.2 hstub
    obtain ⟨_, ⟨σ, hσ, rfl⟩, he⟩ := hstub
    obtain ⟨k, hkw⟩ := exp_eq_exp_iff_exists_int.1 he.symm
    have hD := (h2 hw).1
    by_cases hk0 : k = 0
    · rw [hk0, Int.cast_zero, zero_mul, add_zero] at hkw
      exact off σ (hkw ▸ hD)
    rcases hk k hk0 with h3 | h3
    · exact h3 σ hσ (hkw ▸ hD)
    · exact (h2 hw).2.2 k ⟨hk0, h3⟩ σ hσ hkw
  · have ho : ∀ A ∈ 𝓝 (f τ), ∀ᶠ t in 𝓝 τ, f t ∈ interior A := fun A hA =>
      hf.cont.continuousAt.preimage_mem_nhds (interior_mem_nhds.2 hA)
    filter_upwards [ho M hM, ho _ (continuous_exp.continuousAt.preimage_mem_nhds hN)]
      with t ht1 ht2 ht3
    exact ⟨f t, Or.inr ⟨mem_range_self t, ht1, ht2, ht3⟩, rfl⟩

#print axioms free_loc
#print axioms mem_closure_downSet
end IGBlueprint.Lib.N78_SideFree
