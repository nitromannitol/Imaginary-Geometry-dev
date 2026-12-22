import IGBlueprint.Lib.N33_2_WinnerIntegral
import IGBlueprint.Lib.N33_2_Cover

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! Node 33.2, task 06: the character integral vanishes on the stopped atoms. -/

namespace IGBlueprint.Lib.N33_2

theorem StoppedIntegral {Ω Y : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Y]
    (U : Window) (P : Measure Ω) [IsProbabilityMeasure P] (e : Visits Ω Y) (he : e.valid U P)
    (F : Filtration ℝ≥0 mΩ) (hf : e.usual P F) (S : Ω → ℝ≥0∞)
    (hs : IsStoppingTime F S) (hl : ∀ᵐ x ∂P, S x < e.T x) (m : ℂ → ℝ) (h : Ω → Fld U)
    (hh : GFF P h m) (ht : e.tested P h m) (n : ℕ) (v : Fin n → Test U)
    (hv : OrthonormalTests v) (u : Fin n → ℝ) (D : Set Ω)
    (hd : MeasurableSet[hs.measurableSpace] D)
    (A : Set (Fld U)) (ha : MeasurableSet A) :
    let Y := fun x => cis (∑ i, u i * coefficients v m (h x) i)
    let c := charGaussian 0 (∑ i, (u i)^2)
    ∫ x in {x | x ∈ D ∧ remainder v m (h x) ∈ A ∧
      (∀ i, tsupport (v i) ⊆ points (e.atTime S x))}, Y x - c ∂P = 0 := by
  intro Y c
  have hhm : Measurable h := hh.2.1
  have hRm : Measurable (remainder v m ∘ h) := (N4_1.measurable_remainder v m).comp hhm
  set K : Set ℂ := ⋃ i, tsupport (v i : ℂ → ℝ) with hKdef
  have hK : IsCompact K := isCompact_supports v
  set E : Set Ω := {x | x ∈ D ∧ remainder v m (h x) ∈ A ∧
    (∀ i, tsupport (v i) ⊆ points (e.atTime S x))} with hE
  set W : ℕ → ℕ → Set Ω := fun N j => {x | x ∈ D ∧ remainder v m (h x) ∈ A ∧
    (S x < e.cursor j x ∧ e.cursor j x < e.T x ∧
       (∀ i < N, S x < e.cursor i x → e.cursor j x ≤ e.cursor i x) ∧
       (∀ i < j, e.cursor i x ≠ e.cursor j x)) ∧
    (∀ i, tsupport (v i) ⊆ points (e.atTime (e.cursor j) x))} with hW
  have hf1 : Integrable (fun x => Y x - c) P :=
    (integrable_character hhm m v u P).sub (integrable_const c)
  have hWm : ∀ N j, j < N → NullMeasurableSet (W N j) P := by
    intro N j hj
    obtain ⟨M, hM, -, hMae⟩ := winner_version U P e he F hf S hs hl N j hj D hd K hK
    refine (hM.inter (ha.preimage hRm)).nullMeasurableSet.congr (eventuallyEq_set.2
      (hMae.mono fun x hx => ?_))
    rw [hW]
    simp only [mem_setOf_eq, mem_inter_iff, mem_preimage, Function.comp_apply]
    rw [← hx, hKdef, iUnion_subset_iff]
    tauto
  have hEm : NullMeasurableSet E P := by
    obtain ⟨C, hC, hCae⟩ := (Survivor U P e he F hf S hs hl).2 _ (CompactWindow K hK)
    have hD : MeasurableSet D := hs.measurableSpace_le _ hd
    refine ((hD.inter (ha.preimage hRm)).inter
      (hs.measurableSpace_le _ hC)).nullMeasurableSet.congr (eventuallyEq_set.2
      (hCae.mono fun x hx => ?_))
    change x ∈ (D ∩ (remainder v m ∘ h) ⁻¹' A) ∩ C ↔ x ∈ E
    have hx' : K ⊆ points (e.atTime S x) ↔ x ∈ C := hx
    rw [hE]
    simp only [mem_setOf_eq, mem_inter_iff, mem_preimage, Function.comp_apply]
    rw [← hx', hKdef, iUnion_subset_iff, and_assoc]
  set Un : ℕ → Set Ω := fun N => ⋃ j ∈ Finset.range N, W N j with hUn
  have hsum : ∀ N x, (Un N).indicator (fun x => Y x - c) x =
      ∑ j ∈ Finset.range N, (W N j).indicator (fun x => Y x - c) x := by
    intro N x
    have hdisj : ∀ j ∈ Finset.range N, ∀ k ∈ Finset.range N, x ∈ W N j → x ∈ W N k → j = k := by
      intro j hj k hk hxj hxk
      rw [Finset.mem_range] at hj hk
      obtain ⟨-, -, ⟨hSj, -, hminj, htiej⟩, -⟩ := hxj
      obtain ⟨-, -, ⟨hSk, -, hmink, htiek⟩, -⟩ := hxk
      have heq : e.cursor j x = e.cursor k x :=
        le_antisymm (hminj k hk hSk) (hmink j hj hSj)
      rcases lt_trichotomy j k with hlt | hjk | hlt
      · exact absurd heq (htiek j hlt)
      · exact hjk
      · exact absurd heq.symm (htiej k hlt)
    by_cases hx : x ∈ Un N
    · rw [indicator_of_mem hx]
      rw [hUn] at hx
      simp only [mem_iUnion, exists_prop] at hx
      obtain ⟨j, hj, hxj⟩ := hx
      rw [Finset.sum_eq_single_of_mem j hj, indicator_of_mem hxj]
      intro k hk hkj
      exact indicator_of_notMem (fun hxk => hkj (hdisj k hk j hj hxk hxj)) _
    · rw [indicator_of_notMem hx]
      refine (Finset.sum_eq_zero fun j hj => indicator_of_notMem (fun hxj => hx ?_) _).symm
      rw [hUn]
      exact mem_biUnion hj hxj
  have hzero : ∀ N, ∫ x, (Un N).indicator (fun x => Y x - c) x ∂P = 0 := by
    intro N
    simp_rw [hsum N]
    rw [integral_finsetSum _ fun j hj => hf1.indicator₀ (hWm N j (Finset.mem_range.1 hj))]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [integral_indicator₀ (hWm N j (Finset.mem_range.1 hj))]
    exact WinnerIntegral U P e he F hf S hs hl m h hh ht n v hv u D hd A ha N j
      (Finset.mem_range.1 hj)
  have hUm : ∀ N, NullMeasurableSet (Un N) P := fun N => by
    refine NullMeasurableSet.biUnion (Finset.range N).countable_toSet fun j hj => ?_
    exact hWm N j (Finset.mem_range.1 hj)
  have hlim : Tendsto (fun N => ∫ x, (Un N).indicator (fun x => Y x - c) x ∂P) atTop
      (𝓝 (∫ x, E.indicator (fun x => Y x - c) x ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖Y x - c‖)
      (fun N => (hf1.indicator₀ (hUm N)).aestronglyMeasurable) hf1.norm
      (fun N => .of_forall fun x => norm_indicator_le_norm_self _ _) ?_
    filter_upwards [Cover U P e he F hf S hs hl K hK] with x hx
    refine tendsto_const_nhds.congr' (hx.mono fun N hN => ?_)
    have hiff : x ∈ Un N ↔ x ∈ E := by
      rw [hUn, hE]
      simp only [mem_iUnion, exists_prop, Finset.mem_range, mem_setOf_eq]
      rw [hKdef] at hN
      simp only [iUnion_subset_iff] at hN
      constructor
      · rintro ⟨j, hj, h1, h2, h3, h4⟩
        exact ⟨h1, h2, hN.2 ⟨j, hj, h3, h4⟩⟩
      · rintro ⟨h1, h2, h3⟩
        obtain ⟨j, hj, h4, h5⟩ := hN.1 h3
        exact ⟨j, hj, h1, h2, h4, h5⟩
    beta_reduce
    by_cases hxE : x ∈ E
    · rw [indicator_of_mem hxE, indicator_of_mem (hiff.2 hxE)]
    · rw [indicator_of_notMem hxE, indicator_of_notMem (mt hiff.1 hxE)]
  simp_rw [hzero] at hlim
  rw [← integral_indicator₀ hEm]
  exact (tendsto_nhds_unique tendsto_const_nhds hlim).symm

end IGBlueprint.Lib.N33_2
