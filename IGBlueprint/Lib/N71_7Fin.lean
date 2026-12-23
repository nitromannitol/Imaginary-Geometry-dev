import IGBlueprint.Lib.N71_7FinDefs
import IGBlueprint.Lib.N14_1Cum
import IGBlueprint.Lib.N15_3Access
import IGBlueprint.Lib.N51_3FinBrb
import IGBlueprint.Lib.N62_8FinStHit
import IGBlueprint.Lib.N42_1FinStep
import IGBlueprint.Lib.N36_2FinTarAbs
import IGBlueprint.Lib.N5_3FinFour
import IGBlueprint.Lib.ExtWangWuLevelPath

/-!
# Node 71.7: failure of the enlarged window at eight

`n71_7` is the frozen statement. No input of the blueprint is used as a hypothesis.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N71_7Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N36_2Fin

/-! ### The contradiction -/

theorem realPt_cl (y : ℝ) : realPt y ∈ closure half := N2_9.realPt_mem_closure_half y

/-- The closed ray from `1` to the closing is connected. -/
theorem ray_conn : IsPreconnected (insert pole (realPt '' Ici (1:ℝ))) := by
  have h1 : IsPreconnected (realPt '' Ici (1:ℝ)) :=
    isPreconnected_Ici.image _ (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn
  refine h1.subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
  have e : realPt '' Ici (1:ℝ) = pt '' ((fun y : ℝ => (y:ℂ)) '' Ici (1:ℝ)) := by rw [image_image]; rfl
  rw [e]
  refine N15_3Acc.pole_mem_closure fun R => ⟨_, ⟨max 1 (|R| + 1), mem_Ici.2 (le_max_left _ _), rfl⟩, ?_⟩
  have h2 : |R| + 1 ≤ max 1 (|R| + 1) := le_max_right _ _
  have h3 : (0:ℝ) < max 1 (|R| + 1) := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [Complex.norm_real, Real.norm_of_nonneg h3.le]
  linarith [le_abs_self R]

/-- Off a closed set which misses the closed ray from `1`, the point `1` and the closing have the same component. -/
theorem sv_ray {C : Set Sph} (hC : IsClosed C) (hp : pole ∉ C) (hr : ∀ y : ℝ, 1 ≤ y → realPt y ∉ C) :
    Sv C (realPt 1) = Sv C pole := by
  set E : Set Sph := insert pole (realPt '' Ici (1:ℝ)) with hE
  have hcl : ∀ x ∈ E, x ∈ closure half := by
    rintro x (rfl | ⟨y, -, rfl⟩)
    · exact N1_1.pole_mem_closure_half
    · exact realPt_cl y
  have hoff : ∀ x ∈ E, x ∉ C := by
    rintro x (rfl | ⟨y, hy, rfl⟩)
    · exact hp
    · exact hr y hy
  have hloc : ∀ x ∈ E, ∀ᶠ y in 𝓝[E] x, Sv C x = Sv C y := by
    intro x hx
    have hc := exists_cell hC (hcl x hx) (hoff x hx)
    obtain ⟨N, h1, h2, h3⟩ := hc.near
    filter_upwards [mem_nhdsWithin_of_mem_nhds (h1.mem_nhds h2), self_mem_nhdsWithin] with y hy hyE
    refine (hc.eq_of hC (hcl y hyE) (hoff y hyE) (mem_closure_iff.2 fun O hO hyO => ?_)).symm
    obtain ⟨p, hp1, hp2⟩ := mem_closure_iff.1 (hcl y hyE) _ (hO.inter h1) ⟨hyO, hy⟩
    exact ⟨p, hp1.1, h3 ⟨hp1.2, hp2⟩⟩
  exact ray_conn.induction₂ (fun x y => Sv C x = Sv C y) hloc (fun _ _ _ _ _ _ h1 h2 => h1.trans h2)
    (fun _ _ _ _ h => h.symm) (Or.inr ⟨1, self_mem_Ici, rfl⟩) (Or.inl rfl)

theorem detStep : DetStep := by
  intro A b hb h0 ht hf hpr
  have hmem : (1:ℝ) ∈ A.times pole := by rw [ht]; exact rfl
  have hpA : pole ∈ A.trace := ⟨1, hmem.1, hmem.2⟩
  have hne : pole ≠ A.start := by rw [h0]; exact (OnePoint.coe_ne_infty _).symm
  obtain ⟨Q, hQ⟩ := (projects_iff hpA hne).1 hpr
  obtain ⟨p1, p2, p3, p4⟩ := first_facts hpA hne
  have hτ : A.firstTime {pole} = 1 := by
    have : A.firstTime {pole} ∈ A.times pole := ⟨p2, p3⟩
    rwa [ht] at this
  rw [hτ] at hQ
  -- a point near `1` which the path never separates from `1`
  have hbc : IsClosed b.trace := (isCompact_Icc.image (N17_2Window.continuous_run b)).isClosed
  obtain ⟨z, hz⟩ := (exists_cell hbc (realPt_cl 1) (hb 1 le_rfl)).nonempty
  have hzH : z ∈ half := ((exists_cell hbc (realPt_cl 1) (hb 1 le_rfl)).sub hz).1
  obtain ⟨t, htI, rfl⟩ := hf hzH
  have ht1 : t < 1 := lt_of_le_of_ne htI.2 fun e => by
    rw [e, hmem.2] at hzH
    obtain ⟨u, -, hu⟩ := hzH
    exact OnePoint.coe_ne_infty _ hu
  have htc : t ∈ Icc (0:ℝ) 1 := htI
  have hQt := hQ.mapsQ htc
  have hsub : Past b (Q t) ⊆ b.trace := image_mono (Icc_subset_Icc_right hQt.2)
  have hsv := hQ.sv t htc
  have hcA := exists_cell (isClosed_past A t) N1_1.pole_mem_closure_half (hQ.not_mem ht1)
  have hpb : pole ∉ Past b (Q t) := fun h => by
    have := hcA.nonempty
    rw [hsv, sv_empty h] at this
    exact not_nonempty_empty this
  have h1 : A.run t ∈ Sv (Past b (Q t)) pole := by
    rw [← sv_ray (isClosed_past b _) hpb fun y hy h => hb y hy (hsub h)]
    exact sv_anti (isClosed_past b _) hbc hsub (realPt_cl 1) hz
  rw [← hsv] at h1
  exact (hcA.sub h1).2 (mem_past A htI.1 le_rfl)

/-! ### Zero jumps -/

theorem zero_ordered : withZeroJumps.ordered := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [withZeroJumps, Word.xL]
  · intro i; fin_cases i <;> simp [withZeroJumps, Word.xL]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [withZeroJumps, Word.xR]
  · intro i; fin_cases i <;> simp [withZeroJumps, Word.xR]

theorem zeroStep : ZeroStep := by
  refine N14_1.chordal_eq_of_cum (by norm_num) zero_ordered (N3_2.ordered_adj 3 3) fun s r hr => ?_
  rw [N5_3Fin.cum_adjacent _ _ _ hr, N5_3Fin.cum_list]
  cases s <;> simp [withZeroJumps, Word.atSide, Side.select, hr]

/-! ### The path misses the ray -/

theorem zero_right : ∃ j, (Word.adjacent 3 3).xR j = 0 := ⟨⟨0, Nat.one_pos⟩, rfl⟩

/-- **The path misses each compact part of the ray**, since the weight `3` is at least `8/2-2 = 2`. -/
theorem miss_seg (n : ℕ) : ∀ᵐ c ∂chordal 8 (.adjacent 3 3), Disjoint c.trace (realPt '' Icc 1 (n : ℝ)) := by
  have hk : (0:ℝ) < 8 := by norm_num
  have hw := N3_2.ordered_adj 3 3
  have hK : IsClosed (realPt '' Icc 1 (n : ℝ)) :=
    (isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed
  unfold chordal
  have hp := PathMeasurable.aemeasurable_path hk hw
  obtain ⟨e, X, hR, hX, hmap⟩ := N2_6.isStageLaw_stageLaw hk hw
  rw [← hmap] at hp ⊢
  rw [AEMeasurable.map_map_of_aemeasurable hp hX]
  refine (ae_map_iff (hp.comp_aemeasurable hX) (N19_1Rep.meas_miss hK)).2 ?_
  obtain ⟨-, ⟨F, B, hE⟩, hae⟩ := hR
  have := hE.1
  have hq : ∀ z ∈ Ioo (1/2 : ℝ) (n + 1), N62_8Fin.upTo (Word.adjacent 3 3).xR (Word.adjacent 3 3).ρR z = 3 := fun z hz => by
    rw [N62_8Fin.upTo_cum hw z, N5_3Fin.cum_adjacent _ _ _ (by linarith [hz.1])]; rfl
  filter_upwards [N62_8Fin.evo_miss (η := fun ω => (X ω).η) hk hw hE.2 (hae.mono fun ω h => h.2.1) zero_right
    (by norm_num) hq (by norm_num), hae] with ω h2 h3
  refine Set.disjoint_left.2 ?_
  rintro _ h4 ⟨y, hy, rfl⟩
  obtain ⟨t, ht, he⟩ := N62_8Fin.trace_time h3.2 h4
  exact h2 y ⟨by linarith [hy.1], by linarith [hy.2]⟩ t ht he

theorem missStep : MissStep := by
  filter_upwards [ae_all_iff.2 miss_seg] with c hc y hy h
  obtain ⟨n, hn⟩ := exists_nat_ge y
  exact Set.disjoint_left.1 (hc n) h ⟨y, ⟨hy, hn⟩, rfl⟩

theorem graphStep : GraphStep :=
  N51_3Fin.graph_ae (by norm_num) (N3_2.ordered_adj 3 3) (p := fun c => ∀ y : ℝ, 1 ≤ y → realPt y ∉ c.trace) missStep

theorem shared : Shared71_7 := shared_of_steps zeroStep graphStep detStep

/-- **Node 71.7**, exactly as stated. -/
theorem n71_7 :
    let w := Word.adjacent 3 3
    chordal 8 withZeroJumps = chordal 8 w ∧
    ∀ᵐ g ∂w.field 8, ¬∃ A : Curve, A.start = pt 0 ∧ A.finish = pole ∧
      A.times pole = {1} ∧ A.trace = closure half ∧
      A.projectsTo half pole (graphPath 8 w g) := shared

end IGBlueprint.Lib.N71_7Fin
