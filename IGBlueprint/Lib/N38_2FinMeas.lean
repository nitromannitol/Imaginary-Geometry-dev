import IGBlueprint.Lib.N38_2FinDefs

/-!
# Node 38.2: measurability, and the turn of the null set

`exists_shrink`: a null set lies in the intersection of open sets, which is null; two given points can be left out.
`measurable_free`: for curves with finitely many double visits at the scale `ε` on the boundary (`Good`), the absence of a
double visit in such an intersection is a measurable event. `good_nice`: `Good` holds in all charts.
`turned_null`: the null set in the coordinate of the arc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N38_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N38_1Fin (Vis Good isClosed_vis isClosed_ex measurable_good level_step cutStep singleStep nice_inj)
open IGBlueprint.Lib.N17_2Moves (Moves)
open IGBlueprint.Lib.N17_1Fin (tn)
open IGBlueprint.Lib.N19_3Fin (Nice nice_cont turnT)

attribute [-instance] curveTopology

variable {K ε : ℝ} {w : Word} {g : SphereMap} {N : Set ℝ}

local notation "cl" => closure (half : Set Sph)

/-- **Open sets shrinking to a null set**, off two points. -/
theorem exists_shrink (hN : volume N = 0) (a b : ℝ) : ∃ U : ℕ → Set ℝ, (∀ n, IsOpen (U n)) ∧ Antitone U ∧
    (∀ x ∈ N, x ≠ a → x ≠ b → ∀ n, x ∈ U n) ∧ (∀ n, a ∉ U n ∧ b ∉ U n) ∧ volume (⋂ n, U n) = 0 := by
  have h1 : ∀ n : ℕ, ∃ O : Set ℝ, N ⊆ O ∧ IsOpen O ∧ volume O < ((n : ℝ≥0∞) + 1)⁻¹ := fun n => by
    refine Set.exists_isOpen_lt_of_lt N _ ?_
    rw [hN]
    exact ENNReal.inv_pos.2 (by simp)
  choose O hO1 hO2 hO3 using h1
  have hc : IsClosed ({a, b} : Set ℝ) := (toFinite _).isClosed
  refine ⟨fun n => (⋂ k ∈ Finset.range (n + 1), O k) \ {a, b}, fun n => ?_, fun m n hmn => ?_, ?_, ?_, ?_⟩
  · exact (isOpen_biInter_finset fun k _ => hO2 k).sdiff hc
  · exact sdiff_subset_sdiff_left (biInter_subset_biInter_left fun k hk =>
      Finset.mem_range.2 ((Finset.mem_range.1 hk).trans_le (Nat.add_le_add_right hmn 1)))
  · refine fun x hx h1 h2 n => ⟨mem_iInter₂.2 fun k _ => hO1 k hx, ?_⟩
    rintro (h | h)
    · exact h1 h
    · exact h2 h
  · exact fun n => ⟨fun h => h.2 (Or.inl rfl), fun h => h.2 (Or.inr rfl)⟩
  · refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun r hr _ => ?_) bot_le
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (a := (r : ℝ≥0∞)) (by simpa using hr.ne')
    refine (measure_mono ((iInter_subset _ n).trans (sdiff_subset.trans
      (iInter₂_subset n (Finset.mem_range.2 n.lt_succ_self))))).trans ((hO3 n).le.trans ?_)
    rw [zero_add]
    exact (ENNReal.inv_le_inv.2 le_self_add).trans hn.le

theorem inj_real (hg : Nice g) {x y : ℝ} (h : g (realPt x) = g (realPt y)) : x = y :=
  N9_8.realPt_injective (nice_inj hg (N9_8.realPt_mem_closure_half x) (N9_8.realPt_mem_closure_half y) h)

/-- A double visit in an open set is a measurable event. -/
theorem measurable_open (hg : Nice g) {U : Set ℝ} (hU : IsOpen U) :
    MeasurableSet {c : Curve | ∃ x ∈ U, Vis c ε 2 (g (realPt x))} := by
  obtain ⟨F, hF, -, hFU, -⟩ := hU.exists_iUnion_isClosed
  have hc : Continuous fun x : ℝ => g (realPt x) :=
    (nice_cont hg).comp_continuous N8_1Fin.continuous_realPt N9_8.realPt_mem_closure_half
  have h1 : ∀ n k : ℕ, IsClosed {c : Curve | ∃ z, (c, z) ∈ {q : Curve × Sph |
      q.2 ∈ (fun x : ℝ => g (realPt x)) '' (F n ∩ Icc (-(k : ℝ)) k) ∧ Vis q.1 ε 2 q.2}} := fun n k => by
    refine isClosed_ex ?_
    have h2 : IsCompact (F n ∩ Icc (-(k : ℝ)) k) := isCompact_Icc.inter_left (hF n)
    exact ((h2.image hc).isClosed.preimage continuous_snd).inter (isClosed_vis ε 2)
  convert MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun k => (h1 n k).measurableSet using 1
  ext c
  simp only [mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨x, hx, hv⟩
    rw [← hFU] at hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    obtain ⟨k, hk⟩ := exists_nat_ge |x|
    exact ⟨n, k, _, ⟨x, ⟨hn, abs_le.1 hk⟩, rfl⟩, hv⟩
  · rintro ⟨n, k, _, ⟨x, ⟨hx, -⟩, rfl⟩, hv⟩
    exact ⟨x, hFU ▸ mem_iUnion.2 ⟨n, hx⟩, hv⟩

/-- **The absence of a double visit in the intersection is a measurable event**, on the good curves. -/
theorem measurable_free (hg : Nice g) {U : ℕ → Set ℝ} (hU : ∀ n, IsOpen (U n)) (hA : Antitone U) :
    MeasurableSet {c : Curve | Good ε (g '' frontier half) c → Free ε g (⋂ n, U n) c} := by
  have hB : IsClosed (g '' frontier half) :=
    ((N19_1Rep.ccl.of_isClosed_subset isClosed_frontier frontier_subset_closure).image_of_continuousOn
      ((nice_cont hg).mono frontier_subset_closure)).isClosed
  convert (measurable_good ε hB).compl.union
    (MeasurableSet.iInter fun n => measurable_open (ε := ε) hg (hU n)).compl using 1
  ext c
  simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_iInter]
  constructor
  · intro h
    by_cases hc : Good ε (g '' frontier half) c
    · right
      intro hn
      have h1 : ∀ z ∈ {z | z ∈ g '' frontier half ∧ Vis c ε 2 z}, ∀ᶠ n in atTop, ∀ x ∈ U n, g (realPt x) ≠ z := by
        rintro z ⟨-, hv⟩
        by_cases hz : ∃ x : ℝ, g (realPt x) = z
        · obtain ⟨x, rfl⟩ := hz
          have hx : x ∉ ⋂ n, U n := fun hx => h hc x hx hv
          simp only [mem_iInter, not_forall] at hx
          obtain ⟨n, hn⟩ := hx
          filter_upwards [eventually_ge_atTop n] with k hk y hy he
          exact hn (hA hk (inj_real hg he ▸ hy))
        · exact Eventually.of_forall fun n x _ he => hz ⟨x, he⟩
      obtain ⟨n, hn'⟩ := ((eventually_all_finite hc.edgeFin).2 h1).exists
      obtain ⟨x, hx, hv⟩ := hn n
      exact hn' _ ⟨mem_image_of_mem g (N17_2Far.pt_real_mem x), hv⟩ x hx rfl
    · exact Or.inl hc
  · rintro (h | h) hc
    · exact absurd hc h
    · exact fun x hx hv => h fun n => ⟨x, mem_iInter.1 hx n, hv⟩

/-- **The counts of 38.1 in all charts.** -/
theorem good_nice (hK : 8 ≤ K) (hw : w.filling K) (hl : w.nonneg) (hε : 0 < ε) (hg : Nice g) :
    ∀ᵐ c ∂inChart g (chordal K w), Good ε (g '' frontier half) c := by
  have hall : ∀ m, N38_1Fin.Level K ε m := fun m => by
    induction m with
    | zero => exact fun w _ _ g _ => Eventually.of_forall fun c => Or.inl (N17_2Moves.moves_zero _ _)
    | succ m ih => exact level_step cutStep singleStep hK hε ih
  filter_upwards [ae_all_iff.2 fun m => hall m w hw hl g hg] with c hc
  obtain ⟨m, hm⟩ := N17_2Moves.exists_not_Moves c (show 0 < ε / 32 by positivity)
  exact (hc m).resolve_left hm

/-! ### The coordinate of the arc -/

theorem turnT_real {x : ℝ} (h0 : x ≠ 0) (h1 : x ≠ -1) : turnT (realPt (-x⁻¹ - 1)) = realPt x := by
  have h2 : -x⁻¹ - 1 ≠ 0 := fun h => h1 (by
    have h3 : x⁻¹ = -1 := by linarith
    rw [← inv_inv x, h3]; norm_num)
  have h4 : ∀ {t : ℝ}, t ≠ 0 → tn (realPt t) = realPt (-t⁻¹ - 1) := fun ht => by
    rw [tn, N16_1Fin.turn_real 1 ht, inv_one]
  have h5 : -(-x⁻¹ - 1)⁻¹ - 1 ≠ 0 := fun h => by
    have h6 : (-x⁻¹ - 1)⁻¹ = -1 := by linarith
    have h7 : -x⁻¹ - 1 = -1 := by rw [← inv_inv (-x⁻¹ - 1), h6]; norm_num
    exact inv_ne_zero h0 (by linarith)
  show tn (tn (realPt (-x⁻¹ - 1))) = _
  rw [h4 h2, h4 h5]
  congr 1
  have h8 : 1 + x ≠ 0 := fun h => h1 (by linarith)
  field_simp
  ring

/-- **The null set in the coordinate of the arc.** -/
theorem turned_null (hN : volume N = 0) (h0 : (0 : ℝ) ∉ N) (h1 : (-1 : ℝ) ∉ N) :
    volume ((fun x : ℝ => -x⁻¹ - 1) '' N) = 0 ∧ ∀ s ∈ (fun x : ℝ => -x⁻¹ - 1) '' N, s ≠ 0 ∧ s ≠ -1 := by
  refine ⟨addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (fun x hx => ?_) hN, ?_⟩
  · exact (((differentiableAt_inv (fun h => h0 (h ▸ hx))).neg).sub_const 1).differentiableWithinAt
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨fun h => h1 ?_, fun h => ?_⟩
    · have h3 : x⁻¹ = -1 := by linarith [show -x⁻¹ - 1 = 0 from h]
      rwa [← inv_inv x, h3, show ((-1 : ℝ))⁻¹ = -1 by norm_num] at hx
    · have h3 : x⁻¹ = 0 := by linarith [show -x⁻¹ - 1 = -1 from h]
      exact h0 (inv_eq_zero.1 h3 ▸ hx)

end IGBlueprint.Lib.N38_2Fin
