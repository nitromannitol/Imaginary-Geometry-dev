import IGBlueprint.Lib.PrintedP1UpTo
import IGBlueprint.Lib.N21_3Stop

/-!
# The first time after an exit at which the path meets a closed set

The first time after the exit of a window `W₀` at which the path meets a closed set `C`, cut at the
exit of a larger window `W`, is a stopping time of the path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.PrintedIV.Tail

open IGBlueprint IGBlueprint.Lib

/-- The times at or after `t₀` at which `a` is in `C`, together with the time `t₁`. -/
def hitSet (C : Set ℂ) (a : PlaneRay) (t₀ t₁ : ℝ) : Set ℝ :=
  insert t₁ (Ici t₀ ∩ a.η ⁻¹' C)

/-- The first time after the exit of `W₀` at which the path is in `C`, cut at the exit of `W`. -/
def hitStop (C : Set ℂ) (W₀ W : Window) (a : PlaneRay) : ℝ :=
  sInf (hitSet C a (a.exitTime W₀) (a.exitTime W))

lemma hitStop_le_iff {C : Set ℂ} (hC : IsClosed C) {a : PlaneRay} (hη : Continuous a.η) {t₀ t₁ t : ℝ}
    (h01 : t₀ ≤ t₁) :
    sInf (hitSet C a t₀ t₁) ≤ t ↔ t₁ ≤ t ∨ ∃ s, t₀ ≤ s ∧ s ≤ t ∧ a.η s ∈ C := by
  have ne : (hitSet C a t₀ t₁).Nonempty := ⟨t₁, mem_insert _ _⟩
  have bd : BddBelow (hitSet C a t₀ t₁) := by
    refine ⟨t₀, fun s hs => ?_⟩
    rcases hs with rfl | hs
    · exact h01
    · exact hs.1
  have cl : IsClosed (hitSet C a t₀ t₁) := by
    rw [hitSet, insert_eq]
    exact isClosed_singleton.union (isClosed_Ici.inter (hC.preimage hη))
  constructor
  · intro h
    rcases cl.csInf_mem ne bd with h1 | h1
    · exact Or.inl (h1 ▸ h)
    · exact Or.inr ⟨_, h1.1, h, h1.2⟩
  · rintro (h | ⟨s, h0, h1, h2⟩)
    · exact (csInf_le bd (mem_insert _ _)).trans h
    · exact (csInf_le bd (mem_insert_of_mem _ ⟨h0, h2⟩)).trans h1

/-- A closed set met, up to time `t` and after `t₀`, seen through rational times. -/
lemma exists_hit_iff {C : Set ℂ} (hC : IsClosed C) {a : PlaneRay} (hη : Continuous a.η) {t₀ t : ℝ}
    (h0 : t₀ ≤ t) :
    (∃ s, t₀ ≤ s ∧ s ≤ t ∧ a.η s ∈ C) ↔ ∀ k : ℕ, ∃ q : ℚ,
      a.η (min (q : ℝ) t) ∈ thickening (1 / ((k : ℝ) + 1)) C ∧
      t₀ ≤ min (min (q : ℝ) t + 1 / ((k : ℝ) + 1)) t := by
  constructor
  · rintro ⟨s, s0, s1, sC⟩ k
    have pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
      (Metric.tendsto_nhds.1 (hη.tendsto s) _ pos)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self s (lt_min hε pos))
    have qt : min (q : ℝ) t = q := min_eq_left (hq2.le.trans s1)
    have m1 := min_le_left ε (1 / ((k : ℝ) + 1))
    have m2 := min_le_right ε (1 / ((k : ℝ) + 1))
    refine ⟨q, ?_, ?_⟩
    · rw [qt]
      refine mem_thickening_iff.2 ⟨a.η s, sC, hball ?_⟩
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    · rw [qt]
      exact le_min (by linarith) h0
  · intro h
    choose q hq using h
    set d : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hd
    set s : ℕ → ℝ := fun k => min (q k : ℝ) t with hs
    have d1 : ∀ k, d k ≤ 1 := fun k => by
      rw [hd]
      exact (div_le_one (by positivity)).2 (le_add_of_nonneg_left (Nat.cast_nonneg k))
    have mem : ∀ k, s k ∈ Icc (t₀ - 1) t := fun k => by
      have h2 : t₀ ≤ s k + d k := (hq k).2.trans (min_le_left _ _)
      exact ⟨by linarith [d1 k], min_le_right _ _⟩
    obtain ⟨u, hu, φ, φm, lim⟩ := isCompact_Icc.tendsto_subseq mem
    have d0 : Tendsto (fun n => d (φ n)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp φm.tendsto_atTop
    have u0 : t₀ ≤ u := by
      have := lim.add d0
      rw [add_zero] at this
      exact ge_of_tendsto' this fun n => (hq (φ n)).2.trans (min_le_left _ _)
    have ne : C.Nonempty := by
      obtain ⟨w, hw, -⟩ := mem_thickening_iff.1 (hq 0).1
      exact ⟨w, hw⟩
    have dist0 : infDist (a.η u) C = 0 := by
      have l1 : Tendsto (fun n => infDist (a.η (s (φ n))) C) atTop (𝓝 (infDist (a.η u) C)) :=
        ((continuous_infDist_pt C).comp hη).continuousAt.tendsto.comp lim
      have l2 : Tendsto (fun n => infDist (a.η (s (φ n))) C) atTop (𝓝 0) := by
        refine squeeze_zero (fun n => infDist_nonneg) (fun n => ?_) d0
        obtain ⟨w, hw, dw⟩ := mem_thickening_iff.1 (hq (φ n)).1
        exact (infDist_le_dist_of_mem hw).trans dw.le
      exact tendsto_nhds_unique l1 l2
    exact ⟨u, u0, hu.2, (hC.mem_iff_infDist_zero ne).2 dist0⟩

/-- **The first time after the exit of `W₀` at which the path meets `C`, cut at the exit of `W`,
is a stopping time.** -/
theorem recordStop_hitStop {P : Measure PlaneRay} {C : Set ℂ} (hC : IsClosed C) {W₀ W : Window}
    (h00 : (0 : ℂ) ∈ points W₀) (h0 : (0 : ℂ) ∈ points W) (hsub : points W₀ ⊆ points W)
    (hP₀ : ∀ᵐ a ∂P, a ∈ IGBlueprint.Lib.N20_0.planeCont ∧
      (a.η (a.exitTime W₀) ∉ points W₀ ∧ ∀ s < a.exitTime W₀, a.η s ∈ points W₀) ∧
      Tendsto a.η atBot (𝓝 0))
    (hP : ∀ᵐ a ∂P, a ∈ IGBlueprint.Lib.N20_0.planeCont ∧
      (a.η (a.exitTime W) ∉ points W ∧ ∀ s < a.exitTime W, a.η s ∈ points W) ∧
      Tendsto a.η atBot (𝓝 0)) :
    RecordStop P PlaneRay.past (hitStop C W₀ W) := by
  have R0 := IGBlueprint.PrintedIV.UpTo.recordStop_exit_leaves h00 hP₀
  have R1 := IGBlueprint.PrintedIV.UpTo.recordStop_exit_leaves h0 hP
  have known : ∀ t : ℝ, Known P (observed (fun a : PlaneRay => a.past t))
      {a | hitStop C W₀ W a ≤ t} := by
    intro t
    obtain ⟨B1, m1, e1⟩ := R1.2 t
    obtain ⟨B0, m0, e0⟩ := R0.2 t
    have early : ∀ u : ℝ, ∃ B : Set PlaneRay,
        MeasurableSet[observed (fun a : PlaneRay => a.past u)] B ∧
        ∀ᵐ a ∂P, (a.exitTime W₀ ≤ u ↔ a ∈ B) := fun u => R0.2 u
    choose E mE eE using early
    set d : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hd
    refine ⟨B1 ∪ (B0 ∩ ⋂ k : ℕ, ⋃ q : ℚ,
        (fun a : PlaneRay => a.past t) ⁻¹' {f | (f (q : ℝ)).2.2 ∈ thickening (d k) C} ∩
          E (min (min (q : ℝ) t + d k) t)), ?_, ?_⟩
    · let : MeasurableSpace PlaneRay := observed (fun a : PlaneRay => a.past t)
      refine m1.union (m0.inter (MeasurableSet.iInter fun k => MeasurableSet.iUnion fun q => ?_))
      refine MeasurableSet.inter (MeasurableSpace.measurableSet_comap.2 ⟨_, ?_, rfl⟩) ?_
      · exact isOpen_thickening.measurableSet.preimage
          ((measurable_snd.comp measurable_snd).comp (measurable_pi_apply (q : ℝ)))
      · obtain ⟨S, hS, hSe⟩ := MeasurableSpace.measurableSet_comap.1 (mE (min (min (q : ℝ) t + d k) t))
        set v : ℝ := min (min (q : ℝ) t + d k) t with hv
        have vt : v ≤ t := min_le_right _ _
        refine MeasurableSpace.measurableSet_comap.2
          ⟨(fun f (r : ℝ) => f (min r v)) ⁻¹' S, ?_, ?_⟩
        · exact hS.preimage (measurable_pi_iff.2 fun r => measurable_pi_apply _)
        · rw [← hSe]
          ext a
          have e : (fun r => a.past t (min r v)) = a.past v := by
            funext r
            simp only [PlaneRay.past, min_eq_left ((min_le_right r v).trans vt)]
          show (fun r => a.past t (min r v)) ∈ S ↔ a.past v ∈ S
          rw [e]
    have all : ∀ᵐ a ∂P, ∀ (k : ℕ) (q : ℚ),
        (a.exitTime W₀ ≤ min (min (q : ℝ) t + d k) t ↔ a ∈ E (min (min (q : ℝ) t + d k) t)) :=
      ae_all_iff.2 fun k => ae_all_iff.2 fun q => eE _
    filter_upwards [hP₀, hP, e0, e1, all] with a ha0 ha e0a e1a alla
    have hη : Continuous a.η := ha.1.1.2
    have h01 : a.exitTime W₀ ≤ a.exitTime W := by
      by_contra h
      exact ha.2.1.1 (hsub (ha0.2.1.2 _ (not_le.1 h)))
    show sInf (hitSet C a (a.exitTime W₀) (a.exitTime W)) ≤ t ↔ _
    rw [hitStop_le_iff hC hη h01, mem_union, mem_inter_iff]
    refine or_congr e1a ?_
    constructor
    · rintro ⟨s, s0, s1, sC⟩
      have T0 : a.exitTime W₀ ≤ t := s0.trans s1
      refine ⟨e0a.1 T0, mem_iInter.2 fun k => ?_⟩
      obtain ⟨q, q1, q2⟩ := (exists_hit_iff hC hη T0).1 ⟨s, s0, s1, sC⟩ k
      exact mem_iUnion.2 ⟨q, q1, (alla k q).1 q2⟩
    · rintro ⟨hB, hk⟩
      have T0 : a.exitTime W₀ ≤ t := e0a.2 hB
      refine (exists_hit_iff hC hη T0).2 fun k => ?_
      obtain ⟨q, q1, q2⟩ := mem_iUnion.1 (mem_iInter.1 hk k)
      exact ⟨q, q1, (alla k q).2 q2⟩
  refine ⟨?_, known⟩
  have nm : NullMeasurable (hitStop C W₀ W) P := by
    refine measurable_of_Iic (δ := NullMeasurableSpace PlaneRay P) fun t => ?_
    show NullMeasurableSet {a | hitStop C W₀ W a ≤ t} P
    obtain ⟨B, mB, eB⟩ := known t
    have le : observed (fun a : PlaneRay => a.past t) ≤ (inferInstance : MeasurableSpace PlaneRay) :=
      (IGBlueprint.Lib.N21_3.measurable_past t).comap_le
    refine (le _ mB).nullMeasurableSet.congr ?_
    exact eventuallyEqSet_iff.2 (eB.mono fun a h => h.symm)
  exact nm.aemeasurable

end IGBlueprint.PrintedIV.Tail
