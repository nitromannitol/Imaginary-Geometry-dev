import MoT.S13KE
import MoT.S13C0A

/-!
# 13.K, part F: a weight `T` at which the parts on the left are continuous at the position `k/2`

`exists_weight`: for some `T ≥ k + 2`, almost surely in the fan of weight `T` the parts on the left of the rays at `k/2 + 1/(n+1)` decrease to the part on the
left of the ray at `k/2`. In a larger fan the probability that a fixed point is on the left of the ray at `x` is monotone in `x`, so all these
functions (for rational points) are continuous at `y + k/2` for some `y`; the part on the right of the ray at `y` is the fan of weight `T`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S13K

open MoT.S13F

/-- The positions which come down to `k/2`. -/
def pos (γ : ℝ) (n : ℕ) : ℝ := γ ^ 2 / 2 + 1 / ((n : ℝ) + 1)

theorem pos_gt (γ : ℝ) (n : ℕ) : γ ^ 2 / 2 < pos γ n := by
  have : (0:ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  unfold pos; linarith

theorem pos_le (γ : ℝ) (n : ℕ) : pos γ n ≤ γ ^ 2 / 2 + 1 := by
  have : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  unfold pos; linarith

theorem tendsto_pos (γ : ℝ) : Tendsto (pos γ) atTop (𝓝 (γ ^ 2 / 2)) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (γ ^ 2 / 2)
  rw [add_zero] at h
  exact h

theorem pos_anti (γ : ℝ) {m n : ℕ} (h : m < n) : pos γ n < pos γ m := by
  unfold pos
  have : (m : ℝ) < n := by exact_mod_cast h
  have : 1 / ((n : ℝ) + 1) < 1 / ((m : ℝ) + 1) := by gcongr
  linarith

/-- Rational points of the plane. -/
def rat (q : ℚ × ℚ) : ℂ := ⟨q.1, q.2⟩

theorem dense_rat : DenseRange rat := by
  have h1 : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) := Rat.denseRange_cast.prodMap Rat.denseRange_cast
  exact Complex.equivRealProdCLM.symm.surjective.denseRange.comp h1 Complex.equivRealProdCLM.symm.continuous

theorem ae_ae_of_given {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} {F : Ω → X}
    {K : X → Measure Ω} (hK : Given P F id K) {Q : Ω → Prop} (hQ : ∀ᵐ ω ∂P, Q ω) : ∀ᵐ x ∂P.map F, ∀ᵐ ω ∂K x, Q ω := by
  obtain ⟨E, hsub, hEm, hE0⟩ := exists_measurable_superset_of_null (ae_iff.1 hQ)
  obtain ⟨hF, -, hKm, -, hlaw⟩ := hK
  have h := hlaw univ E MeasurableSet.univ hEm
  have h0 : P {ω | F ω ∈ univ ∧ id ω ∈ E} = 0 := measure_mono_null (fun ω hω => hω.2) hE0
  rw [h0, preimage_univ, Measure.restrict_univ] at h
  have hm : AEMeasurable (fun x => K x E) (P.map F) := (Measure.measurable_coe hEm).comp_aemeasurable hKm
  have h1 : ∫⁻ x, K x E ∂(P.map F) = 0 := by rw [lintegral_map' hm hF, ← h]
  filter_upwards [(lintegral_eq_zero_iff' hm).1 h1] with x hx
  exact ae_iff.2 (measure_mono_null hsub hx)

/-- The larger fan has weight `3k/2 + 4`. -/
theorem good_shift {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : ∃ y ∈ Ioo (γ ^ 2 / 2) (γ ^ 2 / 2 + 1), ∀ᵐ h ∂(fanData γ (3 * γ ^ 2 / 2 + 4)).law, ∀ q : ℚ × ℚ,
    ¬ ((∀ n, rat q ∈ side (ray γ (3 * γ ^ 2 / 2 + 4) (y + pos γ n) h) .left) ∧ rat q ∈ side (ray γ (3 * γ ^ 2 / 2 + 4) (y + γ ^ 2 / 2) h) .right) := by
  have hk : 0 < γ ^ 2 := by have := hγ.1; positivity
  set T := 3 * γ ^ 2 / 2 + 4 with hT
  have := prob_fan hγ T
  let g : ℚ × ℚ → ℝ → ℝ≥0∞ := fun q x => (fanData γ T).law {h | rat q ∈ side (ray γ T x h) .left}
  set S := Icc (γ ^ 2 / 2) (γ ^ 2 + 2) with hS
  have mono : ∀ q, MonotoneOn (g q) S := by
    intro q x hx x' hx' hxx
    rcases hxx.lt_or_eq with hlt | rfl
    · refine measure_mono_ae ?_
      filter_upwards [rays_mono hγ (fun b : Bool => if b then x' else x) (fun b => by cases b <;> simp [hx.1, hx'.1])
        (fun b => by cases b <;> simp only [hT, ite_true, ite_false, Bool.false_eq_true] <;> linarith [hx.2, hx'.2])] with h hh h1
      exact (hh.2 false true (by simpa using hlt)).1 h1
    · exact le_rfl
  have hc : (⋃ q, {x ∈ S | ¬ ContinuousWithinAt (g q) S x}).Countable := countable_iUnion fun q => (mono q).countable_not_continuousWithinAt
  have hc' : ((fun y : ℝ => y + γ ^ 2 / 2) ⁻¹' ⋃ q, {x ∈ S | ¬ ContinuousWithinAt (g q) S x}).Countable := hc.preimage (add_left_injective _)
  obtain ⟨y, hy, hyc⟩ := (hc'.dense_compl ℝ).exists_mem_open (isOpen_Ioo (a := γ ^ 2 / 2) (b := γ ^ 2 / 2 + 1)) (nonempty_Ioo.2 (by linarith))
  refine ⟨y, hyc, ?_⟩
  have hyS : y + γ ^ 2 / 2 ∈ S := ⟨by linarith [hyc.1], by linarith [hyc.2]⟩
  have hnS : ∀ n, y + pos γ n ∈ S := fun n => ⟨by linarith [hyc.1, pos_gt γ n], by linarith [hyc.2, pos_le γ n]⟩
  have hcont : ∀ q, ContinuousWithinAt (g q) S (y + γ ^ 2 / 2) := fun q => by
    by_contra hn
    exact hy (mem_iUnion.2 ⟨q, hyS, hn⟩)
  let x : Option ℕ → ℝ := fun i => i.elim (y + γ ^ 2 / 2) fun n => y + pos γ n
  have hxS : ∀ i, x i ∈ S := fun i => by cases i; exacts [hyS, hnS _]
  have hr := rays_mono hγ (T := T) x (fun i => (hxS i).1) fun i => by have := (hxS i).2; linarith [hT]
  refine ae_all_iff.2 fun q => ?_
  have hyT : y + γ ^ 2 / 2 ∈ Ioo 0 T := ⟨by linarith [hyS.1], by linarith [hyS.2]⟩
  set A : Set HField := {h | rat q ∈ side (ray γ T (y + γ ^ 2 / 2) h) .left} with hA
  set B : Set HField := {h | ∀ n, rat q ∈ side (ray γ T (y + pos γ n) h) .left} with hB
  have hAm : NullMeasurableSet A (fanData γ T).law := by
    refine ((measurable_ray hγ hyT) (measurableSet_holds (rat q) 0 .left)).nullMeasurableSet.congr ?_
    filter_upwards [hr] with h hh
    have := (hh.1 none).holds_iff (rat q) (r := 0) .left
    rw [Metric.closedBall_zero, singleton_subset_iff] at this
    exact propext this
  have hAB : A ≤ᵐ[(fanData γ T).law] B := by
    filter_upwards [hr] with h hh h1 n
    exact (hh.2 none (some n) (by simpa [x] using pos_gt γ n)).1 h1
  have hBA : (fanData γ T).law B ≤ (fanData γ T).law A := by
    have ht : Tendsto (fun n => g q (y + pos γ n)) atTop (𝓝 (g q (y + γ ^ 2 / 2))) :=
      (hcont q).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(tendsto_pos γ).const_add y, Eventually.of_forall hnS⟩)
    exact ge_of_tendsto' ht fun n => measure_mono fun h hh => hh n
  have he := ae_eq_of_ae_subset_of_measure_ge hAB hBA hAm (measure_ne_top _ _)
  filter_upwards [he, hr] with h h1 h2 h3
  have h4 : h ∈ A := by rw [show (h ∈ A) = (h ∈ B) from h1]; exact h3.1
  exact disjoint_left.1 (h2.1 none).disjoint h4 h3.2

/-- No disk is on the left of all rays `pos γ n` and on the right of the ray `k/2`. -/
def NoDisk (γ T : ℝ) (h : HField) : Prop := ∀ (q : ℚ × ℚ) (m : ℕ),
  ¬ ((∀ n, ray γ T (pos γ n) h ∈ Holds (rat q) (1 / ((m : ℝ) + 1)) .left) ∧ ray γ T (γ ^ 2 / 2) h ∈ Holds (rat q) (1 / ((m : ℝ) + 1)) .right)

theorem measurableSet_noDisk {γ T : ℝ} (hγ : γ ∈ Ioo 0 2) (hT : γ ^ 2 + 2 ≤ T) : MeasurableSet {h | NoDisk γ T h} := by
  have hk : 0 < γ ^ 2 := by have := hγ.1; positivity
  have hp : ∀ n, pos γ n ∈ Ioo 0 T := fun n => ⟨by linarith [pos_gt γ n], by linarith [pos_le γ n]⟩
  have e : {h | NoDisk γ T h} = ⋂ q : ℚ × ℚ, ⋂ m : ℕ, ((⋂ n, ray γ T (pos γ n) ⁻¹' Holds (rat q) (1 / ((m : ℝ) + 1)) .left) ∩
      ray γ T (γ ^ 2 / 2) ⁻¹' Holds (rat q) (1 / ((m : ℝ) + 1)) .right)ᶜ := by
    ext h; simp [NoDisk]
  rw [e]
  exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun m => ((MeasurableSet.iInter fun n => measurable_ray hγ (hp n) (measurableSet_holds _ _ _)).inter
    (measurable_ray hγ ⟨by linarith, by linarith⟩ (measurableSet_holds _ _ _))).compl

/-- In the fan of the right weight there is almost surely no such disk. -/
theorem ae_noDisk {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : ∃ T, γ ^ 2 + 2 ≤ T ∧ ∀ᵐ h ∂(fanData γ T).law, NoDisk γ T h := by
  have hk : 0 < γ ^ 2 := by have := hγ.1; positivity
  obtain ⟨y, hy, hq⟩ := good_shift hγ
  set T' := 3 * γ ^ 2 / 2 + 4 with hT'
  have hT : γ ^ 2 + 2 ≤ T' - y := by linarith [hy.2]
  refine ⟨T' - y, hT, ?_⟩
  have := prob_fan hγ T'
  have := prob_fan hγ (T' - y)
  let x : Option ℕ → ℝ := fun i => i.elim (γ ^ 2 / 2) (pos γ)
  have hx : ∀ i, x i ∈ Icc (γ ^ 2 / 2) (γ ^ 2 / 2 + 1) := fun i => by
    cases i with
    | none => exact ⟨le_rfl, by show γ ^ 2 / 2 ≤ γ ^ 2 / 2 + 1; linarith⟩
    | some n => exact ⟨(pos_gt γ n).le, pos_le γ n⟩
  have hyT : y ∈ Ioo 0 T' := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hx' : ∀ i, y + x i ∈ Ioo 0 T' := fun i => ⟨by linarith [hy.1, (hx i).1], by linarith [hy.2, (hx i).2]⟩
  have a1 := rays_mono hγ (T := T') (fun i => y + x i) (fun i => by linarith [hy.1, (hx i).1]) fun i => by linarith [hy.2, (hx i).2]
  have a2 := nice_ray hγ (T := T') hy.1.le (by linarith [hy.2])
  have b1 := base_given (x := fun i => y + x i) hγ hyT hx'
  have b2 := ae_ae_of_given (given_base hγ hyT) (a1.and (a2.and hq))
  have : IsProbabilityMeasure ((fanData γ T').law.map (ray γ T' y)) := (Measure.isProbabilityMeasure_map_iff (measurable_ray hγ hyT).aemeasurable).2 inferInstance
  obtain ⟨c, hc, hc'⟩ := (b1.and b2).exists
  set μ := base γ T' y c
  have := hc.prob
  have hn : Nice c := by
    obtain ⟨h, h1, h2⟩ := (hc.same.and hc').exists
    exact h1 ▸ h2.2.1
  obtain ⟨p, hp, hs, h0, h1, hb⟩ := hn.one .right
  obtain ⟨hl, hbr⟩ := hc.pocket p hp
  have hw : width p.side T' y = T' - y := by rw [hs]; simp [width, Side.select]
  have hbr' : ∀ᵐ h ∂μ, ∀ i, p.branch (ray γ T' (y + x i) h) = ray γ (T' - y) (x i) (sideField γ y p h) := by
    filter_upwards [hbr] with h hh i
    have := hh i (by rw [hs]; show S13F.Beyond .right y (y + x i); simp only [S13F.Beyond, Side.select]; norm_num; linarith [(hx i).1])
    rw [hw] at this
    rw [this, hs]
    simp [subPos, Side.select]
  rw [hw] at hl
  have hn2 : ∀ᵐ h ∂μ, ∀ i, Nice (ray γ (T' - y) (x i) (sideField γ y p h)) := by
    refine ae_all_iff.2 fun i => ae_of_ae_map (p := fun g => Nice (ray γ (T' - y) (x i) g)) hl.1 ?_
    rw [hl.2]
    exact nice_ray hγ (hx i).1 (by linarith [(hx i).2])
  have key : ∀ᵐ h ∂μ, NoDisk γ (T' - y) (sideField γ y p h) := by
    filter_upwards [hc', hbr', hn2, hc.pasted] with h h2 h3 h4 h5 q m h6
    have hparts : ∀ i s, p.chart '' part (ray γ (T' - y) (x i) (sideField γ y p h)) s ⊆ part (ray γ T' (y + x i) h) s := fun i s => by
      have h7 := h4 i
      rw [← h3 i] at h7 ⊢
      refine chart_part hn (h2.1.1 i) hp h0 h1 (by rw [hb, hs]) ?_ h7 s
      rw [hs]
      exact h5 .right i (by simp only [S13F.Beyond, Side.select]; norm_num; linarith [(hx i).1])
    have h8 : ∀ n, Metric.closedBall (rat q) (1 / ((m : ℝ) + 1)) ⊆ side (ray γ (T' - y) (pos γ n) (sideField γ y p h)) .left := fun n =>
      ((h4 (some n)).holds_iff (rat q) .left).1 (h6.1 n)
    have h9 : Metric.closedBall (rat q) (1 / ((m : ℝ) + 1)) ⊆ side (ray γ (T' - y) (γ ^ 2 / 2) (sideField γ y p h)) .right :=
      ((h4 none).holds_iff (rat q) .right).1 h6.2
    set V := Metric.ball (rat q) (1 / ((m : ℝ) + 1)) with hV
    have hVn : V.Nonempty := ⟨rat q, Metric.mem_ball_self (by positivity)⟩
    have hVH : V ⊆ H := fun z hz => (side_sub _ _ (h9 (Metric.ball_subset_closedBall hz))).1
    have hpole : pole ∉ onSphere p.dom := by rintro ⟨z, -, e⟩; exact OnePoint.coe_ne_infty _ e
    obtain ⟨e1, e2, e3⟩ := S13C0.chart_fin hp.2.2.2.2.1.1 hpole
    have hO : IsOpen (localCoord p.chart '' V) :=
      SmallGammaGeodesics.CC.isOpen_image_conf Metric.isOpen_ball (e2.mono hVH) (e3.injOn.mono hVH)
    obtain ⟨q', w, hw, hw'⟩ := dense_rat.exists_mem_open hO (hVn.image _)
    have h10 : ∀ i s, w ∈ side (ray γ (T' - y) (x i) (sideField γ y p h)) s → rat q' ∈ side (ray γ T' (y + x i) h) s := fun i s hw1 => by
      show pt (rat q') ∈ part _ s
      rw [← hw', ← e1 w (hVH hw)]
      exact hparts i s (mem_image_of_mem _ hw1)
    exact h2.2.2 q' ⟨fun n => h10 (some n) .left (h8 n (Metric.ball_subset_closedBall hw)), h10 none .right (h9 (Metric.ball_subset_closedBall hw))⟩
  rw [← hl.2]
  exact (ae_map_iff hl.1 (measurableSet_noDisk hγ hT)).2 key

/-- **The choice of the weight.** Almost surely the parts on the left of the rays at `pos γ n` decrease to the part on the left of the ray at `k/2`. -/
theorem exists_weight {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : ∃ T, γ ^ 2 + 2 ≤ T ∧ ∀ᵐ h ∂(fanData γ T).law,
    (∀ n, Nice (ray γ T (pos γ n) h)) ∧ Nice (ray γ T (γ ^ 2 / 2) h) ∧
    (Antitone fun n => side (ray γ T (pos γ n) h) .left) ∧ (∀ n, side (ray γ T (γ ^ 2 / 2) h) .left ⊆ side (ray γ T (pos γ n) h) .left) ∧
    interior (⋂ n, side (ray γ T (pos γ n) h) .left) ⊆ side (ray γ T (γ ^ 2 / 2) h) .left := by
  have hk : 0 < γ ^ 2 := by have := hγ.1; positivity
  obtain ⟨T, hT, hd⟩ := ae_noDisk hγ
  refine ⟨T, hT, ?_⟩
  let x : Option ℕ → ℝ := fun i => i.elim (γ ^ 2 / 2) (pos γ)
  have hx : ∀ i, x i ∈ Icc (γ ^ 2 / 2) (γ ^ 2 / 2 + 1) := fun i => by
    cases i with
    | none => exact ⟨le_rfl, by show γ ^ 2 / 2 ≤ γ ^ 2 / 2 + 1; linarith⟩
    | some n => exact ⟨(pos_gt γ n).le, pos_le γ n⟩
  filter_upwards [hd, rays_mono hγ x (fun i => (hx i).1) fun i => by linarith [(hx i).2]] with h h1 h2
  refine ⟨fun n => h2.1 (some n), h2.1 none, ?_, fun n => (h2.2 none (some n) (pos_gt γ n)).1, ?_⟩
  · intro m n hmn
    rcases hmn.lt_or_eq with h3 | rfl
    · exact (h2.2 (some n) (some m) (pos_anti γ h3)).1
    · exact le_rfl
  · intro z hz
    by_contra hn
    set c := ray γ T (γ ^ 2 / 2) h with hc
    have hN : Nice c := h2.1 none
    set I := interior (⋂ n, side (ray γ T (pos γ n) h) .left) with hI
    have hzH : z ∈ H := (side_sub _ _ (mem_iInter.1 (interior_subset hz) 0)).1
    have hne : (I ∩ side c .right).Nonempty := by
      by_cases ht : pt z ∈ c.trace
      · obtain ⟨_, ⟨w, hw, rfl⟩, hw'⟩ := mem_closure_iff.1 (hN.run_closure .right ht) (pt '' I) (OnePoint.isOpenMap_coe _ isOpen_interior) ⟨z, hz, rfl⟩
        exact ⟨w, hw, hw'⟩
      · obtain ⟨s, hs⟩ := hN.cover (z := pt z) ⟨⟨z, hzH, rfl⟩, ht⟩
        cases s
        · exact absurd hs hn
        · exact ⟨z, hz, hs⟩
    obtain ⟨w, hw⟩ := hne
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (isOpen_interior.inter (hN.isOpen_side .right)) w hw
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨q, hq⟩ := dense_rat.exists_mem_open Metric.isOpen_ball ⟨w, Metric.mem_ball_self (half_pos hε)⟩
    have hsub : Metric.closedBall (rat q) (1 / ((m : ℝ) + 1)) ⊆ I ∩ side c .right := by
      refine Subset.trans (fun v hv => ?_) hb
      have h4 := Metric.mem_closedBall.1 hv
      have h5 := Metric.mem_ball.1 hq
      exact Metric.mem_ball.2 (by linarith [dist_triangle v (rat q) w])
    exact h1 q m ⟨fun n => ((h2.1 (some n)).holds_iff _ .left).2 fun v hv => mem_iInter.1 (interior_subset (hsub hv).1) n,
      (hN.holds_iff _ .right).2 fun v hv => (hsub hv).2⟩

end MoT.S13K
