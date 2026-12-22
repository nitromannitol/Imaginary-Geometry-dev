import IGBlueprint.Lib.N27_3ShoreTests
import IGBlueprint.Lib.N7_4PocketReader
import IGBlueprint.Lib.N7_1Field
import IGBlueprint.Lib.N5_2PocketBoundaryRead
import IGBlueprint.Lib.HarmBoundary

/-! The law of the chart field of a shore record, and its absolute continuity
against the one-force word agreeing with it at the contacts. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_3
open InteractingSLE

/-- A comparison with a point which is not moved by approaching. -/
theorem eventually_lt_iff_of_ne {a y : ℝ} (h : y ≠ a) : ∀ᶠ z in 𝓝 y, (z < a ↔ y < a) := by
  rcases h.lt_or_gt with h | h
  · filter_upwards [eventually_lt_nhds h] with z hz
    exact iff_of_true hz h
  · filter_upwards [eventually_gt_nhds h] with z hz
    exact iff_of_false (not_lt.2 hz.le) (not_lt.2 h.le)

/-- Force-word heights are locally constant off the marks. -/
theorem heights_eventually_eq (w : Word) (q : ℝ) {y : ℝ} (hy : y ∉ w.marks) :
    ∀ᶠ z in 𝓝 y, w.heights q z = w.heights q y := by
  have h0 : y ≠ 0 := fun h => hy (Or.inl h)
  have hL : ∀ i, y ≠ w.xL i := fun i h => hy (Or.inr (Or.inl ⟨i, h.symm⟩))
  have hR : ∀ i, y ≠ w.xR i := fun i h => hy (Or.inr (Or.inr ⟨i, h.symm⟩))
  filter_upwards [eventually_lt_iff_of_ne h0,
    eventually_all.2 fun i => eventually_lt_iff_of_ne (hL i),
    eventually_all.2 fun i => eventually_lt_iff_of_ne (hR i)] with z hz hzL hzR
  have eL : (Finset.univ.filter fun i => z < w.xL i) =
      Finset.univ.filter fun i => y < w.xL i :=
    Finset.filter_congr fun i _ => hzL i
  have eR : (Finset.univ.filter fun i => w.xR i ≤ z) =
      Finset.univ.filter fun i => w.xR i ≤ y :=
    Finset.filter_congr fun i _ => by
      rw [← not_lt, ← not_lt, hzR i]
  unfold Word.heights forceBoundaryData
  simp only [hz, eL, eR]

variable {k : ℝ} {g : GatePair}

theorem chartSteps_valid (K : ShoreKey k g) : (chartSteps K).valid := by
  intro y hy
  have hy' : y ∉ (keyWord K).marks := by
    intro h
    apply hy
    change y ∈ insert 0 (((keyWord K).left.map Prod.fst ++
      (keyWord K).right.map Prod.fst).toFinset)
    rw [Finset.mem_insert, List.mem_toFinset, List.mem_append, List.mem_map, List.mem_map]
    rcases h with h | ⟨i, hi⟩ | ⟨i, hi⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨(keyWord K).left.get i, List.get_mem _ _, hi⟩)
    · exact Or.inr (Or.inr ⟨(keyWord K).right.get i, List.get_mem _ _, hi⟩)
  filter_upwards [heights_eventually_eq (keyWord K) k hy'] with z hz
  exact congrArg (· + tilt k g) hz

/-- The finite set off which the chart word has the translated data. -/
def chartExc (K : ShoreKey k g) : Set ℝ :=
  (chartWord K).marks ∪ (fun x => x + keyShift K) ⁻¹' ((chartSteps K).changes : Set ℝ)

theorem chartExc_finite (K : ShoreKey k g) : (chartExc K).Finite :=
  (N7_1H.finite_marks _).union
    ((chartSteps K).changes.finite_toSet.preimage
      fun _ _ _ _ h => add_right_cancel h)

theorem chart_heights (hk : 0 < k) (K : ShoreKey k g) {x : ℝ} (hx : x ∉ chartExc K) :
    (chartWord K).heights k x = (keyWord K).heights k (x + keyShift K) + tilt k g := by
  have hxm : x ∉ (chartWord K).marks := fun h => hx (Or.inl h)
  have hx0 : x ≠ 0 := fun h => hxm (Or.inl h)
  have hc : x + keyShift K ∉ (chartSteps K).changes := fun h => hx (Or.inr h)
  have hb := chartSteps_valid K
  have hev : ∀ᶠ z in 𝓝 (x + keyShift K),
      (chartSteps K).value z = (chartSteps K).value (x + keyShift K) := hb _ hc
  have ht : ∀ l : Filter ℝ, l ≤ 𝓝 (x + keyShift K) →
      Tendsto (chartSteps K).value l (𝓝 ((chartSteps K).value (x + keyShift K))) :=
    fun l hl => tendsto_const_nhds.congr' (EventuallyEq.symm (hl hev))
  change (chartWord K).heights k x = (chartSteps K).value (x + keyShift K)
  rw [add_comm x]
  rw [add_comm x] at ht
  rcases hx0.lt_or_gt with h | h
  · rw [chartWord, N5_2.word_height_left_limit hk hb (keyShift K) 0 h hxm, zero_mul, add_zero]
    exact (ht _ nhdsWithin_le_nhds).limUnder_eq
  · rw [chartWord, N5_2.word_height_right_limit hk hb (keyShift K) 0 h, zero_mul, add_zero]
    exact (ht _ nhdsWithin_le_nhds).limUnder_eq

/-- The chart pull-back is the translation of the field followed by the tilt. -/
theorem chartPull_eq (K : ShoreKey k g) :
    (pullAdd hWin (fun z => z + (keyShift K : ℂ)) (fun _ => tilt k g) : HField → HField) =
      fun f : HField => shift (pullAdd hWin (fun z : ℂ => ((1 : ℝ) : ℂ) * z + (keyShift K : ℂ))
        (fun _ => 0) f) (tilt k g) := by
  funext f
  have e : (fun z : ℂ => ((1 : ℝ) : ℂ) * z + (keyShift K : ℂ)) =
      fun z => z + (keyShift K : ℂ) := by
    funext z
    rw [Complex.ofReal_one, one_mul]
  rw [e, N42_1Translation.pullAdd_translate, N42_1Translation.pullAdd_translate]
  refine ContinuousLinearMap.ext fun φ => ?_
  change Exist.flowField (keyShift K) (tilt k g) f φ =
    Exist.flowField (keyShift K) 0 f φ + regular hWin (fun _ => tilt k g) φ
  rw [N25_2.regular_apply (locallyIntegrableOn_const _), Exist.flowField_apply,
    Exist.flowField_apply, zero_mul, add_zero, integral_const_mul]

/-- The chart field of the active word field is the field of the chart word. -/
theorem chart_law (hk : 0 < k) (K : ShoreKey k g) :
    ((keyWord K).field k).map
        (pullAdd hWin (fun z => z + (keyShift K : ℂ)) (fun _ => tilt k g)) =
      (chartWord K).field k := by
  haveI := N7_3Base.isProbabilityMeasure_word_field hk (keyWord K)
  have h := N7_4.gff_pullAdd_affine_shift (P := (keyWord K).field k) (X := id)
    (N7_1H.finite_marks (keyWord K)) (N7_1F.gff_word k (keyWord K))
    (N7_1F.mean_spec k (keyWord K)) (a := 1) (c := keyShift K) (d := tilt k g) (k := k)
    (w' := chartWord K) (S := chartExc K) one_pos (chartExc_finite K)
    (fun x hx => Or.inl hx) (fun x hx => by rw [one_mul]; exact chart_heights hk K hx)
  rw [← h, chartPull_eq]
  rfl

/-- The corridor data agreeing with a one-force word on the contacts. -/
def Agree (k : ℝ) (g : GatePair) (K : ShoreKey k g) (s : Side) (x m : ℝ) (C : Corridor) : Prop :=
  ∀ u ∈ C.contacts, ∀ᶠ t in 𝓝[≠] u,
    (Word.one s x m).heights k t = (keyWord K).heights k (t + keyShift K) + tilt k g

theorem chart_matched (hk : 0 < k) (K : ShoreKey k g) (s : Side) (x m : ℝ) (C : Corridor)
    (hf : C.f = id) (ha : C.a = 0) (hagr : Agree k g K s x m C) :
    C.matched k (Word.one s x m) ((chartWord K).mean k) := by
  intro x0 hx0
  have h := hagr x0 hx0
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨r, hr, h⟩ := h
  refine ⟨r, hr, fun t ht => ?_⟩
  set w := Word.one s x m with hw
  have hC := N7_1F.mean_spec k (chartWord K)
  have hO := N7_1F.mean_spec k w
  have e : (fun z => (chartWord K).mean k (C.f z) - chi k * C.a z - w.mean k z) =
      fun z => (chartWord K).mean k z - w.mean k z := by
    funext z
    rw [hf, ha]
    simp
  rw [e]
  set E : Set ℝ := w.marks ∪ chartExc K ∪ {x0} with hE
  refine HarmRemovable.tendsto_zero_of_finite (x := x0) (ρ := r) (F := E)
    (((N7_1H.finite_marks w).union (chartExc_finite K)).union (finite_singleton x0))
    ((hC.1.mono inter_subset_right).sub (hO.1.mono inter_subset_right)) ?_ ?_ t ht
  · intro t _ _
    obtain ⟨A, hA⟩ := hC.2.1
    obtain ⟨B, hB⟩ := hO.2.1
    refine ⟨1, one_pos, A + B, fun z hz => ?_⟩
    exact (abs_sub _ _).trans (add_le_add (hA z hz.2) (hB z hz.2))
  · intro u hu huE
    have huw : u ∉ w.marks := fun h => huE (Or.inl (Or.inl h))
    have huc : u ∉ chartExc K := fun h => huE (Or.inl (Or.inr h))
    have hux : u ≠ x0 := fun h => huE (Or.inr h)
    have hum : u ∉ (chartWord K).marks := fun h => huc (Or.inl h)
    have hdist : dist u x0 < r := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have heq : w.heights k u = (chartWord K).heights k u := by
      rw [chart_heights hk K huc]
      exact h hdist hux
    have h1 := hC.2.2 u hum
    have h2 := hO.2.2 u huw
    rw [heq] at h2
    have h3 := h1.sub h2
    rw [sub_self] at h3
    exact h3

/-- Piece 2: absolute continuity of the chart field with the one-force field. -/
theorem shore_ac (hk : 0 < k) (K : ShoreKey k g) (s : Side) (x m : ℝ) (hx : x ∈ s.ray)
    (C : Corridor) (hfit : C.fits hWin) (hf : C.f = id) (ha : C.a = 0)
    (hagr : Agree k g K s x m C) :
    ((keyWord K).field k).map (fun f => restrictField C.obs
        (pullAdd hWin (fun z => z + (keyShift K : ℂ)) (fun _ => tilt k g) f)) ≪
      ((Word.one s x m).field k).map (restrictField C.obs) := by
  have hobs : C.obs ≤ hWin := fun z hz =>
    hfit.2.2.1 (hfit.2.2.2.2.2.2.1 hz)
  have hm : Harmonic (points hWin) ((chartWord K).mean k) :=
    (N7_1F.mean_spec k (chartWord K)).1
  have hcmp := (IGBlueprint.n4_1 k hk).2 C hWin (Word.one s x m) ((chartWord K).mean k) hfit
    (ready_one_ray s hx m).1 hm (chart_matched hk K s x m C hf ha hagr)
  have e : coordField (U := hWin) C.obs C.f C.a (chi k) = restrictField C.obs := by
    funext f
    rw [hf, ha]
    exact N4_6.pullAdd_id hobs _ (fun z => by simp) f
  have hT : Measurable
      (pullAdd hWin (fun z => z + (keyShift K : ℂ)) (fun _ => tilt k g) : HField → HField) := by
    have e2 : (pullAdd hWin (fun z => z + (keyShift K : ℂ)) (fun _ => tilt k g) : HField → HField) =
        Exist.flowField (keyShift K) (tilt k g) :=
      funext fun f => N42_1Translation.pullAdd_translate _ _ f
    rw [e2]
    exact Exist.measurable_flowField _ _
  have emap : ((keyWord K).field k).map (fun f => restrictField C.obs
        (pullAdd hWin (fun z => z + (keyShift K : ℂ)) (fun _ => tilt k g) f)) =
      (gffLaw hWin ((chartWord K).mean k)).map (coordField C.obs C.f C.a (chi k)) := by
    rw [e]
    change _ = ((chartWord K).field k).map (restrictField C.obs)
    rw [← chart_law hk K, Measure.map_map (N37_3.measurable_restrictField hobs) hT]
    rfl
  rw [emap]
  exact hcmp.1

end IGBlueprint.Lib.N27_3
