import IGBlueprint.Lib.N10_5Width
import IGBlueprint.Lib.N2_7Run
import IGBlueprint.Lib.N2_6Core
import IGBlueprint.Lib.N2_8

/-!
# Node 10.5: exposure of `b` and `-b` before the lifetime

**Right** (`expoRight`). If the right total is at most `-2` and `b > 0` is at or beyond every right
mark, `b` is exposed (a positive real solution from `b` exists) at every time before the lifetime,
almost surely along every run. Otherwise let `x` be the outermost right mark:

* if `x = 0`, every right mark sits at `0` and the threshold holds at the seed, against `ready`;
* if `x > 0`, `b` not exposed at `T` forces `x` not exposed at `T` (`N2_7Run.exposed_of_le`), so
  `x` is swallowed at some `σ ≤ T` (`N2_6.exists_swallows_of_not_exposed`). At `σ` the force
  process of `x` meets the driver (`N2_7Life.ae_contact`), and so do all the right force processes,
  which lie between them (`w_le_vR`, `monotone_vR`). Their sum is the right total `≤ -2`: a
  threshold strictly before the lifetime, against the clause `not_threshold`.

**Left** (`expoLeft`). On a protected left side the trace never visits the open left half-line
(`ae_left_trace`): the marks by node 2.5 on the runs (`N2_5.ae_ne_of_runs`,
`N2_5.ae_ne_of_runs_uncovered_good`), the points off the marks by Leo's Lemma GB7a
(`gb7aEvol_left_any`, over a countable family of intervals, `ae_left_avoid`), with a zero-weight
left mark at `0` inserted when there is none (`N2_5.seedLeftEvery`). If `-b` were swallowed, the
reflected drive would swallow `b`, and at that time the trace is a real point `≤ -b`
(`N2_8.visit_of_swallow` for the reflected trace).

`driveTail_of_cases` then assembles `DriveTail` from the width tail (case `r.sum ≤ -2`) and the case
`-2 < r.sum`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N10_5

open IGBlueprint InteractingSLE.MartChar.RealFlow

theorem sum_get_snd' (l : Marks) : ∑ i : Fin l.length, (l.get i).2 = (l.map Prod.snd).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Fin.sum_univ_succ]

theorem sum_ρR {w : Word} {l r : List ℝ} (h : w.hasWeights l r) : ∑ i, w.ρR i = r.sum := by
  show ∑ i : Fin w.right.length, (w.right.get i).2 = r.sum
  rw [sum_get_snd', h.2]

/-- **The point `b` is exposed before the lifetime** when the right total is at most `-2`. -/
theorem expoRight {k : ℝ} {l r : List ℝ} (hr : r.sum ≤ -2) : ExpoRight k l r := by
  intro w hwl hrd _ b hb hsite e X hX
  have hcon := N2_7Life.ae_contact hX
  obtain ⟨-, ⟨F, B, -, hE⟩, hae⟩ := hX
  have hsum := sum_ρR hwl
  -- there is a right mark
  have hne : 0 < w.right.length := by
    rcases hrl : w.right with _ | ⟨m, rest⟩
    · have h2 := hwl.2
      rw [hrl] at h2
      simp only [List.map_nil] at h2
      rw [← h2] at hr
      norm_num at hr
    · simp
  set m : Fin w.right.length := ⟨w.right.length - 1, by omega⟩ with hm
  have him : ∀ i : Fin w.right.length, i ≤ m := fun i => by
    rw [Fin.le_def, hm]; simp only; omega
  have hxm : ∀ i, w.xR i ≤ w.xR m := fun i => hrd.1.2.2.1 (him i)
  have hxb : w.xR m ≤ b := hsite _ ⟨(w.right.get m).2, List.get_mem _ _⟩
  filter_upwards [hcon, hE.2.2.2.2, hae] with ω hcω hp hfg
  intro T hT hTl
  set a := (X ω).toDrive with ha
  have hWc : Continuous a.W := hfg.1.1
  obtain ⟨hW0', -, -, -, -, -, -, -, hwle, hmono, -, -, -, -, -, -, -, hnth, -, -⟩ := hp
  have hW0 : a.W 0 = 0 := hW0'
  have hb' : a.W 0 < b := by rw [hW0]; exact hb
  set T' : ℝ≥0 := T.toNNReal with hT'
  have hTT : ((T' : ℝ≥0) : ℝ) = T := Real.coe_toNNReal _ hT
  -- it suffices to show that `b` is exposed at `T'`
  suffices hexp : a.exposed b T' by
    obtain ⟨X₀, hX₀⟩ := (N2_6.exposed_iff_alive a hWc hb' T').1 hexp
    refine ⟨X₀, ?_, fun s hs => ?_⟩
    · rw [← hTT]; exact hX₀.1
    · have hs' : s ∈ Icc (0 : ℝ) T' := by rw [hTT]; exact hs
      exact ⟨(hX₀.2 s hs').1.ne', (hX₀.2 s hs').2⟩
  by_contra hnot
  rcases (hrd.1.2.2.2 m).eq_or_lt with h0 | hpos
  · -- every right mark is at `0`: a threshold at the seed
    apply hrd.2
    right
    have hall : ∀ i, w.xR i = 0 := fun i => le_antisymm (h0 ▸ hxm i) (hrd.1.2.2.2 i)
    rw [Finset.filter_true_of_mem (fun i _ => hall i), hsum]
    exact hr
  · have hx' : a.W 0 < w.xR m := by rw [hW0]; exact hpos
    have hnotm : ¬ a.exposed (w.xR m) T' := fun h =>
      hnot (N2_7Run.exposed_of_le a hWc hW0 hpos hxb h)
    obtain ⟨σ, hsw⟩ := N2_6.exists_swallows_of_not_exposed a hWc hx' hnotm hTl.le
    have hσT : σ ≤ T' := by
      by_contra hlt
      exact hnotm (hsw.2.2.2 T' (lt_of_not_ge hlt))
    have hσl : (σ : ℝ≥0∞) < (X ω).life := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hσT) hTl
    have hc := (hcω m hpos σ hsw).1
    have hallσ : ∀ i : Fin w.right.length, a.right w i σ = a.W σ := fun i =>
      le_antisymm ((hmono σ hσl (him i)).trans hc.le) (hwle σ hσl i)
    apply hnth σ hσl
    right
    beta_reduce
    rw [show (Finset.univ.filter fun i => ((Stage.toDrive ∘ X) ω).right w i σ =
        ((Stage.toDrive ∘ X) ω).W σ) = Finset.univ from
      Finset.filter_true_of_mem fun i _ => hallσ i, hsum]
    exact hr

/-! ### The protected left side is never visited -/

/-- **No visit of the open left half-line off the marks**, on an evolution with a left mark at `0`
whose cumulative weights from every left mark are at least `κ/2 - 2` (Leo's Lemma GB7a over a
countable family of intervals). -/
theorem ae_left_avoid {κ : ℝ} {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ}
    {ρR : Fin nR → ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W B : ℝ≥0 → Ω → ℝ}
    {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hκ : 0 < κ) (hord : InteractingSLE.IsOrderedForceWord xL xR)
    (hE : InteractingSLE.IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ)
    {η : Ω → ℝ≥0 → ℂ}
    (hη : ∀ᵐ ω ∂P, InteractingSLE.IsGeneratingTrace (fun t => W t ω) (ζ ω) (η ω))
    (h0 : ∃ k, xL k = 0)
    (hS : ∀ k, κ / 2 - 2 ≤ ∑ i ∈ Finset.univ.filter (fun i => xL k ≤ xL i), ρL i) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω → ∀ y : ℝ, y < 0 → (∀ i, xL i ≠ y) →
      η ω t ≠ (y : ℂ) := by
  have E : ∀ᵐ ω ∂P, ∀ (k : Fin nL) (a : ℚ), (∀ j, xL j < xL k → xL j ≤ a) →
      ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω → ∀ y ∈ Ioo (a : ℝ) (xL k), η ω t ≠ (y : ℂ) := by
    rw [ae_all_iff]
    intro k
    rw [ae_all_iff]
    intro a
    by_cases hA : ∀ j, xL j < xL k → xL j ≤ a
    · filter_upwards [InteractingSLE.Sec5.GB7aAbove4.gb7aEvol_left_any hκ hord hE hη hA (hS k)]
        with ω hω _
      exact hω
    · exact Eventually.of_forall fun ω h => absurd h hA
  filter_upwards [E] with ω hω t ht y hy hne
  obtain ⟨k0, hk0⟩ := h0
  -- the nearest mark to the right of `y`
  obtain ⟨k, hk, hmin⟩ := (Finset.univ.filter fun i => y < xL i).exists_min_image xL
    ⟨k0, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hk0]; exact hy⟩⟩
  have hyk : y < xL k := (Finset.mem_filter.1 hk).2
  have hfar : ∀ j, xL j < xL k → xL j < y := fun j hj => by
    rcases lt_or_ge y (xL j) with h | h
    · exact absurd (hmin j (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)) (not_le.2 hj)
    · exact lt_of_le_of_ne h (hne j)
  set s : Finset ℝ := insert (y - 1) ((Finset.univ.filter fun j => xL j < xL k).image xL)
    with hs
  have hsne : s.Nonempty := Finset.insert_nonempty _ _
  have hsm : s.max' hsne < y := by
    refine (Finset.max'_lt_iff s hsne).2 fun z hz => ?_
    rcases Finset.mem_insert.1 hz with rfl | hz
    · linarith
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz
      exact hfar j (Finset.mem_filter.1 hj).2
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hsm
  refine hω k a (fun j hj => ?_) t ht y ⟨ha2, hyk⟩
  exact (Finset.le_max' s _ (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)))).trans ha1.le

/-- The weight of the left marks at or right of `c ≤ 0` is the left cumulative weight at `-c`. -/
theorem sum_left_eq_cum {w : Word} (hw : w.ordered) {c : ℝ} :
    ∑ i ∈ Finset.univ.filter (fun i => c ≤ w.xL i), w.ρL i = w.cum .left (-c) := by
  have hcum : ∀ r, w.cum .left r =
      ∑ i : Fin w.left.length, if |w.xL i| ≤ r then w.ρL i else 0 := fun r => rfl
  rw [Finset.sum_filter, hcum]
  refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
  rw [abs_of_nonpos (hw.2.1 i)]
  constructor <;> intro h <;> linarith

theorem protects_sum {k : ℝ} {w : Word} (hw : w.ordered) (hp : w.protects k .left) {c : ℝ}
    (hc : c ≤ 0) : k / 2 - 2 ≤ ∑ i ∈ Finset.univ.filter (fun i => c ≤ w.xL i), w.ρL i := by
  rw [sum_left_eq_cum hw]
  exact hp (-c) (by linarith)

theorem mem_sites_left (w : Word) (i : Fin w.left.length) : w.xL i ∈ w.sites .left :=
  ⟨(w.left.get i).2, by
    show w.left.get i ∈ w.left
    exact List.mem_iff_get.2 ⟨i, rfl⟩⟩

/-- **The trace never visits the open left half-line** when the left side is protected, almost
surely along every run. -/
theorem ae_left_trace {k : ℝ} {w : Word} (hk : 0 < k) (hw : w.ordered)
    (hp : w.protects k .left) {e : Experiment} {X : e.space → Stage} (hR : Runs k w e.law X) :
    ∀ᵐ ω ∂e.law, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ (X ω).life → ∀ y : ℝ, y < 0 →
      (X ω).η t ≠ (y : ℂ) := by
  -- the marks: node 2.5
  have M : ∀ᵐ ω ∂e.law, ∀ i : Fin w.left.length, w.xL i < 0 →
      ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ (X ω).life → (X ω).η t ≠ (w.xL i : ℂ) := by
    rw [ae_all_iff]
    intro i
    by_cases hi : w.xL i < 0
    · have hsep : w.xL i ∈ Side.left.ray := by simpa [Side.ray, Side.sign] using hi
      have hkn : w.nearerLegal .left (w.xL i) := fun r hr _ =>
        lt_of_lt_of_le (N2_7.neg_two_lt_avoid hk) (hp r hr)
      have hkc : crit k < w.cum .left |w.xL i| :=
        lt_of_lt_of_le (N2_7.crit_lt_avoid k) (hp _ (abs_nonneg _))
      by_cases hcov : ∃ y ∈ w.sites .left, |y| < |w.xL i|
      · filter_upwards [N2_5.ae_ne_of_runs hk hw hsep hcov hkn hkc hR] with ω hω _
        exact hω
      · filter_upwards [N2_5.ae_ne_of_runs_uncovered_good N2_5.seedNoDefect hk hw hsep hcov hkc hR]
          with ω hω _
        exact hω
    · exact Eventually.of_forall fun ω h => absurd h hi
  -- off the marks: Lemma GB7a, with a zero-weight seed mark if no left mark is at `0`
  have N : ∀ᵐ ω ∂e.law, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ (X ω).life → ∀ y : ℝ, y < 0 →
      (∀ i, w.xL i ≠ y) → (X ω).η t ≠ (y : ℂ) := by
    obtain ⟨-, ⟨F, B, hP, hE⟩, hae⟩ := hR
    have := hP
    have hη : ∀ᵐ ω ∂e.law, InteractingSLE.IsGeneratingTrace (fun t => (X ω).W t) (X ω).life
        (X ω).η := by
      filter_upwards [hae] with ω hω using hω.2.1
    by_cases h0 : ∃ i, w.xL i = 0
    · exact ae_left_avoid hk hw hE hη h0 fun i => protects_sum hw hp (hw.2.1 i)
    · push Not at h0
      have hneg : ∀ i, w.xL i < 0 := fun i => lt_of_le_of_ne (hw.2.1 i) (h0 i)
      obtain ⟨G, hG, hPG, hGp⟩ := OnGood.exists_good hE.2.2.2.2
      have := OnGood.isProbabilityMeasure_onG hG hPG
      have hE' := OnGood.evolution_onG hG hPG hE
      have htr := (OnGood.ae_onG_iff hG hPG (p := fun ω =>
        InteractingSLE.IsGeneratingTrace (fun t => (X ω).W t) (X ω).life (X ω).η)).2 hη
      obtain ⟨V, hE2⟩ := N2_5.seedLeftEvery N2_5.seedNoDefect k hk w.xL w.xR w.ρL w.ρR hw hneg
        _ _ _ _ _ _ _ hE' (fun y => hGp y.1 y.2)
      have hS2 : ∀ j : Fin (w.left.length + 1), k / 2 - 2 ≤ ∑ i ∈ Finset.univ.filter
          (fun i => (Fin.cons (0 : ℝ) w.xL : Fin (w.left.length + 1) → ℝ) j ≤
            (Fin.cons (0 : ℝ) w.xL : Fin (w.left.length + 1) → ℝ) i),
          (Fin.cons (0 : ℝ) w.ρL : Fin (w.left.length + 1) → ℝ) i := by
        intro j
        induction j using Fin.cases with
        | zero =>
          rw [Fin.cons_zero, N2_5.sum_cons_zero w.left.length w.xL w.ρL (fun r => 0 ≤ r)]
          exact protects_sum hw hp le_rfl
        | succ j =>
          rw [Fin.cons_succ, N2_5.sum_cons_zero w.left.length w.xL w.ρL (fun r => w.xL j ≤ r)]
          exact protects_sum hw hp (hw.2.1 j)
      have h := ae_left_avoid hk (N2_5.ordered_cons_zero_left hw) hE2 (η := fun y => (X y.1).η)
        htr ⟨0, Fin.cons_zero _ _⟩ hS2
      refine (OnGood.ae_onG_iff hG hPG (p := fun ω => ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ (X ω).life →
        ∀ y : ℝ, y < 0 → (∀ i, w.xL i ≠ y) → (X ω).η t ≠ (y : ℂ))).1 ?_
      filter_upwards [h] with ω hω t ht y hy hne
      refine hω t ht y hy fun i => ?_
      induction i using Fin.cases with
      | zero => rw [Fin.cons_zero]; exact (ne_of_gt hy)
      | succ j => rw [Fin.cons_succ]; exact hne j
  filter_upwards [M, N] with ω hM hN t ht y hy
  by_cases hm : ∃ i, w.xL i = y
  · obtain ⟨i, rfl⟩ := hm
    exact hM i hy t ht
  · push Not at hm
    exact hN t ht y hy hm

/-! ### Exposure of `-b` -/

/-- The drive with the driver reflected. -/
def refl (a : Drive) : Drive := ⟨fun t => -a.W t, a.V, a.life⟩

theorem exposed_refl {a : Drive} {x : ℝ} {t : ℝ≥0} (h : a.exposed x t) :
    (refl a).exposed (-x) t := by
  obtain ⟨u, hu⟩ := h
  have h1 := InteractingSLE.LP.isForwardSol_neg hu
  rw [N2_8.reflectC_ofReal] at h1
  exact ⟨_, h1⟩

theorem exposed_of_refl {a : Drive} {x : ℝ} {t : ℝ≥0} (h : (refl a).exposed (-x) t) :
    a.exposed x t := by
  obtain ⟨u, hu⟩ := h
  have h1 := InteractingSLE.LP.isForwardSol_neg hu
  have e : -(refl a).realDriver = a.realDriver := by
    funext s
    simp [refl, Drive.realDriver]
  rw [e, N2_8.reflectC_ofReal, neg_neg] at h1
  exact ⟨_, h1⟩

/-- **The point `-b` is exposed before the lifetime** on a protected left side. -/
theorem expoLeft {k : ℝ} {l r : List ℝ} (hk : 0 < k) : ExpoLeft k l r := by
  intro w _ hrd hp b hb _ e X hX
  have htr := ae_left_trace hk hrd.1 hp hX
  filter_upwards [htr, N9_2Flow.ae_driver hX] with ω hω hdr
  obtain ⟨hgen, hWc, hW0⟩ := hdr
  intro T hT hTl
  set a := (X ω).toDrive with ha
  set a' := refl a with ha'
  have hWc' : Continuous a'.W := hWc.neg
  have hW0' : a'.W 0 < b := by
    show -a.W 0 < b
    rw [show a.W 0 = 0 from hW0]
    linarith
  set T' : ℝ≥0 := T.toNNReal with hT'
  have hTT : ((T' : ℝ≥0) : ℝ) = T := Real.coe_toNNReal _ hT
  suffices hexp : a'.exposed b T' by
    obtain ⟨X₀, hX₀⟩ := (N2_6.exposed_iff_alive a' hWc' hW0' T').1 hexp
    refine ⟨fun s => -X₀ s, ?_, fun s hs => ?_⟩
    · rw [← hTT]; exact hX₀.1.neg
    · have hs' : s ∈ Icc (0 : ℝ) T' := by rw [hTT]; exact hs
      obtain ⟨hpos, heq⟩ := hX₀.2 s hs'
      refine ⟨neg_ne_zero.2 hpos.ne', ?_⟩
      have hi : ∫ r in (0 : ℝ)..s, 2 / -X₀ r = -∫ r in (0 : ℝ)..s, 2 / X₀ r := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun r _ => div_neg _
      show -X₀ s = -b - a.W s.toNNReal + ∫ r in (0 : ℝ)..s, 2 / -X₀ r
      rw [hi, heq]
      show -(b - -a.W s.toNNReal + _) = -b - a.W s.toNNReal + -_
      ring
  by_contra hnot
  have hnot' : ¬ a'.exposed b T' := hnot
  obtain ⟨σ, hsw⟩ := N2_6.exists_swallows_of_not_exposed a' hWc' hW0' hnot' hTl.le
  have hRS := N2_8.realSwallowAt_of_swallows hsw
  obtain ⟨c, hbc, hc⟩ := N2_8.visit_of_swallow (InteractingSLE.LP.isGeneratingTrace_reflect hgen.1)
    hWc' (by show -a.W 0 = 0; rw [show a.W 0 = 0 from hW0, neg_zero]) hb hsw.2.1 hRS
  have hη : (X ω).η σ = ((-c : ℝ) : ℂ) := by
    have h1 := congrArg InteractingSLE.LP.reflectC hc
    rw [InteractingSLE.LP.reflectC_reflectC, N2_8.reflectC_ofReal] at h1
    exact h1
  exact hω σ hsw.2.1 (-c) (by linarith) hη

/-- **`DriveTail` by the two cases of the printed proof.** -/
theorem driveTail_of_cases {k : ℝ} {l r : List ℝ} (hk : 0 < k)
    (hkill : r.sum ≤ -2 → WidthTail k l r)
    (hsurv : -2 < r.sum → DriveTail k l r) : DriveTail k l r := by
  rcases le_or_gt r.sum (-2) with h | h
  · exact driveTail_of_width (expoRight h) (expoLeft hk) (hkill h)
  · exact hsurv h

end IGBlueprint.Lib.N10_5
