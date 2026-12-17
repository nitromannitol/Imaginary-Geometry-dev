import IGBlueprint.Lib.N6_3Leg
import IGBlueprint.Lib.N17_2Raw

/-!
# Node 6.3: the lifetime of a legal word, and the restart read in a general chart

* `life_eq_top_of_legal`, `ae_life_legal`: a legal word never meets the continuation threshold,
  so its lifetime is infinite almost surely (the hypothesis `hlife` of `n6_3_of_zip`). At the
  lifetime, the marks colliding with the driver form an initial run of each side; marks that
  start together stay together (`left_tie_at`, `right_tie_at`). So the colliding weight is `0`
  or a cumulative of `w` at a mark (`sum_tie`), hence `> -2`.
* `n6_3_of_read`: node 6.3 from a restart reading `Θ t` of the restarted path. `Θ t` need not
  be the chart `zipChart`, which is chosen by `Classical.epsilon` and is fixed only on the
  closed upper half.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_3

open IGBlueprint IGBlueprint.Lib.StageMarkov

/-! ### Ties before the lifetime -/

/-- **Equal starting positions give equal left force processes** before the lifetime. -/
theorem left_tie_at {q : ℝ} {w : Word} {a : Drive} {b : ℝ≥0 → ℝ}
    (hp : InteractingSLE.IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR (fun t => a.W t)
      (fun i t => a.left w i t) (fun i t => a.right w i t) b a.life)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) (i j : Fin w.left.length) (hij : i ≤ j)
    (hx : w.xL i = w.xL j) :
    a.V .left i t = a.V .left j t := by
  obtain ⟨-, -, -, -, -, -, hanti, hLle, -, -, hintL, -, -, hvLeq, -, hcol, -⟩ := hp
  have hlt : ∀ u : ℝ≥0, u ≤ t → (u : ℝ≥0∞) < a.life := fun u hu =>
    lt_of_le_of_lt (by exact_mod_cast hu) ht
  have hfun : ∀ k : Fin w.left.length,
      (fun u : ℝ => 2 / (a.V .left k u.toNNReal - a.W u.toNNReal)) =
        fun u => -2 * (a.W u.toNNReal - a.V .left k u.toNNReal)⁻¹ := fun k => by
    funext u
    rw [div_eq_mul_inv, ← neg_sub, inv_neg]
    ring
  have hgi : ∀ k : Fin w.left.length, IntervalIntegrable
      (fun u : ℝ => 2 / (a.V .left k u.toNNReal - a.W u.toNNReal)) volume 0 t := by
    intro k
    rw [hfun k]
    exact (hintL t ht k).const_mul (-2)
  have hnull : ∀ᵐ u ∂(volume : Measure ℝ), u ∉ {s : ℝ | 0 ≤ s ∧
      (s.toNNReal : ℝ≥0∞) < a.life ∧ a.W s.toNNReal = a.V .left i s.toNNReal} :=
    measure_eq_zero_iff_ae_notMem.1 (hcol i)
  have hint : ∫ u in (0 : ℝ)..t, 2 / (a.V .left i u.toNNReal - a.W u.toNNReal) ≤
      ∫ u in (0 : ℝ)..t, 2 / (a.V .left j u.toNNReal - a.W u.toNNReal) := by
    refine intervalIntegral.integral_mono_ae_restrict (NNReal.coe_nonneg t) (hgi i)
      (hgi j) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hnull] with u hu hn
    have hut : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hu.2
    have hne : a.W u.toNNReal ≠ a.V .left i u.toNNReal := fun h => hn ⟨hu.1, hlt _ hut, h⟩
    have hWi : a.V .left i u.toNNReal < a.W u.toNNReal :=
      lt_of_le_of_ne (hLle _ (hlt _ hut) i) (Ne.symm hne)
    have hij' : a.V .left j u.toNNReal ≤ a.V .left i u.toNNReal := hanti _ (hlt _ hut) hij
    have h2 : 2 / (a.W u.toNNReal - a.V .left j u.toNNReal) ≤
        2 / (a.W u.toNNReal - a.V .left i u.toNNReal) :=
      div_le_div_of_nonneg_left zero_le_two (sub_pos.2 hWi) (by linarith)
    have e1 : ∀ k : Fin w.left.length, 2 / (a.V .left k u.toNNReal - a.W u.toNNReal) =
        -(2 / (a.W u.toNNReal - a.V .left k u.toNNReal)) := fun k => by
      rw [← neg_sub, div_neg]
    rw [e1 i, e1 j]
    linarith
  have hle : a.V .left j t ≤ a.V .left i t := hanti t ht hij
  have e1 : a.V .left i t =
      w.xL i + ∫ u in (0 : ℝ)..t, 2 / (a.V .left i u.toNNReal - a.W u.toNNReal) :=
    hvLeq t ht i
  have e2 : a.V .left j t =
      w.xL j + ∫ u in (0 : ℝ)..t, 2 / (a.V .left j u.toNNReal - a.W u.toNNReal) :=
    hvLeq t ht j
  linarith

/-- **Equal starting positions give equal right force processes** before the lifetime. -/
theorem right_tie_at {q : ℝ} {w : Word} {a : Drive} {b : ℝ≥0 → ℝ}
    (hp : InteractingSLE.IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR (fun t => a.W t)
      (fun i t => a.left w i t) (fun i t => a.right w i t) b a.life)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) (i j : Fin w.right.length) (hij : i ≤ j)
    (hx : w.xR i = w.xR j) :
    a.V .right i t = a.V .right j t := by
  obtain ⟨-, -, -, -, -, -, -, -, hRle, hmon, -, hintR, -, -, hvReq, -, hcol, -⟩ := hp
  have hlt : ∀ u : ℝ≥0, u ≤ t → (u : ℝ≥0∞) < a.life := fun u hu =>
    lt_of_le_of_lt (by exact_mod_cast hu) ht
  have hgi : ∀ k : Fin w.right.length, IntervalIntegrable
      (fun u : ℝ => 2 / (a.V .right k u.toNNReal - a.W u.toNNReal)) volume 0 t := by
    intro k
    have h1 := (hintR t ht k).const_mul (-2)
    have hfun : (fun u : ℝ => 2 / (a.V .right k u.toNNReal - a.W u.toNNReal)) =
        fun u => -2 * (a.W u.toNNReal - a.V .right k u.toNNReal)⁻¹ := by
      funext u
      rw [div_eq_mul_inv, ← neg_sub, inv_neg]
      ring
    rw [hfun]
    exact h1
  have hnull : ∀ᵐ u ∂(volume : Measure ℝ), u ∉ {s : ℝ | 0 ≤ s ∧
      (s.toNNReal : ℝ≥0∞) < a.life ∧ a.W s.toNNReal = a.V .right i s.toNNReal} :=
    measure_eq_zero_iff_ae_notMem.1 (hcol i)
  have hle : a.V .right i t ≤ a.V .right j t := hmon t ht hij
  have hint : ∫ u in (0 : ℝ)..t, 2 / (a.V .right j u.toNNReal - a.W u.toNNReal) ≤
      ∫ u in (0 : ℝ)..t, 2 / (a.V .right i u.toNNReal - a.W u.toNNReal) := by
    refine intervalIntegral.integral_mono_ae_restrict (NNReal.coe_nonneg t) (hgi j)
      (hgi i) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hnull] with u hu hn
    have hut : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hu.2
    have hne : a.W u.toNNReal ≠ a.V .right i u.toNNReal := fun h => hn ⟨hu.1, hlt _ hut, h⟩
    have hWi : a.W u.toNNReal < a.V .right i u.toNNReal :=
      lt_of_le_of_ne (hRle _ (hlt _ hut) i) hne
    have hij' : a.V .right i u.toNNReal ≤ a.V .right j u.toNNReal := hmon _ (hlt _ hut) hij
    exact div_le_div_of_nonneg_left zero_le_two (sub_pos.2 hWi) (by linarith)
  have e1 : a.V .right i t =
      w.xR i + ∫ u in (0 : ℝ)..t, 2 / (a.V .right i u.toNNReal - a.W u.toNNReal) :=
    hvReq t ht i
  have e2 : a.V .right j t =
      w.xR j + ∫ u in (0 : ℝ)..t, 2 / (a.V .right j u.toNNReal - a.W u.toNNReal) :=
    hvReq t ht j
  linarith

/-! ### The colliding weight of a legal word -/

/-- The left weight colliding with the driver is `> -2`. -/
theorem left_sum_gt {w : Word} (hw : w.legal) (W : ℝ) (v : Fin w.left.length → ℝ)
    (hle : ∀ i, v i ≤ W) (hanti : ∀ i j, i ≤ j → v j ≤ v i)
    (htie : ∀ i j, w.xL i = w.xL j → v i = v j) :
    -2 < ∑ i ∈ Finset.univ.filter (fun i => v i = W), w.ρL i := by
  obtain ⟨hxa, hxl, -, -⟩ := hw.1
  rw [Finset.sum_filter]
  have e : (∑ i, if v i = W then w.ρL i else 0) =
      ∑ i, if W - v i ≤ 0 then w.ρL i else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hiff : v i = W ↔ W - v i ≤ 0 := by
      constructor
      · intro h
        linarith
      · intro h
        linarith [hle i]
    by_cases h : v i = W
    · rw [if_pos h, if_pos (hiff.1 h)]
    · rw [if_neg h, if_neg fun h' => h (hiff.2 h')]
  rw [e]
  rcases sum_tie (fun i => -w.xL i) (fun i => W - v i) w.ρL
    (fun i j hij => by have := hxa hij; simp only; linarith)
    (fun i j hij => by have := hanti i j hij; simp only; linarith)
    (fun i j hij => congrArg (W - ·) (htie i j (neg_inj.1 hij))) 0 with h0 | ⟨i0, hi0⟩
  · rw [h0]
    norm_num
  · rw [hi0]
    have hc := hw.2 .left (-w.xL i0) (by linarith [hxl i0])
    have e2 : w.cum .left (-w.xL i0) = ∑ i : Fin w.left.length,
        if -w.xL i ≤ -w.xL i0 then w.ρL i else 0 := by
      show (∑ i : Fin w.left.length, if |w.xL i| ≤ -w.xL i0 then w.ρL i else 0) = _
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [abs_of_nonpos (hxl i)]
    rw [e2] at hc
    exact hc

/-- The right weight colliding with the driver is `> -2`. -/
theorem right_sum_gt {w : Word} (hw : w.legal) (W : ℝ) (v : Fin w.right.length → ℝ)
    (hle : ∀ j, W ≤ v j) (hmon : ∀ i j, i ≤ j → v i ≤ v j)
    (htie : ∀ i j, w.xR i = w.xR j → v i = v j) :
    -2 < ∑ j ∈ Finset.univ.filter (fun j => v j = W), w.ρR j := by
  obtain ⟨-, -, hxm, hxr⟩ := hw.1
  rw [Finset.sum_filter]
  have e : (∑ j, if v j = W then w.ρR j else 0) =
      ∑ j, if v j - W ≤ 0 then w.ρR j else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hiff : v j = W ↔ v j - W ≤ 0 := by
      constructor
      · intro h
        linarith
      · intro h
        linarith [hle j]
    by_cases h : v j = W
    · rw [if_pos h, if_pos (hiff.1 h)]
    · rw [if_neg h, if_neg fun h' => h (hiff.2 h')]
  rw [e]
  rcases sum_tie w.xR (fun j => v j - W) w.ρR hxm
    (fun i j hij => by have := hmon i j hij; simp only; linarith)
    (fun i j hij => congrArg (· - W) (htie i j hij)) 0 with h0 | ⟨j0, hj0⟩
  · rw [h0]
    norm_num
  · rw [hj0]
    have hc := hw.2 .right (w.xR j0) (hxr j0)
    have e2 : w.cum .right (w.xR j0) = ∑ j : Fin w.right.length,
        if w.xR j ≤ w.xR j0 then w.ρR j else 0 := by
      show (∑ j : Fin w.right.length, if |w.xR j| ≤ w.xR j0 then w.ρR j else 0) = _
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [abs_of_nonneg (hxr j)]
    rw [e2] at hc
    exact hc

/-- A closed inequality holding before a positive time holds at that time. -/
theorem le_at_of_lt {T : ℝ≥0} (hT : 0 < T) {f g : ℝ≥0 → ℝ} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ s, s < T → f s ≤ g s) : f T ≤ g T := by
  have hc : IsClosed {s | f s ≤ g s} := isClosed_le hf hg
  have hsub : closure (Iio T) ⊆ {s | f s ≤ g s} := hc.closure_subset_iff.2 fun s hs => h s hs
  rw [_root_.closure_Iio' (show (Iio T).Nonempty from ⟨0, hT⟩)] at hsub
  exact hsub (le_refl T)

/-! ### The lifetime of a legal word -/

/-- **A legal word has infinite lifetime** on almost every run. -/
theorem life_eq_top_of_legal {q : ℝ} {w : Word} (hw : w.legal) {e : Experiment}
    {X : e.space → Stage} (hrun : Runs q w e.law X) : ∀ᵐ ω ∂e.law, (X ω).life = ⊤ := by
  obtain ⟨-, ⟨F, B, hEv⟩, hae⟩ := hrun
  filter_upwards [hEv.2.2.2.2.2, hae] with ω hp hfg
  have hp' := hp
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h0, hT⟩ := hp'
  obtain ⟨hW, hV, -⟩ := hfg.1
  by_contra hne
  have hT' : (((X ω).life.toNNReal : ℝ≥0) : ℝ≥0∞) = (X ω).life := ENNReal.coe_toNNReal hne
  obtain ⟨hxa, hxl, hxm, hxr⟩ := hw.1
  rcases (zero_le : (0 : ℝ≥0) ≤ (X ω).life.toNNReal).eq_or_lt with h | h
  · have hz : (X ω).life = 0 := by
      rw [← hT', ← h]
      rfl
    rcases h0 hz with hs | hs
    · linarith [left_sum_gt hw 0 w.xL hxl (fun i j hij => hxa hij) (fun i j h => h)]
    · linarith [right_sum_gt hw 0 w.xR hxr (fun i j hij => hxm hij) (fun i j h => h)]
  · set T := (X ω).life.toNNReal with hTdef
    have hlt : ∀ s, s < T → (s : ℝ≥0∞) < (X ω).life := fun s hs => by
      rw [← hT']
      exact_mod_cast hs
    have hcL : ∀ i : Fin w.left.length, Continuous fun s => (X ω).toDrive.left w i s :=
      fun i => hV .left i.val
    have hcR : ∀ j : Fin w.right.length, Continuous fun s => (X ω).toDrive.right w j s :=
      fun j => hV .right j.val
    have htL : ∀ i j : Fin w.left.length, w.xL i = w.xL j →
        (X ω).toDrive.left w i T = (X ω).toDrive.left w j T := by
      intro i j hx
      have hs : ∀ s, s < T → (X ω).toDrive.left w i s = (X ω).toDrive.left w j s := by
        intro s hs
        rcases le_total i j with hij | hij
        · exact left_tie_at hp (hlt s hs) i j hij hx
        · exact (left_tie_at hp (hlt s hs) j i hij hx.symm).symm
      exact le_antisymm (le_at_of_lt h (hcL i) (hcL j) fun s hs' => (hs s hs').le)
        (le_at_of_lt h (hcL j) (hcL i) fun s hs' => (hs s hs').ge)
    have htR : ∀ i j : Fin w.right.length, w.xR i = w.xR j →
        (X ω).toDrive.right w i T = (X ω).toDrive.right w j T := by
      intro i j hx
      have hs : ∀ s, s < T → (X ω).toDrive.right w i s = (X ω).toDrive.right w j s := by
        intro s hs
        rcases le_total i j with hij | hij
        · exact right_tie_at hp (hlt s hs) i j hij hx
        · exact (right_tie_at hp (hlt s hs) j i hij hx.symm).symm
      exact le_antisymm (le_at_of_lt h (hcR i) (hcR j) fun s hs' => (hs s hs').le)
        (le_at_of_lt h (hcR j) (hcR i) fun s hs' => (hs s hs').ge)
    have hth := hT T h hT' ((X ω).W T) (fun i => (X ω).toDrive.left w i T)
      (fun i => (X ω).toDrive.right w i T)
      ((Continuous.tendsto (hW.prodMk ((continuous_pi fun (i : Fin w.left.length) =>
        hV .left i.val).prodMk (continuous_pi fun (i : Fin w.right.length) =>
          hV .right i.val))) _).mono_left nhdsWithin_le_nhds)
    rcases hth with hs | hs
    · have := left_sum_gt hw ((X ω).W T) (fun i => (X ω).toDrive.left w i T)
        (fun i => le_at_of_lt h (hcL i) hW fun s hs =>
          hp.2.2.2.2.2.2.2.1 s (hlt s hs) i)
        (fun i j hij => le_at_of_lt h (hcL j) (hcL i) fun s hs =>
          hp.2.2.2.2.2.2.1 s (hlt s hs) hij) htL
      linarith
    · have := right_sum_gt hw ((X ω).W T) (fun j => (X ω).toDrive.right w j T)
        (fun j => le_at_of_lt h hW (hcR j) fun s hs =>
          hp.2.2.2.2.2.2.2.2.1 s (hlt s hs) j)
        (fun i j hij => le_at_of_lt h (hcR i) (hcR j) fun s hs =>
          hp.2.2.2.2.2.2.2.2.2.1 s (hlt s hs) hij) htR
      linarith

/-- **`hlife`**: under the stage law of a legal word the lifetime is infinite almost surely. -/
theorem ae_life_legal {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal) :
    ∀ᵐ a ∂stageLaw k w, a.life = ⊤ := by
  obtain ⟨e, X, hR, hXa, hlaw₀⟩ := Classical.epsilon_spec (StageLaw.exists_isStageLaw hk hw.1)
  have hlaw : e.law.map X = stageLaw k w := hlaw₀
  rw [← hlaw]
  exact (ae_map_iff hXa (measurableSet_eq_fun PathMeasurable.measurable_life
    measurable_const)).2 (life_eq_top_of_legal hw hR)

/-! ### A chart continuous on the sphere

`zipChart` is fixed only on the closed upper half. Folding the sphere onto the closed upper
half gives a chart that is continuous on the whole sphere and reads curves of the closed upper
half in the same way. -/

/-- The fold `x + iy ↦ x + i|y|`. -/
def foldC (z : ℂ) : ℂ := ⟨z.re, |z.im|⟩

/-- The fold of the sphere onto the closed upper half. -/
def fold : Sph → Sph := OnePoint.map foldC

theorem continuous_foldC : Continuous foldC := by
  have h : foldC = fun z : ℂ => (z.re : ℂ) + ((|z.im| : ℝ) : ℂ) * Complex.I := by
    funext z
    apply Complex.ext <;> simp [foldC]
  rw [h]
  fun_prop

theorem norm_foldC (z : ℂ) : ‖foldC z‖ = ‖z‖ := by
  rw [Complex.norm_def, Complex.norm_def]
  congr 1
  simp only [Complex.normSq_apply, foldC]
  rw [abs_mul_abs_self]

theorem continuous_fold : Continuous fold := by
  refine OnePoint.continuous_map continuous_foldC ?_
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
  refine tendsto_comap_iff.2 ?_
  have e : (norm ∘ foldC) = norm := funext norm_foldC
  rw [e]
  exact tendsto_comap

theorem fold_mem (p : Sph) : fold p ∈ closure half := by
  induction p using OnePoint.rec with
  | infty => exact N17_2Chart.pole_mem
  | coe z =>
    have hz : foldC z ∈ closure QuantumZipper.H := by
      show foldC z ∈ closure {z : ℂ | 0 < z.im}
      rw [Complex.closure_setOfPred_lt_im]
      exact abs_nonneg z.im
    exact image_closure_subset_closure_image (OnePoint.continuous_coe (X := ℂ)) ⟨_, hz, rfl⟩

theorem fold_of_mem {p : Sph} (hp : p ∈ closure half) : fold p = p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    have hz : 0 ≤ z.im := N1_1.mem_closure_half hp
    show ((foldC z : ℂ) : Sph) = (z : Sph)
    congr 1
    apply Complex.ext
    · rfl
    · exact abs_of_nonneg hz

/-- The folded chart. -/
def foldChart (f : SphereMap) : SphereMap := f ∘ fold

theorem continuous_foldChart {f : SphereMap} (hf : ContinuousOn f (closure half)) :
    Continuous (foldChart f) :=
  hf.comp_continuous continuous_fold fold_mem

theorem foldChart_of_mem (f : SphereMap) {p : Sph} (hp : p ∈ closure half) :
    foldChart f p = f p := by
  show f (fold p) = f p
  rw [fold_of_mem hp]

theorem ofFun_congr {g g' : ℝ → Sph} (h : ∀ u ∈ unitInterval, g u = g' u) :
    Curve.ofFun g = Curve.ofFun g' := by
  unfold Curve.ofFun
  congr 1
  congr 1
  funext p
  apply propext
  constructor
  · intro hp u
    rw [hp u, h u u.2]
  · intro hp u
    rw [hp u, h u u.2]

/-- **The folded chart reads a curve of the closed upper half as the chart does.** -/
theorem map_foldChart (f : SphereMap) {x : Curve} (hx : x.trace ⊆ closure half) :
    x.map (foldChart f) = x.map f :=
  ofFun_congr fun u hu => foldChart_of_mem f (hx ⟨u, hu, rfl⟩)

/-! ### The node from a general restart reading -/

/-- **Node 6.3 from a restart reading.** For each level the restarted path is read by
`Θ t a`. The reading is measurable jointly with the past, it gives the terminal germ of the
reversed chord, and it is the reversal in a chart keeping the target. -/
theorem n6_3_of_read (k : ℝ) (w : Word) (hk : flowing k) (hw : w.legal)
    (hid : ∀ w' : Word, w'.legal → TermIdent k w')
    (Θ : ℝ≥0 → Stage → Curve → Curve)
    (hΘ : ∀ t : ℝ≥0, 0 < t →
      Measurable[(pastσ w t).prod inferInstance] fun p : Stage × Curve => Θ t p.1 p.2)
    (hpath : ∀ t : ℝ≥0, 0 < t → ∀ᵐ a ∂stageLaw k w, ∀ G, Germ stubSeq G →
      (a.path.rev ∈ G ↔ Θ t a (rpath w t a) ∈ G))
    (hchart : ∀ t : ℝ≥0, 0 < t → ∀ᵐ a ∂stageLaw k w, ∃ f : SphereMap,
      KeepsTarget k (w.total .right) (w.total .left) f ∧ ∀ x, Θ t a x = x.rev.map f) :
    EndTrivial (chordal k w) ∧ CommonGerm (twoEnds (chordal k w)) (endReference k w) := by
  have hlife := ae_life_legal hk.1 hw
  refine n6_3_of_term k w hk hw fun N E hE hs => ?_
  have ht : 0 < (rad N ^ 2).toNNReal := Real.toNNReal_pos.2 (pow_pos (rad_pos N) 2)
  exact hterm_of_restart k w hk hw N ht le_rfl hlife (Θ _) (hΘ _ ht) (hpath _ ht)
    (hker_of_ident k w hk hw ht hlife hid (ae_legal_reword hk.1 hw _ hlife) (Θ _)
      (hchart _ ht)) E hE hs

/-! ### The node read in the folded zipping chart -/

/-- The reading of a restarted path at time `t`: reversed, in the folded zipping chart. -/
def foldRead (t : ℝ≥0) (a : Stage) (x : Curve) : Curve := x.rev.map (foldChart (a.zipChart t))

/-- The folded zipping chart is continuous as soon as the unzipping map has a continuous
extension to the closed upper half. -/
theorem continuous_foldChart_zip {a : Stage} {t : ℝ≥0}
    (hex : ∃ f : SphereMap, ContinuousOn f (closure half) ∧
      ∀ z ∈ IGBlueprint.H, f (pt z) = pt (a.unzip t z)) :
    Continuous (foldChart (a.zipChart t)) :=
  continuous_foldChart (Classical.epsilon_spec hex).1

/-- On curves of the closed upper half the folded reading is the zipping reading. -/
theorem foldRead_eq (t : ℝ≥0) (a : Stage) {x : Curve} (hx : x.trace ⊆ closure half) :
    foldRead t a x = zipRead t a x := by
  have hr : x.rev.trace ⊆ closure half := N17_2Raw.trace_rev_subset isClosed_closure hx
  exact map_foldChart _ hr

/-- **Node 6.3 in the folded zipping chart.** The chart hypothesis asks for the extension of
the unzipping map and for the two germ conditions of `KeepsTarget`; continuity on the sphere
is then automatic. -/
theorem n6_3_of_fold (k : ℝ) (w : Word) (hk : flowing k) (hw : w.legal)
    (hid : ∀ w' : Word, w'.legal → TermIdent k w')
    (hΘ : ∀ t : ℝ≥0, 0 < t →
      Measurable[(pastσ w t).prod inferInstance] fun p : Stage × Curve => foldRead t p.1 p.2)
    (hpath : ∀ t : ℝ≥0, 0 < t → ∀ᵐ a ∂stageLaw k w, ∀ G, Germ stubSeq G →
      (a.path.rev ∈ G ↔ foldRead t a (rpath w t a) ∈ G))
    (hext : ∀ t : ℝ≥0, 0 < t → ∀ᵐ a ∂stageLaw k w, ∃ f : SphereMap,
      ContinuousOn f (closure half) ∧ ∀ z ∈ IGBlueprint.H, f (pt z) = pt (a.unzip t z))
    (hgerm : ∀ t : ℝ≥0, 0 < t → ∀ᵐ a ∂stageLaw k w, ∀ G, Germ stubSeq G →
      Germ stubSeq ((fun c : Curve => c.map (foldChart (a.zipChart t))) ⁻¹' G) ∧
      (termRef k (w.total .right) (w.total .left) G = 0 →
        termRef k (w.total .right) (w.total .left)
          ((fun c : Curve => c.map (foldChart (a.zipChart t))) ⁻¹' G) = 0)) :
    EndTrivial (chordal k w) ∧ CommonGerm (twoEnds (chordal k w)) (endReference k w) :=
  n6_3_of_read k w hk hw hid foldRead hΘ hpath fun t ht => by
    filter_upwards [hext t ht, hgerm t ht] with a hx hg
    exact ⟨_, ⟨continuous_foldChart_zip hx, hg⟩, fun x => rfl⟩

end IGBlueprint.Lib.N6_3
