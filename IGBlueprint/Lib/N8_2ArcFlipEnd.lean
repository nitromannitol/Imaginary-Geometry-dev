import IGBlueprint.Lib.N8_2ArcDownEnd
import IGBlueprint.Lib.N8_2ArcLaw
import IGBlueprint.Lib.N8_2ArcFirst
import IGBlueprint.Lib.N8_2ArcStable
import IGBlueprint.Lib.N8_2ArcCollapse
import IGBlueprint.Lib.N8_2ArcKerCont
import IGBlueprint.Lib.N8_2NearEntrance
import IGBlueprint.Lib.N8_2From73
import IGBlueprint.Lib.N8_2TV
import IGBlueprint.Lib.N8_2Prox

/-!
Card 25 of node 8.2: the law of the down pass with one collapsing step converges. The statement
that a pass is near the pass restarted at the cut of its two seeds is a hypothesis.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N8_2Arc
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N8_2PassPrem (codedArc PassCont)
open IGBlueprint.Lib.N8_2TV (TVLe)
open IGBlueprint.Lib.N8_2Prox (Near)

private theorem isOpen_goodSet (nL nR : ℕ) : IsOpen (Good nL nR) := by
  have hL : ∀ i : Fin nL, Continuous fun x : St nL nR => x.2.1 i := fun i =>
    (continuous_apply i).comp (continuous_fst.comp continuous_snd)
  have hR : ∀ j : Fin nR, Continuous fun x : St nL nR => x.2.2 j := fun j =>
    (continuous_apply j).comp (continuous_snd.comp continuous_snd)
  have e : Good nL nR = (⋂ i, {x : St nL nR | x.2.1 i < 0}) ∩ (⋂ j, {x : St nL nR | 0 < x.2.2 j})
      ∩ (⋂ i, ⋂ j, {x : St nL nR | i < j → x.2.1 j < x.2.1 i})
      ∩ (⋂ i, ⋂ j, {x : St nL nR | i < j → x.2.2 i < x.2.2 j}) := by
    ext x
    simp only [Good, mem_setOf_eq, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨⟨h1, h2⟩, fun i j h => h3 h⟩, fun i j h => h4 h⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨h1, h2, fun i j h => h3 i j h, fun i j h => h4 i j h⟩
  rw [e]
  refine ((((isOpen_iInter_of_finite fun i => isOpen_lt (hL i) continuous_const).inter
    (isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (hR j))).inter ?_).inter ?_)
  · refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    by_cases h : i < j
    · simpa [h] using isOpen_lt (hL j) (hL i)
    · simp [h]
  · refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    by_cases h : i < j
    · simpa [h] using isOpen_lt (hR i) (hR j)
    · simp [h]

private theorem measurable_stateWord' {nL nR : ℕ} (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) :
    Measurable (stateWord ρL ρR) := by
  refine measurable_comap_iff.2 ?_
  have h1 : Measurable fun x : St nL nR => fun i => (x.2.1 i, ρL i) :=
    measurable_pi_iff.2 fun i =>
      ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)).prodMk measurable_const
  have h2 : Measurable fun x : St nL nR => fun j => (x.2.2 j, ρR j) :=
    measurable_pi_iff.2 fun j =>
      ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)).prodMk measurable_const
  exact (N42_1ListCode.measurable_ofFn.comp h1).prodMk (N42_1ListCode.measurable_ofFn.comp h2)

private theorem measurable_map_param {α W Ω Y : Type*} [MeasurableSpace α] [MeasurableSpace W]
    [MeasurableSpace Ω] [MeasurableSpace Y] {G : α → W} (hG : Measurable G) {μ : W → Measure Ω}
    (hμ : Measurable μ) (hμP : ∀ w, IsProbabilityMeasure (μ w)) {F : W → Ω → Y}
    (hF : Measurable fun q : W × Ω => F q.1 q.2) :
    Measurable fun x => (μ (G x)).map (F (G x)) := by
  let κ : Kernel α Ω := ⟨fun x => μ (G x), hμ.comp hG⟩
  haveI : IsMarkovKernel κ := ⟨fun x => hμP (G x)⟩
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have hj : Measurable fun p : α × Ω => F (G p.1) p.2 :=
    hF.comp ((hG.comp measurable_fst).prodMk measurable_snd)
  have h := Kernel.measurable_kernel_prodMk_left (κ := κ) (hj hS)
  have e : (fun x => (μ (G x)).map (F (G x)) S) =
      fun x => κ x (Prod.mk x ⁻¹' ((fun p : α × Ω => F (G p.1) p.2) ⁻¹' S)) :=
    funext fun x => Measure.map_apply (hF.comp measurable_prodMk_left) hS
  rw [e]
  exact h

/-! ### Words with one mark on the left -/

private theorem cum_eq_sum_map (w : Word) (s : Side) (r : ℝ) :
    w.cum s r = ((w.atSide s).map fun p => if |p.1| ≤ r then p.2 else 0).sum := by
  show (∑ i : Fin (w.atSide s).length,
    if |((w.atSide s).get i).1| ≤ r then ((w.atSide s).get i).2 else 0) = _
  generalize w.atSide s = l
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    exact Fin.sum_univ_succ (n := l.length) _

private theorem cum_ofFn (w : Word) (s : Side) {n : ℕ} (f : Fin n → ℝ × ℝ)
    (h : w.atSide s = List.ofFn f) (r : ℝ) :
    w.cum s r = ∑ j, if |(f j).1| ≤ r then (f j).2 else 0 := by
  rw [cum_eq_sum_map, h, List.map_ofFn, List.sum_ofFn]
  rfl

private theorem cum_left_one {nR : ℕ} (ρL : Fin 1 → ℝ) (ρR : Fin nR → ℝ) (xL : Fin 1 → ℝ)
    (xR : Fin nR → ℝ) (r : ℝ) :
    (mkWord ρL ρR xL xR).cum .left r = if |xL 0| ≤ r then ρL 0 else 0 := by
  rw [cum_ofFn (mkWord ρL ρR xL xR) .left (fun i => (xL i, ρL i)) rfl, Fin.sum_univ_one]

private theorem ordered_one {nR : ℕ} (ρL : Fin 1 → ℝ) (ρR : Fin nR → ℝ) {xL : Fin 1 → ℝ}
    {xR : Fin nR → ℝ} (hL : xL 0 ≤ 0) (hR : Monotone xR) (hR0 : ∀ j, 0 ≤ xR j) :
    (mkWord ρL ρR xL xR).ordered := by
  set w := mkWord ρL ρR xL xR with hwdef
  have hmR : w.right.length = nR := by simp [hwdef, mkWord]
  have eL : ∀ i, w.xL i = xL 0 := fun i => by
    have h1 : ∀ p ∈ w.left, p.1 = xL 0 := by simp [hwdef, mkWord, List.ofFn_succ]
    exact h1 _ (List.get_mem _ _)
  have eR : ∀ j, w.xR j = xR (Fin.cast hmR j) := fun j => by simp [hwdef, mkWord, Word.xR] <;> rfl
  unfold Word.ordered
  refine ⟨fun a b hab => ?_, fun i => ?_, fun a b hab => ?_, fun j => ?_⟩
  · rw [eL a, eL b]
  · rw [eL]; exact hL
  · rw [eR a, eR b]; exact hR (show Fin.cast hmR a ≤ Fin.cast hmR b from hab)
  · rw [eR]; exact hR0 _

private theorem passOK_one {k : ℝ} (hk : ordinary k) {nR : ℕ} (ρR : Fin nR → ℝ) {xL : Fin 1 → ℝ}
    {xR : Fin nR → ℝ} (hL : xL 0 ≤ 0) (hR : Monotone xR) (hR0 : ∀ j, 0 ≤ xR j) :
    N7_3Base.PassWordOK k .right (mkWord (fun _ => avoid k) ρR xL xR) := by
  refine ⟨ordered_one _ ρR hL hR hR0, fun r _ => ?_⟩
  change avoid k ≤ (mkWord (fun _ : Fin 1 => avoid k) ρR xL xR).cum .left r
  rw [cum_left_one]
  split_ifs
  · exact le_rfl
  · unfold avoid
    linarith [hk.2]

private theorem passOK_all {k : ℝ} (hk : ordinary k) {nR : ℕ} (ρR : Fin nR → ℝ) :
    ∀ (yL : Fin 1 → ℝ) (yR : Fin nR → ℝ), (mkWord (fun _ => avoid k) ρR yL yR).ordered →
      N7_3Base.PassWordOK k .right (mkWord (fun _ => avoid k) ρR yL yR) := by
  intro yL yR h
  set w := mkWord (fun _ : Fin 1 => avoid k) ρR yL yR with hwdef
  have hmL : w.left.length = 1 := by simp [hwdef, mkWord]
  have hmR : w.right.length = nR := by simp [hwdef, mkWord]
  have eL : ∀ i, w.xL i = yL 0 := fun i => by
    have h1 : ∀ p ∈ w.left, p.1 = yL 0 := by simp [hwdef, mkWord, List.ofFn_succ]
    exact h1 _ (List.get_mem _ _)
  have eR : ∀ j, w.xR j = yR (Fin.cast hmR j) := fun j => by simp [hwdef, mkWord, Word.xR] <;> rfl
  unfold Word.ordered at h
  obtain ⟨-, h2, h3, h4⟩ := h
  refine passOK_one hk ρR ?_ (fun a b hab => ?_) (fun j => ?_)
  · have := h2 (Fin.cast hmL.symm 0)
    rwa [eL] at this
  · have := h3 (show Fin.cast hmR.symm a ≤ Fin.cast hmR.symm b from hab)
    rwa [eR, eR] at this
  · have := h4 (Fin.cast hmR.symm j)
    rwa [eR] at this

private theorem strictMono_cons_zero {m : ℕ} {f : Fin m → ℝ} (h0 : ∀ j, 0 < f j)
    (hf : StrictMono f) : StrictMono (Fin.cons 0 f : Fin (m + 1) → ℝ) := by
  intro i j hij
  induction j using Fin.cases with
  | zero => exact absurd hij (Fin.not_lt_zero _)
  | succ j =>
    induction i using Fin.cases with
    | zero => simpa using h0 j
    | succ i => simpa using hf (Fin.succ_lt_succ_iff.1 hij)

private theorem ready_one {k : ℝ} (hk : ordinary k) {m : ℕ} {ρR : Fin (m + 1) → ℝ} (hρ : -2 < ρR 0)
    {xL : Fin 1 → ℝ} {f : Fin m → ℝ} (hL : xL 0 ≤ 0) (h0 : ∀ j, 0 < f j) (hf : StrictMono f) :
    (mkWord (fun _ => avoid k) ρR xL (Fin.cons 0 f)).ready := by
  have hx := strictMono_cons_zero h0 hf
  have hx0 : ∀ j : Fin (m + 1), 0 ≤ (Fin.cons 0 f : Fin (m + 1) → ℝ) j := by
    intro j
    induction j using Fin.cases with
    | zero => simp
    | succ j => simpa using (h0 j).le
  refine ⟨ordered_one _ ρR hL hx.monotone hx0, fun h => ?_⟩
  rw [threshold_iff_cum] at h
  have hl : -2 < (mkWord (fun _ : Fin 1 => avoid k) ρR xL (Fin.cons 0 f)).cum .left 0 := by
    rw [cum_left_one]
    split_ifs
    · unfold avoid
      linarith [hk.1]
    · norm_num
  have hr : (mkWord (fun _ : Fin 1 => avoid k) ρR xL (Fin.cons 0 f)).cum .right 0 = ρR 0 := by
    rw [cum_ofFn (mkWord (fun _ : Fin 1 => avoid k) ρR xL (Fin.cons 0 f)) .right
      (fun j => ((Fin.cons 0 f : Fin (m + 1) → ℝ) j, ρR j)) rfl, Fin.sum_univ_succ]
    have hz : ∀ j : Fin m, ¬ |f j| ≤ 0 := fun j => by
      rw [abs_of_pos (h0 j)]
      exact not_le.2 (h0 j)
    simp [hz]
  rcases h with h | h
  · exact absurd h (not_le.2 hl)
  · rw [hr] at h
    exact absurd h (not_le.2 hρ)

/-! ### The pass with one collapsing step -/

set_option maxHeartbeats 1000000 in
/-- **Card 25.** The down pass with one step collapsing to the launch converges, once a pass is
near the pass restarted at the cut of its two seeds (card 22). -/
theorem flipCollapse_of_cutNear {k : ℝ} (hk : ordinary k) (hcont : PassCont k)
    (hcut : ∀ (nR : ℕ) (hnR : 0 < nR) (ρL : Fin 1 → ℝ) (ρR : Fin nR → ℝ) (θ : ℝ), 0 < θ →
      ∀ N : ℕ, ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (xL : Fin 1 → ℝ) (xR : Fin nR → ℝ) (r : ℝ), 0 < r → r < r₀ → r ≤ 4 →
        (mkWord ρL ρR xL xR).ready →
        (∀ (yL : Fin 1 → ℝ) (yR : Fin nR → ℝ), (mkWord ρL ρR yL yR).ordered →
          N7_3Base.PassWordOK k .right (mkWord ρL ρR yL yR)) →
        xR ⟨0, hnR⟩ - xL ⟨0, one_pos⟩ < r →
        ∀ B : Set Curve, MeasurableSet B →
          ((mkWord ρL ρR xL xR).field k).map
              (codedArc k .right (mkWord ρL ρR xL xR) (N + 1)) B ≤
            ∫⁻ x, passKernel k .right ρL ρR (N + 1) x (Metric.thickening θ B)
                ∂(cutLaw one_pos hnR r k (mkWord ρL ρR xL xR))
              + stageLaw k (mkWord ρL ρR xL xR) (cutOK one_pos hnR r)ᶜ ∧
          ∫⁻ x, passKernel k .right ρL ρR (N + 1) x B
              ∂(cutLaw one_pos hnR r k (mkWord ρL ρR xL xR)) ≤
            ((mkWord ρL ρR xL xR).field k).map
                (codedArc k .right (mkWord ρL ρR xL xR) (N + 1)) (Metric.thickening θ B)
              + stageLaw k (mkWord ρL ρR xL xR) (cutOK one_pos hnR r)ᶜ)
    {u : Wall} (hu : u.valid) (hb : 0 < u.bottom) (hd : ∀ x ∈ u.steps, x.2 ≠ 0) {v : ℕ → Wall}
    (hv : ∀ n, (v n).valid) (hvb : ∀ n, (v n).bottom = u.bottom)
    (hvd : ∀ n, (v n).steps.map Prod.snd = u.steps.map Prod.snd)
    (hvp : ∀ j, Tendsto (fun n => ((v n).steps.getD j (0,0)).1) atTop
      (𝓝 (u.steps.getD j (0,0)).1))
    {e : ℕ → ℝ} (he : ∀ n, 0 < e n) (hev : ∀ n i, e n < (v n).pos i)
    (he0 : Tendsto e atTop (𝓝 0)) :
    WeakFor Curve.fd atTop (fun n => passLaw k .right (nearWall (v n) (e n)))
      (passLaw k .right u) := by
  obtain ⟨m, hm⟩ : ∃ m, m = u.steps.length := ⟨_, rfl⟩
  have hlen : ∀ n, (v n).steps.length = m := fun n => by
    have h := congrArg List.length (hvd n)
    rw [List.length_map, List.length_map] at h
    exact h.trans hm.symm
  have hmu : ∀ j : Fin m, j.val < u.steps.length := fun j => hm ▸ j.isLt
  have hmv : ∀ n (j : Fin m), j.val < (v n).steps.length := fun n j => (hlen n).symm ▸ j.isLt
  -- the weights and the positions
  obtain ⟨ρL, hρLdef⟩ : ∃ ρL : Fin 1 → ℝ, ρL = fun _ => avoid k := ⟨_, rfl⟩
  obtain ⟨g, hgdef⟩ : ∃ g : Fin m → ℝ, g = fun j => (u.steps[j.val]'(hmu j)).1 := ⟨_, rfl⟩
  obtain ⟨gn, hgndef⟩ : ∃ gn : ℕ → Fin m → ℝ,
      gn = fun n j => ((v n).steps.getD j.val (0,0)).1 - e n := ⟨_, rfl⟩
  obtain ⟨ρR, hρRdef⟩ : ∃ ρR : Fin (m + 1) → ℝ,
      ρR = Fin.cons (-2 + u.bottom) fun j => (u.steps[j.val]'(hmu j)).2 := ⟨_, rfl⟩
  have hρR0 : -2 < ρR 0 := by
    rw [hρRdef, Fin.cons_zero]
    linarith
  have hg0 : ∀ j, 0 < g j := fun j => by
    rw [hgdef]
    exact hu.2 ⟨j.val, hmu j⟩
  have hgm : StrictMono g := fun i j hij => by
    rw [hgdef]
    exact hu.1 (show (⟨i.val, hmu i⟩ : u.Idx) < ⟨j.val, hmu j⟩ from hij)
  have hgnv : ∀ n (j : Fin m), gn n j = (v n).pos ⟨j.val, hmv n j⟩ - e n := fun n j => by
    rw [hgndef]
    show ((v n).steps.getD j.val (0,0)).1 - e n = _
    rw [List.getD_eq_getElem _ _ (hmv n j)]
    rfl
  have hgn0 : ∀ n j, 0 < gn n j := fun n j => by
    rw [hgnv]
    exact sub_pos.2 (hev n _)
  have hgnm : ∀ n, StrictMono (gn n) := fun n i j hij => by
    rw [hgnv, hgnv]
    exact sub_lt_sub_right
      ((hv n).1 (show (⟨i.val, hmv n i⟩ : (v n).Idx) < ⟨j.val, hmv n j⟩ from hij)) _
  have hgt : ∀ j, Tendsto (fun n => gn n j) atTop (𝓝 (g j)) := fun j => by
    have h := (hvp j.val).sub he0
    rw [sub_zero, List.getD_eq_getElem _ _ (hmu j)] at h
    rw [hgndef, hgdef]
    exact h
  -- the words
  have hnearw : ∀ n, nearRoot k (v n) (e n) =
      mkWord ρL ρR (fun _ => -e n) (Fin.cons 0 (gn n)) := by
    intro n
    refine N8_2NewRoot.word_ext ?_ ?_
    · show [(-e n, avoid k)] = List.ofFn fun i : Fin 1 => (-e n, ρL i)
      rw [hρLdef]
      simp [List.ofFn_succ]
    · show (0, -2 + (v n).bottom) :: (v n).steps.map (fun x => (x.1 - e n, x.2)) =
        List.ofFn fun j : Fin (m + 1) => ((Fin.cons 0 (gn n) : Fin (m + 1) → ℝ) j, ρR j)
      rw [List.ofFn_succ, hρRdef]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hvb n]
      congr 1
      refine List.ext_getElem (by simp [hlen n]) fun i h1 h2 => ?_
      have hi : i < m := by simpa using h2
      have hiv : i < (v n).steps.length := hmv n ⟨i, hi⟩
      have hiu : i < u.steps.length := hmu ⟨i, hi⟩
      have hsnd : ((v n).steps[i]'hiv).2 = (u.steps[i]'hiu).2 := by
        have h := List.getElem_of_eq (hvd n) (i := i) (by simpa using hiv)
        simpa using h
      subst hgndef
      rw [List.getElem_map, List.getElem_ofFn]
      refine Prod.ext ?_ hsnd
      show ((v n).steps[i]'hiv).1 - e n = ((v n).steps.getD i (0,0)).1 - e n
      rw [List.getD_eq_getElem _ _ hiv]
  have hlimw : passWord k .right u = mkWord ρL ρR (fun _ => 0) (Fin.cons 0 g) := by
    refine N8_2NewRoot.word_ext ?_ ?_
    · show [(0, avoid k)] = List.ofFn fun i : Fin 1 => ((0:ℝ), ρL i)
      rw [hρLdef]
      simp [List.ofFn_succ]
    · show (0, -2 + u.bottom) :: (u.change fun x => -2 + x).steps.map
          (fun x => (Side.right.sign * x.1, x.2)) =
        List.ofFn fun j : Fin (m + 1) => ((Fin.cons 0 g : Fin (m + 1) → ℝ) j, ρR j)
      have hsign : (fun x : ℝ × ℝ => (Side.right.sign * x.1, x.2)) = id := by
        funext x
        show (1 * x.1, x.2) = x
        rw [one_mul]
      rw [change_add_steps hu, hsign, List.map_id, List.ofFn_succ, hρRdef]
      simp only [Fin.cons_zero, Fin.cons_succ]
      congr 1
      refine List.ext_getElem (by simp [hm]) fun i h1 h2 => ?_
      subst hgdef
      rw [List.getElem_ofFn]
  -- the kernel
  have hρL2 : -2 < ρL 0 := by
    rw [hρLdef]
    show -2 < avoid k
    unfold avoid
    linarith [hk.1]
  have hok : ∀ x ∈ Good 1 (m + 1), N7_3Base.PassWordOK k .right (stateWord ρL ρR x) := by
    rintro x ⟨h1, h2, _, h4⟩
    rw [hρLdef]
    exact passOK_one hk ρR (h1 0).le h4.monotone fun j => (h2 j).le
  have hcm : ∀ w : Word, Measurable (codedArc k .right w (m + 3)) := fun w =>
    N8_2PassPrem.measurable_codedArc k .right w (m + 3)
  have hKP : ∀ x : St 1 (m + 1), IsProbabilityMeasure (passKernel k .right ρL ρR (m + 3) x) := by
    intro x
    haveI : IsProbabilityMeasure ((stateWord ρL ρR x).field k) :=
      N7_3Base.isProbabilityMeasure_word_field hk.1 _
    exact (Measure.isProbabilityMeasure_map_iff (hcm _).aemeasurable).2 inferInstance
  have hKm : Measurable (passKernel k .right ρL ρR (m + 3)) :=
    measurable_map_param (measurable_stateWord' ρL ρR) (μ := fun w => w.field k)
      (N7_3Base.measurable_word_field k hk.1)
      (fun w => N7_3Base.isProbabilityMeasure_word_field hk.1 w)
      (F := fun w h => codedArc k .right w (m + 3) h)
      (N8_2From73.measurable_codedArc_joint k .right (m + 3))
  obtain ⟨K, hK⟩ : ∃ K : Kernel (St 1 (m + 1)) Curve,
      ∀ x, K x = passKernel k .right ρL ρR (m + 3) x :=
    ⟨⟨_, hKm⟩, fun x => rfl⟩
  haveI : IsMarkovKernel K := ⟨fun x => (hK x) ▸ hKP x⟩
  have hKf : ⇑K = passKernel k .right ρL ρR (m + 3) := funext hK
  have hK1 : ∀ x, K x univ ≤ 1 := fun x => prob_le_one
  -- the statement
  have hμP : ∀ n, IsProbabilityMeasure (passLaw k .right (nearWall (v n) (e n))) := fun n =>
    isProbabilityMeasure_passLaw hk .right _
  haveI := isProbabilityMeasure_passLaw hk .right u
  refine N8_2Prox.weakFor_of_near hμP fun ε hε => ?_
  have hθ : 0 < ε / 8 := by positivity
  obtain ⟨r₀, hr₀, hcutr⟩ :=
    hcut (m + 1) (Nat.succ_pos m) ρL ρR (ε / 8) hθ (m + 2)
  have hent := entranceConv_right hk.1 (Nat.succ_pos m) ρL ρR hρL2 hρR0
    (yR := Fin.cons 0 g) (Fin.cons_zero _ _) (strictMono_cons_zero hg0 hgm)
    (xR := fun n => Fin.cons 0 (gn n)) (fun n => Fin.cons_zero _ _)
    (fun n => strictMono_cons_zero (hgn0 n) (hgnm n))
    (fun i => by
      induction i using Fin.cases with
      | zero => simpa using tendsto_const_nhds
      | succ j => simpa using hgt j)
    (e := e) he he0 hθ
  obtain ⟨r, ⟨mm, M, hM, hG, h1, h2, h3, h4⟩, hr⟩ :=
    (hent.and (Ioo_mem_nhdsGT (lt_min hr₀ (by norm_num : (0:ℝ) < 4)))).exists
  have hr0 : 0 < r := hr.1
  have hrr : r < r₀ := hr.2.trans_le (min_le_left _ _)
  have hr4 : r ≤ 4 := (hr.2.trans_le (min_le_right _ _)).le
  obtain ⟨e₀, he₀, h18⟩ := first_connector_near hk hθ (m + 3)
  -- the restarted passes converge
  have hint : ∀ (ν : Measure (St 1 (m + 1))) [IsProbabilityMeasure ν]
      (f : BoundedContinuousFunction Curve ℝ),
      ∫ c, f c ∂(ν.bind K) = ∫ x, ∫ c, f c ∂passKernel k .right ρL ρR (m + 3) x ∂ν := by
    intro ν _ f
    have hi : Integrable f ((K ∘ₖ Kernel.const Unit ν) ()) := by
      rw [Kernel.comp_apply, Kernel.const_apply]
      haveI : IsProbabilityMeasure (ν.bind K) := inferInstanceAs (IsProbabilityMeasure (K ∘ₘ ν))
      exact f.integrable _
    have h := Kernel.integral_comp hi
    rw [Kernel.comp_apply, Kernel.const_apply] at h
    rw [h]
    simp only [hK]
  have hweak : WeakFor Curve.fd atTop (fun n => (M n : Measure (St 1 (m + 1))).bind K)
      ((mm : Measure (St 1 (m + 1))).bind K) := by
    rintro f hf ⟨C, hC⟩
    have hfc : Continuous f := by
      refine Metric.continuous_iff.2 fun b ε' hε' => ?_
      obtain ⟨δ, hδ, h⟩ := hf b ε' hε'
      refine ⟨δ, hδ, fun a ha => ?_⟩
      rw [dist_comm, CurveBorel.dist_eq_fd] at ha
      rw [Real.dist_eq, abs_sub_comm]
      exact h a ha
    let F : BoundedContinuousFunction Curve ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup f hfc C fun x => by
        rw [Real.norm_eq_abs]; exact hC x
    have hF : ∀ c, F c = f c := fun c => rfl
    obtain ⟨hΦm, hΦc⟩ := passKernel_continuousOn hk hcont (s := .right) hok (N := m + 3)
      (by omega) F
    have h := tendsto_integral_of_open hM (isOpen_goodSet 1 (m + 1)) hG hΦm (C := C)
      (fun x => by
        haveI := hKP x
        have h := norm_integral_le_of_norm_le_const (μ := passKernel k .right ρL ρR (m + 3) x)
          (f := f) (C := C) (ae_of_all _ fun c => by rw [Real.norm_eq_abs]; exact hC c)
        rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h) hΦc
    simp only [← hF]
    rw [hint]
    simp only [hint]
    exact h
  have hbP : ∀ (ν : Measure (St 1 (m + 1))) [IsProbabilityMeasure ν],
      IsProbabilityMeasure (ν.bind K) := fun ν _ =>
    inferInstanceAs (IsProbabilityMeasure (K ∘ₘ ν))
  have hW := eventually_near_of_weakFor (fun n => hbP _) (hbP _) hweak hθ
  have hmass : ∀ (a : St 1 (m + 1) → Measure Curve), a = ⇑K → ∀ (ν : Measure (St 1 (m + 1)))
      (B : Set Curve), MeasurableSet B → ∫⁻ x, a x B ∂ν = (ν.bind K) B := by
    rintro a rfl ν B hB
    rw [Measure.bind_apply hB K.measurable.aemeasurable]
  have hTV : ∀ {ν ν' : Measure (St 1 (m + 1))}, TVLe ν ν' (ENNReal.ofReal (ε / 8)) →
      Near (ε / 8) (ENNReal.ofReal (ε / 8)) (ν.bind K) (ν'.bind K) := by
    intro ν ν' h
    have h' := N8_2TV.tvLe_bind h (κ' := ⇑K) (κ := ⇑K) K.measurable.aemeasurable K.measurable hK1
      (τ := fun _ => 0) (ae_of_all _ fun x => N8_2TV.tvLe_refl _)
    rw [lintegral_zero, zero_add] at h'
    exact N8_2TV.near_of_tvLe hθ h'
  filter_upwards [h4, hW, he0.eventually (gt_mem_nhds hr0), he0.eventually (gt_mem_nhds he₀)]
    with n h4n hWn her hee
  have hnz : ∀ x ∈ (v n).steps, x.2 ≠ 0 := by
    intro x hx h0
    have hmem : x.2 ∈ (v n).steps.map Prod.snd := List.mem_map.2 ⟨x, hx, rfl⟩
    rw [hvd n] at hmem
    obtain ⟨y, hy, hyx⟩ := List.mem_map.1 hmem
    exact hd y hy (hyx.trans h0)
  -- the collapsing pass and the pass from the end of its first connector
  have hnv := valid_nearWall (hv n) (he n) (hev n)
  have hA := (h18 (v n) (e n) (hv n) hnz ((hvb n).symm ▸ hb) (he n) hee (hev n)).1
  have hlawA : passLaw k .right (nearWall (v n) (e n)) =
      ((passWord k .right (nearWall (v n) (e n))).field k).map
        (codedArc k .right (passWord k .right (nearWall (v n) (e n))) (m + 3 + 1)) := by
    have hsep := N7_3Base.sepSiteCount_passWord_le k .right (nearWall (v n) (e n))
    have hl : (nearWall (v n) (e n)).steps.length = m + 1 := by
      show ((e n, (v n).bottom) :: (v n).steps).length = m + 1
      rw [List.length_cons, hlen n]
    rw [hl] at hsep
    unfold passLaw
    rw [hl]
    exact Measure.map_congr ((codedArc_stable hk (N7_3Base.passWord_ok hk .right hnv)).mono
      fun h hh => hh _ _ (by omega) (by omega))
  rw [← hlawA] at hA
  have hA' : Near (ε / 8) 0 (passLaw k .right (nearWall (v n) (e n)))
      (((mkWord ρL ρR (fun _ => -e n) (Fin.cons 0 (gn n))).field k).map
        (codedArc k .right (mkWord ρL ρR (fun _ => -e n) (Fin.cons 0 (gn n))) (m + 2 + 1))) := by
    rw [← hnearw n]
    exact hA
  -- restart it at the cut
  have hreadyn : (mkWord ρL ρR (fun _ => -e n) (Fin.cons 0 (gn n))).ready := by
    rw [hρLdef]
    exact ready_one hk hρR0 (neg_nonpos.2 (he n).le) (hgn0 n) (hgnm n)
  have hOK : ∀ (yL : Fin 1 → ℝ) (yR : Fin (m + 1) → ℝ), (mkWord ρL ρR yL yR).ordered →
      N7_3Base.PassWordOK k .right (mkWord ρL ρR yL yR) := by
    rw [hρLdef]
    exact passOK_all hk ρR
  have hB : Near (ε / 8) (ENNReal.ofReal (ε / 8))
      (((mkWord ρL ρR (fun _ => -e n) (Fin.cons 0 (gn n))).field k).map
        (codedArc k .right (mkWord ρL ρR (fun _ => -e n) (Fin.cons 0 (gn n))) (m + 2 + 1)))
      ((cutLaw one_pos (Nat.succ_pos m) r k
        (mkWord ρL ρR (fun _ => -e n) (Fin.cons 0 (gn n)))).bind K) := by
    intro B hBm
    have hc := hcutr (fun _ => -e n) (Fin.cons 0 (gn n)) r hr0 hrr hr4 hreadyn hOK
      (by
        show (Fin.cons 0 (gn n) : Fin (m + 1) → ℝ) 0 - -e n < r
        rw [Fin.cons_zero]
        linarith) B hBm
    refine hc.1.trans (add_le_add (le_of_eq ?_) h4n.2.2)
    exact hmass _ (hKf.symm) _ _ isOpen_thickening.measurableSet
  -- the limit word
  have hready : (mkWord ρL ρR (fun _ => 0) (Fin.cons 0 g)).ready := by
    rw [hρLdef]
    exact ready_one hk hρR0 le_rfl hg0 hgm
  have hlawL : passLaw k .right u =
      ((mkWord ρL ρR (fun _ => 0) (Fin.cons 0 g)).field k).map
        (codedArc k .right (mkWord ρL ρR (fun _ => 0) (Fin.cons 0 g)) (m + 2 + 1)) := by
    have hsep := N7_3Base.sepSiteCount_passWord_le k .right u
    unfold passLaw
    rw [← hm, ← hlimw]
    exact Measure.map_congr ((codedArc_stable hk (N7_3Base.passWord_ok hk .right hu)).mono
      fun h hh => hh _ _ (by omega) (by omega))
  have hC : Near (ε / 8) (ENNReal.ofReal (ε / 8))
      ((cutLaw one_pos (Nat.succ_pos m) r k (mkWord ρL ρR (fun _ => 0) (Fin.cons 0 g))).bind K)
      (passLaw k .right u) := by
    rw [hlawL]
    intro B hBm
    have hc := hcutr (fun _ => 0) (Fin.cons 0 g) r hr0 hrr hr4 hready hOK
      (by
        show (Fin.cons 0 g : Fin (m + 1) → ℝ) 0 - 0 < r
        rw [Fin.cons_zero, sub_zero]
        exact hr0) B hBm
    rw [← hmass _ (hKf.symm) _ _ hBm]
    exact hc.2.trans (add_le_add le_rfl h3)
  have htot := N8_2Prox.near_trans (N8_2Prox.near_trans (N8_2Prox.near_trans
    (N8_2Prox.near_trans (N8_2Prox.near_trans hA' hB) (hTV h4n.1)) hWn.1) (hTV h2)) hC
  refine N8_2Prox.near_mono (by linarith) (le_of_eq_of_le
    (b := 5 * ENNReal.ofReal (ε / 8)) (by ring) ?_) htot
  rw [← ENNReal.ofReal_ofNat 5, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end IGBlueprint.Lib.N8_2Arc
