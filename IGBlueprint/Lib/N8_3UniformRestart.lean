import IGBlueprint.S08Data
import IGBlueprint.Lib.N8_3Slices
import IGBlueprint.Lib.N8_1StageAlign
import IGBlueprint.Lib.N8_1_Dilation
import IGBlueprint.Lib.N6_1Geom
import IGBlueprint.Lib.N14_1Side
import IGBlueprint.Lib.N2_5Every
import IGBlueprint.Lib.N4_5Q
import IGBlueprint.Lib.N8_2Wall
import IGBlueprint.Lib.N8_3FarEnd
import InteractingSLE.Spec.Restart.FCDetAnnounce

/-!
# Node 8.3, piece E2: uniform restart

The walk restarted at a later live cut rarely comes near the two passive points. The restarted
word, scaled by `1 / L`, moves to a limit word along subsequences, to which the exact comparison of
node 8.1 applies; the limit walk does not hit the two limit points.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_3

open IGBlueprint InteractingSLE InteractingSLE.MartChar.RealFlow IGBlueprint.Lib.N6_1

/-! ## Finite traces of generated stages -/

theorem finiteTrace_range {a : Stage} (h : a.generated) {z : ℂ} (hz : z ∈ a.path.finiteTrace) :
    ∃ s : ℝ≥0, (s : ℝ≥0∞) ≤ a.life ∧ a.η s = z := by
  have hg := PathMeasurable.good_of_generated h
  change pt z ∈ a.path.trace at hz
  rw [PathMeasurable.path_eq_raw hg, IGBlueprint.Lib.N4_7Dim.trace_ofRaw] at hz
  obtain ⟨v, hv⟩ := hz
  rw [PathMeasurable.raw_apply, if_pos hg] at hv
  unfold Stage.fromTime at hv
  have key : ∀ t : ℝ≥0, a.η t = z → ∃ s : ℝ≥0, (s : ℝ≥0∞) ≤ a.life ∧ a.η s = z := by
    intro t ht
    by_cases h1 : (t : ℝ≥0∞) ≤ a.life
    · exact ⟨t, h1, ht⟩
    · have htop : a.life ≠ ⊤ := fun e => h1 (e ▸ le_top)
      refine ⟨a.life.toNNReal, (ENNReal.coe_toNNReal htop).le, ?_⟩
      rw [← h.2.2.1 t (le_of_not_ge h1), ht]
  split_ifs at hv with hv1
  · exact key _ (OnePoint.coe_injective hv)
  · by_cases htop : a.life = ⊤
    · simp [Stage.endPoint, htop, pole, pt] at hv
    · simp only [Stage.endPoint, if_neg htop] at hv
      exact ⟨_, (ENNReal.coe_toNNReal htop).le, OnePoint.coe_injective hv⟩

/-! ## Real points of curves -/

theorem measurableSet_real_mem (x : ℝ) : MeasurableSet {c : Curve | (x : ℂ) ∈ c.finiteTrace} := by
  have e : {c : Curve | (x : ℂ) ∈ c.finiteTrace} =
      (fun c : Curve => (((x, x) : ℝ × ℝ), c)) ⁻¹' {y | y.2 ∈ nearSet 0 y.1.1 y.1.2} := by
    ext c
    simp only [mem_setOf_eq, mem_preimage, nearSet, or_self, norm_le_zero_iff, sub_eq_zero]
    exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨z, hz, h⟩ => h ▸ hz⟩
  rw [e]
  exact (isClosed_near_graph 0).measurableSet.preimage (measurable_const.prodMk measurable_id)

theorem measurableSet_nearSet (r p m : ℝ) : MeasurableSet (nearSet r p m) :=
  (isClosed_near_graph r).measurableSet.preimage
    (measurable_const.prodMk measurable_id : Measurable fun c : Curve => (((p, m) : ℝ × ℝ), c))

/-- **An uncovered real point is not hit** by the walk of an ordered word. -/
theorem ae_notMem_chordal {k x : ℝ} {w : Word} {s : Side} (hk : 0 < k) (hw : w.ordered)
    (hx : x ∈ s.ray) (hnone : ¬ ∃ y ∈ w.sites s, |y| < |x|) (hn : crit k < w.cum s |x|) :
    ∀ᵐ c ∂chordal k w, (x : ℂ) ∉ c.finiteTrace := by
  show ∀ᵐ c ∂(stageLaw k w).map Stage.path, (x : ℂ) ∉ c.finiteTrace
  refine (ae_map_iff (PathMeasurable.aemeasurable_path hk hw)
    (p := fun c : Curve => (x : ℂ) ∉ c.finiteTrace) (measurableSet_real_mem x).compl).2 ?_
  have hm : MeasurableSet {a : Stage |
      (x : ℂ) ∉ (Curve.ofRaw (PathMeasurable.raw a)).finiteTrace} :=
    (measurableSet_real_mem x).compl.preimage PathMeasurable.measurable_path'
  have h : ∀ᵐ a ∂stageLaw k w, (x : ℂ) ∉ (Curve.ofRaw (PathMeasurable.raw a)).finiteTrace ∧
      a.generated := by
    obtain ⟨e, X, hR, hX, hmap⟩ := Classical.epsilon_spec (StageLaw.exists_isStageLaw hk hw)
    have e1 : stageLaw k w = e.law.map X := hmap.symm
    have hgen : ∀ᵐ a ∂stageLaw k w, a ∈ N4_6Gen.Gen := N8_2Arc.ae_gen_stageLaw hk hw
    have h1 : ∀ᵐ a ∂stageLaw k w,
        (x : ℂ) ∉ (Curve.ofRaw (PathMeasurable.raw a)).finiteTrace := by
      rw [e1]
      refine (ae_map_iff hX (p := fun a : Stage =>
        (x : ℂ) ∉ (Curve.ofRaw (PathMeasurable.raw a)).finiteTrace) hm).2 ?_
      filter_upwards [N2_5.ae_ne_of_runs_uncovered_good N2_5.seedNoDefect hk hw hx hnone hn hR,
        hR.2.2] with ω hne hω hmem
      have hg := PathMeasurable.good_of_generated hω.2
      rw [← PathMeasurable.path_eq_raw hg] at hmem
      obtain ⟨t, ht, htz⟩ := finiteTrace_range hω.2 hmem
      exact hne t ht htz
    filter_upwards [h1, hgen] with a ha hg
    exact ⟨ha, N4_6Gen.generated_of_mem hg⟩
  filter_upwards [h] with a ha
  rw [PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated ha.2)]
  exact ha.1

/-! ## Scaling the near event -/

theorem chordal_near_scale {k L R x y : ℝ} (hk : 0 < k) {u : Word} (hu : u.ordered) (hL : 0 < L)
    (hu1 : (N61_1.wdil (1 / L) u).ordered) :
    chordal k u (nearSet R x y) ≤
      chordal k (N61_1.wdil (1 / L) u) (nearSet (R / L) (x / L) (y / L)) := by
  set d : ℝ≥0 := (1 / L).toNNReal with hd
  have hdc : (d : ℝ) = 1 / L := Real.coe_toNNReal _ (by positivity)
  have hd0 : 0 < d := Real.toNNReal_pos.2 (by positivity)
  set c : ℝ≥0 := d⁻¹ ^ 2 with hc
  have hc0 : c ≠ 0 := pow_ne_zero 2 (inv_ne_zero hd0.ne')
  have hmap : (stageLaw k u).map (N61_1.sdil c) = stageLaw k (N61_1.wdil (1 / L) u) := by
    rw [← hdc]
    exact N8_1StageAlign.map_sdil_inv_sq_stageLaw hk hu hd0
  have hsm : Measurable (N61_1.sdil c) := N61_1.measurable_sdil hc0
  have hsq : (Real.sqrt (c : ℝ))⁻¹ = 1 / L := by
    rw [hc]
    push_cast
    rw [Real.sqrt_sq (inv_nonneg.2 d.coe_nonneg), inv_inv, hdc]
  show (stageLaw k u).map Stage.path (nearSet R x y) ≤
    (stageLaw k (N61_1.wdil (1 / L) u)).map Stage.path (nearSet (R / L) (x / L) (y / L))
  rw [Measure.map_apply_of_aemeasurable (PathMeasurable.aemeasurable_path hk hu)
      (measurableSet_nearSet _ _ _),
    Measure.map_apply_of_aemeasurable (PathMeasurable.aemeasurable_path hk hu1)
      (measurableSet_nearSet _ _ _), ← hmap]
  refine le_trans (measure_mono_ae ?_) (Measure.le_map_apply hsm.aemeasurable _)
  have h1 : ∀ᵐ a ∂stageLaw k u, N61_1.sdil c a ∈ N4_6Gen.Gen := by
    refine ae_of_ae_map (p := fun b : Stage => b ∈ N4_6Gen.Gen) hsm.aemeasurable ?_
    rw [hmap]
    exact N8_2Arc.ae_gen_stageLaw hk hu1
  filter_upwards [N8_2Arc.ae_gen_stageLaw hk hu, h1] with a ha hb
  intro hmem
  change a.path ∈ nearSet R x y at hmem
  change (N61_1.sdil c a).path ∈ nearSet (R / L) (x / L) (y / L)
  obtain ⟨z, hz, hnear⟩ := hmem
  obtain ⟨s, -, hs⟩ := finiteTrace_range (N4_6Gen.generated_of_mem ha) hz
  have heta : (N61_1.sdil c a).η (s / c) = ((1 / L : ℝ) : ℂ) * z := by
    show (((Real.sqrt (c : ℝ))⁻¹ : ℝ) : ℂ) * a.η (c * (s / c)) = _
    rw [hsq, mul_div_cancel₀ s hc0, hs]
  refine ⟨_, IGBlueprint.Lib.N4_5Q.mem_finiteTrace (N4_6Gen.generated_of_mem hb) (s / c), ?_⟩
  rw [heta]
  have key : ∀ t : ℝ, ‖((1 / L : ℝ) : ℂ) * z - ((t / L : ℝ) : ℂ)‖ = ‖z - (t : ℂ)‖ / L := by
    intro t
    have e : ((1 / L : ℝ) : ℂ) * z - ((t / L : ℝ) : ℂ) = ((1 / L : ℝ) : ℂ) * (z - (t : ℂ)) := by
      push_cast; ring
    rw [e, norm_mul, Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / L)]
    ring
  rcases hnear with h | h
  · exact Or.inl (by rw [key]; exact div_le_div_of_nonneg_right h hL.le)
  · exact Or.inr (by rw [key]; exact div_le_div_of_nonneg_right h hL.le)

/-! ## Words with prescribed positions -/

/-- The word with the weights of `w`, one far left mark, and prescribed positions. -/
def mkW (w : Word) (M : Fin w.left.length → ℝ) (P : Fin w.right.length → ℝ) (F : ℝ) : Word :=
  ⟨List.ofFn (fun i => (M i, w.ρL i)) ++ [(F, -2 - w.total .left)],
    List.ofFn (fun j => (P j, w.ρR j))⟩

theorem wdil_mkW (w : Word) (M : Fin w.left.length → ℝ) (P : Fin w.right.length → ℝ) (F L : ℝ) :
    N61_1.wdil (1 / L) (mkW w M P F) =
      mkW w (fun i => M i / L) (fun j => P j / L) (F / L) := by
  simp only [N61_1.wdil, mkW, List.map_append, List.map_ofFn, List.map_cons, List.map_nil,
    Function.comp_def, one_div_mul_eq_div]

theorem mkW_snd (w : Word) (M M' : Fin w.left.length → ℝ) (P P' : Fin w.right.length → ℝ)
    (F F' : ℝ) (s : Side) :
    ((mkW w M P F).atSide s).map Prod.snd = ((mkW w M' P' F').atSide s).map Prod.snd := by
  cases s <;>
    simp [mkW, Word.atSide, Side.select, List.map_ofFn, Function.comp_def]

theorem position_mkW_left (w : Word) (M : Fin w.left.length → ℝ) (P : Fin w.right.length → ℝ)
    (F : ℝ) (i : ℕ) :
    N8_1StageAlign.position (mkW w M P F) .left i =
      if h : i < w.left.length then M ⟨i, h⟩ else if i = w.left.length then F else 0 := by
  change ((List.ofFn (fun i => (M i, w.ρL i)) ++ [(F, -2 - w.total .left)]).getD i (0, 0)).1 = _
  split_ifs with h h'
  · rw [List.getD_append _ _ _ _ (by simpa using h), List.getD_eq_getElem _ _ (by simpa using h)]
    simp
  · rw [List.getD_append_right _ _ _ _ (by simp [h'])]
    simp [h']
  · rw [List.getD_eq_default _ _ (by simp; omega)]

theorem position_mkW_right (w : Word) (M : Fin w.left.length → ℝ) (P : Fin w.right.length → ℝ)
    (F : ℝ) (i : ℕ) :
    N8_1StageAlign.position (mkW w M P F) .right i =
      if h : i < w.right.length then P ⟨i, h⟩ else 0 := by
  change ((List.ofFn (fun j => (P j, w.ρR j))).getD i (0, 0)).1 = _
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simpa using h)]
    simp
  · rw [List.getD_eq_default _ _ (by simp; omega)]

/-- Ordered words with no mark at the origin are ready. -/
theorem ready_of_signs {u : Word} (h1 : u.left.Pairwise (fun a b => b.1 ≤ a.1))
    (h2 : ∀ p ∈ u.left, p.1 < 0) (h3 : u.right.Pairwise (fun a b => a.1 ≤ b.1))
    (h4 : ∀ p ∈ u.right, 0 < p.1) : u.ready := by
  have hL : ∀ i : Fin u.left.length, u.xL i < 0 := fun i => h2 _ (List.get_mem _ _)
  have hR : ∀ j : Fin u.right.length, 0 < u.xR j := fun j => h4 _ (List.get_mem _ _)
  refine ⟨⟨fun i j hij => ?_, fun i => (hL i).le, fun i j hij => ?_, fun j => (hR j).le⟩, ?_⟩
  · rcases hij.eq_or_lt with h | h
    · rw [h]
    · exact List.pairwise_iff_get.1 h1 i j h
  · rcases hij.eq_or_lt with h | h
    · rw [h]
    · exact List.pairwise_iff_get.1 h3 i j h
  · intro h
    have eL : Finset.univ.filter (fun i => u.xL i = 0) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun i _ => (hL i).ne
    have eR : Finset.univ.filter (fun j => u.xR j = 0) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun j _ => (hR j).ne'
    rcases h with h | h
    · rw [eL, Finset.sum_empty] at h
      norm_num at h
    · rw [eR, Finset.sum_empty] at h
      norm_num at h

theorem mkW_ready {w : Word} {M : Fin w.left.length → ℝ} {P : Fin w.right.length → ℝ} {F : ℝ}
    (hM : Antitone M) (hMn : ∀ i, M i < 0) (hP : Monotone P) (hPp : ∀ j, 0 < P j)
    (hF : ∀ i, F ≤ M i) (hFn : F < 0) : (mkW w M P F).ready := by
  refine ready_of_signs ?_ ?_ ?_ ?_
  · refine List.pairwise_append.2 ⟨List.pairwise_ofFn.2 fun i j h => hM h.le,
      List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
    rw [List.mem_singleton.1 hb]
    exact hF i
  · intro p hp
    rcases List.mem_append.1 hp with h | h
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h
      exact hMn i
    · rw [List.mem_singleton.1 h]
      exact hFn
  · exact List.pairwise_ofFn.2 fun i j h => hP h.le
  · intro p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hp
    exact hPp j

/-! ## The weights of the moving words -/

theorem total_eq_sum (u : Word) (s : Side) : u.total s = ((u.atSide s).map Prod.snd).sum :=
  N8_2Wall.sum_get (u.atSide s) Prod.snd

theorem cum_eq_sum (u : Word) (s : Side) (r : ℝ) :
    u.cum s r = ((u.atSide s).map (fun p => if |p.1| ≤ r then p.2 else 0)).sum :=
  N8_2Wall.sum_get (u.atSide s) (fun p => if |p.1| ≤ r then p.2 else 0)

/-- The restarted word of a word with the far mark, in the normal form. -/
theorem reword_lastLeft {w u : Word} (hL : u.left.map Prod.snd = w.left.map Prod.snd)
    (hR : u.right.map Prod.snd = w.right.map Prod.snd) (a : Stage) (t : ℝ≥0) (X : ℝ) :
    a.reword (u.lastLeft X) t =
      mkW w (fun i => a.V .left i.val t - a.W t) (fun j => a.V .right j.val t - a.W t)
        (a.V .left w.left.length t - a.W t) := by
  have lL : u.left.length = w.left.length := by simpa using congrArg List.length hL
  have lR : u.right.length = w.right.length := by simpa using congrArg List.length hR
  have wL : ∀ (i : ℕ) (h : i < u.left.length) (h' : i < w.left.length),
      (u.left[i]).2 = (w.left[i]).2 := fun i h h' => by
    have e := congrArg (fun l : List ℝ => l[i]?) hL
    simpa [List.getElem?_map, h, h'] using e
  have wR : ∀ (i : ℕ) (h : i < u.right.length) (h' : i < w.right.length),
      (u.right[i]).2 = (w.right[i]).2 := fun i h h' => by
    have e := congrArg (fun l : List ℝ => l[i]?) hR
    simpa [List.getElem?_map, h, h'] using e
  have htot : u.total .left = w.total .left := by
    rw [total_eq_sum, total_eq_sum]
    exact congrArg List.sum hL
  have l1 : (u.lastLeft X).left.length = w.left.length + 1 := by simp [Word.lastLeft, lL]
  have l2 : (u.lastLeft X).right.length = w.right.length := lR
  unfold Stage.reword mkW
  refine congrArg₂ Word.mk (List.ext_getElem ?_ ?_) (List.ext_getElem ?_ ?_)
  · simp [l1]
  · intro i h1 h2
    rw [List.getElem_ofFn]
    have hi : i < w.left.length + 1 := by simpa [l1] using h1
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · rw [List.getElem_append_left (by simpa using h), List.getElem_ofFn]
      refine Prod.ext rfl ?_
      show ((u.left ++ [(-X, -2 - u.total .left)])[i]'(by simp; omega)).2 = (w.left[i]).2
      rw [List.getElem_append_left (by omega)]
      exact wL i (by omega) h
    · rw [List.getElem_append_right (by simp [h])]
      simp only [List.getElem_singleton]
      subst h
      refine Prod.ext rfl ?_
      show ((u.left ++ [(-X, -2 - u.total .left)])[w.left.length]'(by simp; omega)).2 =
        -2 - w.total .left
      rw [List.getElem_append_right (by omega)]
      simp [htot]
  · simp [l2]
  · intro i h1 h2
    rw [List.getElem_ofFn, List.getElem_ofFn]
    refine Prod.ext rfl ?_
    have hi : i < w.right.length := by simpa using h2
    exact wR i (by omega) hi

/-! ## The restart drivers are the geometric images -/

theorem ae_images {k : ℝ} (hk : 0 < k) {u : Word} (hu : u.ordered) :
    ∀ᵐ a ∂stageLaw k u, ∀ q : ℚ, (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < a.life →
      (∀ j : Fin u.right.length,
        a.V .right j.val (q : ℝ).toNNReal = rightImg a.realDriver (u.xR j) (q : ℝ).toNNReal) ∧
      (∀ i : Fin u.left.length,
        a.V .left i.val (q : ℝ).toNNReal = limg a.realDriver (u.xL i) (q : ℝ).toNNReal) := by
  refine ae_all_iff.2 fun q => ?_
  set t : ℝ≥0 := (q : ℝ).toNNReal with ht
  have hgen : ∀ᵐ a ∂stageLaw k u, a ∈ N4_6Gen.Gen := N8_2Arc.ae_gen_stageLaw hk hu
  have hread : ∀ᵐ a ∂stageLaw k u, (t : ℝ≥0∞) < a.life →
      (∀ j : Fin u.right.length, a.V .right j.val t = pR t (u.xR j) a) ∧
      (∀ i : Fin u.left.length, a.V .left i.val t = pL t (-u.xL i) a) := by
    obtain ⟨e, X, hR, hX, hmap⟩ := Classical.epsilon_spec (StageLaw.exists_isStageLaw hk hu)
    have e1 : stageLaw k u = e.law.map X := hmap.symm
    have hm : MeasurableSet {a : Stage | (t : ℝ≥0∞) < a.life →
        (∀ j : Fin u.right.length, a.V .right j.val t = pR t (u.xR j) a) ∧
        (∀ i : Fin u.left.length, a.V .left i.val t = pL t (-u.xL i) a)} := by
      have h1 : ∀ j : Fin u.right.length,
          MeasurableSet {a : Stage | a.V .right j.val t = pR t (u.xR j) a} := fun j =>
        measurableSet_eq_fun (StageMarkov.stV .right j.val t)
          ((measurable_past_data u t (u.xR j)).1.mono (N6_3.past_le u t) le_rfl)
      have h2 : ∀ i : Fin u.left.length,
          MeasurableSet {a : Stage | a.V .left i.val t = pL t (-u.xL i) a} := fun i =>
        measurableSet_eq_fun (StageMarkov.stV .left i.val t)
          ((measurable_past_data u t (-u.xL i)).2.1.mono (N6_3.past_le u t) le_rfl)
      have h3 : MeasurableSet {a : Stage | (t : ℝ≥0∞) < a.life} :=
        measurableSet_lt measurable_const PathMeasurable.measurable_life
      have e2 : {a : Stage | (t : ℝ≥0∞) < a.life →
            (∀ j : Fin u.right.length, a.V .right j.val t = pR t (u.xR j) a) ∧
            (∀ i : Fin u.left.length, a.V .left i.val t = pL t (-u.xL i) a)} =
          {a : Stage | (t : ℝ≥0∞) < a.life}ᶜ ∪
            ((⋂ j : Fin u.right.length, {a : Stage | a.V .right j.val t = pR t (u.xR j) a}) ∩
              ⋂ i : Fin u.left.length,
                {a : Stage | a.V .left i.val t = pL t (-u.xL i) a}) := by
        ext a
        simp only [mem_setOf_eq, mem_union, mem_compl_iff, mem_inter_iff, mem_iInter,
          imp_iff_not_or]
      rw [e2]
      exact h3.compl.union ((MeasurableSet.iInter h1).inter (MeasurableSet.iInter h2))
    have hgX : ∀ᵐ ω ∂e.law, X ω ∈ N4_6Gen.Gen :=
      ae_of_ae_map (p := fun a : Stage => a ∈ N4_6Gen.Gen) hX (e1 ▸ hgen)
    rw [e1]
    refine (ae_map_iff hX (p := fun a : Stage => (t : ℝ≥0∞) < a.life →
      (∀ j : Fin u.right.length, a.V .right j.val t = pR t (u.xR j) a) ∧
      (∀ i : Fin u.left.length, a.V .left i.val t = pL t (-u.xL i) a)) hm).2 ?_
    obtain ⟨-, ⟨F, B, hEv⟩, hae⟩ := hR
    filter_upwards [hEv.2.2.2.2.2, hae, hgX] with ω hp hω hg htl
    have hp' := hp.isSLEPathUpTo le_rfl
    have hW : Continuous (X ω).W := hω.1.1
    have key : ∀ x : ℝ, pR t x (X ω) = passR x (X ω) t ∧ pL t x (X ω) = passL x (X ω) t :=
      fun x => by
        have h := ((mem_testD (B := 0) (b := 0) (lam := 0) (A := x) hg (t := t) one_pos).2 htl)
        exact ⟨h.1, h.2.1⟩
    refine ⟨fun j => ?_, fun i => ?_⟩
    · rw [(key (u.xR j)).1]
      exact path_imgR hp' hW htl j
    · rw [(key (-u.xL i)).2]
      unfold passL
      rw [neg_neg]
      exact path_imgL hp' hW htl i
  filter_upwards [hread, hgen] with a ha hg htl
  have key : ∀ x : ℝ, pR t x a = passR x a t ∧ pL t x a = passL x a t := fun x => by
    have h := ((mem_testD (B := 0) (b := 0) (lam := 0) (A := x) hg (t := t) one_pos).2 htl)
    exact ⟨h.1, h.2.1⟩
  refine ⟨fun j => ?_, fun i => ?_⟩
  · rw [(ha htl).1 j, (key (u.xR j)).1]
    rfl
  · rw [(ha htl).2 i, (key (-u.xL i)).2]
    unfold passL
    rw [neg_neg]

/-! ## The bounds of the images -/

theorem rightImg_between {g : ℝ → ℝ} (hg : Continuous g) (hg0 : g 0 = 0) {x A t : ℝ}
    (hx : 0 ≤ x) (hxA : x ≤ A) (ht : 0 ≤ t) :
    rightImg g A t - A ≤ rightImg g x t ∧ rightImg g x t ≤ rightImg g A t := by
  have h1 := InteractingSLE.Restart.FCDet.rightImg_sub_anti hg hxA (le_refl (0 : ℝ)) ht
  rw [rightImg_zero hg hg0 hx, rightImg_zero hg hg0 (hx.trans hxA)] at h1
  exact ⟨by linarith, rightImg_mono_index hg ht hxA⟩

theorem le_rightImg {g : ℝ → ℝ} (hg : Continuous g) (hg0 : g 0 = 0) {x t : ℝ} (hx : 0 ≤ x)
    (ht : 0 ≤ t) : x ≤ rightImg g x t := by
  have h := rightImg_mono_time hg x (le_refl (0 : ℝ)) ht
  rwa [rightImg_zero hg hg0 hx] at h

/-! ## The main statement -/

set_option maxHeartbeats 2000000 in
/-- **Uniform restart** (piece E2 of node 8.3). -/
theorem uniformRestart (k : ℝ) (hk : ordinary k) (w : Word) (v : ℕ → Word) (L : ℕ → ℝ)
    (hm : Moving w v) (hd : ∀ x, ¬ SplitAt w v x) (ht : ∀ s, -2 < w.total s)
    (hL : Tendsto L atTop atTop) (hb : ∀ n, Beyond (v n) (L n)) (B : ℝ) (hB1 : 1 ≤ B)
    (hB : Beyond w B) (b lam A C : ℝ) (hb0 : 0 < b) (hb1 : b < 1 / 60) (hlam0 : 0 < lam)
    (hlam1 : lam < 1 / 8) (hA0 : 0 < A) (hA : ∀ n, Beyond (v n) A) (hC : 0 < C) (ε : ℝ≥0∞)
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᵐ a ∂stageLaw k ((v n).lastLeft (L n)), ∀ q : ℚ,
      a ∈ testSet B b lam A (L n) (q : ℝ).toNNReal →
        chordal k (a.reword ((v n).lastLeft (L n)) (q : ℝ).toNNReal)
          (nearSet (C * Real.sqrt (L n)) (passR A a (q : ℝ).toNNReal - a.W (q : ℝ).toNNReal)
            (passL A a (q : ℝ).toNNReal - a.W (q : ℝ).toNNReal)) ≤ ε := by
  have hk0 : 0 < k := hk.1
  have hlb : 0 < lam * b := mul_pos hlam0 hb0
  -- the weights of the moving words
  have hsL : ∀ n, (v n).left.map Prod.snd = w.left.map Prod.snd := fun n => hm.2.2.1 n .left
  have hsR : ∀ n, (v n).right.map Prod.snd = w.right.map Prod.snd := fun n => hm.2.2.1 n .right
  have lL : ∀ n, (v n).left.length = w.left.length := fun n => by
    simpa using congrArg List.length (hsL n)
  have lR : ∀ n, (v n).right.length = w.right.length := fun n => by
    simpa using congrArg List.length (hsR n)
  have hvo : ∀ n, (v n).ordered := fun n => (hm.2.1 n).1
  by_contra hcon
  rw [not_eventually] at hcon
  have hbig : ∀ᶠ n in atTop, max (max A 1) (3 * A / (lam * b)) < L n :=
    hL.eventually_gt_atTop _
  obtain ⟨φ, hφ, hP⟩ := extraction_of_frequently_atTop (hcon.and_eventually hbig)
  have hAL : ∀ n, A < L (φ n) := fun n =>
    (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt (hP n).2)
  have hL0 : ∀ n, 0 < L (φ n) := fun n => hA0.trans (hAL n)
  have h3A : ∀ n, A / L (φ n) < lam * b / 3 := fun n => by
    have h : 3 * A / (lam * b) < L (φ n) := (le_max_right _ _).trans_lt (hP n).2
    rw [div_lt_iff₀ hlb] at h
    rw [div_lt_iff₀ (hL0 n)]
    nlinarith
  have hLtop : Tendsto (fun n => L (φ n)) atTop atTop := hL.comp hφ.tendsto_atTop
  -- one bad restart for each index
  have hsample : ∀ n, ∃ (p m f : ℝ) (M : Fin w.left.length → ℝ) (P : Fin w.right.length → ℝ),
      (p ∈ Icc (lam * b / 3) (2 * b) ∧ m ∈ Icc (-(2 * b)) (-(lam * b / 3)) ∧
        f ∈ Icc (-1 - 2 * b) (-1 + 2 * b)) ∧
      (∀ i, M i ∈ Icc m (m + A / L (φ n))) ∧ (∀ j, P j ∈ Icc (p - A / L (φ n)) p) ∧
      Antitone M ∧ Monotone P ∧ (∀ i, f ≤ M i) ∧
      ε < chordal k (mkW w M P f) (nearSet (C / Real.sqrt (L (φ n))) p m) := by
    intro n
    set N := φ n with hN
    set X := L N with hX
    have hX0 : 0 < X := hL0 n
    have hAX : A < X := hAL n
    set u := (v N).lastLeft X with hu
    have hvr := hm.2.1 N
    have huo : u.ordered :=
      (lastLeft_ready hvr hX0 (fun y hy => hb N y hy)).1
    have hmarkL : ∀ i : Fin (v N).left.length, -A ≤ (v N).xL i ∧ (v N).xL i ≤ 0 := fun i => by
      have h := hA N ((v N).xL i) (Or.inr (Or.inl ⟨i, rfl⟩))
      exact ⟨(abs_lt.1 h).1.le, hvr.1.2.1 i⟩
    have hmarkR : ∀ j : Fin (v N).right.length, 0 ≤ (v N).xR j ∧ (v N).xR j ≤ A := fun j => by
      have h := hA N ((v N).xR j) (Or.inr (Or.inr ⟨j, rfl⟩))
      exact ⟨hvr.1.2.2.2 j, (abs_lt.1 h).2.le⟩
    have hG : ∀ᵐ a ∂stageLaw k u, a ∈ N4_6Gen.Gen ∧
        ∀ q : ℚ, (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < a.life →
          (∀ j : Fin u.right.length,
            a.V .right j.val (q : ℝ).toNNReal = rightImg a.realDriver (u.xR j) (q : ℝ).toNNReal) ∧
          (∀ i : Fin u.left.length,
            a.V .left i.val (q : ℝ).toNNReal = limg a.realDriver (u.xL i) (q : ℝ).toNNReal) :=
      (N8_2Arc.ae_gen_stageLaw hk0 huo).and (ae_images hk0 huo)
    have hbad : ∃ a : Stage, (∃ q : ℚ, a ∈ testSet B b lam A X (q : ℝ).toNNReal ∧
        ¬ chordal k (a.reword u (q : ℝ).toNNReal)
          (nearSet (C * Real.sqrt X) (passR A a (q : ℝ).toNNReal - a.W (q : ℝ).toNNReal)
            (passL A a (q : ℝ).toNNReal - a.W (q : ℝ).toNNReal)) ≤ ε) ∧
        a ∈ N4_6Gen.Gen ∧
        ∀ q : ℚ, (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < a.life →
          (∀ j : Fin u.right.length,
            a.V .right j.val (q : ℝ).toNNReal = rightImg a.realDriver (u.xR j) (q : ℝ).toNNReal) ∧
          (∀ i : Fin u.left.length,
            a.V .left i.val (q : ℝ).toNNReal =
              limg a.realDriver (u.xL i) (q : ℝ).toNNReal) := by
      by_contra hno
      apply (hP n).1
      show ∀ᵐ a ∂stageLaw k u, ∀ q : ℚ, a ∈ testSet B b lam A X (q : ℝ).toNNReal →
        chordal k (a.reword u (q : ℝ).toNNReal)
          (nearSet (C * Real.sqrt X) (passR A a (q : ℝ).toNNReal - a.W (q : ℝ).toNNReal)
            (passL A a (q : ℝ).toNNReal - a.W (q : ℝ).toNNReal)) ≤ ε
      filter_upwards [hG] with a ha q hq
      by_contra hgt
      exact hno ⟨a, ⟨q, hq, hgt⟩, ha⟩
    obtain ⟨a, ⟨q, hq, hgt⟩, hg, himg⟩ := hbad
    set t : ℝ≥0 := (q : ℝ).toNNReal with ht'
    obtain ⟨htl, -, hw1, hw2, hg1, hg2⟩ := hq
    obtain ⟨himR, himL⟩ := himg q htl
    obtain ⟨hWc, hW0, -, -⟩ := gen_data hg
    have hcd : Continuous a.realDriver := hWc.comp continuous_real_toNNReal
    have hcd0 : a.realDriver 0 = 0 := by
      show a.W (Real.toNNReal 0) = 0
      rw [Real.toNNReal_zero, hW0]
    have hcn : Continuous (fun s => -a.realDriver s) := hcd.neg
    have hcn0 : (fun s => -a.realDriver s) 0 = 0 := by simp [hcd0]
    have htr : (0 : ℝ) ≤ t := t.2
    set pr := passR A a t with hpr
    set pl := passL A a t with hpl
    set W := a.W t with hW
    have hpr' : A ≤ pr := le_rightImg hcd hcd0 hA0.le htr
    have hpleq : pl = -rightImg (fun s => -a.realDriver s) A t := by
      show limg a.realDriver (-A) t = _
      unfold limg
      rw [neg_neg]
    have hpl' : pl ≤ -A := by
      rw [hpleq]
      exact neg_le_neg (le_rightImg hcn hcn0 hA0.le htr)
    have hgap : 0 < pr - pl := by linarith
    have hlg : 0 < lam * (pr - pl) := mul_pos hlam0 hgap
    have hwidX : pr - pl < 2 * b * X := hw2
    have hWabs : |W| ≤ pr - pl := abs_le.2 ⟨by linarith, by linarith⟩
    have hlow : lam * b * X / 3 < lam * (pr - pl) := by
      have h := mul_lt_mul_of_pos_left hw1 hlam0
      linarith [h, show lam * (b * X / 3) = lam * b * X / 3 by ring]
    set F := a.V .left w.left.length t with hFd
    -- the far mark
    have hfar : -X - (X - X) ≤ 0 := by linarith
    have hi0 : w.left.length < u.left.length := by
      simp [hu, Word.lastLeft, lL N]
    have hxfar : u.xL ⟨w.left.length, hi0⟩ = -X := by
      show ((((v N).left ++ [(-X, -2 - (v N).total .left)])[w.left.length]'(by simp [lL N]))).1 = -X
      rw [List.getElem_append_right (by simp [lL N])]
      simp
    have hFimg : F = -rightImg (fun s => -a.realDriver s) X t := by
      have h := himL ⟨w.left.length, hi0⟩
      rw [hxfar] at h
      show a.V .left w.left.length t = _
      rw [h]
      unfold limg
      rw [neg_neg]
    have hFlow : pl - (X - A) ≤ F := by
      have h1 := InteractingSLE.Restart.FCDet.rightImg_sub_anti hcn hAX.le (le_refl (0 : ℝ)) htr
      rw [rightImg_zero hcn hcn0 hA0.le, rightImg_zero hcn hcn0 hX0.le] at h1
      rw [hFimg, hpleq]
      linarith
    have hFup : F ≤ -X := by
      rw [hFimg]
      exact neg_le_neg (le_rightImg hcn hcn0 hX0.le htr)
    -- the old marks
    have hiL : ∀ i : Fin w.left.length, i.val < u.left.length := fun i => by
      have := i.isLt
      simp [hu, Word.lastLeft, lL N]
    have hiR : ∀ j : Fin w.right.length, j.val < u.right.length := fun j => by
      show j.val < (v N).right.length
      rw [lR N]
      exact j.isLt
    set yL : Fin w.left.length → ℝ := fun i => (v N).xL (i.cast (lL N).symm) with hyL
    set yR : Fin w.right.length → ℝ := fun j => (v N).xR (j.cast (lR N).symm) with hyR
    have hxL : ∀ i, u.xL ⟨i.val, hiL i⟩ = yL i := fun i => by
      show ((((v N).left ++ [(-X, -2 - (v N).total .left)])[i.val]'(by
        have := i.isLt
        simp [lL N]))).1 = _
      rw [List.getElem_append_left (by rw [lL N]; exact i.isLt)]
      rfl
    have hxR : ∀ j, u.xR ⟨j.val, hiR j⟩ = yR j := fun j => rfl
    have hVL : ∀ i : Fin w.left.length,
        a.V .left i.val t = -rightImg (fun s => -a.realDriver s) (-yL i) t := fun i => by
      have h := himL ⟨i.val, hiL i⟩
      rw [hxL] at h
      rw [h]
      rfl
    have hVR : ∀ j : Fin w.right.length, a.V .right j.val t = rightImg a.realDriver (yR j) t :=
      fun j => by
        have h := himR ⟨j.val, hiR j⟩
        rw [hxR] at h
        exact h
    have hVLb : ∀ i : Fin w.left.length, pl ≤ a.V .left i.val t ∧ a.V .left i.val t ≤ pl + A :=
      fun i => by
        have h1 := hmarkL (i.cast (lL N).symm)
        have h2 := rightImg_between hcn hcn0 (x := -yL i) (A := A) (t := t)
          (by show 0 ≤ -(v N).xL _; linarith [h1.2]) (by show -(v N).xL _ ≤ A; linarith [h1.1]) htr
        rw [hVL, hpleq]
        exact ⟨by linarith [h2.2], by linarith [h2.1]⟩
    have hVRb : ∀ j : Fin w.right.length, pr - A ≤ a.V .right j.val t ∧ a.V .right j.val t ≤ pr :=
      fun j => by
        have h1 := hmarkR (j.cast (lR N).symm)
        rw [hVR]
        exact rightImg_between hcd hcd0 h1.1 h1.2 htr
    have hVLa : Antitone (fun i : Fin w.left.length => a.V .left i.val t) := fun i j hij => by
      have h : yL j ≤ yL i := hvr.1.1 (show i.cast (lL N).symm ≤ j.cast (lL N).symm from hij)
      show a.V .left j.val t ≤ a.V .left i.val t
      rw [hVL, hVL]
      exact neg_le_neg (rightImg_mono_index hcn htr (neg_le_neg h))
    have hVRm : Monotone (fun j : Fin w.right.length => a.V .right j.val t) := fun i j hij => by
      have h : yR i ≤ yR j := hvr.1.2.2.1 (show i.cast (lR N).symm ≤ j.cast (lR N).symm from hij)
      show a.V .right i.val t ≤ a.V .right j.val t
      rw [hVR, hVR]
      exact rightImg_mono_index hcd htr h
    -- the scaled word
    have hrw : a.reword u t =
        mkW w (fun i => a.V .left i.val t - W) (fun j => a.V .right j.val t - W) (F - W) :=
      reword_lastLeft (hsL N) (hsR N) a t X
    set M : Fin w.left.length → ℝ := fun i => (a.V .left i.val t - W) / X with hMd
    set P : Fin w.right.length → ℝ := fun j => (a.V .right j.val t - W) / X with hPd
    have hscale : N61_1.wdil (1 / X) (a.reword u t) = mkW w M P ((F - W) / X) := by
      rw [hrw, wdil_mkW]
    set p := (pr - W) / X with hp
    set m := (pl - W) / X with hm'
    have hp1 : lam * b / 3 ≤ p := by
      rw [hp, le_div_iff₀ hX0]
      linarith
    have hp2 : p ≤ 2 * b := by
      rw [hp, div_le_iff₀ hX0]
      linarith
    have hm1 : -(2 * b) ≤ m := by
      rw [hm', le_div_iff₀ hX0]
      linarith
    have hm2 : m ≤ -(lam * b / 3) := by
      rw [hm', div_le_iff₀ hX0]
      linarith
    have hf1 : -1 - 2 * b ≤ (F - W) / X := by
      rw [le_div_iff₀ hX0]
      have h1 := (abs_le.1 hWabs).2
      nlinarith
    have hf2 : (F - W) / X ≤ -1 + 2 * b := by
      rw [div_le_iff₀ hX0]
      have h1 := (abs_le.1 hWabs).1
      nlinarith
    have hMb : ∀ i, M i ∈ Icc m (m + A / X) := fun i => by
      have h := hVLb i
      refine ⟨div_le_div_of_nonneg_right (by linarith) hX0.le, ?_⟩
      rw [hMd, hm', ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hX0.le
    have hPb : ∀ j, P j ∈ Icc (p - A / X) p := fun j => by
      have h := hVRb j
      refine ⟨?_, div_le_div_of_nonneg_right (by linarith) hX0.le⟩
      rw [hPd, hp, div_sub_div_same]
      exact div_le_div_of_nonneg_right (by linarith) hX0.le
    have hMa : Antitone M := fun i j hij =>
      div_le_div_of_nonneg_right (sub_le_sub_right (hVLa hij) _) hX0.le
    have hPm : Monotone P := fun i j hij =>
      div_le_div_of_nonneg_right (sub_le_sub_right (hVRm hij) _) hX0.le
    have hfM : ∀ i, (F - W) / X ≤ M i := fun i => by
      have h := (hMb i).1
      linarith only [h, hm1, hf2, hb1]
    refine ⟨p, m, (F - W) / X, M, P, ⟨⟨hp1, hp2⟩, ⟨hm1, hm2⟩, ⟨hf1, hf2⟩⟩, hMb, hPb, hMa, hPm,
      hfM, ?_⟩
    have hyr : (mkW w M P ((F - W) / X)).ready := by
      refine mkW_ready hMa (fun i => ?_) hPm (fun j => ?_) hfM (by linarith)
      · have h := (hMb i).2
        have h3 := h3A n
        linarith
      · have h := (hPb j).1
        have h3 := h3A n
        linarith
    have huo' : (a.reword u t).ordered := by
      rw [hrw]
      refine (mkW_ready (fun i j hij => sub_le_sub_right (hVLa hij) _) (fun i => ?_)
        (fun i j hij => sub_le_sub_right (hVRm hij) _) (fun j => ?_) (fun i => ?_) ?_).1
      · have h := hVLb i
        have h3 := h3A n
        rw [div_lt_iff₀ hX0] at h3
        nlinarith
      · have h := hVRb j
        have h3 := h3A n
        rw [div_lt_iff₀ hX0] at h3
        nlinarith
      · have h := (hVLb i).1
        nlinarith
      · nlinarith
    have hsc := chordal_near_scale (R := C * Real.sqrt X) (x := pr - W) (y := pl - W) hk0 huo' hX0
      (hscale ▸ hyr.1)
    have hrad : C * Real.sqrt X / X = C / Real.sqrt X := by
      rw [mul_div_assoc, Real.sqrt_div_self, ← div_eq_mul_inv]
    rw [hscale, hrad, ← hp, ← hm'] at hsc
    exact lt_of_lt_of_le (not_le.1 hgt) hsc
  choose p m f M P hbox hMb hPb hMa hPm hfM hbad using hsample
  -- a convergent subsequence
  have hK : IsCompact (Icc (lam * b / 3) (2 * b) ×ˢ
      (Icc (-(2 * b)) (-(lam * b / 3)) ×ˢ Icc (-1 - 2 * b) (-1 + 2 * b))) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨⟨p0, m0, f0⟩, hmem, ψ, hψ, hlim⟩ := hK.tendsto_subseq
    (x := fun n => (p n, m n, f n)) (fun n => ⟨(hbox n).1, (hbox n).2.1, (hbox n).2.2⟩)
  obtain ⟨hp0, hm0, hf0⟩ := hmem
  have hlp : Tendsto (fun n => p (ψ n)) atTop (𝓝 p0) := (continuous_fst.tendsto _).comp hlim
  have hlm : Tendsto (fun n => m (ψ n)) atTop (𝓝 m0) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hlim
  have hlf : Tendsto (fun n => f (ψ n)) atTop (𝓝 f0) :=
    ((continuous_snd.comp continuous_snd).tendsto _).comp hlim
  have hLψ : Tendsto (fun n => L (φ (ψ n))) atTop atTop := hLtop.comp hψ.tendsto_atTop
  have hAz : Tendsto (fun n => A / L (φ (ψ n))) atTop (𝓝 0) := hLψ.const_div_atTop A
  have hp00 : 0 < p0 := lt_of_lt_of_le (by positivity) hp0.1
  have hm00 : m0 < 0 := lt_of_le_of_lt hm0.2 (by linarith)
  have hfm : f0 < m0 := by
    have h1 := hf0.2
    have h2 := hm0.1
    linarith
  have hf00 : f0 < 0 := hfm.trans hm00
  set v0 : Word := mkW w (fun _ => m0) (fun _ => p0) f0 with hv0
  set y : ℕ → Word := fun n => mkW w (M (ψ n)) (P (ψ n)) (f (ψ n)) with hy
  have hv0r : v0.ready := mkW_ready antitone_const (fun _ => hm00) monotone_const
    (fun _ => hp00) (fun _ => hfm.le) hf00
  have hMn : ∀ n i, M n i < 0 := fun n i => by
    have h1 := (hMb n i).2
    have h2 := h3A n
    have h3 := (hbox n).2.1.2
    linarith
  have hPp : ∀ n j, 0 < P n j := fun n j => by
    have h1 := (hPb n j).1
    have h2 := h3A n
    have h3 := (hbox n).1.1
    linarith
  have hfn : ∀ n, f n < 0 := fun n => by
    have h := (hbox n).2.2.2
    linarith
  have hyr : ∀ n, (y n).ready := fun n =>
    mkW_ready (hMa _) (hMn _) (hPm _) (hPp _) (hfM _) (hfn _)
  have hMt : ∀ i, Tendsto (fun n => M (ψ n) i) atTop (𝓝 m0) := fun i => by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlm
      (g := fun n => m (ψ n)) (h := fun n => m (ψ n) + A / L (φ (ψ n)))
      (by simpa using hlm.add hAz) (fun n => (hMb _ i).1) (fun n => (hMb _ i).2)
  have hPt : ∀ j, Tendsto (fun n => P (ψ n) j) atTop (𝓝 p0) := fun j => by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun n => p (ψ n) - A / L (φ (ψ n))) (h := fun n => p (ψ n))
      (by simpa using hlp.sub hAz) hlp (fun n => (hPb _ j).1) (fun n => (hPb _ j).2)
  have hmov : N8_1StageAlign.Moving v0 y := by
    refine ⟨hv0r, hyr, fun n s => mkW_snd _ _ _ _ _ _ _ s, fun n s i => ?_, fun s i => ?_⟩
    · cases s
      · rw [hv0, hy]
        simp only [position_mkW_left]
        split_ifs with h1 h2
        · exact iff_of_false hm00.ne (hMn _ _).ne
        · exact iff_of_false hf00.ne (hfn _).ne
        · exact Iff.rfl
      · rw [hv0, hy]
        simp only [position_mkW_right]
        split_ifs with h1
        · exact iff_of_false hp00.ne' (hPp _ _).ne'
        · exact Iff.rfl
    · cases s
      · rw [hv0, hy]
        simp only [position_mkW_left]
        split_ifs with h1 h2
        · exact hMt _
        · exact hlf
        · exact tendsto_const_nhds
      · rw [hv0, hy]
        simp only [position_mkW_right]
        split_ifs with h1
        · exact hPt _
        · exact tendsto_const_nhds
  -- the only splits are at the two limit points
  have hcumR : crit k < v0.cum .right |p0| := by
    have hc : crit k ≤ -2 := by
      unfold crit
      linarith [hk.2]
    have e : v0.cum .right |p0| = w.total .right := by
      rw [cum_eq_sum]
      show ((List.ofFn (fun j => (p0, w.ρR j))).map
        (fun p : ℝ × ℝ => if |p.1| ≤ |p0| then p.2 else 0)).sum = _
      simp only [List.map_ofFn, Function.comp_def, le_refl, if_true, List.sum_ofFn]
      rfl
    rw [e]
    exact hc.trans_lt (ht .right)
  have hcumL : crit k < v0.cum .left |m0| := by
    have hc : crit k ≤ -2 := by
      unfold crit
      linarith [hk.2]
    have hfa : ¬ |f0| ≤ |m0| := by
      rw [abs_of_neg hf00, abs_of_neg hm00]
      linarith
    have e : v0.cum .left |m0| = w.total .left := by
      rw [cum_eq_sum]
      show ((List.ofFn (fun i => (m0, w.ρL i)) ++ [(f0, -2 - w.total .left)]).map
        (fun p : ℝ × ℝ => if |p.1| ≤ |m0| then p.2 else 0)).sum = _
      simp only [List.map_append, List.map_ofFn, Function.comp_def, le_refl, if_true,
        List.map_cons, List.map_nil, if_neg hfa, List.sum_append, List.sum_ofFn, List.sum_cons,
        List.sum_nil, add_zero]
      rfl
    rw [e]
    exact hc.trans_lt (ht .left)
  have hsiteR : ¬ ∃ z ∈ v0.sites .right, |z| < |p0| := by
    rintro ⟨z, ⟨c, hz⟩, hlt⟩
    change (z, c) ∈ List.ofFn (fun j => (p0, w.ρR j)) at hz
    obtain ⟨j, hj⟩ := List.mem_ofFn.1 hz
    have e : p0 = z := congrArg Prod.fst hj
    rw [← e] at hlt
    exact lt_irrefl _ hlt
  have hsiteL : ¬ ∃ z ∈ v0.sites .left, |z| < |m0| := by
    rintro ⟨z, ⟨c, hz⟩, hlt⟩
    change (z, c) ∈ List.ofFn (fun i => (m0, w.ρL i)) ++ [(f0, -2 - w.total .left)] at hz
    rcases List.mem_append.1 hz with h | h
    · obtain ⟨i, hi⟩ := List.mem_ofFn.1 h
      have e : m0 = z := congrArg Prod.fst hi
      rw [← e] at hlt
      exact lt_irrefl _ hlt
    · have e : z = f0 := congrArg Prod.fst (List.mem_singleton.1 h)
      rw [e, abs_of_neg hf00, abs_of_neg hm00] at hlt
      linarith
  have hnotR : ∀ᵐ c ∂chordal k v0, (p0 : ℂ) ∉ c.finiteTrace :=
    ae_notMem_chordal (s := .right) hk0 hv0r.1
      (show 0 < (1 : ℝ) * p0 by linarith) hsiteR hcumR
  have hnotL : ∀ᵐ c ∂chordal k v0, (m0 : ℂ) ∉ c.finiteTrace :=
    ae_notMem_chordal (s := .left) hk0 hv0r.1
      (show 0 < (-1 : ℝ) * m0 by linarith) hsiteL hcumL
  have hsplit : N8_1StageAlign.AllowedSplits k v0 y := by
    intro x hx
    obtain ⟨hx0, s, i, j, hi, hj, n, hne⟩ := hx
    have hx' : x = p0 ∨ x = m0 := by
      cases s
      · rw [hv0, position_mkW_left] at hi hj
        rw [hy] at hne
        simp only [position_mkW_left] at hne
        split_ifs at hi with h1 h2
        · exact Or.inr hi.symm
        · split_ifs at hj with h3 h4
          · exact absurd (hi.trans hj.symm) hfm.ne
          · subst h2
            subst h4
            exact absurd rfl hne
          · exact absurd hj.symm hx0
        · exact absurd hi.symm hx0
      · rw [hv0, position_mkW_right] at hi
        split_ifs at hi with h1
        · exact Or.inl hi.symm
        · exact absurd hi.symm hx0
    show ∀ᵐ c ∂chordal k v0, (x : ℂ) ∉ c.finiteTrace
    rcases hx' with rfl | rfl
    · exact hnotR
    · exact hnotL
  obtain ⟨J, εs, hJ, hεs, hH⟩ := N8_1StageAlign.n8_1_clause1_exact hk hmov hsplit
  haveI := StageLaw.isProbabilityMeasure_stageLaw hk0 hv0r.1
  have hfin : IsFiniteMeasure (chordal k v0) := by
    unfold chordal
    infer_instance
  -- the limit walk comes near the limit points
  have hnear : ∀ j : ℕ, ε ≤ chordal k v0 (nearSet (1 / ((j : ℝ) + 1)) p0 m0) := by
    intro j
    set δ : ℝ := 1 / ((j : ℝ) + 1) with hδ
    have hδ0 : 0 < δ := by positivity
    have hrad : Tendsto (fun n => C / Real.sqrt (L (φ (ψ n)))) atTop (𝓝 0) :=
      (Real.tendsto_sqrt_atTop.comp hLψ).const_div_atTop C
    have h1 : ∀ᶠ n in atTop, C / Real.sqrt (L (φ (ψ n))) ≤ δ / 4 :=
      hrad.eventually_le_const (by positivity)
    have hnorm : ∀ {g : ℕ → ℝ} {g0 : ℝ}, Tendsto g atTop (𝓝 g0) →
        ∀ᶠ n in atTop, |g n - g0| ≤ δ / 8 := fun {g g0} hg => by
      have h := (tendsto_iff_norm_sub_tendsto_zero.1 hg).eventually_le_const
        (show (0 : ℝ) < δ / 8 by positivity)
      simpa [Real.norm_eq_abs] using h
    have h4 : ∀ᶠ n in atTop, εs n ≤ 1 / 2 := hεs.eventually_le_const (by norm_num)
    have h5 : ∀ᶠ n in atTop, εs n ≤ δ / (8 * (|p0| + |m0| + 1)) :=
      hεs.eventually_le_const (by positivity)
    set bad : ℕ → Set (Stage × Stage) := fun n => {x | ¬ (N8_1StageAlign.AlignAt v0 (y n) (εs n)
      x.1 x.2 ∧ x ∈ {x | N8_1StageAlign.AlignAt v0 (y n) (εs n) x.1 x.2})} with hbadd
    have hstep : ∀ᶠ n in atTop, ε ≤ J n {x | ¬ N8_1StageAlign.AlignAt v0 (y n) (εs n) x.1 x.2} +
        chordal k v0 (nearSet δ p0 m0) := by
      filter_upwards [h1, hnorm hlp, hnorm hlm, h4, h5] with n e1 e2 e3 e4 e5
      have hyo : (y n).ordered := (hyr n).1
      have hμ : ε < chordal k (y n)
          (nearSet (C / Real.sqrt (L (φ (ψ n)))) (p (ψ n)) (m (ψ n))) := hbad (ψ n)
      set S := nearSet (C / Real.sqrt (L (φ (ψ n)))) (p (ψ n)) (m (ψ n)) with hS
      have hSm : MeasurableSet S := measurableSet_nearSet _ _ _
      have hTm : MeasurableSet (nearSet δ p0 m0) := measurableSet_nearSet _ _ _
      have hcp := hJ n
      have hpy := PathMeasurable.aemeasurable_path hk0 hyo
      have hp0m := PathMeasurable.aemeasurable_path hk0 hv0r.1
      have e6 : chordal k (y n) S = J n (Prod.snd ⁻¹' (Stage.path ⁻¹' S)) := by
        show (stageLaw k (y n)).map Stage.path S = _
        rw [Measure.map_apply_of_aemeasurable hpy hSm, ← hcp.2]
        refine Measure.map_apply₀ measurable_snd.aemeasurable ?_
        rw [hcp.2]
        exact hpy.nullMeasurableSet_preimage hSm
      have e7 : J n (Prod.fst ⁻¹' (Stage.path ⁻¹' nearSet δ p0 m0)) =
          chordal k v0 (nearSet δ p0 m0) := by
        show _ = (stageLaw k v0).map Stage.path _
        rw [Measure.map_apply_of_aemeasurable hp0m hTm, ← hcp.1]
        refine (Measure.map_apply₀ measurable_fst.aemeasurable ?_).symm
        rw [hcp.1]
        exact hp0m.nullMeasurableSet_preimage hTm
      have hg1 : ∀ᵐ x ∂J n, x.1 ∈ N4_6Gen.Gen := by
        refine ae_of_ae_map (p := fun a : Stage => a ∈ N4_6Gen.Gen) measurable_fst.aemeasurable ?_
        rw [hcp.1]
        exact N8_2Arc.ae_gen_stageLaw hk0 hv0r.1
      have hg2 : ∀ᵐ x ∂J n, x.2 ∈ N4_6Gen.Gen := by
        refine ae_of_ae_map (p := fun a : Stage => a ∈ N4_6Gen.Gen) measurable_snd.aemeasurable ?_
        rw [hcp.2]
        exact N8_2Arc.ae_gen_stageLaw hk0 hyo
      have hincl : (Prod.snd ⁻¹' (Stage.path ⁻¹' S) : Set (Stage × Stage)) ≤ᵐ[J n]
          ({x | ¬ N8_1StageAlign.AlignAt v0 (y n) (εs n) x.1 x.2} ∪
            Prod.fst ⁻¹' (Stage.path ⁻¹' nearSet δ p0 m0) : Set (Stage × Stage)) := by
        filter_upwards [hg1, hg2] with x ha hb'
        intro hmem
        by_cases hal : N8_1StageAlign.AlignAt v0 (y n) (εs n) x.1 x.2
        swap
        · exact Or.inl hal
        refine Or.inr ?_
        obtain ⟨d, hd0, hdε, -, hlife, halign, -⟩ := hal
        change x.2.path ∈ S at hmem
        change x.1.path ∈ nearSet δ p0 m0
        obtain ⟨z, hz, hzn⟩ := hmem
        obtain ⟨s, hs, hsz⟩ := finiteTrace_range (N4_6Gen.generated_of_mem hb') hz
        have hd2 : (d : ℝ≥0) ^ 2 ≠ 0 := pow_ne_zero 2 hd0.ne'
        set τ : ℝ≥0 := s / d ^ 2 with hτ
        have hτs : d ^ 2 * τ = s := mul_div_cancel₀ s hd2
        have hτl : (τ : ℝ≥0∞) ≤ x.1.life := by
          have h : (s : ℝ≥0∞) ≤ (d : ℝ≥0∞) ^ 2 * x.1.life := hlife ▸ hs
          rw [← hτs] at h
          push_cast at h
          exact (ENNReal.mul_le_mul_iff_right
            (pow_ne_zero 2 (ENNReal.coe_ne_zero.2 hd0.ne'))
            (ENNReal.pow_ne_top ENNReal.coe_ne_top)).1 h
        have hη := (halign τ hτl).1
        rw [hτs, hsz] at hη
        have hwmem := IGBlueprint.Lib.N4_5Q.mem_finiteTrace (N4_6Gen.generated_of_mem ha) τ
        refine ⟨_, hwmem, ?_⟩
        set ζ := x.1.η τ with hζ
        have hdr : (1 : ℝ) / 2 ≤ d := by
          have h := (abs_le.1 hdε).1
          linarith
        have hd1 : |1 - (d : ℝ)| ≤ εs n := by
          rw [abs_sub_comm]
          exact hdε
        have key : ∀ q0 qn : ℝ, |qn - q0| ≤ δ / 8 → |q0| ≤ |p0| + |m0| + 1 →
            ‖z - (qn : ℂ)‖ ≤ C / Real.sqrt (L (φ (ψ n))) → ‖ζ - (q0 : ℂ)‖ ≤ δ := by
          intro q0 qn hq hq0 hzq
          have hmul : (d : ℝ) * ‖ζ - (q0 : ℂ)‖ ≤ δ / 2 := by
            have e : ((d : ℝ) : ℂ) * (ζ - (q0 : ℂ)) =
                (z - (qn : ℂ)) + ((((qn - q0) + (1 - (d : ℝ)) * q0 : ℝ)) : ℂ) := by
              have hzd : z = ((d : ℝ) : ℂ) * ζ := hη
              rw [hzd]
              push_cast
              ring
            have h := congrArg norm e
            rw [norm_mul, Complex.norm_of_nonneg d.coe_nonneg] at h
            rw [h]
            refine (norm_add_le _ _).trans ?_
            rw [Complex.norm_real, Real.norm_eq_abs]
            have h6 : |(1 - (d : ℝ)) * q0| ≤ δ / 8 := by
              rw [abs_mul]
              have h7 : |1 - (d : ℝ)| * |q0| ≤
                  δ / (8 * (|p0| + |m0| + 1)) * (|p0| + |m0| + 1) :=
                mul_le_mul (hd1.trans e5) hq0 (abs_nonneg _) (by positivity)
              have h8 : δ / (8 * (|p0| + |m0| + 1)) * (|p0| + |m0| + 1) = δ / 8 := by
                have : (|p0| + |m0| + 1) ≠ 0 := by positivity
                field_simp
              linarith
            have h9 := abs_add_le (qn - q0) ((1 - (d : ℝ)) * q0)
            linarith
          have h10 : (1 : ℝ) / 2 * ‖ζ - (q0 : ℂ)‖ ≤ (d : ℝ) * ‖ζ - (q0 : ℂ)‖ :=
            mul_le_mul_of_nonneg_right hdr (norm_nonneg _)
          linarith
        rcases hzn with h | h
        · exact Or.inl (key p0 _ e2 (by linarith [abs_nonneg m0]) h)
        · exact Or.inr (key m0 _ e3 (by linarith [abs_nonneg p0]) h)
      calc ε ≤ J n (Prod.snd ⁻¹' (Stage.path ⁻¹' S)) := by
              rw [← e6]; exact hμ.le
        _ ≤ J n ({x | ¬ N8_1StageAlign.AlignAt v0 (y n) (εs n) x.1 x.2} ∪
              Prod.fst ⁻¹' (Stage.path ⁻¹' nearSet δ p0 m0)) := measure_mono_ae hincl
        _ ≤ J n {x | ¬ N8_1StageAlign.AlignAt v0 (y n) (εs n) x.1 x.2} +
              J n (Prod.fst ⁻¹' (Stage.path ⁻¹' nearSet δ p0 m0)) := measure_union_le _ _
        _ = _ := by rw [e7]
    have hzero : Tendsto (fun n => J n {x | ¬ N8_1StageAlign.AlignAt v0 (y n) (εs n) x.1 x.2})
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hH
        (fun n => zero_le) (fun n => measure_mono fun x hx h => hx h.1)
    have hsum := hzero.add (tendsto_const_nhds (x := chordal k v0 (nearSet δ p0 m0)) (f := atTop))
    rw [zero_add] at hsum
    exact ge_of_tendsto hsum hstep
  have hanti : Antitone (fun j : ℕ => nearSet (1 / ((j : ℝ) + 1)) p0 m0) := by
    intro i j hij γ ⟨z, hz, h⟩
    have hle : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (i : ℝ) ≤ j := Nat.cast_le.2 hij
      linarith
    exact ⟨z, hz, h.imp (fun h => h.trans hle) (fun h => h.trans hle)⟩
  have htend := tendsto_measure_iInter_atTop (μ := chordal k v0)
    (fun j : ℕ => (measurableSet_nearSet (1 / ((j : ℝ) + 1)) p0 m0).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  have hle : ε ≤ chordal k v0 (⋂ j : ℕ, nearSet (1 / ((j : ℝ) + 1)) p0 m0) :=
    ge_of_tendsto' htend hnear
  have hnull : chordal k v0 (⋂ j : ℕ, nearSet (1 / ((j : ℝ) + 1)) p0 m0) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hnotR, hnotL] with c h1 h2 hc
    have hcl : IsClosed c.finiteTrace := N14_1.isClosed_finiteTrace c
    obtain ⟨r1, hr1, hb1'⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl _ h1
    obtain ⟨r2, hr2, hb2'⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl _ h2
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (lt_min hr1 hr2)
    obtain ⟨z, hz, h⟩ := mem_iInter.1 hc j
    rcases h with h | h
    · refine hb1' (mem_ball.2 ?_) hz
      rw [dist_eq_norm]
      exact h.trans_lt (hj.trans_le (min_le_left _ _))
    · refine hb2' (mem_ball.2 ?_) hz
      rw [dist_eq_norm]
      exact h.trans_lt (hj.trans_le (min_le_right _ _))
  rw [hnull] at hle
  exact absurd hε (not_lt.2 hle)

end IGBlueprint.Lib.N8_3
