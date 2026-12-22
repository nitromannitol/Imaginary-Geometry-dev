import IGBlueprint.Lib.N25_1FinRays
import IGBlueprint.Lib.N25_1FinWin
import IGBlueprint.Lib.N30_2Cpl

/-!
# Node 25.1: observed paths and exits of windows

For a consistent sequence `g` of stopped rays and the ray `R = Ray.stop V W g` stopped at the exit
of a window `W`: the cut `g m` at a time before the exit is read from `R` (`absolute_eq`); a front
lies in `O` if and only if it ends before the exit of some window of `Wins O z` (`front_sub_iff`);
the whole path lies in `O` if and only if every level is reached inside some window
(`range_sub_iff`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real ENNReal

namespace IGBlueprint.Lib.N25_1Fin

open N22_1Fin N30_2Cpl

theorem isCompact_trace' {e : PlaneRay} (hc : Continuous e.η) (hb : Tendsto e.η atBot (𝓝 0))
    (s : ℝ) : IsCompact (e.trace s) := by
  have h1 : IsCompact (pt '' e.trace s) := by
    show IsCompact (pt '' insert 0 (e.η '' Iic s))
    rw [← prefix_image e s]
    refine isCompact_Icc.image_of_continuousOn ?_
    exact prefix_continuousOn (w := (e.absolute s).η) (hc.comp (continuous_const.min continuous_id))
      (hb.congr' ((eventually_le_atBot s).mono fun u hu => by
        show e.η u = e.η (min s u); rw [min_eq_right hu])) s
  exact (OnePoint.isOpenEmbedding_coe.isInducing.isCompact_iff).2 h1

theorem finiteTrace_prefix {e : PlaneRay} {s : ℝ} (hf : e.absolute s = e) (hc : Continuous e.η)
    (hb : Tendsto e.η atBot (𝓝 0)) (z : ℂ) :
    ((e.prefixTo s).map (translate z)).finiteTrace = (· + z) '' e.trace s := by
  unfold Curve.finiteTrace
  rw [N30_2Trace.trace_map _ (N30_2Trace.continuous_translate z)]
  unfold PlaneRay.prefixTo
  rw [N30_2Trace.trace_ofFun (prefix_continuousOn hc hb s)]
  have h1 := prefix_image e s
  rw [hf] at h1
  rw [h1, image_image]
  ext y
  simp only [mem_preimage, mem_image]
  constructor
  · rintro ⟨u, hu, he⟩
    exact ⟨u, hu, OnePoint.coe_injective he⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, hu, rfl⟩

variable {p : Seed} {V W W' : Window} {g : Ray}

namespace Rg

/-- A common level. -/
theorem level (h : Rg p V g) (h0 : (0 : ℂ) ∈ points W) (hW : insideCompactly W V) (m : ℕ) :
    ∃ n, m ≤ n ∧ points W ⊆ points (exhauster V n) ∧ Ray.stop V W g = (g n).exitRay W ∧
      (Ray.stop V W g).exitTime W = (g n).exitTime W := by
  obtain ⟨n, hn⟩ := exists_level h.ex hW
  have hn' : points W ⊆ points (exhauster V (max m n)) :=
    (subset_closure.trans hn).trans (exhausts_mono h.ex (le_max_right m n))
  have e := h.stop_eq h0 hW hn'
  exact ⟨max m n, le_max_left _ _, hn', e, by rw [e]; exact (h.adm _).exitTime_restrict h0 hn'⟩

theorem level_absolute (h : Rg p V g) {m n : ℕ} (hmn : m ≤ n) {t : ℝ}
    (ht : t ≤ Ray.endTime V g m) : (g m).absolute t = (g n).absolute t := by
  have h1 := consistent_read h.ex h.cons h.adm hmn
  have h2 := (h.adm n).exitTime_restrict (h.ex.1 m).1.1 (exhausts_mono h.ex hmn)
  rw [h1] at h2
  have h3 : t ≤ (g n).exitTime (exhauster V m) := by rw [← h2]; exact ht
  rw [← h1]
  exact absolute_absolute (g n) h3

theorem stop_absolute (h0 : (0 : ℂ) ∈ points W) (hW : insideCompactly W V) (h : Rg p V g)
    {t : ℝ} (ht : t ≤ (Ray.stop V W g).exitTime W) {n : ℕ}
    (hn : points W ⊆ points (exhauster V n)) :
    (Ray.stop V W g).absolute t = (g n).absolute t := by
  have e := h.stop_eq h0 hW hn
  rw [e] at ht ⊢
  rw [(h.adm n).exitTime_restrict h0 hn] at ht
  exact absolute_absolute (g n) ht

/-- Times before the exit of an inner window are live. -/
theorem live_of_le (h : Rg p V g) (h0 : (0 : ℂ) ∈ points W) (hW : insideCompactly W V) {t : ℝ}
    (ht : t ≤ (Ray.stop V W g).exitTime W) : Ray.live V g t := by
  obtain ⟨n, -, hn, -, e⟩ := h.level h0 hW 0
  exact ⟨n, ht.trans (e.trans_le ((h.adm n).le_exit h0 hn))⟩

theorem lt_exit (h : Rg p V g) (h0 : (0 : ℂ) ∈ points W) (hW' : insideCompactly W' V)
    (hWW : closure (points W) ⊆ points W') :
    (Ray.stop V W g).exitTime W < (Ray.stop V W' g).exitTime W' := by
  have h0' := hWW (subset_closure h0)
  have hW : insideCompactly W V := ⟨hW'.1.of_isClosed_subset isClosed_closure
    (hWW.trans subset_closure), (hWW.trans subset_closure).trans hW'.2⟩
  obtain ⟨n, -, hn, e, eT⟩ := h.level h0' hW' 0
  have hn' : points W ⊆ points (exhauster V n) := (subset_closure.trans hWW).trans hn
  have e1 : (Ray.stop V W g).exitTime W = (g n).exitTime W := by
    rw [h.stop_eq h0 hW hn']; exact (h.adm n).exitTime_restrict h0 hn'
  rw [e1, eT]
  have hl' := (h.adm n).leaves_sub h0' hn
  refine lt_of_le_of_ne (exitTime_le h0 (h.adm n).tendsto fun hh => hl'.1 (hWW (subset_closure hh)))
    fun he => hl'.1 ?_
  rw [← he]
  have h2 := (h.adm_stop h0 hW).trace_subset h0 le_rfl
  have h3 : (g n).trace ((g n).exitTime W) = ((g n).exitRay W).trace ((g n).exitTime W) :=
    (SamePast.absolute (g n) ((g n).exitTime W)).trace le_rfl
  rw [e1, h.stop_eq h0 hW hn', ← h3] at h2
  exact hWW (h2 (mem_insert_of_mem _ ⟨_, self_mem_Iic, rfl⟩))

/-- The level `m` is read from the stopped ray, if it is reached. -/
theorem level_of_leaves (h : Rg p V g) (h0 : (0 : ℂ) ∈ points W) (hW : insideCompactly W V) {m : ℕ}
    (hl : Leaves (exhauster V m) (Ray.stop V W g)) :
    (Ray.stop V W g).exitRay (exhauster V m) = g m ∧
      Ray.endTime V g m ≤ (Ray.stop V W g).exitTime W := by
  obtain ⟨n, hmn, hn, e, eT⟩ := h.level h0 hW m
  have hsp : SamePast (Ray.stop V W g) (g n) ((g n).exitTime W) := by
    rw [e]; exact (SamePast.absolute (g n) _).symm
  have ha : (Ray.stop V W g).exitTime (exhauster V m) ≤ (g n).exitTime W := by
    by_contra hlt
    rw [not_le] at hlt
    refine hl.1 ?_
    have h1 := hl.2 _ hlt
    rw [e] at h1 ⊢
    have h2 : ∀ u, (g n).exitTime W ≤ u → ((g n).exitRay W).η u = (g n).η ((g n).exitTime W) :=
      fun u hu => by show (g n).η (min _ u) = _; rw [min_eq_left hu]
    rw [h2 _ le_rfl] at h1
    rw [e] at hlt
    rw [h2 _ hlt.le]; exact h1
  have h1 := exitTime_congr hsp hl ha
  have h2 := consistent_read h.ex h.cons h.adm hmn
  have h3 := (h.adm n).exitTime_restrict (h.ex.1 m).1.1 (exhausts_mono h.ex hmn)
  rw [h2] at h3
  constructor
  · rw [← h2]
    show (Ray.stop V W g).absolute _ = (g n).absolute _
    rw [h1]; exact hsp.absolute_eq ha
  · rw [eT]; show (g m).exitTime _ ≤ _; rw [h3, h1]; exact ha

/-- The level `m`, as far as it is known from the stopped ray. -/
def lev (V : Window) (R : PlaneRay) (m : ℕ) : PlaneRay :=
  open scoped Classical in if Leaves (exhauster V m) R then R.exitRay (exhauster V m) else R

theorem absolute_eq (h : Rg p V g) (h0 : (0 : ℂ) ∈ points W) (hW : insideCompactly W V) {t : ℝ}
    (ht : t ≤ (Ray.stop V W g).exitTime W) (m : ℕ) :
    (g m).absolute t = (lev V (Ray.stop V W g) m).absolute t := by
  unfold lev
  split_ifs with hl
  · rw [(h.level_of_leaves h0 hW hl).1]
  · obtain ⟨n, hmn, hn, e, eT⟩ := h.level h0 hW m
    rw [h.stop_absolute h0 hW ht hn]
    have h2 := (h.adm n).leaves_sub (h.ex.1 m).1.1 (exhausts_mono h.ex hmn)
    refine h.level_absolute hmn (ht.trans (eT.trans_le ?_))
    have h3 := (h.adm n).exitTime_restrict (h.ex.1 m).1.1 (exhausts_mono h.ex hmn)
    rw [consistent_read h.ex h.cons h.adm hmn] at h3
    show _ ≤ (g m).exitTime _
    rw [h3]
    by_contra hlt
    rw [not_le] at hlt
    refine hl (leaves_congr ?_ h2 hlt.le)
    rw [e]; exact SamePast.absolute _ _

theorem leaves_of_lt (h : Rg p V g) (h0 : (0 : ℂ) ∈ points W) (hW : insideCompactly W V) {m : ℕ}
    (hlt : Ray.endTime V g m < (Ray.stop V W g).exitTime W) :
    Leaves (exhauster V m) (Ray.stop V W g) := by
  by_contra hl
  obtain ⟨n, hmn, hn, e, eT⟩ := h.level h0 hW m
  have h2 := (h.adm n).leaves_sub (h.ex.1 m).1.1 (exhausts_mono h.ex hmn)
  have h3 := (h.adm n).exitTime_restrict (h.ex.1 m).1.1 (exhausts_mono h.ex hmn)
  rw [consistent_read h.ex h.cons h.adm hmn] at h3
  refine hl (leaves_congr (a := g n) ?_ h2 (T := (g n).exitTime W) ?_)
  · rw [e]; exact SamePast.absolute _ _
  · rw [← h3, ← eT]; exact hlt.le

/-- Before the exit the path stays in the closed window. -/
theorem trace_sub (h : Rg p V g) (h0 : (0 : ℂ) ∈ points W) (hW : insideCompactly W V) {s : ℝ}
    {c : ℕ} (hs : s ≤ Ray.endTime V g c) (ht : s ≤ (Ray.stop V W g).exitTime W) :
    (g c).trace s ⊆ closure (points W) := by
  obtain ⟨n, hcn, hn, -, -⟩ := h.level h0 hW c
  have h1 := (h.adm_stop h0 hW).trace_subset h0 ht
  rw [(SamePast.absolute (Ray.stop V W g) s).trace le_rfl, h.stop_absolute h0 hW ht hn,
    ← h.level_absolute hcn hs, ← (SamePast.absolute (g c) s).trace le_rfl] at h1
  exact h1

theorem lt_of_trace_sub (h : Rg p V g) (h0 : (0 : ℂ) ∈ points W) (hW : insideCompactly W V) {s : ℝ}
    {c : ℕ} (hs : s ≤ Ray.endTime V g c) (ht : (g c).trace s ⊆ points W) :
    s < (Ray.stop V W g).exitTime W := by
  by_contra hlt
  rw [not_lt] at hlt
  obtain ⟨n, hcn, hn, -, eT⟩ := h.level h0 hW c
  rw [(SamePast.absolute (g c) s).trace le_rfl, h.level_absolute hcn hs,
    ← (SamePast.absolute (g n) s).trace le_rfl] at ht
  refine ((h.adm n).leaves_sub h0 hn).1 (ht (mem_insert_of_mem _ ⟨_, ?_, rfl⟩))
  rw [← eT]; exact hlt

theorem clock_le {s : ℝ} (hs : Ray.live V g s) : s ≤ Ray.endTime V g (clockLevel V g s) :=
  Nat.sInf_mem (s := {n | s ≤ Ray.endTime V g n}) hs

variable {O : Window} {z : ℂ} {Wk : ℕ → Window}

theorem trace_sub_iff (h : Rg p V g) (hW : Wins O z Wk) (hV : ∀ k, insideCompactly (Wk k) V)
    {s : ℝ} {c : ℕ} (hs : s ≤ Ray.endTime V g c) :
    (· + z) '' (g c).trace s ⊆ points O ↔ ∃ k, s < (Ray.stop V (Wk k) g).exitTime (Wk k) := by
  constructor
  · intro hsub
    have hc := (h.adm c).continuous_η
    have hb := (h.adm c).tendsto
    obtain ⟨k, hk⟩ := hW.cover ((g c).trace s) (isCompact_trace' hc hb s)
      (trace_isConnected hb hc.continuousOn) (mem_insert _ _) fun w hw => hsub ⟨w, hw, rfl⟩
    exact ⟨k, h.lt_of_trace_sub (hW.zero k) (hV k) hs hk⟩
  · rintro ⟨k, hk⟩ _ ⟨w, hw, rfl⟩
    exact hW.sub k w (h.trace_sub (hW.zero k) (hV k) hs hk.le hw)

end Rg

variable {U O : Window} {z : ℂ} {Wk : ℕ → Window}

theorem Rg.front_sub_iff (h : Rg p (around U z) g) (hW : Wins O z Wk)
    (hV : ∀ k, insideCompactly (Wk k) (around U z)) {s : ℝ} (hs : Ray.live (around U z) g s) :
    (Ray.front U z g s).finiteTrace ⊆ points O ↔
      ∃ k, s < (Ray.stop (around U z) (Wk k) g).exitTime (Wk k) := by
  rw [front_finiteTrace (h.adm _).continuous_η (h.adm _).tendsto]
  exact h.trace_sub_iff hW hV (Rg.clock_le hs)

theorem Rg.geometry_trace (h : Rg p (around U z) g) (m : ℕ) :
    (Ray.geometry U z g m).finiteTrace =
      (· + z) '' (g m).trace (Ray.endTime (around U z) g m) :=
  finiteTrace_prefix (h.cons m).1.2.2 (h.adm _).continuous_η (h.adm _).tendsto z

theorem Rg.range_sub_iff (h : Rg p (around U z) g) (hW : Wins O z Wk)
    (hV : ∀ k, insideCompactly (Wk k) (around U z)) :
    Ray.rangeAt U z g ⊆ points O ↔
      ∀ m, ∃ k, Leaves (exhauster (around U z) m) (Ray.stop (around U z) (Wk k) g) := by
  unfold Ray.rangeAt
  rw [iUnion_subset_iff]
  refine forall_congr' fun m => ?_
  rw [h.geometry_trace, h.trace_sub_iff hW hV le_rfl]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, h.leaves_of_lt (hW.zero k) (hV k) hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, (h.level_of_leaves (hW.zero k) (hV k) hk).2.trans_lt
      (h.lt_exit (hW.zero k) (hV (k + 1)) (hW.succ k))⟩

end IGBlueprint.Lib.N25_1Fin
