import IGBlueprint.Lib.N78_MxhTxt
import IGBlueprint.Lib.N78_MxtGeo

/-!
# Node 78.1, `ChamberStep`: the head of the chord in the lens of the tip

`hed`: if the tip of the stub is in the lens `n`, it is the point of the line of the moving path at a time `y` in the span of the lens; `headT` and `restT` are
the parts of the chord up to and from this time, and `headT` is a segment of the stage of the chord.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Mxh
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Muf
open IGBlueprint.Lib.N29_5Fin (lineArc lt)
open IGBlueprint.Lib.N77_5Second (Span)
open IGBlueprint.Lib.N77_5FinFst.Len (ex ChT inv exists_clk exists_cht)
open IGBlueprint.Lib.N78_Mxt (lf Lf)
open IGBlueprint.Lib.StrongMarkov (GoodSt wordM segChart segWord cl)

attribute [-instance] IGBlueprint.curveTopology

local notation "J" => unitInterval

/-- The path of a stage at the capacity time `t`. -/
theorem run_cl {a : Stage} (ha : a ∈ GoodSt) (t : ℝ≥0) : a.path.run (cl a t) = pt (a.η t) := by
  have h1 := StrongMarkov.segment_eq_part ha.1 ha.2.1 t
  have h2 := N60_4Fin.part_finish a.path 0 (cl a t)
  rw [← h1] at h2
  rw [← h2]
  have hη : Continuous a.η := N2_5.continuous_eta_of_generated ha.1
  obtain ⟨κ, hκ⟩ := N62_7Fin.exists_clocked (F := fun u : ℝ => pt (a.η ((t : ℝ) * u).toNNReal))
    ((OnePoint.continuous_coe.comp (hη.comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)))).continuousOn)
  have h1 := hκ.run 1 ⟨zero_le_one, le_rfl⟩
  rw [hκ.one] at h1
  exact h1.trans (by simp)

/-- Every finite point of the path is reached at a capacity time. -/
theorem time_cl {a : Stage} (ha : a ∈ GoodSt) (hs : a.path.Simple) {θ : ℝ} (hθ : θ ∈ J) (h1 : a.path.run θ ≠ pole) : ∃ t : ℝ≥0, cl a t = θ := by
  have hc : ContinuousOn a.fromTime J := N4_3Start.fromTime_continuousOn ha.1
  have h2 : a.path.run θ ∈ a.path.trace := ⟨θ, hθ, rfl⟩
  have h3 := h2
  unfold Stage.path at h2
  rw [N5_2.trace_ofFun hc] at h2
  obtain ⟨u, hu, e⟩ := h2
  have hu1 : u < 1 := lt_of_le_of_ne hu.2 fun h => h1 (by
    show (Curve.ofFun a.fromTime).run θ = _
    rw [← e, h]; exact N4_5I.fromTime_one ha.2.1)
  refine ⟨(u / (1 - u)).toNNReal, hs (StrongMarkov.cl_mem a _) hθ ?_⟩
  rw [run_cl ha]
  show _ = (Curve.ofFun a.fromTime).run θ
  rw [← e]
  unfold Stage.fromTime
  rw [ite_eq_left hu1]

/-- **The head and the rest of the chord in the lens of the tip.** -/
theorem hed {p : PairParameters} {s : ℝ} {x : DirectedPair} (hg : Gd p s true x) {n : ℕ} (hn : n ∈ lensIdx x.2) (hT : TipIn x.2 n (orderedPrefix x.1 s)) :
    ∃ (y s' t' : ℝ) (χ : ℝ → ℝ) (a : Stage) (t : ℝ≥0), Span (lensAt x.2 n) (lf x.2 x.1) s' t' ∧ ChT (lensPart x.2 (lensAt x.2 n) x.1) (lensAt x.2 n) (lf x.2 x.1) s' t' χ ∧
      y ∈ Ioo s' t' ∧ y ∈ Ioo (0 : ℝ) 1 ∧ (orderedPrefix x.1 s).finish = ex (lf x.2 x.1) y ∧ (lf x.2 x.1).pos (lt y) ∈ points (lensAt x.2 n).dom ∧
      headT x.2 n (orderedPrefix x.1 s) x.1 = (lensPart x.2 (lensAt x.2 n) x.1).part 0 (χ y) ∧
      restT x.2 n (orderedPrefix x.1 s) x.1 = (lensPart x.2 (lensAt x.2 n) x.1).part (χ y) 1 ∧ χ y ∈ Ioo (0 : ℝ) 1 ∧
      a ∈ GoodSt ∧ a ∈ wordM p.swap.word ∧ (∀ t : ℝ≥0, (a.reword p.swap.word t).ready) ∧ a.path = lensPart x.2 (lensAt x.2 n) x.1 ∧ 0 < t ∧ cl a t = χ y ∧
      headT x.2 n (orderedPrefix x.1 s) x.1 = a.segment t := by
  have ho : N78_Mxt.Ov x.2 x.1 := hg.moves.lifts
  have hF : N78_Mxt.Full x.2 := hg.whole
  set i : lensIdx x.2 := ⟨n, hn⟩ with hi
  obtain ⟨s', t', S⟩ := N78_Mxt.span ho i
  obtain ⟨χ, hχ⟩ := exists_cht (N78_Mxt.fam ho hF) (N78_Mxt.lift ho) S
  have hχ : ChT (lensPart x.2 (lensAt x.2 n) x.1) (lensAt x.2 n) (lf x.2 x.1) s' t' χ := hχ
  obtain ⟨φ, ψ, C⟩ := exists_clk ho.2.1
  obtain ⟨hgm, -⟩ := N78_OlfFin.clock_of (N77_2Fin.cuts_of_ordered hg.lifts).1 hg.lifts.1
  obtain ⟨σ₀, hσ, eσ⟩ := N77_5RayMeas.prefix_nonempty hgm s
  have hfin : (orderedPrefix x.1 s).finish = x.1.run σ₀ := by
    show ((coordinateRay x.1).prefixTo s).finish = _
    rw [← eσ]; exact N60_4Fin.part_finish _ _ _
  set y := ψ (σ₀) with hy
  have hyJ : y ∈ J := C.mψ hσ
  have ey : (orderedPrefix x.1 s).finish = ex (lf x.2 x.1) y := by rw [hfin, ← C.run y hyJ, C.φψ _ hσ]
  obtain ⟨y0, yd⟩ := N78_Mxt.tip_dom ho (i := i) hyJ (by rw [← ey]; exact hT)
  obtain ⟨t1, t2, -⟩ := N78_Mxt.tip_eq ho (i := i) y0 yd ey
  have t1 : tipAt x.2 n (orderedPrefix x.1 s) = inv (lensAt x.2 n) (pt (lineArc (lf x.2 x.1).pos y)) := t1
  have t2 : tipAt x.2 n (orderedPrefix x.1 s) ∈ half := t2
  have hyc : y ∈ Icc s' t' := N77_5Second.mem_span (N78_Mxt.trip ho).hb S (N78_Mxt.crs ho i) hyJ (by
    rw [N77_5Second.arc_mid y0]; exact subset_closure (mem_image_of_mem _ yd))
  have er := (hχ.run y hyc).trans t1.symm
  have hyo : y ∈ Ioo s' t' := by
    have hZ : (lensPart x.2 (lensAt x.2 n) x.1).start = pt 0 := (hg.chord n hn).sees.2.1
    obtain ⟨a, ha, -, -, ea⟩ := (hg.chord n hn).stage
    change a.path = lensPart x.2 (lensAt x.2 n) x.1 at ea
    have hZ1 : (lensPart x.2 (lensAt x.2 n) x.1).finish = pole := by rw [← ea]; exact StrongMarkov.path_finish' ha.1 ha.2.1
    refine ⟨lt_of_le_of_ne hyc.1 fun h => ?_, lt_of_le_of_ne hyc.2 fun h => ?_⟩
    · rw [← h, hχ.lo] at er
      rw [← er, show Curve.run _ 0 = pt 0 from hZ] at t2
      obtain ⟨z, hz, e⟩ := t2
      have := OnePoint.coe_injective e
      rw [this] at hz; exact lt_irrefl (0:ℝ) hz
    · rw [h, hχ.hi] at er
      rw [← er, show Curve.run _ 1 = pole from hZ1] at t2
      obtain ⟨z, hz, e⟩ := t2
      exact OnePoint.coe_ne_infty _ e
  have hχy : χ y ∈ Ioo (0:ℝ) 1 := ⟨hχ.lo ▸ hχ.mono ⟨le_rfl, S.lt.le⟩ hyc hyo.1, hχ.hi ▸ hχ.mono hyc ⟨S.lt.le, le_rfl⟩ hyo.2⟩
  have hχy' := Ioo_subset_Icc_self hχy
  have hh : headT x.2 n (orderedPrefix x.1 s) x.1 = (lensPart x.2 (lensAt x.2 n) x.1).part 0 (χ y) := by
    unfold headT Curve.through
    rw [← er, N29_5Fin.firstTime_run hχ.simple hχy']
  obtain ⟨a, ha, hm, hr, ea⟩ := (hg.chord n hn).stage
  change a.path = lensPart x.2 (lensAt x.2 n) x.1 at ea
  have hL : 0 < N1_1.Lc (lensPart x.2 (lensAt x.2 n) x.1) := N1_1.Lc_pos_of_ne (fun h => zero_ne_one (hχ.simple ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h))
  have hp : a.path.run (χ y) ≠ pole := by
    rw [ea, er]; rintro h; rw [h] at t2
    obtain ⟨z, hz, e⟩ := t2
    exact OnePoint.coe_ne_infty _ e
  obtain ⟨t, ht⟩ := time_cl ha (by rw [ea]; exact hχ.simple) hχy' hp
  have ht0 : 0 < t := by
    refine pos_iff_ne_zero.2 fun h => hχy.1.ne ?_
    rw [← ht, h]
    refine (hχ.simple (StrongMarkov.cl_mem a 0) ⟨le_rfl, zero_le_one⟩ ?_).symm
    rw [← ea, run_cl ha, ← h]
    have h0 : a.path.run 0 = pt 0 := by rw [ea]; exact (hg.chord n hn).sees.2.1
    rw [h0, h]
    rw [N4_1.eta_zero ha.1]
  refine ⟨y, s', t', χ, a, t, S, hχ, hyo, y0, ey, yd, hh, ?_, hχy, ha, hm, hr, ea, ht0, ht, ?_⟩
  · unfold restT
    rw [hh, N1_1.after_part _ hχy' hL]
  · rw [hh, StrongMarkov.segment_eq_part ha.1 ha.2.1, ea, ht]

end IGBlueprint.Lib.N78_Mxh
