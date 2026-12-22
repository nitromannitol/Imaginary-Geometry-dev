import IGBlueprint.Lib.N22_1FinDefs
import IGBlueprint.Lib.N22_1FinRay
import IGBlueprint.Lib.N22_1FinPath
import IGBlueprint.Lib.N22_1FinCongr

/-!
# Node 22.1: exits of nested windows

`Adm p V e` collects the almost sure conditions of `ExitPrescription` on the ray: it is stopped at
its exit from `V`, admissible up to the exit, and passive there at zero weight. Such a ray has
continuous coordinates (`Adm.good`). For a smaller window `V ⊆ O` the exit from `V` comes earlier,
and the ray stopped there satisfies the conditions for `V` (`Adm.restrict`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint

/-- The ray leaves `V` exactly at its exit time. -/
def Leaves (V : Window) (e : PlaneRay) : Prop :=
  e.η (e.exitTime V) ∉ points V ∧ ∀ s < e.exitTime V, e.η s ∈ points V

theorem bddBelow_exit {e : PlaneRay} {V : Window} (h0 : (0 : ℂ) ∈ points V)
    (he : Tendsto e.η atBot (𝓝 0)) : BddBelow {s | e.η s ∉ points V} := by
  obtain ⟨t, ht⟩ := eventually_atBot.1 (he.eventually (V.isOpen.mem_nhds h0))
  exact ⟨t, fun s hs => le_of_not_gt fun h => hs (ht s h.le)⟩

theorem leaves_of {e : PlaneRay} {V : Window} (h0 : (0 : ℂ) ∈ points V)
    (he : Tendsto e.η atBot (𝓝 0)) (hc : Continuous e.η) (hx : ∃ s, e.η s ∉ points V) :
    Leaves V e := by
  have hcl : IsClosed {s | e.η s ∉ points V} := (V.isOpen.preimage hc).isClosed_compl
  exact ⟨hcl.csInf_mem hx (bddBelow_exit h0 he), fun s hs => by
    by_contra h
    exact absurd (csInf_le (bddBelow_exit h0 he) h) (not_le.2 hs)⟩

theorem exitTime_le {e : PlaneRay} {V : Window} (h0 : (0 : ℂ) ∈ points V)
    (he : Tendsto e.η atBot (𝓝 0)) {s : ℝ} (hs : e.η s ∉ points V) : e.exitTime V ≤ s :=
  csInf_le (bddBelow_exit h0 he) hs

/-- The exit time is read from the past. -/
theorem exitTime_congr {a b : PlaneRay} {V : Window} {T : ℝ} (h : SamePast a b T)
    (hl : Leaves V a) (hT : a.exitTime V ≤ T) : b.exitTime V = a.exitTime V := by
  have h1 : b.η (a.exitTime V) ∉ points V := by rw [← h.η (mem_Iic.2 hT)]; exact hl.1
  have h2 : ∀ s < a.exitTime V, b.η s ∈ points V := fun s hs => by
    rw [← h.η (mem_Iic.2 (hs.le.trans hT))]; exact hl.2 s hs
  have hlb : a.exitTime V ∈ lowerBounds {s | b.η s ∉ points V} := fun s hs =>
    le_of_not_gt fun hh => hs (h2 s hh)
  exact le_antisymm (csInf_le ⟨_, hlb⟩ h1) (le_csInf ⟨_, h1⟩ hlb)

theorem leaves_congr {a b : PlaneRay} {V : Window} {T : ℝ} (h : SamePast a b T)
    (hl : Leaves V a) (hT : a.exitTime V ≤ T) : Leaves V b := by
  unfold Leaves
  rw [exitTime_congr h hl hT]
  exact ⟨by rw [← h.η (mem_Iic.2 hT)]; exact hl.1, fun s hs => by
    rw [← h.η (mem_Iic.2 (hs.le.trans hT))]; exact hl.2 s hs⟩

theorem absolute_absolute (e : PlaneRay) {s t : ℝ} (h : s ≤ t) :
    (e.absolute t).absolute s = e.absolute s := by
  unfold PlaneRay.absolute
  have : ∀ u, min t (min s u) = min s u := fun u => min_eq_right ((min_le_left _ _).trans h)
  simp only [PlaneRay.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> funext u <;> simp [Function.comp, this u]

/-- The almost sure conditions of an exit prescription on the ray. -/
def Adm (p : Seed) (V : Window) (e : PlaneRay) : Prop :=
  e.stoppedAt V ∧ e.admissibleTo (e.exitTime V) ∧ (p.ρ = 0 → e.passiveTo (e.exitTime V))

namespace Adm

variable {p : Seed} {V O : Window} {e : PlaneRay}

theorem leaves (h : Adm p V e) : Leaves V e := ⟨h.1.1, h.1.2.1⟩

theorem fixed (h : Adm p V e) : e.absolute (e.exitTime V) = e := h.1.2.2

theorem tendsto (h : Adm p V e) : Tendsto e.η atBot (𝓝 0) := h.2.1.1.1

theorem eq_min (h : Adm p V e) (t : ℝ) :
    e.U t = e.U (min (e.exitTime V) t) ∧ e.X t = e.X (min (e.exitTime V) t) ∧
      e.η t = e.η (min (e.exitTime V) t) :=
  ⟨(congrFun (congrArg PlaneRay.U h.fixed) t).symm, (congrFun (congrArg PlaneRay.X h.fixed) t).symm,
    (congrFun (congrArg PlaneRay.η h.fixed) t).symm⟩

theorem _root_.IGBlueprint.Lib.N22_1Fin.continuous_of_min {α : Type*} [TopologicalSpace α]
    {f : ℝ → α} {T : ℝ} (hf : ContinuousOn f (Iic T)) (h : ∀ t, f t = f (min T t)) :
    Continuous f := by
  have : f = f ∘ fun t => min T t := funext h
  rw [this]
  exact hf.comp_continuous (by fun_prop) fun t => mem_Iic.2 (min_le_left _ _)

theorem continuous_U (h : Adm p V e) : Continuous e.U :=
  continuous_of_min h.2.1.1.2.1 fun t => (h.eq_min t).1

theorem continuous_η (h : Adm p V e) : Continuous e.η :=
  continuous_of_min h.2.1.1.2.2.1 fun t => (h.eq_min t).2.2

theorem continuous_X (h : Adm p V e) : Continuous e.X :=
  continuous_of_min (continuousOn_X h.continuous_U (fun t ht => (h.2.1.1.2.2.2 t ht).1) h.2.1.2)
    fun t => (h.eq_min t).2.1

theorem good (h : Adm p V e) : e ∈ Good := ⟨h.continuous_U, h.continuous_η, h.continuous_X⟩

theorem le_exit (h : Adm p O e) (h0 : (0 : ℂ) ∈ points V) (hVO : points V ⊆ points O) :
    e.exitTime V ≤ e.exitTime O :=
  exitTime_le h0 h.tendsto fun hh => h.1.1 (hVO hh)

theorem leaves_sub (h : Adm p O e) (h0 : (0 : ℂ) ∈ points V) (hVO : points V ⊆ points O) :
    Leaves V e :=
  leaves_of h0 h.tendsto h.continuous_η ⟨_, fun hh => h.1.1 (hVO hh)⟩

theorem exitTime_restrict (h : Adm p O e) (h0 : (0 : ℂ) ∈ points V)
    (hVO : points V ⊆ points O) : (e.exitRay V).exitTime V = e.exitTime V :=
  exitTime_congr (SamePast.absolute e _) (h.leaves_sub h0 hVO) le_rfl

/-- **The ray stopped at the exit from a smaller window.** -/
theorem restrict (h : Adm p O e) (h0 : (0 : ℂ) ∈ points V) (hVO : points V ⊆ points O) :
    Adm p V (e.exitRay V) := by
  have hsp : SamePast e (e.exitRay V) (e.exitTime V) := SamePast.absolute e _
  have hl := h.leaves_sub h0 hVO
  have hT := h.exitTime_restrict h0 hVO
  have hle := h.le_exit h0 hVO
  have hl' := leaves_congr hsp hl le_rfl
  have hco : e.coherentTo (e.exitTime V) := fun s t hst ht => h.2.1.2 s t hst (ht.trans hle)
  refine ⟨⟨hl'.1, hl'.2, ?_⟩, ?_, fun hρ => ?_⟩
  · show (e.exitRay V).absolute ((e.exitRay V).exitTime V) = e.exitRay V
    rw [hT]
    exact absolute_absolute e le_rfl
  · rw [hT]
    exact hsp.admissibleTo ⟨N30_1PastGeometry.geometricTo_mono h.2.1.1 hle, hco⟩
  · rw [hT]
    exact hsp.passiveTo ⟨hco, fun s t hst ht => (h.2.2 hρ).2 s t hst (ht.trans hle)⟩

theorem geometricTo_le (h : Adm p V e) {s : ℝ} (hs : s ≤ e.exitTime V) : e.geometricTo s :=
  N30_1PastGeometry.geometricTo_mono h.2.1.1 hs

/-- The trace up to the exit lies in the closure of the window. -/
theorem trace_subset (h : Adm p V e) (h0 : (0 : ℂ) ∈ points V) {s : ℝ} (hs : s ≤ e.exitTime V) :
    e.trace s ⊆ closure (points V) := by
  have hV : ∀ u < e.exitTime V, e.η u ∈ points V := h.leaves.2
  rintro z (rfl | ⟨u, hu, rfl⟩)
  · exact subset_closure h0
  · rcases (show u ≤ e.exitTime V from le_trans hu hs).lt_or_eq with hh | hh
    · exact subset_closure (hV u hh)
    · rw [hh]
      have h1 : Tendsto e.η (𝓝[<] (e.exitTime V)) (𝓝 (e.η (e.exitTime V))) :=
        (h.continuous_η.tendsto _).mono_left nhdsWithin_le_nhds
      exact mem_closure_of_tendsto h1 (by
        filter_upwards [self_mem_nhdsWithin] with v hv using hV v hv)

end Adm

theorem exitRestrict_exitRestrict {U V O : Window} {p : Seed} {x : ExitPair U}
    (h0 : (0 : ℂ) ∈ points V) (hVO : points V ⊆ points O) {W : Window}
    (hW : Adm p W x.1) (hOW : points O ⊆ points W) (h0O : (0 : ℂ) ∈ points O) :
    exitRestrict V (exitRestrict O x) = exitRestrict V x := by
  have hl := hW.leaves_sub h0 (hVO.trans hOW)
  have hle : x.1.exitTime V ≤ x.1.exitTime O :=
    exitTime_le h0 hW.tendsto fun hh => (hW.leaves_sub h0O hOW).1 (hVO hh)
  unfold exitRestrict PlaneRay.exitRay
  rw [exitTime_congr (SamePast.absolute x.1 _) hl hle, absolute_absolute _ hle]

end IGBlueprint.Lib.N22_1Fin
