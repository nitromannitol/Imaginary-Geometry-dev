import IGBlueprint.Lib.N49_2FinPrj
import IGBlueprint.Lib.N49_2FinUni
import IGBlueprint.Lib.N35_2FinGap

/-!
# Node 49.2, steps `InjStep` and `PathStep`

`map_inj`: a chart is injective on the curves whose single visits of the open half-plane are dense in time. The chart may identify points of
the boundary. `injStep`: the step. `pathStep`: the curve determines its clock (`branch_clock`), so the driver (`drv_eq`), and the driver
determines the mark (the cotangent is decreasing).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (NC run_iso same_clock cont Past)
open IGBlueprint.Lib.N49_1Fin (Ur Cr sv_cr isEmb drv_eq dom_maps)

local notation "I" => unitInterval

/-! ### A chart is injective on the curves -/

section Inj

variable {A B : Curve} {f : SphereMap} {U : Region}

/-- The times at which a curve is in the open half-plane are dense. -/
theorem dense_half (h : N36_2Fin.Sparse A) : Dense {t : I | A.run t ∈ half} := fun s => by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨t, ⟨v, hv, ht⟩, hst⟩ := Metric.mem_closure_iff.1 (h.2 s.2) ε hε
  obtain ⟨h1, h2⟩ := run_of_times ht
  exact ⟨⟨t, h1⟩, by show A.run t ∈ half; rw [h2]; exact ⟨v, hv, rfl⟩, hst⟩

theorem open_times (A : Curve) : IsOpen {t : I | A.run t ∈ half} :=
  N36_2Fin.isOpen_half.preimage ((cont A).comp continuous_subtype_val)

/-- **A chart is injective on the curves.** -/
theorem map_inj (tA : A.trace = closure half) (hA : N36_2Fin.Sparse A) (tB : B.trace = closure half) (hB : N36_2Fin.Sparse B)
    (hf : Extended f half U) (h : A.map f = B.map f) : A = B := by
  obtain ⟨e, he⟩ := same_clock (cont_chart tA hf) (cont_chart tB hf) (nc_chart hA hf) (nc_chart hB hf) h
  have h1 : Dense {t : I | B.run (e t) ∈ half} := (dense_half hB).preimage e.toHomeomorph.isOpenMap
  have h2 : Dense ({t : I | A.run t ∈ half} ∩ {t : I | B.run (e t) ∈ half}) := (dense_half hA).inter_of_isOpen_left h1 (open_times A)
  have h3 : (fun t : I => A.run t) = fun t : I => B.run (e t) := by
    refine Continuous.ext_on h2 ((cont A).comp continuous_subtype_val) ((cont B).comp (continuous_subtype_val.comp e.continuous)) fun t ht => ?_
    exact hf.1.2.2.1.injOn ht.1 ht.2 (he t)
  have h4 : A.rep = B.rep.comp ⟨e, e.continuous⟩ := ContinuousMap.ext fun r => by
    have : A.run r = B.run (e r) := congrFun h3 r
    rwa [N1_2.run_eq_rep, N1_2.run_eq_rep] at this
  rw [← CurveMeas.ofRaw_rep A, ← CurveMeas.ofRaw_rep B, h4]
  exact Quot.sound (N5_2.matchCost_comp_zero _ e.continuous e.monotone (map_bot e) (map_top e))

/-- **The step `InjStep`.** -/
theorem injStep : InjStep := fun _ _ _ _ sA hA sB hB hf h => map_inj sA.2.2.2.1 hA sB.2.2.2.1 hB hf h

end Inj

/-! ### The curve determines the driver and the mark -/

section Path

variable {s : Side} {q : ℂ} {r r' : Radial}

/-- **The driver determines the mark.** -/
theorem mark_eq (F : FineR s q r) (F' : FineR s q r') (hW : r.W = r'.W) : r.V (ix s) = r'.V (ix s) := by
  have cg : ∀ {x : Radial}, FineR s q x → Continuous (gq (ix s) x) := fun h => (h.cV _).sub h.cW
  have h0 : gq (ix s) r 0 = gq (ix s) r' 0 := by
    show r.V (ix s) 0 - r.W 0 = r'.V (ix s) 0 - r'.W 0
    rw [F.mark, F'.mark, hW, show cotInt (gq (ix s) r) 0 = 0 from intervalIntegral.integral_same,
      show cotInt (gq (ix s) r') 0 = 0 from intervalIntegral.integral_same]
  funext t
  have h1 := N35_2Fin.abs_sub_le_of_err (E := fun _ => 0) (κ := 1) (ε := 0) zero_le_one (cg F) (cg F') F.free F'.free h0 (T := t)
    (fun u _ => by
      have h2 := F.mark u
      have h3 := F'.mark u
      have h4 := congrFun hW u
      show (r.V (ix s) u - r.W u) - (r'.V (ix s) u - r'.W u) = _
      linarith) (fun _ _ _ _ => by simp) le_rfl t le_rfl
  have h2 := abs_nonpos_iff.1 h1
  have h4 := congrFun hW t
  have h5 : (r.V (ix s) t - r.W t) - (r'.V (ix s) t - r'.W t) = 0 := h2
  linarith

/-- **The step `PathStep`.** -/
theorem pathStep : PathStep := by
  intro s q r r' hq F F' h
  have w := F.whole
  have w' := F'.whole
  obtain ⟨Φ, Φm, ΦI, -, ΦP, Φs, -⟩ := branch_clock w hq
  obtain ⟨Φ', -, -, -, ΦP', Φs', -⟩ := branch_clock w' hq
  have hU : ∀ t, Ur q r t = Ur q r' t := fun t => by
    obtain ⟨t', e⟩ := Φs' _ (ΦI t)
    have h1 : Cr q r t = Cr q r' t' := by rw [← ΦP, ← ΦP', e, h]
    have h2 : Ur q r t = Ur q r' t' := by rw [← (sv_cr w hq t).2.1, h1, (sv_cr w' hq t').2.1]
    have h3 : t = t' := by
      have h4 := h2
      unfold Ur at h4
      rw [image_image, image_image] at h4
      exact (dom_maps w.cont w'.cont ((isEmb hq).injective.image_injective h4)).1
    rw [h2, h3]
  have hD : ∀ t, radialDomain r.W t = radialDomain r'.W t := fun t => by
    have h4 := hU t
    unfold Ur at h4
    rw [image_image, image_image] at h4
    exact (isEmb hq).injective.image_injective h4
  have hW : r.W = r'.W := funext fun t => drv_eq w.cont w'.cont (F.start.trans F'.start.symm) (T := t) (fun u _ => hD u) le_rfl
  exact ⟨hW, mark_eq F F' hW⟩

end Path

end IGBlueprint.Lib.N49_2Fin
