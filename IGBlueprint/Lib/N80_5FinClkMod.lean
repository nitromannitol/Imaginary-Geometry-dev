import IGBlueprint.Lib.N80_3FinGrwCom
import IGBlueprint.Lib.N78_StubHull
import IGBlueprint.Lib.N27_1HullRead

/-!
# Node 80.5, `Clock`: the modulus along one ray

`HasMod M e t m`: the outer region of `M` minus the hull of the ray `e` at time `t` is a ring of modulus `m`.
`cut_mod`: a marked cut on the ray gives this at its own time, with its own modulus.
`exists_mod`: at every time at which the hull is in the outer region and the tip is not `0` there is such a modulus.
No marked cut is needed at that time, so a tip which is a double point does no harm.
`mod_lt`: the modulus falls strictly.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N80_5FinClk

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N80_3Fin (Clk.rec_disk)
open IGBlueprint.Lib.N80_3Fin.Edg IGBlueprint.Lib.N80_3Fin.Grw
open IGBlueprint.Lib.N78_CutMap (stubFill chartSet)
open IGBlueprint.Lib.RingGrowth

/-- The modulus of the outer region minus the hull at time `t`. -/
def HasMod (M : OuterObservation) (e : PlaneRay) (t m : ℝ) : Prop :=
  ∃ f, RingMap (chartSet M (e.prefixTo t)) m f

theorem HasMod.pos {M : OuterObservation} {e : PlaneRay} {t m : ℝ} (h : HasMod M e t m) : 0 < m := by
  obtain ⟨f, hf⟩ := h; exact hf.pos

theorem fill_at {e : PlaneRay} (he : e.generated) (t : ℝ) : stubFill (e.prefixTo t) = (unboundedComp (e.trace t))ᶜ := by
  unfold stubFill unboundedComp
  rw [N27_1.PrefixState.trace_prefixTo he]

theorem fill_le {e : PlaneRay} (he : e.generated) {s t : ℝ} (h : s ≤ t) :
    stubFill (e.prefixTo s) ⊆ stubFill (e.prefixTo t) := by
  rw [fill_at he, fill_at he]
  exact compl_subset_compl.2 (N21_3.unboundedComp_anti (N80_3Fin.Clk.trace_mono e h))

/-- The hull grows strictly. -/
theorem fill_lt {e : PlaneRay} (he : e.generated) {s t : ℝ} (h : s < t) :
    ¬ stubFill (e.prefixTo t) ⊆ stubFill (e.prefixTo s) := fun h' => by
  have h1 := subset_antisymm h' (fill_le he h.le)
  rw [fill_at he, fill_at he, compl_inj_iff] at h1
  have h2 := N80_3Fin.Clk.rec_disk he s
  have h3 := N80_3Fin.Clk.rec_disk he t
  unfold reciprocalDisk at h2 h3
  rw [h1] at h3
  exact h.ne (N27_1.capacity_eq_of_reciprocalDisk (K := e.trace s) h2 h3 (N74_1Ray.zero_mem_trace e s))

theorem chart_fill {I : AnnularCut} (hI : I.marked) : dk I '' I.fill = chartSet I.outer I.stub := by
  ext u
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := dk_spec hI (hI.2.1 hx)
    refine ⟨h1, ?_⟩
    rw [← (pt_Xm hI.1 h1).1, h2]
    exact hx
  · rintro ⟨h1, h2⟩
    refine ⟨_, h2, ?_⟩
    rw [← (pt_Xm hI.1 h1).1]
    exact disk_left hI.1 h1

/-- **A marked cut on the ray.** -/
theorem cut_mod {I : AnnularCut} (hI : I.marked) {M : OuterObservation} (ho : I.outer = M) {e : PlaneRay}
    (hs : I.stub = e.prefixTo I.time) : HasMod M e I.time I.modulus := by
  have h := ring_map hI
  rw [chart_fill hI, ho, hs] at h
  exact ⟨_, h⟩

/-- **Every time has a modulus.** -/
theorem exists_mod {M : OuterObservation} (hM : M.good) {e : PlaneRay} (he : e.generated) {t : ℝ}
    (hF : stubFill (e.prefixTo t) ⊆ M.region) (h0 : e.η t ≠ 0) : ∃ m, HasMod M e t m := by
  have hfin : (e.prefixTo t).finish ≠ pt 0 := by
    rw [N27_1.PrefixState.finish_prefixTo he]
    exact fun h => h0 (OnePoint.coe_injective h)
  obtain ⟨hK, hKc, hnt, hsub, hD, hl⟩ := N78_StubHull.stub_hull hM (N27_1.PrefixState.start_prefixTo he t) hfin hF
  obtain ⟨L, hL, f, f1, f2, f3, -, -, f6⟩ := N78_RingMap.ring_uniformization _ hK hKc hsub hnt hD hl
  refine ⟨L, f, N79_1RingEdge.ringMap_of hL hK hsub f1 f2 fun z hz => ⟨f z, f6 (by simpa using hz), ?_⟩⟩
  have hz1 : Real.exp (-L) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  exact (f3 z ⟨hz.ge, hz ▸ hz1⟩).mono_left (nhdsWithin_mono _ fun w hw => ⟨hw.1.le, hw.2.le⟩)

/-- **The modulus falls strictly along the ray.** -/
theorem mod_lt {M : OuterObservation} (hM : M.good) {e : PlaneRay} (he : e.generated) {s t a b : ℝ} (hst : s < t)
    (hF : stubFill (e.prefixTo t) ⊆ M.region) (ha : HasMod M e s a) (hb : HasMod M e t b) : b < a := by
  obtain ⟨f, hf⟩ := ha
  obtain ⟨g, hg⟩ := hb
  refine N79_1RingEdge.smaller_modulus hf hg (fun u hu => ⟨hu.1, fill_le he hst.le hu.2⟩) (fun h => ?_) fun u hu => hu.1
  refine fill_lt he hst fun x hx => ?_
  have hxr := hF hx
  have e1 : pt (value x) = x := value_ne (region_ne_pole hM hxr)
  have h1 := disk_spec hM (p := value x) (e1 ▸ hxr)
  have h2 : M.diskChart (pt (localCoord (InverseOn M.diskChart disc) (value x))) = x := by
    rw [← (pt_Xm hM h1.1).1, h1.2, e1]
  have h3 := (h ⟨h1.1, by rw [h2]; exact hx⟩).2
  rwa [h2] at h3

end IGBlueprint.Lib.N80_5FinClk
