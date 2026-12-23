import IGBlueprint.Lib.N50_2FinBlo
import IGBlueprint.Lib.N50_2FinSit
import IGBlueprint.Lib.N50_2FinIdn
import IGBlueprint.Lib.N50_2FinHuf

/-!
# Node 50.2: the common disk of a clean host

`Cfg d Q θ s`: the time `s` of the label in the filling of the lower disk, the disk `C` as the component of the future of `z` (`win`), and the common
disk as the image of the component which is left after the time `s` (`surv`). `disk_chart`: the chart of the exterior of the cut gives an extended
uniformization of the common disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_2Fin
open IGBlueprint.Lib.N29_4Fin (Kf)
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites)
open IGBlueprint.Lib.N36_2Fin (Sv Past Prj exists_cell isClosed_past half_mem mem_past rm rm_open rm_sub)
open IGBlueprint.Lib.N48_4Fin (Blk Cho Door)

local notation "I" => unitInterval

/-- **Composition of uniformizations** through a subset of the half-plane. -/
theorem ext_comp {g f : SphereMap} {E : Set ℂ} {V : Region} (hE : E ⊆ H) (hg : Extended g half (pt '' E)) (hf : ContinuousOn f (closure half))
    (hd : ∀ z ∈ H, f (pt z) ≠ pole → DifferentiableAt ℂ (localCoord f) z) (hb : BijOn f (pt '' E) V) (hV : IsOpen V) : Extended (f ∘ g) half V := by
  have hEh : pt '' E ⊆ half := image_mono hE
  have hm : MapsTo g (closure half) (closure half) := fun x hx => by
    have h1 := (hg.1.2.2.1.mapsTo.closure_of_continuousOn hg.2) hx
    exact closure_mono hEh h1
  have hc : ContinuousOn (f ∘ g) (closure half) := hf.comp hg.2 hm
  have hB : BijOn (f ∘ g) half V := hb.comp hg.1.2.2.1
  refine ⟨⟨N1_2.isRegion_half, ⟨hV, ?_⟩, hB, hc.mono subset_closure, fun z hz hne => ?_⟩, hc⟩
  · rw [← hB.image_eq]; exact N1_2.isRegion_half.2.image _ (hc.mono subset_closure)
  · obtain ⟨w, hw, ew⟩ := hg.1.2.2.1.mapsTo hz
    have e1 : localCoord g z = w := by show value (g (pt z)) = w; rw [← ew]; rfl
    have hgne : g (pt z) ≠ pole := by rw [← ew]; exact OnePoint.coe_ne_infty _
    have d1 := hg.1.2.2.2.2 z hz hgne
    have hne' : f (pt w) ≠ pole := by rw [ew]; exact hne
    have d2 := hd w (hE hw) hne'
    rw [← e1] at d2
    have d3 := d2.comp z d1
    refine d3.congr_of_eventuallyEq ?_
    have hzH : z ∈ H := half_mem.1 hz
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hzH] with x hx
    obtain ⟨y, hy, ey⟩ := hg.1.2.2.1.mapsTo (show pt x ∈ half from ⟨x, hx, rfl⟩)
    show value (f (g (pt x))) = value (f (pt (value (g (pt x)))))
    rw [← ey]; rfl

/-- **The time of the label in the filling of the lower disk.** -/
structure Cfg (d : Host) (Q : ℝ → ℝ) (θ : I → ℝ) (s : I) : Prop where
  pos : 0 < (s : ℝ)
  lt : (s : ℝ) < 1
  eq : (s : ℝ) = (pairedFill d.K d.v).firstTime {pt d.qV}
  run : (pairedFill d.K d.v).run s = pt d.qV
  th : θ s = d.c.through d.z
  lab : d.inV (pt d.qV) = pt d.z
  img : ∀ r : I, d.inV ((pairedFill d.K d.v).run r) = pt (d.c.η (θ r))
  win : points (d.C.window d.z) = rm d.c d.u (d.c.through d.z)
  surv : ∀ p ∈ half, p ∈ Sv (Past (pairedFill d.K d.v) s) pole ↔ ∃ w ∈ points (d.C.window d.z), d.inV p = pt w
  ext : Extended d.inV half (onSphere (d.V.window d.u))

theorem inV_eq (d : Host) (x : Sph) : d.inV x = translate d.u ((d.V.chartAt 0 ∘ exchange) x) := chart_tr _ _ _

theorem chart_diff {f : SphereMap} {V : Region} (h : IsUniformization f half V) : ∀ z ∈ H, f (pt z) ≠ pole → DifferentiableAt ℂ (localCoord f) z :=
  fun z hz => h.2.2.2.2 z ⟨z, hz, rfl⟩

/-- **The survivors in the lower disk**, at each time. -/
theorem blo_surv {d : Host} {Q : ℝ → ℝ} {θ : I → ℝ} (B : Blo d Q θ) {r : I} (hr : (r : ℝ) < 1) {p : Sph} (hp : p ∈ half) :
    p ∈ Sv (Past (pairedFill d.K d.v) r) pole ↔ ∃ w ∈ rm d.c d.u (θ r), d.inV p = pt w := by
  have h3 := B.blk.surv B.cho B.door B.area B.first B.conv (s := r) hr hp
  rw [← h3]
  obtain ⟨e1, -⟩ := B.blk.inC hp
  have e2 : d.inV p = pt (value ((d.V.chartAt 0 ∘ exchange) p) + d.u) := by rw [inV_eq, e1]; rfl
  have h4 : value ((d.V.chartAt 0 ∘ exchange) p) ∈ rm (trc d.c d.u) 0 (θ r) ↔ value ((d.V.chartAt 0 ∘ exchange) p) + d.u ∈ rm d.c d.u (θ r) := by
    unfold rm
    rw [trc_rm, zero_add]
    constructor
    · rintro ⟨w, hw, e⟩
      rw [← e]; show w - d.u + d.u ∈ _; rwa [sub_add_cancel]
    · exact fun h => ⟨_, h, add_sub_cancel_right _ _⟩
  rw [h4]
  exact ⟨fun h => ⟨_, h, e2⟩, fun ⟨w, hw, e⟩ => (OnePoint.coe_injective (e2.symm.trans e)) ▸ hw⟩

theorem cfg_of {d : Host} {q : ℕ → ℂ} {L R : ℕ → Ray} {a b : ℕ} (M : Mk d q L R a b) (hc : d.clean) (S : Site d) {Q : ℝ → ℝ} {θ : I → ℝ}
    (B : Blo d Q θ) : ∃ s, Cfg d Q θ s := by
  set A := pairedFill d.K d.v with hA
  have img : ∀ r : I, d.inV (A.run r) = pt (d.c.η (θ r)) := fun r => by
    rw [inV_eq, B.blk.eq r]
    show pt (d.c.η (θ r) - d.u + d.u) = _
    rw [sub_add_cancel]
  have hzV : d.z ∈ points (d.V.window d.u) := by
    rw [N34_5FinPrj.points_window]
    exact ⟨d.z - d.u, S.z_mem, sub_add_cancel _ _⟩
  obtain ⟨g1, g2⟩ := chart_mem S.walls.1.1 hzV
  obtain ⟨hqV, lab⟩ : d.qV ∈ H ∧ d.inV (pt d.qV) = pt d.z := by
    have h1 : ∃ x, x ∈ half ∧ d.inV x = pt d.z := ⟨_, exch_half g1, by
      show d.V.chartAt d.u (exchange (exchange _)) = _
      rw [N3_2.exchange_exchange]; exact g2⟩
    obtain ⟨⟨w, hw, e⟩, h3⟩ := Classical.epsilon_spec h1
    have h2 : d.qV = w := by show value (InverseOn d.inV half (pt d.z)) = w; exact (congrArg value e).symm
    rw [h2]; exact ⟨hw, by rw [e]; exact h3⟩
  have htm := N36_2Fin.tau_mem B.blk.trace hqV
  have hrun : A.run (A.firstTime {pt d.qV}) = pt d.qV := htm.2
  have h0 : (0 : ℝ) < A.firstTime {pt d.qV} := lt_of_le_of_ne htm.1.1 fun e => by
    rw [← e] at hrun
    have := B.blk.start.symm.trans hrun
    exact N43_5Fin.ne_zero_of_H hqV (OnePoint.coe_injective this).symm
  have h1 : A.firstTime {pt d.qV} < 1 := lt_of_le_of_ne htm.1.2 fun e => by
    rw [e, B.cho.prj.at_] at hrun
    exact OnePoint.coe_ne_infty _ hrun.symm
  set s : I := ⟨_, h0.le, h1.le⟩ with hs
  have hηs : d.c.η (θ s) = d.z := OnePoint.coe_injective ((img s).symm.trans (by rw [show A.run s = pt d.qV from hrun]; exact lab))
  obtain ⟨_, _, _, F, _, _⟩ := M.geo.world
  have hth : θ s = d.c.through d.z := by
    have := F.once _ (mem_range_self a) (θ s) (by rw [M.z]; exact hηs)
    rwa [M.z] at this
  have hu : d.u ∈ points (d.C.window d.z) := by
    rw [N34_5FinPrj.points_window]
    exact ⟨d.u - d.z, S.u_mem, sub_add_cancel _ _⟩
  have hwin : points (d.C.window d.z) = rm d.c d.u (d.c.through d.z) := by
    have h2 := M.geo.prj_comp a (l := d.C) (by rw [M.wz]; exact hc.2.1)
    rw [M.geo.future M.sites, M.z] at h2
    obtain ⟨x, hx, e⟩ := h2
    rw [e] at hu ⊢
    exact connectedComponentIn_eq hu
  have hext : Extended d.inV half (onSphere (d.V.window d.u)) := by
    have h2 : (points (d.V.window 0)) ⊆ univ := subset_univ _
    have e : d.inV = translate d.u ∘ (d.V.chartAt 0 ∘ exchange) := funext (inV_eq d)
    have ev : onSphere (d.V.window d.u) = translate d.u '' (pt '' points (d.V.window 0)) := by
      ext x
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [N34_5FinPrj.points_window] at hw
        obtain ⟨y, hy, rfl⟩ := hw
        refine ⟨pt y, ⟨y, ?_, rfl⟩, rfl⟩
        rw [N34_5FinPrj.points_window]; exact ⟨y, hy, add_zero y⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        rw [N34_5FinPrj.points_window] at hy
        obtain ⟨y', hy', rfl⟩ := hy
        refine ⟨y' + d.u, ?_, by show pt _ = pt (y' + 0 + d.u); rw [add_zero]⟩
        rw [N34_5FinPrj.points_window]; exact ⟨y', hy', rfl⟩
    have hU := B.blk.unif
    have hct : ContinuousOn d.inV (closure half) := by rw [e]; exact (N5_2.continuous_translate _).comp_continuousOn B.blk.cf
    have hbj : BijOn d.inV half (onSphere (d.V.window d.u)) := by
      rw [ev, e]; exact ((N5_2L.translate_injective d.u).injOn.bijOn_image).comp hU.2.2.1
    refine ⟨⟨N1_2.isRegion_half, ⟨?_, ?_⟩, hbj, hct.mono subset_closure, fun z hz hne => ?_⟩, hct⟩
    · exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (d.V.window d.u).isOpen
    · rw [← hbj.image_eq]; exact N1_2.isRegion_half.2.image _ (hct.mono subset_closure)
    · have hV : pole ∉ pt '' points (d.V.window 0) := by rintro ⟨w, -, e⟩; exact OnePoint.coe_ne_infty _ e
      have hn : (d.V.chartAt 0 ∘ exchange) (pt z) ≠ pole := fun h => hV (h ▸ hU.2.2.1.mapsTo hz)
      have h3 := (hU.2.2.2.2 z hz hn).add_const d.u
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds (half_mem.1 hz)] with x hx
      obtain ⟨y, -, ey⟩ := hU.2.2.1.mapsTo (show pt x ∈ half from ⟨x, hx, rfl⟩)
      show value (d.inV (pt x)) = value ((d.V.chartAt 0 ∘ exchange) (pt x)) + d.u
      rw [inV_eq, ← ey]; rfl
  refine ⟨s, h0, h1, rfl, hrun, hth, lab, img, hwin, fun p hp => ?_, hext⟩
  rw [hwin, ← hth]; exact blo_surv B h1 hp

/-- **The chart of the common disk.** -/
theorem disk_chart {d : Host} {Q : ℝ → ℝ} {θ : I → ℝ} {s : I} (C : Cfg d Q θ s) (hA : Cut (cut d)) (W : ℝ) :
    Extended (d.inV ∘ ((cut d).hydroChart ∘ translate W)) half d.D := by
  have hh := hA.hydroAt.hydro
  rw [← hA.hydroAt.ext] at hh
  have him : ((W : ℝ) : ℂ).im = 0 := Complex.ofReal_im _
  have hEH : Ex (cut d) ⊆ H := by rw [hA.ex]; exact sdiff_subset
  have h1 : Extended ((cut d).hydroChart ∘ translate W) half (pt '' Ex (cut d)) := by
    have ht : BijOn (translate (W : ℂ)) half half := by
      refine ⟨N5_2L.translate_half him, (N5_2L.translate_injective _).injOn, fun x hx => ⟨translate (-(W:ℂ)) x, N5_2L.translate_half (by simp) hx, ?_⟩⟩
      have := congrFun (N15_4Fin.translate_back (-(W:ℂ))) x
      rwa [neg_neg] at this
    have hc : ContinuousOn ((cut d).hydroChart ∘ translate (W : ℂ)) (closure half) :=
      hh.1.2.comp (N5_2.continuous_translate _).continuousOn (N5_2L.translate_closure him)
    refine ⟨⟨N1_2.isRegion_half, hh.1.1.2.1, hh.1.1.2.2.1.comp ht, hc.mono subset_closure, fun z hz hne => ?_⟩, hc⟩
    have h2 := hh.1.1.2.2.2.2 (z + W) (ht.mapsTo hz) hne
    exact h2.comp (𝕜 := ℂ) (f := fun x : ℂ => x + W) z (by fun_prop)
  have htr : (cut d).trace = Past (pairedFill d.K d.v) s := by
    rw [C.eq]
    exact N15_1.trace_part _ le_rfl (C.eq ▸ C.pos.le) (C.eq ▸ C.lt.le)
  have hEx : ∀ y ∈ H, y ∈ Ex (cut d) ↔ pt y ∈ Sv (Past (pairedFill d.K d.v) s) pole := fun y hy => by
    rw [hA.ex, ← htr]
    have := cut_sv hA hy
    exact ⟨fun h => by_contra fun h' => h.2 (this.2 h'), fun h => ⟨hy, fun h' => this.1 h' h⟩⟩
  refine ext_comp hEH h1 C.ext.2 (chart_diff C.ext.1) ⟨?_, C.ext.1.2.2.1.injOn.mono (image_mono hEH), ?_⟩ ?_
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨w, hw, e⟩ := (C.surv _ ⟨y, hEH hy, rfl⟩).1 ((hEx y (hEH hy)).1 hy)
    exact ⟨⟨w, hw, e.symm⟩, C.ext.1.2.2.1.mapsTo ⟨y, hEH hy, rfl⟩⟩
  · rintro x ⟨⟨w, hw, rfl⟩, hx⟩
    obtain ⟨_, ⟨y, hy, rfl⟩, e⟩ := C.ext.1.2.2.1.surjOn hx
    exact ⟨pt y, ⟨y, (hEx y hy).2 ((C.surv _ ⟨y, hy, rfl⟩).2 ⟨w, hw, e⟩), rfl⟩, e⟩
  · exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ (d.C.window d.z).isOpen).inter (OnePoint.isOpenEmbedding_coe.isOpenMap _ (d.V.window d.u).isOpen)

end IGBlueprint.Lib.N50_2Fin
