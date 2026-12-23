import IGBlueprint.Lib.N63_1FinCom

/-!
# Node 63.1: the common disk of a clean host in the outer coordinate

`com_spec`: `common d` is the outer coordinate of the chart `outD d` of the common disk. `com_inc`: it is injective in the open half-plane.
`com_off`: on the fresh shores it is not in the open half-plane, since the chart of the cut is in the open lower disk at a dense set there, and
the common disk is the intersection of the two disks. `shr_of`: it has the properties `Shr`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (realPt_mem realPt_inj realPt_not_half closed_cases)
open IGBlueprint.Host (cut)
open IGBlueprint.Host (driver toV)

variable {d : Host} {s : Side}

/-- The common disk as a window. -/
def Dw (d : Host) : Window := win (points (d.C.window d.z) ∩ points (d.V.window d.u))

theorem points_Dw : points (Dw d) = points (d.C.window d.z) ∩ points (d.V.window d.u) :=
  N6_4Fin.points_win ((d.C.window d.z).2.inter (d.V.window d.u).2)

theorem D_eq : d.D = onSphere (Dw d) := by
  show pt '' _ ∩ pt '' _ = pt '' points (Dw d)
  rw [points_Dw]
  exact (image_inter OnePoint.coe_injective).symm

theorem depths (hr : resolved d) : Dep (depth d) := ⟨hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.1⟩

theorem extD (hr : resolved d) : Extended (inD d) half (onSphere (Dw d)) := D_eq (d := d) ▸ hr.2.2.2.2.1.1

theorem outD_mem (hr : resolved d) {p : Sph} (hp : p ∈ half) : outD d p ∈ d.D := hr.2.2.2.2.1.1.1.2.2.1.mapsTo (exch_up hp)

theorem outD_cont (hr : resolved d) : ContinuousOn (outD d) (closure half) :=
  hr.2.2.2.2.1.1.2.comp N17_2Rev.continuous_exchange.continuousOn fun _ hp => exch_cl hp

theorem outD_cl (hr : resolved d) {p : Sph} (hp : p ∈ closure half) : outD d p ∈ closure d.D :=
  closure_mono (by rintro _ ⟨q, hq, rfl⟩; exact outD_mem hr hq) ((outD_cont hr).image_closure ⟨p, hp, rfl⟩)

section
variable (hX : Sit d) (hc : d.clean)
include hX

theorem outC_cont : ContinuousOn d.outC (closure half) :=
  hX.extC.2.comp N17_2Rev.continuous_exchange.continuousOn fun _ hp => exch_cl hp

theorem outC_mem {p : Sph} (hp : p ∈ half) : d.outC p ∈ onSphere (d.C.window d.z) := hX.extC.1.2.2.1.mapsTo (exch_up hp)

include hc

omit hX in
theorem outC_inj : InjOn d.outC (closure half) := fun p hp q hq h => by
  have h1 := hc.2.2.2.1 (exch_cl hp) (exch_cl hq) h
  have := congrArg exchange h1
  rwa [exch_exch, exch_exch] at this

theorem outC_of {p : Sph} (hp : p ∈ closure half) (h : d.outC p ∈ onSphere (d.C.window d.z)) : p ∈ half := by
  obtain ⟨q, hq, e⟩ := hX.extC.1.2.2.1.surjOn h
  have h1 := hc.2.2.2.1 (subset_closure hq) (exch_cl hp) e
  have h2 := exch_up (h1 ▸ hq : exchange p ∈ half)
  rwa [exch_exch] at h2

variable (hr : resolved d)
include hr

omit hc hr in
theorem cl_sub : closure d.D ⊆ d.outC '' closure half := by
  have h1 : IsClosed (d.outC '' closure half) := (compact_cl.image_of_continuousOn (outC_cont hX)).isClosed
  refine closure_minimal (fun x hx => ?_) h1
  obtain ⟨q, hq, e⟩ := hX.extC.1.2.2.1.surjOn hx.1
  exact ⟨exchange q, subset_closure (exch_up hq), by show d.inC (exchange (exchange q)) = x; rw [exch_exch, e]⟩

omit hc in
/-- **The map is the outer coordinate.** -/
theorem com_spec {p : Sph} (hp : p ∈ closure half) : common d p ∈ closure half ∧ d.outC (common d p) = outD d p := by
  obtain ⟨q, hq, e⟩ := cl_sub hX (outD_cl hr hp)
  exact Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ d.outC x = outD d p) ⟨q, hq, e⟩

theorem com_up {p : Sph} (hp : p ∈ half) : common d p ∈ half := by
  obtain ⟨h1, h2⟩ := com_spec hX hr (subset_closure hp)
  exact outC_of hX hc h1 (by rw [h2]; exact (outD_mem hr hp).1)

theorem com_eq {p : Sph} (hp : p ∈ half) : common d p = exchange (InverseOn d.inC half (outD d p)) := by
  obtain ⟨h1, h2⟩ := com_spec hX hr (subset_closure hp)
  obtain ⟨q, hq, e⟩ := hX.extC.1.2.2.1.surjOn (outD_mem hr hp).1
  obtain ⟨h3, h4⟩ := Classical.epsilon_spec (p := fun x => x ∈ half ∧ d.inC x = outD d p) ⟨q, hq, e⟩
  refine outC_inj hc h1 (subset_closure (exch_up h3)) ?_
  rw [h2]
  show _ = d.inC (exchange (exchange _))
  rw [exch_exch]; exact h4.symm

/-- **The map is injective in the open half-plane.** -/
theorem com_inc : Inc (common d) := by
  refine ⟨?_, fun p hp => com_up hX hc hr hp, fun p hp q hq h => ?_, ?_⟩
  · have h1 := N14_1.continuousOn_inverseOn compact_cl (outC_cont hX) (outC_inj hc)
    exact h1.comp (outD_cont hr) fun p hp => cl_sub hX (outD_cl hr hp)
  · have h1 : outD d p = outD d q := by
      rw [← (com_spec hX hr (subset_closure hp)).2, ← (com_spec hX hr (subset_closure hq)).2, h]
    have h2 := hr.2.2.2.2.1.1.1.2.2.1.injOn (exch_up hp) (exch_up hq) h1
    have := congrArg exchange h2
    rwa [exch_exch, exch_exch] at this
  · obtain ⟨a1, a2, -, -, -, a6⟩ := N49_2Fin.chart_ext (extD hr)
    obtain ⟨-, -, b3, b4, -, -⟩ := N49_2Fin.chart_ext hX.extC
    set f := localCoord (inD d) with hf
    set g := localCoord (InverseOn d.inC half) with hg
    have hJ : MapsTo (fun z : ℂ => -z⁻¹) H H := fun z hz => N7_1F.mapsTo_J hz
    have hm : MapsTo (fun z : ℂ => f (-z⁻¹)) H (points (d.C.window d.z)) := fun z hz => by
      have h1 := a2.mapsTo (hJ hz)
      rw [points_Dw] at h1
      exact h1.1
    have hdJ : DifferentiableOn ℂ (fun z : ℂ => -z⁻¹) H :=
      (differentiableOn_id.inv fun z hz => N43_5Fin.ne_zero_of_H hz).neg
    have h1 : DifferentiableOn ℂ (fun z => g (f (-z⁻¹))) H := b3.comp (a1.comp hdJ hJ) hm
    have h2 : ∀ z ∈ H, g (f (-z⁻¹)) ≠ 0 := fun z hz => N43_5Fin.ne_zero_of_H (b4.mapsTo (hm hz))
    refine ((h1.inv h2).neg).congr fun z hz => ?_
    have hz0 := N43_5Fin.ne_zero_of_H hz
    have e1 : outD d (pt z) = pt (f (-z⁻¹)) := by
      show inD d (exchange (pt z)) = _
      rw [N6_3.exchange_pt hz0]; exact a6 _ (hJ hz)
    show value (common d (pt z)) = -(g (f (-z⁻¹)))⁻¹
    rw [com_eq hX hc hr ⟨z, hz, rfl⟩, e1]
    obtain ⟨q, hq, e⟩ := hX.extC.1.2.2.1.surjOn (show pt (f (-z⁻¹)) ∈ onSphere (d.C.window d.z) from ⟨_, hm hz, rfl⟩)
    obtain ⟨⟨w, hw, h3⟩, -⟩ := Classical.epsilon_spec (p := fun x => x ∈ half ∧ d.inC x = pt (f (-z⁻¹))) ⟨q, hq, e⟩
    have e2 : InverseOn d.inC half (pt (f (-z⁻¹))) = pt w := h3.symm
    have e3 : g (f (-z⁻¹)) = w := by show value (InverseOn d.inC half (pt (f (-z⁻¹)))) = w; rw [e2]; rfl
    rw [e2, e3, N6_3.exchange_pt (N43_5Fin.ne_zero_of_H hw)]; rfl

theorem com_pole : common d pole = pole := by
  obtain ⟨h1, h2⟩ := com_spec hX hr N17_2Chart.pole_mem
  refine outC_inj hc h1 N17_2Chart.pole_mem ?_
  rw [h2]
  show inD d (exchange pole) = d.inC (exchange pole)
  rw [N17_2Ends.exchange_pole]
  exact hr.2.2.2.2.1.2.1

/-- **The fresh shores are in the boundary of the upper disk.** -/
theorem com_off (hS : N50_2Fin.Site d) {p : Sph} (hp : p ∈ fr (depth d) s) : common d p ∉ half := by
  have he := depths hr
  have hI := com_inc hX hc hr
  obtain ⟨x, rfl⟩ : ∃ x, realPt x = p := by
    by_cases hs : ft (depth d) s = pole
    · unfold fr at hp
      rw [ite_eq_left hs] at hp
      exact absurd hp (notMem_empty _)
    · rw [fr_eq he hs] at hp
      exact ⟨_, hp.choose_spec.2⟩
  intro hcon
  obtain ⟨hs, hx⟩ := (fr_iff he).1 hp
  -- an interval of the shore which goes to the open half-plane
  have h1 : ∀ᶠ y in 𝓝 x, common d (realPt y) ∈ half := by
    have h2 : Tendsto (fun y : ℝ => common d (realPt y)) (𝓝 x) (𝓝 (common d (realPt x))) :=
      (hI.cont _ (realPt_mem x)).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨(OnePoint.continuous_coe.comp Complex.continuous_ofReal).tendsto x, Eventually.of_forall realPt_mem⟩)
    exact h2.eventually (N36_2Fin.open_half.mem_nhds hcon)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and ((set_open (s := s) _).mem_nhds hx))
  -- its image under the inversion
  have hpos := pos_ray he hs
  have hopp : depth d s.opp ≠ 0 := fun h => hs ((ft_pole s).2 h)
  rw [pos_eq] at hx hpos
  have hy0 : -x⁻¹ ∈ Ioo (depth d .left) (depth d .right) ∧ x ≠ 0 := by
    cases s
    · have h2 : 0 < depth d .right := lt_of_le_of_ne he.right (Ne.symm hopp)
      have h3 : (-1 : ℝ) * -(depth d .right)⁻¹ < (-1) * x := hx
      have h4 := inv_pos.2 h2
      have h5 : 0 < -x := by linarith
      have h6 : (-x)⁻¹ < depth d .right := by rw [inv_lt_comm₀ h5 h2]; linarith
      rw [inv_neg] at h6
      have h7 := inv_pos.2 h5
      rw [inv_neg] at h7
      exact ⟨⟨by linarith [he.left], h6⟩, by linarith [h5] |> fun h : x < 0 => h.ne⟩
    · have h2 : depth d .left < 0 := lt_of_le_of_ne he.left hopp
      have h3 : (1 : ℝ) * -(depth d .left)⁻¹ < 1 * x := hx
      have h4 := inv_lt_zero.2 h2
      have h5 : 0 < x := by linarith
      have h6 : x⁻¹ < -depth d .left := by
        rw [inv_lt_comm₀ h5 (by linarith), inv_neg]; linarith
      have h7 := inv_pos.2 h5
      exact ⟨⟨by linarith, by linarith [he.right]⟩, h5.ne'⟩
  obtain ⟨hy0, hx0⟩ := hy0
  have hy0' : -x⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hx0)
  have hinv : -(-x⁻¹)⁻¹ = x := by rw [inv_neg, inv_inv, neg_neg]
  have h2 : ∀ᶠ y in 𝓝 (-x⁻¹), y ≠ 0 ∧ -y⁻¹ ∈ ball x ε ∧ y ∈ Ioo (depth d .left) (depth d .right) := by
    refine (eventually_ne_nhds hy0').and (Eventually.and ?_ (Ioo_mem_nhds hy0.1 hy0.2))
    have h3 : Tendsto (fun y : ℝ => -y⁻¹) (𝓝 (-x⁻¹)) (𝓝 x) := by
      have := (tendsto_inv₀ hy0').neg
      rwa [hinv] at this
    exact h3.eventually (ball_mem_nhds _ hε)
  obtain ⟨η, hη, hball'⟩ := Metric.eventually_nhds_iff_ball.1 h2
  obtain ⟨t, ht, hth⟩ := cut_dense hS.bdd (c := d.τ) hr.2.2.2.2.2.2.2.2.2.1
    (a := -x⁻¹ - η + driver d) (b := -x⁻¹ + η + driver d) (by linarith) fun t ht => by
      have h3 : t - driver d ∈ ball (-x⁻¹) η := by
        rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h4 := (hball' _ h3).2.2
      have e1 : depth d .left = (cut d).endImage .left - driver d := rfl
      have e2 : depth d .right = (cut d).endImage .right - driver d := rfl
      rw [e1, e2] at h4
      exact ⟨by linarith [h4.1], by linarith [h4.2]⟩
  have h3 : t - driver d ∈ ball (-x⁻¹) η := by
    rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨h4, h5, -⟩ := hball' _ h3
  set y := t - driver d with hyd
  have h6 := (hball _ h5).1
  -- the point of the common disk over this value
  have h7 : outD d (realPt (-y⁻¹)) = d.inV ((cut d).hydroChart (realPt t)) := by
    show d.inV ((cut d).hydroChart (translate (driver d) (exchange (realPt (-y⁻¹))))) = _
    rw [← N9_4Fin.exch_real h4, exch_exch, N7_3Fin.translate_realPt, hyd, sub_add_cancel]
  have h8 : outD d (realPt (-y⁻¹)) ∈ onSphere (d.V.window d.u) := by
    rw [h7]; exact hX.extV.1.2.2.1.mapsTo (exch_up hth)
  have h9 : outD d (realPt (-y⁻¹)) ∈ onSphere (d.C.window d.z) := by
    rw [← (com_spec hX hr (realPt_mem _)).2]; exact outC_mem hX h6
  have h10 : exchange (realPt (-y⁻¹)) ∈ half :=
    N36_2Fin.bd_of (extD hr) (pole_not _) _ (exch_cl (realPt_mem _)) (D_eq (d := d) ▸ ⟨h9, h8⟩)
  exact realPt_not_half _ (by have := exch_up h10; rwa [exch_exch] at this)

omit hc in
theorem com_nz {p : Sph} (hp : p ∈ closure half) : common d p ≠ pt 0 := fun h => hX.nob (by
  have h1 := (com_spec hX hr hp).2
  rw [h] at h1
  have h2 : d.outC (pt 0) = d.inC pole := by show d.inC (exchange (pt 0)) = _; rw [N7_1C.exchange_zero]
  rw [← h2, h1]; exact outD_cl hr hp)

/-- **The map of the common disk to the outer coordinate.** -/
theorem shr_of (hS : N50_2Fin.Site d) : Shr (common d) (depth d) :=
  shr_of_off (depths hr) (com_inc hX hc hr) (com_pole hX hc hr) (fun _ _ hp => com_off hX hc hr hS hp) fun s p hp =>
    com_nz hX hr (by
      by_cases hs : ft (depth d) s = pole
      · unfold fr at hp
        rw [ite_eq_left hs] at hp
        exact absurd hp (notMem_empty _)
      · rw [fr_eq (depths hr) hs] at hp
        rw [← hp.choose_spec.2]; exact realPt_mem _)

end

end IGBlueprint.Lib.N63_1Fin
