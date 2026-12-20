import IGBlueprint.Lib.N5_3LiftReflection
import IGBlueprint.Lib.N5_3PocketWordAssemble
import IGBlueprint.Lib.N4_5J
import IGBlueprint.Lib.N5_3PairCellGeometry

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
namespace IGBlueprint.Lib.N5_3
open IGBlueprint N6_6Region N4_2 N5_3LiftDivide N5_3LiftGenuine N5_3LiftReflection

/-- The physical pocket chart does not send a finite source point in the
closed half-plane to the global target. -/
theorem pocket_chart_finite {c : Curve} (hc : c.Simple ∧ halfChord c) {p : Pocket}
    (hp : p.ofChord c) {z : ℂ} (hz : z ∈ closure H) : p.chart (pt z) ≠ pole := by
  intro he
  have hZ : pt z ∈ closure half := by
    exact (OnePoint.continuous_coe.continuousOn (s := closure H)).image_closure (mem_image_of_mem pt hz)
  have hcl : p.chart (pt z) ∈ closure (onSphere p.dom) := by
    rw [←N6_6Branch.closed_image hp]
    exact mem_image_of_mem _ hZ
  rw [he] at hcl
  rcases closed_cases hp hcl with h | h | ⟨t,ht,htp⟩
  · obtain ⟨w,_,hw⟩ := h
    exact OnePoint.coe_ne_infty w hw
  · obtain ⟨x,_,hx⟩ := hp.2.2.2.2.2.1 h
    exact OnePoint.coe_ne_infty (x : ℂ) hx
  · have htime : t = 1 := hc.1 (Icc_subset_Icc hp.1 hp.2.2.1 ht) ⟨zero_le_one,le_rfl⟩
      (htp.trans hc.2.2.1.symm)
    have hlast : p.last = 1 := le_antisymm hp.2.2.1 (htime ▸ ht.2)
    have hchart : p.chart pole = pole := by rw [hp.2.2.2.2.1.1.2.2,hlast]; exact hc.2.2.1
    exact OnePoint.coe_ne_infty z (hp.2.2.2.2.1.2 hZ N4_5.pole_mem_closure_half (he.trans hchart.symm))

theorem pocket_coord_closed {c : Curve} (hc : c.Simple ∧ halfChord c) {p : Pocket} (hp : p.ofChord c) :
    ContinuousOn (localCoord p.chart) (closure H) ∧ InjOn (localCoord p.chart) (closure H) := by
  have hsub (z : ℂ) (hz : z ∈ closure H) : pt z ∈ closure half :=
    (OnePoint.continuous_coe.continuousOn (s := closure H)).image_closure (mem_image_of_mem pt hz)
  have hfin (z : ℂ) (hz : z ∈ closure H) := pocket_chart_finite hc hp hz
  have hcont : ContinuousOn (p.chart ∘ pt) (closure H) :=
    hp.2.2.2.2.1.1.1.2.comp OnePoint.continuous_coe.continuousOn hsub
  refine ⟨?_,?_⟩
  · intro z hz
    change ContinuousWithinAt (value ∘ (p.chart ∘ pt)) (closure H) z
    exact ContinuousAt.comp_continuousWithinAt (f := p.chart ∘ pt) (g := value) (N4_5.continuousAt_value (hfin z hz)) (hcont z hz)
  · intro z hz w hw he
    apply OnePoint.coe_injective
    apply hp.2.2.2.2.1.2 (hsub z hz) (hsub w hw)
    rw [←N17_2Chart.pt_value (hfin z hz),←N17_2Chart.pt_value (hfin w hw),show value (p.chart (pt z)) = value (p.chart (pt w)) from he]

private theorem dd_swap {f : ℂ → ℂ} (x y : ℂ) : dd f x y = dd f y x := by
  by_cases h : x = y
  · subst y; rfl
  · rw [dd,if_neg h,dd,if_neg (Ne.symm h)]
    rw [←neg_sub (f x) (f y),←neg_sub x y,neg_div_neg_eq]

private theorem dd_boundary_swap {D : Set ℂ} (hD : Convex ℝ D) (ho : IsOpen D)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D) (hfc : ContinuousOn f (closure D))
    (hfi : InjOn f (closure D)) {b : ℂ × ℂ → ℝ} (hb : ContinuousOn b (D ×ˢ D))
    (hb' : ∀ p ∈ D ×ˢ D, ArgOf (b p) (dd f p.1 p.2))
    {z₀ : ℂ} (hz₀ : z₀ ∈ D) {x y : ℂ} (hx : x ∈ closure D) (hy : y ∈ closure D)
    (hne : x ≠ y) : extendFrom (D ×ˢ D) b (x,y) = extendFrom (D ×ˢ D) b (y,x) := by
  have hs : EqOn (fun p : ℂ × ℂ => b p.swap) b (D ×ˢ D) := by
    refine N5_3LiftBase.arg_lifts_eqOn (hD.prod hD).isPreconnected
      (hb.comp continuous_swap.continuousOn (fun p hp => ⟨hp.2,hp.1⟩)) hb
      (fun p hp => ?_) hb' (z₀ := (z₀,z₀)) ⟨hz₀,hz₀⟩ rfl
    rw [dd_swap p.1 p.2]
    exact hb' p.swap ⟨hp.2,hp.1⟩
  obtain ⟨A,_,hA⟩ := dd_boundary_limit hD ho hf hfc hb hb' hx hy hne
    (fun he => hne (hfi hx hy he))
  obtain ⟨B,_,hB⟩ := dd_boundary_limit hD ho hf hfc hb hb' hy hx hne.symm
    (fun he => hne.symm (hfi hy hx he))
  have hswap : Tendsto (Prod.swap : ℂ × ℂ → ℂ × ℂ) (𝓝[D ×ˢ D] (x,y)) (𝓝[D ×ˢ D] (y,x)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨continuous_swap.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with p hp using ⟨hp.2,hp.1⟩
  have hB' : Tendsto b (𝓝[D ×ˢ D] (x,y)) (𝓝 B) := (hB.comp hswap).congr' (by
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact hs hp)
  have hcl : (x,y) ∈ closure (D ×ˢ D) := by rw [closure_prod_eq]; exact ⟨hx,hy⟩
  have hcl' : (y,x) ∈ closure (D ×ˢ D) := by rw [closure_prod_eq]; exact ⟨hy,hx⟩
  haveI : (𝓝[D ×ˢ D] (x,y)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  rw [extendFrom_eq hcl hA,extendFrom_eq hcl' hB,tendsto_nhds_unique hA hB']

/-- The actual chart derivative lift determines a continuous divided
difference lift whose finite genuine-base boundary values are zero. -/
theorem actual_pocket_dd_lift {c : Curve} (hc : c.Simple ∧ halfChord c) {p : Pocket} (hp : p.ofChord c) :
    ∃ b : ℂ × ℂ → ℝ,
      ContinuousOn b (H ×ˢ H) ∧
      (∀ z ∈ H ×ˢ H, ArgOf (b z) (dd (localCoord p.chart) z.1 z.2)) ∧
      (∀ z ∈ H, b (z,z) = p.arg z) ∧
      ∀ {x y : ℝ}, x ∈ p.side.ray → y ∈ p.side.ray → x ≠ y →
        extendFrom (H ×ˢ H) b ((x : ℂ),(y : ℂ)) = 0 := by
  obtain ⟨hfd,hfm,hfi,_,_⟩ := N4_5J.pocket_facts hp
  obtain ⟨hfc,hfic⟩ := pocket_coord_closed hc hp
  obtain ⟨b,hb,hb',hdiag⟩ := exists_dd_lift InteractingSLE.convex_H N1_1.isOpen_H
    (z₀ := Complex.I) (by simp [H,QuantumZipper.H]) hfd hfi
    (fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn N1_1.isOpen_H hfd hfi hz) hp.2.2.2.2.2.2.2.2.2.1
  refine ⟨b,hb,hb',hdiag,?_⟩
  have hbase (x : ℝ) (hx : x ∈ p.side.ray) : (localCoord p.chart x).im = 0 := by
    rw [show localCoord p.chart x = value (p.chart (realPt x)) from rfl,(N4_5ZE.base_pt hp hx).1]
    exact Complex.ofReal_im _
  have hmono : StrictMonoOn (fun t : ℝ => (localCoord p.chart t).re) p.side.ray :=
    pocket_atReal_strictMono hp
  have hdiag0 (x : ℝ) (hx : x ∈ p.side.ray) :
      Tendsto b (𝓝[H ×ˢ H] ((x : ℂ),(x : ℂ))) (𝓝 0) := by
    obtain ⟨δ,hδ,hδsub⟩ := Metric.isOpen_iff.1 (N3_2.ray_open p.side) x hx
    have hI (t : ℝ) (ht : t ∈ Ioo (x-δ) (x+δ)) : t ∈ p.side.ray := by
      apply hδsub
      rw [mem_ball,Real.dist_eq,abs_lt]
      exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
    refine dd_genuine_diagonal_limit hb hb' hdiag hδ
      (hfc.mono fun z hz => ?_) (hfd.mono inter_subset_right) (fun z hz hi => hfm hi)
      (fun t ht => hbase t (hI t ht)) (hmono.mono hI) (hp.2.2.2.2.2.2.2.2.2.2 x hx)
    change z ∈ closure {z : ℂ | 0 < z.im}
    rw [Complex.closure_setOfPred_lt_im 0]
    exact hz.2
  intro x y hx hy hne
  let u := min x y
  let v := max x y
  have huv : u < v := min_lt_max.mpr hne
  have hI : Icc u v ⊆ p.side.ray :=
    (N4_5ZE.convex_ray _).ordConnected.uIcc_subset hx hy
  have hm : (u+v)/2 ∈ Ioo u v := ⟨by linarith,by linarith⟩
  have hz (t : ℝ) (_ : t ∈ Icc u v) : (t : ℂ) ∈ closure H := by
    change (t : ℂ) ∈ closure {z : ℂ | 0 < z.im}
    rw [Complex.closure_setOfPred_lt_im 0]
    simp
  have hzero := genuine_real_base_lift_zero InteractingSLE.convex_H N1_1.isOpen_H hfd hfc hfic hb hb'
    hz (fun t ht => hbase t (hI ht)) (hmono.mono hI) hm (hdiag0 _ (hI (Ioo_subset_Icc_self hm)))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hzero x (by simp [u,v,min_eq_left hlt.le,max_eq_right hlt.le,hlt.le])
      y (by simp [u,v,min_eq_left hlt.le,max_eq_right hlt.le,hlt.le]) hlt
  · have he : extendFrom (H ×ˢ H) b ((x:ℂ),(y:ℂ)) = extendFrom (H ×ˢ H) b ((y:ℂ),(x:ℂ)) :=
      dd_boundary_swap InteractingSLE.convex_H N1_1.isOpen_H hfd hfc hfic hb hb'
        (z₀ := Complex.I) (by simp [QuantumZipper.H]) (hz x (by simp [u,v,hgt.le]))
        (hz y (by simp [u,v,hgt.le])) (by exact_mod_cast hne)
    rw [he]
    exact hzero y (by simp [u,v,min_eq_right hgt.le,max_eq_left hgt.le,hgt.le])
      x (by simp [u,v,min_eq_right hgt.le,max_eq_left hgt.le,hgt.le]) hgt

end IGBlueprint.Lib.N5_3
