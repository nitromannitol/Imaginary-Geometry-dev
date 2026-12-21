import IGBlueprint.Lib.N4_1ProtectedChartGeometry
import IGBlueprint.Lib.N4_1CanonicalChartRead
import IGBlueprint.Lib.N4_1ActualLocalChart
import IGBlueprint.Lib.N4_1CompositePointClearance
import IGBlueprint.Lib.N4_1ActualLocalRegion
import IGBlueprint.Lib.N4_1ActualContactData

/-! Each prefix of the protected record has its exact retargeted hull
and a protected real interval for evaluating the canonical chart. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1
variable {W : ℝ → ℝ} {T : ℝ≥0} {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}

def ProtectedChartGeometry.C (p : ProtectedChartGeometry W T a l r K φ) : ℝ → ℝ :=
  clk (rate a (fun t => W t) p.vk)

theorem ProtectedChartGeometry.clock_mem (p : ProtectedChartGeometry W T a l r K φ)
    {t : ℝ} (ht : t∈Icc 0 (T:ℝ)) : p.C t∈Icc 0 (p.C T) := by
  have hR := (p.pull.sep.isSep_of_lt (ENNReal.coe_lt_coe.2 p.hTS)).isRate p.pull.pos
  exact ⟨hR.clk_nonneg ht,(hR.clk_le_clk ht ⟨T.coe_nonneg,le_rfl⟩).2 ht.2⟩

theorem ProtectedChartGeometry.prefix (p : ProtectedChartGeometry W T a l r K φ)
    {t : ℝ≥0} (ht : t≤T) :
    (∀ u∈Icc 0 (p.C t), p.V u=newDrv a (fun s => W s) p.vk u.toNNReal) ∧
    fwdHull p.V (p.C t)=Sec7.targetChange a '' fwdHull W t ∧
    Disjoint (closure K) (closure (fwdHull p.V (p.C t))) ∧
    (∀ z∈H\fwdHull W t, gmap p.V (p.C t) (Sec7.targetChange a z)=
      mobC a (fun s => W s) p.vk t (gmap W t z)) := by
  have hc := p.clock_mem ⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht⟩
  obtain ⟨hh,_,he⟩ := actual_passive_conjugation p.hTS p.pull p.Veq p.Vhull ht
  exact ⟨fun u hu => p.Veq u ⟨hu.1,hu.2.trans hc.2⟩,hh,
    p.disjoint.mono_right (closure_mono ((QuantumZipper.fwdHull_mono (W:=p.V)).1 hc.2)),he⟩

theorem ProtectedChartGeometry.canonical_eq (hW : Continuous W)
    (p : ProtectedChartGeometry W T a l r K φ) (hK : IsHPHull K)
    {t : ℝ≥0} (ht : t≤T) :
    canonicalChart a K (fun s => W s) t =
      reflectMapOut (mapOut (obstacle p.V K (p.C t))) ∘ mobC a (fun s => W s) p.vk t := by
  obtain ⟨he,hh,hd,_⟩ := p.prefix ht
  have hh' : fwdHull (fun s : ℝ => W s.toNNReal) t=fwdHull W t :=
    InteractingSLE.fwdHull_eq_of_eqOn t.coe_nonneg (lt_add_one (t:ℝ))
      (fun s hs => by rw [Real.coe_toNNReal _ hs.1])
  exact canonicalChart_eq (hW.comp NNReal.continuous_coe) (ht.trans_lt p.hTS) p.pull
    he (hh.trans (congrArg (fun H => Sec7.targetChange a '' H) hh'.symm)) hK hd

set_option maxHeartbeats 500000 in
theorem ProtectedChartGeometry.point_clear (hW : Continuous W) (p : ProtectedChartGeometry W T a l r K φ)
    (hlr : l<r) (hra : r<a) (hK : IsHPHull K) (hφ : IsMapOut K φ)
    {t : ℝ≥0} (ht : t≤T) {q : ℝ} (hq : q∈Icc (gmap W t l).re (gmap W t r).re) :
    q≠p.vk t ∧ ∃ ε>0, Disjoint (ball (mobC a (fun s => W s) p.vk t (q:ℂ)) ε)
      (obstacle p.V K (p.C t)) := by
  have htI : (t:ℝ)∈Icc 0 (T:ℝ) := ⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht⟩
  have hc := p.clock_mem htI
  have hR := passive_interval_actual hW p.Vcont p.pull.pos hlr hra p.pull
    (ENNReal.coe_lt_coe.2 (ht.trans_lt p.hTS)) hc.1
    (isForwardSol_restrict p.leftFlow t.coe_nonneg htI.2)
    (isForwardSol_restrict p.rightFlow t.coe_nonneg htI.2)
    (isForwardSol_restrict p.anchorFlow t.coe_nonneg htI.2)
    (isForwardSol_restrict p.targetLeft hc.1 hc.2)
    (isForwardSol_restrict p.targetRight hc.1 hc.2) (p.prefix ht).2.2.2
  have hqn : q≠p.vk t := (hq.2.trans_lt hR.2.1).ne
  have hspos : ∀ u∈Icc 0 (p.C T), 0≤p.s u := fun u hu => by
    rw [←p.szero]
    exact p.smono.monotoneOn ⟨le_rfl,hc.1.trans hc.2⟩ hu hu.1
  obtain ⟨ε,hε,η,hη,hO,_,hint,_,_,_,_,hcl⟩ :=
    actual_local_composite_chart hW p.Vcont p.Vzero p.Ucont hlr hra p.hTS p.pull p.Veq p.Vhull
      p.leftFlow p.rightFlow p.anchorFlow p.targetLeft p.targetRight hK hφ p.disjoint p.scont
      hspos p.imageHull p.conjugation p.δpos p.clearance ht
  refine ⟨hqn,mobC_clear_ball p.pull.pos hO (hcl t ⟨htI,mem_closedBall_self hε.le⟩)
      (hint ⟨q,hq,rfl⟩) ?_⟩
  rw [Real.toNNReal_coe]
  exact fun e => hqn (ofReal_injective e)

end IGBlueprint.Lib.N4_1

/-! The canonical moving chart admits the actual open space-time
region and continuous evaluations through the closed record. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1
variable {W : ℝ → ℝ} {T : ℝ≥0} {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}

theorem ProtectedChartGeometry.s_nonneg (p : ProtectedChartGeometry W T a l r K φ) :
    ∀ u∈Icc 0 (p.C T), 0≤p.s u := by
  intro u hu
  rw [←p.szero]
  exact p.smono.monotoneOn ⟨le_rfl,hu.1.trans hu.2⟩ hu hu.1

set_option maxHeartbeats 500000 in
theorem ProtectedChartGeometry.scaled_region (hW : Continuous W) (hW0 : W 0=0)
    (p : ProtectedChartGeometry W T a l r K φ) (hl : l<0) (hr : 0<r) (hra : r<a)
    (hK : IsHPHull K) (hφ : IsMapOut K φ) {k : ℝ} (hk : 0<k) (y : ℝ) :
    let F := fun t : ℝ≥0 => canonicalChart a K (fun u => W u) (min t T)
    let f := fun t x => ((F t ((k*x:ℝ):ℂ)).re-y)/k
    let d := fun t x => (deriv (F t) (k*x:ℝ)).re
    let h := fun t x => k*(deriv (deriv (F t)) (k*x:ℝ)).re/2
    let j := fun t x => k^2*(deriv (deriv (deriv (F t))) (k*x:ℝ)).re/2
    let v := fun p : ℝ≥0 × ℝ => (chartVelocity (F p.1) (W (min p.1 T : ℝ≥0)) (k*p.2:ℝ)).re/k
    ∃ O, RealChartRegion T f d h j v O ∧ ∀ t∈Icc 0 T, (t,W t/k)∈O := by
  intro F f d h j v
  have hlr := hl.trans hr
  have hwb := (canonical_force_bounds hW hW0 T.coe_nonneg hl hr p.leftFlow p.rightFlow).1
  have hw : ∀ t∈Icc 0 (T:ℝ), W t∈Icc (gmap W t l).re (gmap W t r).re :=
    fun t ht => Ioo_subset_Icc_self (hwb t ht)
  obtain ⟨O,hO,hgraph⟩ := actual_scaled_open_region hW p.Vcont p.Vzero p.Ucont hlr hra
    p.hTS p.pull p.Veq p.Vhull p.leftFlow p.rightFlow p.anchorFlow p.targetLeft p.targetRight
    hK hφ p.disjoint p.scont p.szero p.smono p.s_nonneg p.imageHull p.conjugation p.δpos p.clearance
    hw hw hk y p.driver p.clock
  let A := fun t : ℝ≥0 => reflectMapOut (mapOut (obstacle p.V K (p.C (min t T : ℝ≥0)))) ∘
    mobC a (fun u => W u) p.vk (min t T : ℝ≥0)
  have hA : A=F := funext fun t => (p.canonical_eq hW hK (min_le_right t T)).symm
  change RealChartRegion T
    (fun t x => ((A t ((k*x:ℝ):ℂ)).re-y)/k)
    (fun t x => (deriv (A t) (k*x:ℝ)).re)
    (fun t x => k*(deriv (deriv (A t)) (k*x:ℝ)).re/2)
    (fun t x => k^2*(deriv (deriv (deriv (A t))) (k*x:ℝ)).re/2)
    (fun p : ℝ≥0 × ℝ => (chartVelocity (A p.1) (W (min p.1 T : ℝ≥0)) (k*p.2:ℝ)).re/k) O at hO
  rw [hA] at hO
  exact ⟨O,hO,fun t ht => by simpa only [min_eq_left ht.2] using hgraph t ht⟩

end IGBlueprint.Lib.N4_1

/-! The same canonical chart reads the retained force even through
collisions; the divided-difference correction extends continuously. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1
variable {W : ℝ → ℝ} {T : ℝ≥0} {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}

set_option maxHeartbeats 500000 in
theorem ProtectedChartGeometry.contact (hW : Continuous W) (hW0 : W 0=0)
    (p : ProtectedChartGeometry W T a l r K φ) (hl : l<0) (hr : 0<r) (hra : r<a)
    (hK : IsHPHull K) (hφ : IsMapOut K φ)
    {X : ℝ → ℝ} (hXc : Continuous X)
    (hX : ∀ t∈Icc 0 (T:ℝ), X t∈Icc (gmap W t l).re (gmap W t r).re) :
    let F := fun t : ℝ => canonicalChart a K (fun u => W u) t.toNNReal
    ContinuousOn (fun t => driverCorrection (F t) (W t) (X t)) (Icc 0 (T:ℝ)) ∧
    (∀ t∈Icc 0 (T:ℝ), W t≠X t → F t (W t)≠F t (X t)) ∧
    (∀ t∈Icc 0 (T:ℝ), (F t (X t)).im=0) ∧
    ContinuousOn (fun t => (F t (X t)).re) (Icc 0 (T:ℝ)) := by
  intro F
  have hlr := hl.trans hr
  have hw : ∀ t∈Icc 0 (T:ℝ), W t∈Icc (gmap W t l).re (gmap W t r).re :=
    fun t ht => Ioo_subset_Icc_self ((canonical_force_bounds hW hW0 T.coe_nonneg hl hr
      p.leftFlow p.rightFlow).1 t ht)
  have hXp : ∀ t∈Icc 0 (T:ℝ), X t≠p.vk t.toNNReal := by
    intro t ht
    have hx : X t∈Icc (gmap W (t.toNNReal:ℝ) l).re (gmap W (t.toNNReal:ℝ) r).re := by
      rw [Real.coe_toNNReal _ ht.1]
      exact hX t ht
    exact (p.point_clear hW hlr hra hK hφ (Real.toNNReal_le_iff_le_coe.2 ht.2) hx).1
  let A := fun t : ℝ => reflectMapOut (mapOut (obstacle p.V K (p.C t))) ∘ mobC a (fun u => W u) p.vk t
  have ha : ∀ t∈Icc 0 (T:ℝ), deriv (A t) (W t)≠0 := by
    intro t ht he
    have h := (p.driver t ht).2.1
    change 0<(deriv (A t) (W t)).re at h
    rw [he,zero_re] at h
    exact lt_irrefl _ h
  obtain ⟨hc,hn,hreal,hv⟩ := actual_local_contact_data hW p.Vcont p.Vzero p.Ucont hlr hra
    p.hTS p.pull p.Veq p.Vhull p.leftFlow p.rightFlow p.anchorFlow p.targetLeft p.targetRight hK hφ
    p.disjoint p.scont p.s_nonneg p.imageHull p.conjugation p.δpos p.clearance hw hXc hX hXp p.obstacleHull ha
  have hEq : ∀ t∈Icc 0 (T:ℝ), F t=A t := by
    intro t ht
    have he := p.canonical_eq hW hK (Real.toNNReal_le_iff_le_coe.2 ht.2)
    simpa only [F,A,Real.coe_toNNReal _ ht.1] using he
  refine ⟨hc.congr (fun t ht => by rw [hEq t ht]),
    fun t ht he => by rw [hEq t ht]; exact hn t ht he,
    fun t ht => by rw [hEq t ht]; exact hreal t ht,
    hv.congr (fun t ht => by rw [hEq t ht])⟩

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.ProtectedChartGeometry.contact
