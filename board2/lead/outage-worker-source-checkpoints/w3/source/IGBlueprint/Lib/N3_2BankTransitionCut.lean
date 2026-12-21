import IGBlueprint.Lib.N3_2BankOrder
import IGBlueprint.Lib.N3_2GapBoundary

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE QuantumZipper
open IGBlueprint.Lib.N5_3 IGBlueprint.Lib.N4_5J

/-- The actual curve bank before an exposed cut shares the normalized
winding of the finite Loewner chart. The interval includes the
entry corner and a point on the genuine real base. -/
theorem gap_transition_before_cut {c : Curve} (hc : c.Simple ∧ halfChord c)
    {p : Pocket} (hp : p.ofChord c) {W : ℝ→ℝ} {η : ℝ→ℂ}
    (htr : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0=0)
    {t : ℝ} (ht : 0≤t) (hsub : points p.dom⊆H\fwdHull W t)
    {s r : ℝ} (hr : 0<r)
    (hcut : ∀ u∈Icc 0 s,∀ v : ℂ,c.run u=pt v→v∉H\fwdHull W t)
    (hbefore : Function.invFunOn c.run unitInterval
      (p.chart (realPt (p.side.opp.sign*r)))≤s)
    {x : ℝ} (hx : p.side.opp.sign*x<r) :
    Tendsto (fun z=>(logDerivFwd W t (localCoord p.chart z)).im+p.arg z)
      (𝓝[H] (x:ℂ)) (𝓝 0) := by
  let I := {a : ℝ | p.side.opp.sign*a<r}
  have hIo : IsOpen I := isOpen_lt (continuous_const.mul continuous_id) continuous_const
  have hIc : IsPreconnected I := by
    have he : I=p.side.select (Iio r) (Ioi (-r)) := by
      cases h : p.side <;> ext a <;> simp [I,h,Side.opp,Side.sign,Side.select] <;> linarith
    rw [he]; cases p.side <;> exact isPreconnected_Iio <|> exact isPreconnected_Ioi
  have hsign : p.side.opp.sign*p.side.opp.sign=1 := by cases p.side <;> norm_num [Side.opp,Side.sign]
  have hanchor : p.side.sign∈I := by cases p.side <;> simp [I,Side.opp,Side.sign] <;> linarith
  have hanchorRay : p.side.sign∈p.side.ray := by cases p.side <;> norm_num [Side.ray,Side.sign]
  refine calibrated_gap_transition hp htr hW hW0 ht hsub hIo hIc ?_ hanchor hanchorRay x hx
  intro a ha
  have hacl : (a:ℂ)∈closure IGBlueprint.H := by
    change _∈closure {z : ℂ | 0<z.im}; rw [Complex.closure_setOfPred_lt_im]; simp
  let v := localCoord p.chart (a:ℂ)
  have hv : pt v=p.chart (realPt a) := N17_2Chart.pt_value (pocket_chart_finite hc hp hacl)
  refine ⟨v,?_,(((pocket_coord_closed hc hp).1 _ hacl).mono subset_closure).tendsto⟩
  by_cases hb : a∈p.side.ray
  · have hreal := (N4_5ZE.base_pt hp hb).1
    rw [hreal] at hv
    have h := congrArg (fun z : Sph=>(value z).im) hv
    have him : v.im=0 := by simpa [realPt] using h
    exact fun h=> (lt_irrefl 0) (him ▸ h.1)
  · let b := p.side.opp.sign*a
    have hb0 : 0≤b := by
      cases hs : p.side <;> simp [hs,Side.opp,Side.sign,Side.ray,b] at hb ⊢ <;> linarith
    have hbR : b<r := ha
    have hba : p.side.opp.sign*b=a := by dsimp [b];rw [←mul_assoc,hsign,one_mul]
    let g := Function.invFunOn c.run unitInterval
    have htime : g (p.chart (realPt a))≤s := by
      have h := pocket_curve_bank_order hc.1 hp hb0 hr.le hbR
      rw [hba] at h
      exact h.le.trans hbefore
    have hbank : p.chart (realPt a)∈c.run '' unitInterval := by
      by_cases ha0 : a=0
      · rw [ha0,show realPt 0=pt 0 from rfl,hp.2.2.2.2.1.1.2.1]
        exact mem_image_of_mem _ ⟨hp.1,hp.2.1.le.trans hp.2.2.1⟩
      · have haopp : a∈p.side.opp.ray := by
          cases hs : p.side <;> simp [hs,Side.ray,Side.opp,Side.sign] at hb ⊢ <;>
            rcases lt_or_gt_of_ne ha0 with h|h <;> linarith
        have he : p.chart (realPt a)∈bank p.chart p.side.opp :=
          ⟨_,⟨a,haopp,rfl⟩,rfl⟩
        rw [hp.2.2.2.2.2.2.2.1,N15_1.openTrace_part' hc.1 hp.1 hp.2.1 hp.2.2.1] at he
        exact image_mono (fun u hu=>show u∈unitInterval from
          ⟨hp.1.trans hu.1.le,hu.2.le.trans hp.2.2.1⟩) he
    obtain ⟨u,hu,he⟩ := hbank
    rw [←he,hc.1.leftInvOn_invFunOn hu] at htime
    exact hcut u ⟨hu.1,htime⟩ v (he.trans hv.symm)

end IGBlueprint.Lib.N3_2
