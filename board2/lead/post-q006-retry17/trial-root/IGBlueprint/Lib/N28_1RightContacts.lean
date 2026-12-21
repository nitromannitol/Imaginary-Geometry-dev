import IGBlueprint.Lib.N28_1BankContactStep
import IGBlueprint.Lib.N23_1WindowStep

/-! Q011 B. Simplicity of the new trace forces each circle contact
of a short local chart to hit the still-unvisited original bank.
The opposite-direction local contact would project to the old trace,
and is thus excluded. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N28_1RightContacts

open N23_1 RadSew

theorem contacts_right_of_simple {W g : Angle} {s t : ℝ≥0} {pole y T b : ℝ} {k : ℤ}
    (hW : Continuous W) (hg : ∀ r≤ s+t,diskGenerated W r)
    (htT : (t:ℝ)<T) (hgeom : RadialWindowGeometry (shiftW W s) pole y (g s) T)
    (hy : y∈Icc (Real.pi/2) (3*Real.pi/2)) (hpole : pole=W s+y+2*Real.pi*k)
    (hgap : g s∈Icc 0 (2*Real.pi))
    (hcap : ∀ r≤t,|(radialCoverTip (shiftW W s) r).re-W s|<Real.pi/4)
    (hI : InjOn (radialTip W) (Icc 0 (s+t)))
    (hOldRest : ∀ θ∈Icc (W s) (W s+2*Real.pi),θ∉Ioo (W s+g s) b→
      radialInv W s (cis θ)∈radialTip W '' Icc 0 s) :
    let L := radialCoverTip (shiftW W s)
    (∀ r∈Ioc 0 t,(L r).im=0→(L r).re∈Ioo (W s+g s) b ∧
      (L r).re<W s+2*Real.pi) ∧
    ∀ r∈Ioc 0 t,(L r).im=0→∀ v<r,(L v).im=0→(L v).re<(L r).re := by
  let U := shiftW W s
  let L := radialCoverTip U
  have hUc := continuous_shiftW hW s
  have hU0 : U 0=W s := by simp [U,shiftW]
  have hgen (r : ℝ≥0) (hr : r≤t) : diskGenerated U r := hgeom.1 r ((NNReal.coe_le_coe.2 hr).trans htT.le)
  have hgeom' : RadialWindowGeometry U pole y (g s) (t:ℝ) := by
    refine ⟨fun r hr=>hgen r (NNReal.coe_le_coe.1 hr),?_,?_,?_⟩
    · exact hgeom.2.1.mono (fun r hr=>hr.trans htT.le)
    · exact fun r hr=>hgeom.2.2.1 r (hr.trans htT.le)
    · obtain ⟨side,hs,hrec⟩ := hgeom.2.2.2
      exact ⟨side,hs,fun r hr0 hr hrc=>hrec r hr0 (hr.trans htT.le) hrc⟩
  have hnot (r : ℝ≥0) (hr : r∈Ioc 0 t) : radialTip W (s+r)∉radialTip W '' Icc 0 s := by
    rintro ⟨v,hv,he⟩
    have heq := hI ⟨hv.1,hv.2.trans le_self_add⟩ ⟨bot_le,add_le_add_left hr.2 s⟩ he
    exact (not_lt_of_ge hv.2) (heq.symm ▸ lt_add_of_pos_right s hr.1)
  have hread (r : ℝ≥0) (hr : r≤t) (hreal : (L r).im=0) :
      radialTip W (s+r)=radialInv W s (cis (L r).re) := by
    rw [radialTip_add hW (hg s le_self_add).1 (hgen r hr).1,
      radialTip_eq_cis_of_cover_real hUc (hgen r hr) hreal]
  obtain ⟨_,side,hrec⟩ := radialCoverTip_contact_order (W:=U) (k:=k) hUc hgeom' hy
    (by rw [hU0]; exact hpole) hgap (by rw [hU0];exact hcap)
  cases side with
  | right =>
    have hrec' (r : ℝ≥0) (hr : r∈Ioc 0 t) (hreal : (L r).im=0) :
        W s+g s<(L r).re ∧ ∀ v<r,(L v).im=0→(L v).re<(L r).re := by
      simpa [Side.sign,Side.select,hU0,U,shiftW] using hrec r hr.1 hr.2 hreal
    refine ⟨?_,fun r hr hreal=>(hrec' r hr hreal).2⟩
    intro r hr hreal
    have hRv := (hrec' r hr hreal).1
    have hcap' := abs_lt.1 (hcap r hr.2)
    have hhigh : (L r).re<W s+2*Real.pi := by linarith [hcap'.2,Real.pi_pos]
    refine ⟨?_,hhigh⟩
    by_contra hn
    exact hnot r hr (hread r hr.2 hreal ▸ hOldRest _ ⟨by linarith [hRv,hgap.1],hhigh.le⟩ hn)
  | left =>
    have hfalse (r : ℝ≥0) (hr : r∈Ioc 0 t) (hreal : (L r).im=0) : False := by
      have hrec' := hrec r hr.1 hr.2 hreal
      simp [Side.sign,Side.select,hU0,U,shiftW,neg_mul,one_mul,neg_lt_neg_iff] at hrec'
      let v := (L r).re+2*Real.pi
      have hcap' := abs_lt.1 (hcap r hr.2)
      have hv : v∈Icc (W s) (W s+2*Real.pi) := by dsimp [v];constructor <;> linarith [hgap.2,hrec'.1,Real.pi_pos,hcap'.1]
      have hnotv : v∉Ioo (W s+g s) b := fun hv'=>by dsimp [v] at hv';linarith [hv'.1,hrec'.1]
      have he : cis v=cis (L r).re := by dsimp [v];rw [N74_1Full.cis_add_two_pi]
      have h := hOldRest v hv hnotv
      rw [he,←hread r hr.2 hreal] at h
      exact hnot r hr h
    exact ⟨fun r hr hreal=>(hfalse r hr hreal).elim,fun r hr hreal=>(hfalse r hr hreal).elim⟩

end IGBlueprint.Lib.N28_1RightContacts

#print axioms IGBlueprint.Lib.N28_1RightContacts.contacts_right_of_simple
