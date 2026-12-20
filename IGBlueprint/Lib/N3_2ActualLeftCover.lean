import IGBlueprint.Lib.N3_2ActualFree
import IGBlueprint.Lib.N5_3GeneralPaste
import IGBlueprint.Lib.N6_6Pocket
import IGBlueprint.Lib.N9_8U

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE InteractingSLE.Supp9B N6_6Region

/-- If the real mark is in the closure of an actual component, that
component is the normalized physical pocket incident to the mark. -/
theorem component_eq_incident {c : Curve} {x : ℝ} {p : Pocket} (hp : N9_8.ispec c x p)
    {z : ℂ} (hz : z∈IGBlueprint.H \ c.finiteTrace)
    (hx : (x:ℂ)∈closure (connectedComponentIn (IGBlueprint.H \ c.finiteTrace) z)) :
    z∈points p.dom := by
  obtain ⟨r,hr0,hr⟩ := N9_8.exists_ball hp
  obtain ⟨u,huB,huC⟩ := mem_closure_iff.1 hx (Metric.ball (x:ℂ) r) Metric.isOpen_ball (Metric.mem_ball_self hr0)
  have hu := N9_8.halfDisk_sub_dom hp hr0 hr ⟨huB,(connectedComponentIn_subset _ _ huC).1⟩
  obtain ⟨w,hw,he⟩ := hp.1.2.2.2.1
  rw [he] at hu ⊢
  rw [connectedComponentIn_eq hu,←connectedComponentIn_eq huC]
  exact mem_connectedComponentIn hz

/-- Closed right-side ordering forces the left curve to pass through every
negative real contact of the right curve. -/
theorem left_contains_real_contacts {L R : ℝ≥0→ℂ} (hL : IsProperCurve L) (hL0 : L 0=0)
    (hOrder : range R⊆closedRightSide L) :
    ∀ x∈Side.left.ray, (x:ℂ)∈range R → (x:ℂ)∈range L := by
  intro x hx hr
  by_contra h
  have hneg : x<0 := by simpa [Side.ray,Side.sign] using hx
  exact Theorem14.SB.notMem_closedRightSide_of_mem_leftSide hL hL0
    (Theorem14.SB.ofReal_mem_leftSide' hL hL0 hneg h) (hOrder hr)

/-- Every point of the left actual path is either a genuine holder contact
or lies in the closure of one physical left pocket. -/
theorem actual_left_pocket_cover {L R : ℝ≥0→ℂ} (hL : IsProperCurve L) (hR : IsProperCurve R)
    (hL0 : L 0=0) (hR0 : R 0=0)
    (hOrd : range L⊆closedLeftSide R)
    (hav : Disjoint (completedTrace L ⊤).realTrace Side.right.ray) :
    let c := completedTrace R ⊤
    let y := completedTrace L ⊤
    y.trace⊆(c.trace ∩ N5_3.sideShore .left) ∪
      ⋃ p : Pocket,⋃ (_ : p.ofChord c ∧ p.side=.left),closure (onSphere p.dom) := by
  intro c y
  have hc : c.Simple ∧ halfChord c := by
    dsimp [c]
    rw [completedTrace_eq_properChord hR]
    exact ⟨N15_1.chordOf_simple hR,N15_1.chordOf_halfChord hR hR0⟩
  have hcF : c.finiteTrace=range R := by
    dsimp [c]
    rw [completedTrace_eq_properChord hR,N15_1.chordOf_finiteTrace]
  have hyF : y.finiteTrace=range L := by
    dsimp [y]
    rw [completedTrace_eq_properChord hL,N15_1.chordOf_finiteTrace]
  have hput {z : Sph} {p : Pocket} (hp : p.ofChord c) (hs : p.side=.left)
      (hz : z∈closure (onSphere p.dom)) : z∈(c.trace ∩ N5_3.sideShore .left) ∪
        ⋃ p : Pocket,⋃ (_ : p.ofChord c ∧ p.side=.left),closure (onSphere p.dom) :=
    Or.inr (mem_iUnion.2 ⟨p,mem_iUnion.2 ⟨⟨hp,hs⟩,hz⟩⟩)
  intro z hz
  by_cases hzc : z∈c.trace
  · by_cases hs : z∈N5_3.sideShore .left
    · exact Or.inl ⟨hzc,hs⟩
    obtain ⟨t,ht,rfl⟩ := hzc
    obtain ⟨p,hp,hside,hi⟩ := N5_3.interval_exists hc ht (show t∉N5_3.sideContacts .left c from fun h=>hs h.2)
    exact hput hp hside ((run_mem hp hc.1 ht).2 (Ioo_subset_Icc_self hi))
  have hzP : z≠pole := by
    intro h
    apply hzc
    rw [h,←hc.2.2.1]
    exact N9_8.run_mem_trace c 1
  obtain ⟨w,rfl⟩ := OnePoint.ne_infty_iff_exists.mp hzP
  have hw : w∈range L := hyF ▸ (show w∈y.finiteTrace from hz)
  have hwr : w∉range R := fun h=>hzc (show w∈c.finiteTrace from hcF.symm ▸ h)
  have hord := hOrd hw
  obtain ⟨t,rfl⟩ := hw
  by_cases hH : L t∈QuantumZipper.H
  · have hleft : L t∈leftSide R := by
      rcases hord with h|h
      · exact h
      · rcases h with h|h
        · exact (hwr h).elim
        · rw [hR0] at h
          exact (not_lt_of_ge h.2 (show 0<(L t).im from hH)).elim
    obtain ⟨hzH,x,hx,hxn,hxC⟩ := Theorem14.SB.leftSide_inter_H_subset_leftSideOf hR hR0 ⟨hleft,hH⟩
    obtain ⟨p,hp⟩ := N6_6Pocket.exists_ispec hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
      (fun h=>hxn (hcF ▸ (show (x:ℂ)∈c.finiteTrace from h)))
    have hside : p.side=.left := N6_6.side_eq_of_sign (N6_6.ispec_sign hp) (by simp [Side.sign]; linarith)
    rw [←hcF] at hxC hzH
    exact hput hp.1 hside (subset_closure ⟨L t,component_eq_incident hp hzH hxC,rfl⟩)
  · have him : (L t).im=0 := le_antisymm (le_of_not_gt hH) (hL.2.2.1 t)
    have hre : ((L t).re:ℂ)=L t := by apply Complex.ext <;> simp [him]
    have hneg : (L t).re<0 := by
      rcases lt_trichotomy (L t).re 0 with h|h|h
      · exact h
      · exact (hwr ⟨0,by rw [hR0,←hre,h,Complex.ofReal_zero]⟩).elim
      · exact (Set.disjoint_left.1 hav (show (L t).re∈y.realTrace from by
            change pt (((L t).re:ℝ):ℂ)∈y.trace
            rw [hre]
            exact hz) (by simpa [Side.ray,Side.sign] using h)).elim
    have hx : realPt (L t).re∉c.trace := by
      change pt (((L t).re:ℝ):ℂ)∉c.trace
      rwa [hre]
    obtain ⟨p,hp⟩ := N6_6Pocket.exists_ispec hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hx
    have hside : p.side=.left := N6_6.side_eq_of_sign (N6_6.ispec_sign hp) (by simp [Side.sign]; linarith)
    apply hput hp.1 hside
    have h := base_closure hp.1 hp.2.1
    change pt (((L t).re:ℝ):ℂ)∈closure (onSphere p.dom) at h
    rwa [hre] at h

end IGBlueprint.Lib.N3_2
