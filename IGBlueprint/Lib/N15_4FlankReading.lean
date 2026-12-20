import IGBlueprint.Lib.N5_2PocketBoundaryRead
import IGBlueprint.Lib.N5_2Ready

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N15_4
open IGBlueprint InteractingSLE InteractingSLE.PiecewiseConstantBoundaryData N5_2

/-- In the gap between the incident left force image and the stopped
opening, the stopped word reads the unweighted negative flank. -/
theorem unweighted_flank {k : ℝ} {w : Word} {z : ℝ} (hz : z<0)
    (hL : ∀ i,w.xL i<z) (hR : ∀ j,0 ≤ w.xR j) :
    w.heights k z= -lam k ∧ z∉w.marks := by
  constructor
  · unfold Word.heights InteractingSLE.forceBoundaryData
    rw [if_pos hz]
    have he : Finset.univ.filter (fun i=>z<w.xL i)=∅ := Finset.filter_eq_empty_iff.mpr (fun i _=>not_lt_of_ge (hL i).le)
    rw [he,Finset.sum_empty,add_zero,mul_one] <;> rfl
  · rintro (he|⟨i,he⟩|⟨j,he⟩)
    · exact hz.ne he
    · exact (hL i).ne he
    · exact hz.not_ge (he ▸ hR j)

/-- After recentering at a seed to the left of a constant negative flank,
the flank has cumulative weight -2, in the boundary-landing range for 0<k<4. -/
theorem flank_reading {k p₀ l r : ℝ} (hk : flowing k) (hpl : p₀<l) (hlr : l<r)
    {D : Steps} (hD : D.valid) (hh : ∀ y∈Ioo l r,D.value y= -lam k) :
    let J := Ioo (l-p₀) (r-p₀)
    let w := D.word k p₀ 0
    OpenReading w .right J (-2) ∧ Disjoint J w.marks ∧ (-2:ℝ)∈Ioo (crit k) (avoid k) := by
  intro J w
  have hL : 0<lam k := Sec4.sleLambda_pos hk.1
  have hphys (x : ℝ) (hx : x∈J) : p₀+x∈Ioo l r := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hpos (x : ℝ) (hx : x∈J) : 0<x := by linarith [hx.1]
  refine ⟨⟨isOpen_Ioo,isConnected_Ioo (by linarith),fun x hx=>by simpa [Side.ray,Side.sign] using hpos x hx,?_⟩,?_,?_⟩
  · intro x hx
    have hre := Sec4.rightLim_eq_of_forall (hphys x hx).2 (fun y hy=>hh y ⟨(hphys x hx).1.trans hy.1,hy.2⟩)
    change (D.word k p₀ 0).cum .right |x|= -2
    rw [abs_of_pos (hpos x hx),right_cum_height hk.1 hD p₀ 0 (hpos x hx).le,hre,zero_mul,add_zero]
    change -lam k/lam k-1 = -2
    field_simp [hL.ne'] <;> ring
  · apply disjoint_left.2
    intro x hx hm
    have h := hphys x hx
    have hL' := Sec4.leftLim_eq_of_forall h.1 (fun y hy=>hh y ⟨hy.1,hy.2.trans h.2⟩)
    have hR' := Sec4.rightLim_eq_of_forall h.2 (fun y hy=>hh y ⟨h.1.trans hy.1,hy.2⟩)
    change x∈(D.word k p₀ 0).marks at hm
    rw [marks_flowWord,mem_jumpSet_iff_lims_ne hD,add_comm x p₀,hL',hR'] at hm
    exact hm.elim (hpos x hx).ne' (fun he=>he rfl)
  · change k/2-4< -2 ∧ -2<k/2-2
    constructor <;> linarith [hk.1,hk.2]

end IGBlueprint.Lib.N15_4
