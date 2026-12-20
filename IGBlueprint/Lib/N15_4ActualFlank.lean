import IGBlueprint.Lib.N15_4LeftFlank
import IGBlueprint.Lib.N15_4NoRealInterval
import InteractingSLE.Spec.Sec4.Aux25Path

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_4
open IGBlueprint InteractingSLE Aux25
open QuantumZipper (H fwdMapInv)

/-- A strictly live positive landing of an actual simple generated stage
exposes a mark-free open left flank of the trace in its stopped chart. -/
theorem actual_flank {a : Stage} {w : Word} {k : ℝ} {B : ℝ≥0→ℝ}
    (hg : a.generated) (hW : Continuous a.W)
    (hp : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W
      (a.toDrive.left w) (a.toDrive.right w) B a.life)
    (hi : InjOn a.η {s | (s:ℝ≥0∞)<a.life}) {j : Fin w.left.length} (hj : w.xL j=0)
    (hj₀ : ∀ i : Fin w.left.length,j ≤ i) {t : ℝ≥0} (ht : 0<t) (htL : (t:ℝ≥0∞)<a.life)
    {y : ℝ} (hy : 0<y) (hyη : a.η t=(y:ℂ)) :
    ∃ T : ℝ,(t:ℝ)<T ∧ ENNReal.ofReal T<a.life ∧
      ∃ l r : ℝ,l<r ∧ r<0 ∧ (∀ i,a.toDrive.left w i t-a.W t<l) ∧
        ∀ p∈Ioo l r,extendFrom H (fwdMapInv (frozenDrive a.W T) t) (p:ℂ)∈H ∧
          extendFrom H (fwdMapInv (frozenDrive a.W T) t) (p:ℂ)∈a.track t := by
  obtain ⟨T,htT,hTL⟩ := exists_real_btwn_of_lt htL
  let W := frozenDrive a.W T
  let u := centred (a.toDrive.left w j) W
  obtain ⟨hw0,hL0,hR0,hwc,hLc,hRc,hanti,hLw,hwR,hmono,hgapL,hgapR,hwEq,hLeq,hReq,hcolL,hcolR,-⟩ := hp
  have hT0 : 0 ≤ T := t.coe_nonneg.trans htT.le
  have hWc : Continuous W := continuous_frozenDrive_of_lt hwc hTL
  have hW0 : W 0=0 := by rw [show W=frozenDrive a.W T from rfl,frozenDrive_zero hT0,hw0]
  have hm := centred_eq_of_frozen hwc (hLc j) (fun s hs=>hgapL s hs j)
    (fun s hs=>hLeq s hs j) (hcolL j) hTL t.coe_nonneg htT.le
  have hW_eq (s : ℝ) (hs : s∈Icc 0 (t:ℝ)) : W s=a.W s.toNNReal := frozenDrive_eq ⟨hs.1,hs.2.trans htT.le⟩
  have hlt (s : ℝ) (hs : s∈Icc 0 (t:ℝ)) : (s.toNNReal:ℝ≥0∞)<a.life := toNNReal_lt_of_le hTL (hs.2.trans htT.le)
  have hu0 (s : ℝ) (hs : s∈Icc 0 (t:ℝ)) : u s≤0 := by
    change a.toDrive.left w j s.toNNReal-W s≤0
    rw [hW_eq s hs]
    exact sub_nonpos.mpr (hLw _ (hlt s hs) j)
  have hseed : u 0=0 := by simp [u,centred,hW0,hL0 j,hj]
  have hnt {z : ℂ} (hz : z∈(fun s : ℝ=>a.η s.toNNReal) '' Icc 0 (t:ℝ)) : z∈a.track t := by
    obtain ⟨s,hs,rfl⟩ := hz
    exact ⟨s.toNNReal,⟨bot_le,Real.toNNReal_le_iff_le_coe.mpr hs.2⟩,rfl⟩
  have hN (x y : ℝ) (hxy : x<y) : ¬ Complex.ofReal '' Icc x y⊆(fun s : ℝ=>a.η s.toNNReal) '' Icc 0 (t:ℝ) :=
    fun h=> no_real_interval hg hW hw0 hi htL hxy (h.trans fun _ hz=>hnt hz)
  obtain ⟨l,r,hl,hlr,hr,h⟩ := exists_left_flank (hg.1.isLoewnerTraceLT hTL) hWc hW0
    (show 0<(t:ℝ) from ht) htT hy (by simpa using hyη) hm.1 hu0 hseed hm.2.1 hm.2.2.1 hm.2.2.2 hN
  have hu_t : u t=a.toDrive.left w j t-a.W t := by
    simp [u,centred,hW_eq t ⟨t.coe_nonneg,le_rfl⟩]
  refine ⟨T,htT,hTL,l,r,hlr,hr,?_,fun p hp=>⟨(h p hp).1,hnt (h p hp).2⟩⟩
  intro i
  change u t<l at hl
  rw [hu_t] at hl
  exact (sub_le_sub_right (hanti t htL (hj₀ i)) _).trans_lt hl

end IGBlueprint.Lib.N15_4
