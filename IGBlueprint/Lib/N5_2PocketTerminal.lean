import IGBlueprint.Lib.N5_2PocketDeath
import IGBlueprint.Lib.N15_3Mirror

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Finset
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N61_1
open InteractingSLE

/-- On a finite integrated path with a single first illegal prefix
at the right extreme, that extreme is first swallowed exactly at
the lifetime. -/
theorem terminal_swallows_right {q : ℝ} {w : Word} (hw : w.ready)
    {i : Fin w.right.length} (hi : 0<w.xR i) (hm : ∀ j : Fin w.right.length,j ≤ i)
    (hR : w.total .right≤ -2) (hprev : w.nearerLegal .right (w.xR i))
    (hL : ∀ r,0≤r → -2<w.cum .left r)
    {a : Drive} {B : ℝ≥0 → ℝ}
    (hp : IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR a.W (a.left w) (a.right w) B a.life)
    (hf : a.frozen w) (hl : a.life<⊤) : a.swallows (w.xR i) a.life.toNNReal := by
  have hfp := hp.isForcePath
  have he : (a.life.toNNReal:ℝ≥0∞)=a.life := ENNReal.coe_toNNReal hl.ne
  have h0 : a.life≠0 := fun h=>hw.2 (hfp.threshold_of_eq_zero h)
  let T := a.life.toNNReal
  have hT : 0<T := ENNReal.toNNReal_pos h0 hl.ne
  have hlt {t : ℝ≥0} (ht : t<T) : (t:ℝ≥0∞)<a.life :=
    (ENNReal.coe_lt_coe.2 ht).trans_eq he
  have hV := hf.2.1
  have hW := hf.1
  let VL := fun j : Fin w.left.length=>a.V .left j T
  let VR := fun j : Fin w.right.length=>a.V .right j T
  have hLa : Antitone VL := fun j k hjk=>le_at_of_before (hV .left k) (hV .left j) hT
    (fun t ht=>hfp.antitone_vL (hlt ht) hjk)
  have hLw (j : Fin w.left.length) : VL j≤a.W T :=
    le_at_of_before (hV .left j) hW hT (fun t ht=>hfp.vL_le_w (hlt ht) j)
  have hRm : Monotone VR := fun j k hjk=>le_at_of_before (hV .right j) (hV .right k) hT
    (fun t ht=>hfp.monotone_vR (hlt ht) hjk)
  have hwR (j : Fin w.right.length) : a.W T≤VR j :=
    le_at_of_before hW (hV .right j) hT (fun t ht=>hfp.w_le_vR (hlt ht) j)
  have hLt (j k : Fin w.left.length) (h : w.xL j=w.xL k) : VL j=VL k := by
    have key (j k : Fin w.left.length) (hjk : j≤k) (h : w.xL j=w.xL k) : VL j=VL k :=
      le_antisymm (le_at_of_before (hV .left j) (hV .left k) hT (fun t ht=>(left_eq_before hp t (hlt ht) j k hjk h).le))
        (le_at_of_before (hV .left k) (hV .left j) hT (fun t ht=>(left_eq_before hp t (hlt ht) j k hjk h).ge))
    rcases le_total j k with hjk|hjk
    · exact key j k hjk h
    · exact (key k j hjk h.symm).symm
  have hRt (j k : Fin w.right.length) (h : w.xR j=w.xR k) : VR j=VR k := by
    have key (j k : Fin w.right.length) (hjk : j≤k) (h : w.xR j=w.xR k) : VR j=VR k :=
      le_antisymm (le_at_of_before (hV .right j) (hV .right k) hT (fun t ht=>(right_eq_before hp t (hlt ht) j k hjk h).le))
        (le_at_of_before (hV .right k) (hV .right j) hT (fun t ht=>(right_eq_before hp t (hlt ht) j k hjk h).ge))
    rcases le_total j k with hjk|hjk
    · exact key j k hjk h
    · exact (key k j hjk h.symm).symm
  have hthr := hfp.threshold_of_tendsto hT he
    (((hW.prodMk ((continuous_pi fun j : Fin w.left.length=>hV .left j).prodMk
      (continuous_pi fun j : Fin w.right.length=>hV .right j))).tendsto T).mono_left nhdsWithin_le_nhds)
  have hcollide := right_threshold_at_extreme hw.1 hm hL hprev hLa hLw hRm hwR hLt hRt hthr
  have hno (t : ℝ≥0) (ht : t<T) : a.V .right i t ≠ a.W t := by
    intro hc
    apply hfp.not_threshold (hlt ht)
    right
    have hall (j : Fin w.right.length) : a.V .right j t=a.W t :=
      le_antisymm ((hfp.monotone_vR (hlt ht) (hm j)).trans_eq hc) (hfp.w_le_vR (hlt ht) j)
    change (∑ j ∈ Finset.univ.filter (fun j : Fin w.right.length=>a.V .right j t=a.W t),w.ρR j)≤ -2
    simp only [hall,Finset.filter_true]
    exact hR
  apply IGBlueprint.Lib.N2_4Swallow.swallows_of_contact a hW hfp.w_zero (hV .right i) hi (hfp.vR_zero i) he.le
    (fun t ht=>hfp.w_le_vR (hlt ht) i) (fun t ht=>hfp.vR_eq (hlt ht) i)
    (fun t ht=>?_) hcollide hno
  refine (intervalIntegrable_congr fun s _=>?_).1 ((hfp.integrable_gapR (hlt ht) i).const_mul (-2))
  show -2*(a.W s.toNNReal-a.V .right i s.toNNReal)⁻¹=2/(a.V .right i s.toNNReal-a.W s.toNNReal)
  rw [show a.V .right i s.toNNReal-a.W s.toNNReal=-(a.W s.toNNReal-a.V .right i s.toNNReal) by ring,
    div_neg,div_eq_mul_inv]
  ring

end IGBlueprint.Lib.N5_2
