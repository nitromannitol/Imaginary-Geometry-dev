import IGBlueprint.Lib.N3_2ActualNoArc
import IGBlueprint.Lib.N3_2RelativeProper
import InteractingSLE.Spec.Supplement.SB4RTrTopo

set_option autoImplicit false
noncomputable section
open Set Topology Filter
open scoped NNReal

namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE InteractingSLE.Supp9B

/-- A connected subset of the intersection of two proper paths without a
common open arc contains at most one point. -/
theorem common_connected_subsingleton {L R : ℝ≥0→ℂ} (hL : IsProperCurve L)
    (hNo : Sec7.Lemma71I.NoCommonArc L R) {S : Set ℂ} (hS : IsPreconnected S)
    (hSL : S ⊆ range L) (hSR : S ⊆ range R) : S.Subsingleton := by
  have hemb := Theorem14.SB.Lf.isClosedEmbedding_of_isProperCurve hL
  have hpre : IsPreconnected (L ⁻¹' S) := hemb.isInducing.isPreconnected_image.1
    ((image_preimage_eq_of_subset hSL).symm ▸ hS)
  have hinterval {s t : ℝ≥0} (hs : s∈L ⁻¹' S) (ht : t∈L ⁻¹' S) (hst : s<t) : False := by
    obtain ⟨a,ha,hat⟩ := exists_rat_btwn (show (s:ℝ)<t from hst)
    obtain ⟨b,hab,hbt⟩ := exists_rat_btwn hat
    have ha0 : 0<a := by exact_mod_cast (s.2.trans_lt ha)
    have hab' : a<b := by exact_mod_cast hab
    obtain ⟨u,hau,hub,hu⟩ := hNo a b ha0 hab'
    apply hu
    apply hSR
    exact hpre.ordConnected.out hs ht ⟨(ha.le.trans hau),hub.trans hbt.le⟩
  intro x hx y hy
  obtain ⟨s,rfl⟩ := hSL hx
  obtain ⟨t,rfl⟩ := hSL hy
  rcases lt_trichotomy s t with h|h|h
  · exact (hinterval hx hy h).elim
  · rw [h]
  · exact (hinterval hy hx h).elim

/-- A connected arc in a physical real shore hit by a thin chord cannot
contain two distinct points. -/
theorem real_connected_subsingleton {c : Curve} {side : Side} (hm : N5_3.SideThin side c)
    {S : Set ℝ} (hS : IsPreconnected S) (hside : S⊆side.ray)
    (htrace : ∀ x∈S, realPt x∈c.trace) : S.Subsingleton := by
  have hinterval {x y : ℝ} (hx : x∈S) (hy : y∈S) (hlt : x<y) : False := by
    obtain ⟨q,hxq,hqy⟩ := exists_rat_btwn hlt
    have hq : (q:ℝ)∈S := hS.ordConnected.out hx hy ⟨hxq.le,hqy.le⟩
    exact hm q (hside hq) (htrace _ hq)
  intro x hx y hy
  rcases lt_trichotomy x y with h|h|h
  · exact (hinterval hx hy h).elim
  · exact h
  · exact (hinterval hy hx h).elim

end IGBlueprint.Lib.N3_2
