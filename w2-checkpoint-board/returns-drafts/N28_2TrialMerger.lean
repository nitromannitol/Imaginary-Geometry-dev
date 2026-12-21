import IGBlueprint.Lib.N28_2ConfinedHelper
import IGBlueprint.Lib.N28_2LocalRuleTransport

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- A single visit of a longer stopped prefix is also fresh in its
own earlier history. -/
theorem fresh_of_isolated_stop {a : Passage} {s T : ℝ} (hsT : s≤T)
    (h : a.isolatedIn (a.I ∩ Iic T) s) : a.fresh s := by
  refine ⟨h.1,⟨h.2.1.1,le_rfl⟩,fun N hN => ?_⟩
  intro hclos
  apply h.2.2 N hN
  exact closure_mono (image_mono (show (a.I ∩ Iic s) \ N ⊆ (a.I ∩ Iic T) \ N from
    fun _ hu => ⟨⟨hu.1.1,hu.1.2.trans hsT⟩,hu.2⟩)) hclos

/-- The two actual traversals in a trial have a first fresh contact,
with no common incoming part. Any exact zero-gap contact rule then
forces a weighted outgoing merger. -/
theorem trial_contact_merges {a b : Passage} {k T s t : ℝ} {e : Side}
    (ha : ContinuousOn a.pos a.I) (hb : ContinuousOn b.pos b.I)
    (hia : OrdConnected a.I) (hib : OrdConnected b.I)
    (hfirst : a.firstAt b T s t) (hzero : a.signed b k s t e 0)
    {O : Window} {h : Fld O} {A : GatePair → Set HField}
    (hRule : a.freshAt b s t → LocalRule k A h a b s t) : a.matchedOut b k s t := by
  obtain ⟨hT,hsT,hs,hbFresh,hpos,hdis⟩ := hfirst
  have haFresh := fresh_of_isolated_stop hsT.le hs
  have hNoIn : ¬a.sameIn b s t := by
    rintro ⟨u,hu,v,hv,hus,hvt,hEq⟩
    have haI := hia.out hu hs.2.1.1
    have hbI := hib.out hv hbFresh.2.1.1
    have he : a.pos '' Icc u s = b.pos '' Icc v t := by
      rw [← interval_piece_finiteTrace hus (ha.mono haI),← interval_piece_finiteTrace hvt (hb.mono hbI),hEq]
    have hvHit : b.pos v ∈ a.pos '' Icc u s := by
      rw [he]
      exact mem_image_of_mem _ ⟨le_rfl,hvt.le⟩
    obtain ⟨r,hr,hEq'⟩ := hvHit
    exact disjoint_left.1 hdis ⟨v,⟨hv,hvt⟩,rfl⟩ ⟨r,⟨haI hr,hr.2.trans hsT.le⟩,hEq'⟩
  have hrule := (hRule ⟨haFresh,hbFresh,hpos⟩).2.1 hNoIn
  have hsign := hrule.2.2.1 e 0 hzero
  exact hsign.2.2.2.1.1 (by simp)

end IGBlueprint.Lib.N28_2
