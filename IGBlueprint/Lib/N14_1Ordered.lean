import IGBlueprint.Lib.N14_1PairReads
import IGBlueprint.Lib.N14_1Meas
import IGBlueprint.Lib.N1_1Cond

/-!
# Node 14.1: the ordered pair, from the conditional law of the left path

**`ae_orderedPair_of_kernel`**: if, for almost every right path `R`, the left path drawn from
the left conditional law passes the joint test `PairTest`, then the two flow lines form an
ordered pair almost surely. The test is measurable (`measurableSet_pairTest`), which carries the
statement from the conditional law to the joint law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N14_1

open IGBlueprint

/-- **From the conditional law to the joint law.** -/
theorem ae_orderedPair_of_given_kernel {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal)
    (hG : Given (pairLaw k w) Prod.snd Prod.fst
      (fun y => shoreLaw k w (alongRay .left) y true false))
    (hker : ∀ᵐ R ∂chordal k (w.more 2 0),
      ∀ᵐ L ∂shoreLaw k w (alongRay .left) R true false, PairTest (L, R)) :
    ∀ᵐ z ∂pairLaw k w, OrderedPair z.1 z.2 := by
  haveI := isProb_pairLaw hk.1 hw.1
  have hE : MeasurableSet {p : Curve × Curve | PairTest (p.2, p.1)} :=
    (measurable_snd.prodMk measurable_fst) measurableSet_pairTest
  have hmap : (pairLaw k w).map Prod.snd = chordal k (w.more 2 0) := (pair_marginals hk.1 hw.1).2
  have h1 := N1_1.ae_of_given hG hE (by rw [hmap]; exact hker)
  filter_upwards [h1, ae_pair_pockets hk hw] with z hz hp
  exact orderedPair_of_test hp.1.1 hp.1.2.1 hp.2.1 hp.2.2.1 hp.2.2.2 hz

/-- The original specialization uses the two-angle conditional law. -/
theorem ae_orderedPair_of_kernel {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal)
    (h4 : k = 4 → Raywise (w.more 0 2) ∧ Raywise (w.more 2 0))
    (hker : ∀ᵐ R ∂chordal k (w.more 2 0),
      ∀ᵐ L ∂shoreLaw k w (alongRay .left) R true false, PairTest (L, R)) :
    ∀ᵐ z ∂pairLaw k w, OrderedPair z.1 z.2 :=
  ae_orderedPair_of_given_kernel hk hw (pair_given_left hk hw h4) hker

end IGBlueprint.Lib.N14_1
