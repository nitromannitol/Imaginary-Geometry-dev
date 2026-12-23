import IGBlueprint.Lib.N42_2FinAsm
import IGBlueprint.Lib.N42_2_Permits
import IGBlueprint.Lib.N42_2_Active
import IGBlueprint.Lib.N42_2_First
import IGBlueprint.Lib.N42_2_Junction
import IGBlueprint.Lib.N42_2_MoveFinal
import IGBlueprint.S04Local
import IGBlueprint.Lib.Stm35_3
import IGBlueprint.S42Continuation

/-!
# Node 42.2: the first hit of a stopped boundary word

`caps422`: the tip chord of the retained state, mapped by the retained chart, is an initial part of the
old path. `n42_2_of`: the node, from node 35.3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N42_2

/-- **The retained tip chord is an initial part of the old path.** -/
theorem caps422 (K : ℝ) (v : Word) (b : Steps) (u : BoundaryPlan)
    (hK : 4 < K) (hm : Fits422 K v b) (hu : u.strict) (hp : b.permits (dual K) u)
    (ha : Active422 K b u) (hl : Kernel422 K b u)
    (hd : ∀ᵐ h ∂P422 K b u, Clean422 K (C422 K b u h)) :
    Compare422 K v b u := by
  have hK0 : 0 < K := by linarith
  exact caps422_of hK v hm hu hp ha hl hd (turnStep422 _) (followStep422 hK0 (n4_1 K hK0).1)
    (endStep422 K) (oldStep422 hK0) prefixStep422

/-- **Node 42.2, from node 35.3.** -/
theorem n42_2_of (h : Stm.n35_3) (K : ℝ) (w : Word) (U : Region) (a y e : Sph)
    (f : SphereMap) (x : ℝ) (u : BoundaryPlan) (hK : 4 < K) (hw : w.legal)
    (hf : StripChart f U a y) (he : e ∈ frontier half) (hne : e ≠ pt 0)
    (hr : e ≠ pole ∨ x ≠ 0 → w.branching K) (hu : u.strict) :
    tipComparison K w e x u f := by
  refine fun hc => ?_
  have hj := junction422 K hK
  obtain ⟨v, hm, hF, hi, hh, hq⟩ := move422 K w U a y e f x hK hw hf he hne hr hj hc
    fun c hc V s t g hg => (h K c hK hc V s t g hg).2.2
  let b := M422 K w e x
  obtain ⟨hk, hp, ha, hb⟩ := permits422 K v b u hK hm hu
  have hd := active422 K v b u hK hm hu hk hp ha hb
  have hg := joint_spec
  have hs : Signed422 K := by
    intro w' θ hw'
    exact fun hv => signed422 K hK w' θ hw' hv (fun j => hg.2 K j (by linarith))
  have hcut := (n42_1 (dual K) b u hk hm.2.1 hu.1 hp).2.2.1
  have hl := kernel422 K b u hK hm.2.1 hd hs hg.1 hcut
  have hclean := avoid422 K b u hK hm.2.1 hd hl hj
  have hcomp := caps422 K v b u hK hm hu hp hd hl hclean
  obtain ⟨ht, hgiven⟩ := carry422 K v b u (w.field K) (H422 K e x) hK hm hh hd hl hclean hcomp
  refine ⟨hp, ?_, hgiven⟩
  filter_upwards [ht, ae_restrict_of_ae hq] with h h1 h2
  exact first422 K _ _ _ _ hF hi h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.1 h1.2.2.2.2 h2

end IGBlueprint.Lib.N42_2
