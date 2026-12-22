import IGBlueprint.Lib.N7_1Field
import IGBlueprint.Lib.N27_4_RefPositive
import IGBlueprint.Lib.N27_4_ExposedRead
import IGBlueprint.Lib.N27_4_JointSet
import IGBlueprint.Lib.N27_4_PairLaw
import IGBlueprint.Lib.N27_4_RefCut

/-! The means of the pair given both prefixes (Node 27.4, card 212). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

attribute [local instance] N7_1F.isProb_word

open IGBlueprint IGBlueprint.Lib InteractingSLE

namespace RefCut

variable {k : ℝ} {e : Side} {g : GatePair} (z : RefCut k e g)

def MeanData (h : HField) (Q : Measure HField) : Prop :=
  let d := e.sign * g.height k
  ∃ (M N J : HField) (U : Window), points U = H \ jointSet (z.A h) (z.B h) z.s z.t ∧
    Harmonic (points U) (hvalue J) ∧ Q.map (restrictField U) = gffLaw U (hvalue J) ∧
    SlitRead k (refWordL k d) z.s (z.A h) M 0 ∧ SlitRead k (refWordR k d) z.t (z.B h) N d ∧
    ExposedRead (z.A h) z.s M J ∧ ExposedRead (z.B h) z.t N J

end RefCut

namespace RefCut

variable {k : ℝ} {e : Side} {g : GatePair} (z : RefCut k e g)

theorem means (hk : flowing k) (hg : g.ordered k e) :
    let P := (refWordL k (e.sign * g.height k)).field k
    Measurable z.A ∧ Measurable z.B ∧
      ∃ (U V : HField → Window) (J : HField → HField),
        Measurable U ∧ Measurable V ∧ Measurable J ∧
        (∀ᵐ h ∂P, InnerStage (z.A h) ∧ points (U h) = H \ (z.A h).track z.s ∧
          InnerStage (z.B h) ∧ points (V h) = H \ (z.B h).track z.t) ∧
        let r := fun h => ((U h,V h),J h)
        ∀ᵐ h ∂P, h ∈ z.positive → z.MeanData h (condDistrib id r P (r h)) := by
  intro P
  obtain ⟨U, V, M, N, ha, hb⟩ := slit_pair hk hg.2.2 z.s z.t
  obtain ⟨J, hJ, hsp, hgff⟩ := pair_law z.times.1 ha hb
  have h1 := exposed_read z.times.1 ha (fun _ => rfl) (R := fun h => ((U h, V h), J h))
    (fun x => x.1.1) (measurable_fst.comp measurable_fst) (fun _ => rfl) hsp
  have h2 := exposed_read z.times.2 hb (U := fun h => U h ⊓ V h) (fun _ => inf_comm _ _)
    (R := fun h => ((U h, V h), J h)) (fun x => x.1.2) (measurable_snd.comp measurable_fst)
    (fun _ => rfl) hsp
  refine ⟨ha.stage, hb.stage, U, V, J, ha.window, hb.window, hJ, ?_, ?_⟩
  · filter_upwards [ha.sample, hb.sample] with h x y
    exact ⟨x.1, x.2.1, y.1, y.2.1⟩
  · intro r
    filter_upwards [ha.sample, hb.sample, h1, h2, hgff] with h x y e1 e2 hG hpos
    have hU : points (U h ⊓ V h) = H \ jointSet (z.A h) (z.B h) z.s z.t := by
      change points (U h) ∩ points (V h) = _
      rw [x.2.1, y.2.1]
      exact Set.diff_inter_diff
    have p1 : (z.A h).η z.s ∈ points (V h) := by
      rw [y.2.1]
      exact ⟨hpos.1.2.2.1, hpos.1.2.2.2.2.1⟩
    have p2 : (z.B h).η z.t ∈ points (U h) := by
      rw [x.2.1]
      exact ⟨hpos.1.2.2.2.1, hpos.1.2.2.2.2.2.1⟩
    exact ⟨M h, N h, J h, U h ⊓ V h, hU, hG.1, hG.2, x.2.2, y.2.2, e1 p1, e2 p2⟩

end RefCut

end IGBlueprint.Lib.N27_4
