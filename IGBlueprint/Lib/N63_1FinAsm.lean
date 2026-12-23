import IGBlueprint.Lib.N63_1FinStp
import IGBlueprint.Lib.N50_2FinAsm
import IGBlueprint.Lib.N50_2FinSit

/-!
# Node 63.1: the assembly

`law_lst`, `exists_lst`: the lists on the space of plane fields and those on any sample space. `statement_of`: the node in the wording of the other
group from the steps, 50.2 and the inputs of 50.2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N50_2Fin (Inp Rays Cln Every hst lst)
open IGBlueprint.Lib.N36_2Fin (Two flw per exists_pull)

variable {K : ℝ}

/-- **A list on the space of plane fields.** -/
theorem law_lst (hK : narrow K) {z : ℕ → ℂ} {L R : ℕ → PlaneField → Ray} (hR : Rays K z L R) :
    PlaneList.law (dual K) (plaw (sd (dual K))) (lst z L R) := by
  have hk := flw hK.1
  refine ⟨isProb_plaw (good hk), z, hR.dense, fun _ => rfl, fun i s => ?_⟩
  have h1 := (hR.two i).1
  have h2 := (hR.two i).2
  unfold N32_3Fin.Smp at h1 h2
  cases s
  · have t2 : Side.left.opp.θ = -π/2 := by simp [Side.opp, Side.θ, Side.sign]
    rw [t2]; exact h2
  · have t1 : Side.right.opp.θ = π/2 := by simp [Side.opp, Side.θ, Side.sign]
    rw [t1]; exact h1

/-- **From the plane fields to each sample space.** -/
theorem of_cln (hK : narrow K) {Φ : Host → Prop} (H : ∀ z L R, Rays K z L R → Cln K z L R Φ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : Ω → PlaneList} (hB : PlaneList.law (dual K) P B) :
    ∀ᵐ x ∂P, ∀ i j, (Host.mk K (B x) i j).clean → Φ (Host.mk K (B x) i j) := by
  have hk := flw hK.1
  obtain ⟨hP, z, hz, hl, hr⟩ := hB
  have h0 : ∀ i (s : Side), ∃ A₀, IGBlueprint.Lib.N32_3Fin.Smp (dual K) (z i) s.opp.θ A₀ ∧ HasLawOn P (fun x => (B x).h) (plaw (sd (dual K))) ∧
      ∀ᵐ x ∂P, (B x).ray i s = A₀ ((B x).h) := fun i s => exists_pull hk (hr i s)
  choose A a1 a2 a3 using h0
  have t1 : Side.right.opp.θ = π/2 := by simp [Side.opp, Side.θ, Side.sign]
  have t2 : Side.left.opp.θ = -π/2 := by simp [Side.opp, Side.θ, Side.sign]
  have hT : Rays K z (fun i => A i .right) (fun i => A i .left) := ⟨hz, fun i => ⟨t1 ▸ a1 i .right, t2 ▸ a1 i .left⟩⟩
  filter_upwards [ae_of_ae_map (a2 0 .right).1 (by rw [(a2 0 .right).2]; exact H z _ _ hT), ae_all_iff.2 fun i => (a3 i .left).and (a3 i .right)]
    with x h1 h2 i j
  have e : B x = lst z (fun i => A i .right) (fun i => A i .left) (B x).h := by
    have e1 : (B x).ray = (lst z (fun i => A i .right) (fun i => A i .left) (B x).h).ray := by
      funext i s
      cases s
      · exact (h2 i).1
      · exact (h2 i).2
    calc B x = ⟨(B x).label, (B x).h, (B x).ray⟩ := rfl
      _ = _ := by rw [hl x, e1]; rfl
  have h3 := h1 i j
  rw [hst, ← e] at h3
  exact h3

/-- The steps. -/
structure All : Prop where
  sit : SitStep
  arcs : ArcsStep
  nat : NatStep
  old : OldStep
  fol : FolStep
  pos : PosStep

/-- **Clean hosts are resolved**, by 50.2. -/
theorem res_ae (h50 : Open50_2) : Every resolved := by
  intro K z L R hK hR
  filter_upwards [(h50 K Complex.I hK (by show (0:ℝ) < Complex.I.im; simp)).2.1 (plaw (sd (dual K))) (lst z L R) (law_lst hK hR)] with h H i j hc
  obtain ⟨A, hA, -, -, -, hr, -⟩ := H i j hc
  rw [hA] at hr
  exact hr

/-- **The node**, from the steps. -/
theorem statement_of (S : All) (I : Inp) (h50 : Open50_2) : Statement := by
  intro Ω _ P K B hK hB
  refine ⟨S.pos I.h344 P K B hK hB, ?_⟩
  refine of_cln (Φ := fun d => resolved d ∧ ∀ s, twoShores d s) hK (fun z L R hR => ?_) hB
  filter_upwards [res_ae h50 K z L R hK hR, N50_2Fin.siteStep I K z L R hK hR, S.sit I K z L R hK hR, S.arcs I K z L R hK hR,
    S.nat I K z L R hK hR, S.old I K z L R hK hR, S.fol I K z L R hK hR] with h a b c e f g k i j hc
  exact ⟨a i j hc, two_of hc hK (b i j hc) (a i j hc) (c i j hc) (e i j hc) (f i j hc) (g i j hc) (k i j hc)⟩

end IGBlueprint.Lib.N63_1Fin
