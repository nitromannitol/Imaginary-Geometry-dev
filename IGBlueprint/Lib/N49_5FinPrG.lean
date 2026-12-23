import IGBlueprint.Lib.N49_5FinPrV
import IGBlueprint.Lib.N49_5FinPrT
import IGBlueprint.Lib.N49_5FinPrF
import IGBlueprint.Lib.N49_5FinPrE

/-!
# Node 49.5, `ProdStep`: the tests at one near target

`Psi`: the path which a field draws in a cell. `level`: under the law given the banks of a near target, the probability of a test is a product which does not
depend on this target. `level_path`: for the given field itself the pieces are those of the limit.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N49_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin

attribute [-instance] curveTopology

variable {K : ℝ} {w : Word} {u v : ℂ} {η : ℝ} {Z Z' : BankPair} {C : Chamber}

/-- The path which a field draws in a cell. -/
def Psi (K : ℝ) (D : RoundCell) (h : HField) : Curve := (Gr K D h).map (D.f ∘ exchange)

theorem aem_draw (hK : 4 < K) {D : RoundCell} (hc : ContinuousOn D.f (closure half)) (hl : (D.b.innerWord K).legal) : AEMeasurable (Psi K D) (Jd K D) := by
  have h1 : Measurable (Gr K D) := N47_2FinLaw.meas_joint _
  exact aem_on isClosed_closure (hc.comp N17_2Rev.continuous_exchange.continuousOn N17_2Raw.mapsTo_exchange) h1.aemeasurable
    (N47_2FinLaw.graph_half (by linarith) hl)

theorem piece_cl {X : Curve} (h : Z.ordered X) (hC : C ∈ Z.disks) : (C.piece X).trace ⊆ closure C.U := (h.2.2.2.2.2.1.1 C hC).2.2.2.2.1

theorem Po.regb (h : Po u v η Z Z' C) : closure (C.image (mv u v)).U ⊆ Reg (η / 2) := by
  have hr : closure C.U ⊆ Reg η := h.reg.trans (reg_mono (by linarith [h.cmp.near.1]))
  have hc : ContinuousOn (mv u v) (closure C.U) := (mv_cont h.cmp.hu h.cmp.near).mono hr
  have e : closure (C.image (mv u v)).U = mv u v '' closure C.U := (image_closure_of_isCompact isClosed_closure.isCompact hc).symm
  rw [e]; rintro _ ⟨x, hx, rfl⟩; exact mv_reg h.cmp.hu h.cmp.hv h.cmp.near (hr hx)

theorem Po.half' (h : Po u v η Z Z' C) : (C.image (mv u v)).U ⊆ IGBlueprint.half := by
  rintro _ ⟨x, hx, rfl⟩
  exact (mv_half h.cmp.hu h.cmp.hv h.cmp.near ((h.reg.trans (reg_mono (by linarith [h.cmp.near.1]))) (subset_closure hx))).2 (h.half hx)

/-- The label of a disk over the near target. -/
theorem Po.lab (h : Po u v η Z Z' C) {z : ℂ} (hz : pt z ∈ C.U) : pt (gm u v z) ∈ (C.image (mv u v)).U := by
  obtain ⟨y, hy, e⟩ := h.half hz
  obtain rfl := OnePoint.coe_injective e
  have h1 : y ∈ So η := ⟨hy, by have := (h.reg (subset_closure hz)).2.2; linarith [h.cmp.near.1]⟩
  rw [(h.cmp.gm_mem h1).2]; exact ⟨_, hz, rfl⟩

/-- The piece over the near target. -/
theorem Po.ypc (h : Po u v η Z Z' C) {X : Curve} (ho : Z'.ordered X) {z : ℂ} (hz : pt z ∈ C.U) :
    ypc v u (η / 2) (gm u v z) (Z', X) = ((C.image (mv u v)).piece X).map (mv v u) := by
  have h1 := pcs_eq ho h.disk' h.half' (h.lab hz) X
  rw [ypc_eq (by rw [h1]; exact (piece_cl ho h.disk').trans h.regb), h1]

/-- **The pieces for the given field.** -/
theorem level_path (h : Po u v η Z Z' C) {X X' : Curve} (ho : Z.ordered X) (ho' : Z'.ordered X') (hc : (C.piece X).map (mv u v) = (C.image (mv u v)).piece X')
    {z : ℂ} (hz : pt z ∈ C.U) : N49_5Fin.ypc v u (η / 2) (gm u v z) (Z', X') = pcs z (Z, X) := by
  have hr : closure C.U ⊆ Reg η := h.reg.trans (reg_mono (by linarith [h.cmp.near.1]))
  have h1 := piece_cl ho h.disk
  rw [h.ypc ho' hz, pcs_eq ho h.disk h.half hz, ← hc]
  exact map_back ((mv_cont h.cmp.hu h.cmp.near).mono (h1.trans hr)) (fun x hx => mv_inv h.cmp.hu h.cmp.hv h.cmp.near (hr (h1 hx)))
    ((mv_cont h.cmp.hv h.back).mono (by rintro _ ⟨x, hx, rfl⟩; exact mv_reg h.cmp.hu h.cmp.hv h.cmp.near (hr (h1 hx))))

/-- **The probability of a test at a near target.** -/
theorem level (hK : 4 < K) {ι : Type} [Fintype ι] {J : Measure HField} {c : ι → Chamber} (hinj : Function.Injective c)
    (hp : ∀ i, Po u v η Z Z' (c i)) {d D : Chamber → RoundCell} (hG : N57_2Fin.coverGraphs K w v Z' d J) (hD : ∀ i, (D (c i)).coverValid K w u Z (c i))
    {Zx : HField → BankPair} {z : ι → ℂ} (hz : ∀ i, pt (z i) ∈ (c i).U) (h1 : ∀ᵐ x ∂J, Zx x = Z') (h2 : ∀ᵐ x ∂J, Z'.ordered (N56_9Fin.fullLift K w v x))
    (B : ι → List ℕ) {E : ι → Set HField} (hE : ∀ i, MeasurableSet (E i)) :
    J {x | ∀ i, ypc v u (η / 2) (gm u v (z i)) (Zx x, N56_9Fin.fullLift K w v x) ∈ evB (B i) ∧ (D (c i)).coverField K u x ∈ E i} =
      ∏ i, Jd K (D (c i)) (Psi K (D (c i)) ⁻¹' evB (B i) ∩ E i) := by
  obtain ⟨g1, g2⟩ := near_law hK hG (S := range c) (D := D) (by rintro _ ⟨i, rfl⟩; exact hp i) (by rintro _ ⟨i, rfl⟩; exact hD i)
  have hm : ∀ i, AEMeasurable (Psi K (D (c i))) (Jd K (D (c i))) := fun i => aem_draw hK (hD i).1.1.1.1.2 (hD i).2.2.2.1.2.1
  have g3 : iIndepFun (fun i => (D (c i)).coverField K u) J :=
    g2.precomp (g := fun i => (⟨c i, i, rfl⟩ : range c)) fun i j h => hinj (congrArg Subtype.val h)
  let F : ι → Set HField := fun i => (hm i).mk _ ⁻¹' evB (B i) ∩ E i
  have hF : ∀ i, MeasurableSet (F i) := fun i => ((hm i).measurable_mk (meas_evB _)).inter (hE i)
  have e1 : {x | ∀ i, ypc v u (η / 2) (gm u v (z i)) (Zx x, N56_9Fin.fullLift K w v x) ∈ evB (B i) ∧ (D (c i)).coverField K u x ∈ E i} =ᵐ[J]
      ⋂ i ∈ Finset.univ, (D (c i)).coverField K u ⁻¹' F i := by
    have h3 : ∀ᵐ x ∂J, ∀ i, ypc v u (η / 2) (gm u v (z i)) (Zx x, N56_9Fin.fullLift K w v x) = (hm i).mk _ ((D (c i)).coverField K u x) := by
      refine ae_all_iff.2 fun i => ?_
      have g := g1 (c i) ⟨i, rfl⟩
      have h4 : ∀ m : HField → Curve, (∀ᵐ h ∂Jd K (D (c i)), Psi K (D (c i)) h = m h) →
          ∀ᵐ x ∂J, Psi K (D (c i)) ((D (c i)).coverField K u x) = m ((D (c i)).coverField K u x) := fun m hm' => by
        rw [← g.law.2] at hm'; exact ae_of_ae_map g.law.1 hm'
      filter_upwards [h1, h2, g.chord, h4 _ (hm i).ae_eq_mk] with x a1 a2 a3 a4
      rw [a1, (hp i).ypc a2 (hz i), a3]; exact a4
    filter_upwards [h3] with x hx
    refine propext ?_
    show (∀ i, _) ↔ x ∈ ⋂ i ∈ Finset.univ, (D (c i)).coverField K u ⁻¹' F i
    simp only [Finset.mem_univ, iInter_true, mem_iInter]
    exact forall_congr' fun i => by rw [hx i]; rfl
  rw [measure_congr e1, iIndepFun_iff_measure_inter_preimage_eq_mul.1 g3 Finset.univ fun i _ => hF i]
  refine Finset.prod_congr rfl fun i _ => ?_
  have g := g1 (c i) ⟨i, rfl⟩
  rw [← Measure.map_apply_of_aemeasurable g.law.1 (hF i), g.law.2]
  refine measure_congr ?_
  filter_upwards [(hm i).ae_eq_mk] with h hh
  refine propext ?_
  show ((hm i).mk _ h ∈ evB (B i) ∧ h ∈ E i) ↔ (Psi K (D (c i)) h ∈ evB (B i) ∧ h ∈ E i)
  rw [hh]

end IGBlueprint.Lib.N49_5Fin
