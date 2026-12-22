import IGBlueprint.Lib.N43_5FinTwE
import IGBlueprint.Lib.N43_5FinAsm
import IGBlueprint.Lib.N41_1FinDefs

/-!
# Node 43.5: the kernel of one full arm

`arm_unsigned`: the pieces of `N43_5FinTwE` are glued. `armStep`: the sign of the field is put back, and the mean inherits the boundary
values on the real line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_3Fin
open IGBlueprint.Lib.N43_2Fin (R25.Repaired25_6)
open IGBlueprint.Lib.N28_2Fin (RayStd encR decR measurable_encR measurable_decR decR_encR)
open IGBlueprint.Lib.N42_1Fin (RC)

variable {K : ℝ} {w : Word} {z : ℂ}

theorem aem_arm' (h25 : R25.Repaired25_6) (h27 : type_of% @IGBlueprint.n27_6) (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H) (s : Side) :
    AEMeasurable (fun h => arm flip (inp K w z h) s) (w.unsigned K).law :=
  have hG := gapStep h27
  have hR := restartStep_of h25 hG Rst.valueStep
  aem_arm (secondMeas (vertexStep h25) (positiveStep h25 hR) hR) hK hw hz s
    (ae_launch (frozen43_2 h25) (vertexStep h25) hG mirrorStep exchangeStep hK hw hz s)

open Classical in
/-- **The kernel of one arm in the unsigned field.** -/
theorem arm_unsigned (h25 : R25.Repaired25_6) (h27 : type_of% @IGBlueprint.n27_6) (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H) (s : Side) :
    ∃ T : HField → HField, GreenGiven (w.unsigned K).law (readSigma (w.unsigned K).law fun h => arm flip (inp K w z h) s) id T
        (fun h => off (arm flip (inp K w z h) s).path) ∧
      ∀ᵐ h ∂(w.unsigned K).law, poissonPieces (dual K) (off (arm flip (inp K w z h) s).path) (T h) := by
  have := prob_unsigned hK w
  have : StandardBorelSpace RC := N42_1Fin.borel_RC
  have : StandardBorelSpace (RayStd × RC) := StandardBorelSpace.prod
  have hF := aem_arm' h25 h27 hK hw hz s
  set G : HField → RayStd × RC := fun h => mark (hF.mk _ h) with hGd
  have hG : Measurable G := mea_mark.comp hF.measurable_mk
  have hGe : ∀ᵐ h ∂(w.unsigned K).law, G h = mark (arm flip (inp K w z h) s) := hF.ae_eq_mk.mono fun h e => by rw [hGd]; dsimp only; rw [← e]
  set I : HField → Option Bool := fun h => if (inp K w z h).land s ∈ s.ray then none else some (decide (Lg (inp K w z h) s)) with hI
  have key : ∀ i, Good K w z s G {h | I h = i} := by
    rintro (_ | b)
    · have e : {h | I h = none} = {h | (inp K w z h).land s ∈ s.ray} := by
        ext h
        show I h = none ↔ (inp K w z h).land s ∈ s.ray
        rw [hI]; dsimp only
        split_ifs with h1 <;> simp [h1]
      rw [e]; exact piece_right h25 h27 hK hw hz s hGe
    · have e : {h | I h = some b} = {h | (inp K w z h).land s ∉ s.ray ∧ (Lg (inp K w z h) s ↔ (b = true))} := by
        ext h
        show I h = some b ↔ ((inp K w z h).land s ∉ s.ray ∧ (Lg (inp K w z h) s ↔ (b = true)))
        rw [hI]; dsimp only
        split_ifs with h1
        · simp [h1]
        · cases b <;> simp [h1]
      rw [e]; exact piece_wrong h25 h27 hK hw hz s hGe _
  choose d A M p q using key
  have g := green_glue hG (N42_1Fin.readSigma_mono_of mea_mark hGe) I p
  have hq := ae_all_iff.2 q
  refine ⟨_, ⟨g.1, g.2.1, fun φ => ?_⟩, ?_⟩
  · filter_upwards [g.2.2 φ, hq] with h a1 a2
    rw [a1, (a2 (I h) rfl).1]
  · filter_upwards [hq] with h a
    have h1 := (a (I h) rfl).2
    rw [(a (I h) rfl).1] at h1; exact h1

/-- **The kernel of one full arm.** -/
theorem armStep (h25 : R25.Repaired25_6) (h27 : type_of% @IGBlueprint.n27_6) : ArmStep := by
  intro K w z s hK hw hz
  obtain ⟨T, g, hp⟩ := arm_unsigned h25 h27 hK hw hz s
  have hF := aem_arm' h25 h27 hK hw hz s
  have hm := mean_word K w
  have hfd := N11_1FinCap.gff_field w K
  have : IsProbabilityMeasure (w.field K) := hfd.1
  have hQ := field_unsigned K w
  have g' := mov_neg.green_pull hQ hF (ae_of_all _ fun h => ⟨isOpen_off _, sdiff_subset⟩) g
  have g2 : GreenGiven (w.field K) (readSigma (w.field K) (armOf K w z s)) id (fun h => -T (-h)) (fun h => off (armOf K w z s h).path) := by
    have e : (fun h : HField => id '' off (arm flip (inp K w z (-h)) s).path) = fun h => off (armOf K w z s h).path := funext fun h => image_id _
    rw [← e]; exact g'
  have hp2 : ∀ᵐ h ∂w.field K, poissonPieces K (off (armOf K w z s h).path) (-T (-h)) := by
    rw [← hQ] at hp
    filter_upwards [ae_of_ae_map N7_1F.measurable_neg_fld.aemeasurable hp] with h a
    exact pieces_neg (by rw [N41_1Fin.chi_dual (K_pos hK), neg_neg]) (isOpen_off _) sdiff_subset a
  refine ⟨_, g2, ?_⟩
  have hF2 : AEMeasurable (armOf K w z s) (w.field K) := by
    rw [← hQ] at hF
    exact hF.comp_measurable N7_1F.measurable_neg_fld
  have k : Kern (w.field K) (armOf K w z s) tr fun h => -T (-h) :=
    ⟨hF2, fun O hO _ => measurableSet_tr hO, ae_of_all _ fun h => isOpen_off _, g2, hp2.mono fun h hh => hh.1⟩
  have k0 : Kern (w.field K) (fun _ : HField => ()) (fun _ => (∅ : Set ℂ)) fun _ => regular hWin (w.mean K) := kern_triv hm fun φ => by
    have h1 := N42_1Fin.char_gff (N37_3Cy.locInt_harmH hm.1) φ 1
    simp only [one_mul, one_pow] at h1
    exact h1
  have ho := oddStep _ _ _ _ _ _ _ _ hm hfd k0 k (N30_2Ker.readSigma_mono (f := fun _ => ()) measurable_const (ae_of_all _ fun _ => rfl))
    (ae_of_all _ fun h => ⟨empty_subset _, by rw [sdiff_empty]; show IsConnected halfᶜ; exact N15_3Acc.isConnected_compl_half⟩)
  filter_upwards [hp2, ho] with h a b
  rw [sdiff_empty] at b
  exact ⟨a, b⟩

end IGBlueprint.Lib.N43_5Fin
