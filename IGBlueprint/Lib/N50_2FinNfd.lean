import IGBlueprint.Lib.N50_2FinNlf
import IGBlueprint.Lib.N50_2FinGbj

/-!
# Node 50.2, `InnerStep`: the field of an inner cell

`inner_arg`: the argument of an inner cell over the target. `inner_field`: its field is the field of the code of 47.2, in the dilated coordinate.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (clH_half gi coverIn_pt coverOut_pt gi_mem gi_diff neg_inv_mem)
open IGBlueprint.Lib.N47_2FinLaw (cl_iff isOpen_H convex_H Rel Cod conf_dil act_dil)
open IGBlueprint.Lib.N42_1Fin (Conf)
open IGBlueprint.Lib.N47_4Fin (dg)
open InteractingSLE.Sec7.Lemma725RefFull (dilField dilField_inv_dilField)

variable {d : Host} {F : SphereMap} {C T : Chamber} {Z : BankPair} {n : ℕ} {e : Cod}

/-- The coordinate of an inner cell. -/
theorem cell_loc (he : Cde d n e) {c : RoundCell} {a : ℝ} (ha : 0 < a) (hc : c.f = (F ∘ exchange ∘ e.sp) ∘ dilation a) {z : ℂ} (hz : z ∈ closure H) :
    localCoord c.f z = Rch F (e.f (a * z)) := by
  have h1 : (a : ℂ) * z ∈ closure H := cl_iff.2 (by
    have := cl_iff.1 hz
    rw [Complex.im_ofReal_mul]; exact mul_nonneg ha.le this)
  rw [← inner_loc (F := F) he h1, hc]
  rfl

/-- **The argument of an inner cell.** -/
theorem inner_arg (hF : Fra d F C) (he : Cde d n e) {ρ τ : ℂ → ℂ → ℝ} (hρ : PairLift (closure H) (Rch F) ρ)
    (hτ : ∀ z ∈ closure H, ∀ w ∈ closure H, z ≠ w → τ z w = e.tn z w + ρ (e.f z) (e.f w)) {c : RoundCell} {a : ℝ} (ha : 0 < a)
    (hc : c.f = (F ∘ exchange ∘ e.sp) ∘ dilation a) (ht : ∀ z w, c.turn z w = τ (a * z) (a * w)) {z : ℂ} (hz : z ∈ H) :
    (c.projected d.q).arg z = dg ρ (e.f (a * z)) + coverArgument (Rch F (e.f (a * z))) + e.ar (a * z) := by
  have hD := conf_dil ha
  have hG := he.2.geom
  have haz := hD.maps hz
  have hei : InjOn e.f H := hG.ginj.mono subset_closure
  -- the dilation at the diagonal
  have hdil : Tendsto (fun w : ℂ => (a : ℂ) * w) (𝓝[≠] z) (𝓝[≠] ((a : ℂ) * z)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((continuous_const.mul continuous_id).tendsto z).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw e1
    exact hw (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ha.ne') e1)
  have l1 := (he.2.diag.2 _ haz).comp hdil
  have l2 := (dg_comp he.2.hol hei he.2.up hF.rdiff (hF.rinj.mono subset_closure) (N27_3Fin.pairLift_mono hρ subset_closure) haz).comp hdil
  have l3 : Tendsto (fun w => c.turn z w + coverArgument (localCoord c.f z)) (𝓝[≠] z)
      (𝓝 (e.ar (a * z) + dg ρ (e.f (a * z)) + coverArgument (Rch F (e.f (a * z))))) := by
    rw [cell_loc he ha hc (subset_closure hz)]
    refine ((l1.add l2).add_const _).congr' ?_
    filter_upwards [near_ev hz] with w hw
    show e.tn (a * z) (a * w) + ρ (e.f (a * z)) (e.f (a * w)) + _ = c.turn z w + _
    rw [ht, hτ _ (subset_closure haz) _ (subset_closure (hD.maps hw.1)) fun e1 => hw.2 (hD.inj hz hw.1 e1)]
  show limUnder (𝓝[≠] z) (fun w => c.turn z w + coverArgument (localCoord c.f z)) = _
  rw [l3.limUnder_eq]; ring

/-- **The field of an inner cell.** -/
theorem inner_field (hF : Fra d F C) (S : Site d) (hM : Conf (Mo d F)) (he : Cde d n e) {ρ τ : ℂ → ℂ → ℝ} (hρ : PairLift (closure H) (Rch F) ρ)
    (hfld : ofl d = coordField hWin (Mo d F) (fun z => dg ρ z + coverArgument (Rch F z)) (chi (dual d.K)) (centeredOut (dual d.K) d.g))
    (hτ : ∀ z ∈ closure H, ∀ w ∈ closure H, z ≠ w → τ z w = e.tn z w + ρ (e.f z) (e.f w)) {c : RoundCell} {a : ℝ} (ha : 0 < a)
    (hc : c.f = (F ∘ exchange ∘ e.sp) ∘ dilation a) (ht : ∀ z w, c.turn z w = τ (a * z) (a * w)) :
    c.coverField d.K d.q d.g = dilField (inv_pos.2 (inv_pos.2 ha)) (e.act d.K (ofl d)) := by
  have hD := conf_dil ha
  have hG := he.2.geom
  have hE : Conf e.f := ⟨he.2.hol, hG.ginj.mono subset_closure, he.2.up⟩
  have hA : ContinuousOn (fun z => dg ρ z + coverArgument (Rch F z)) H :=
    (dg_lift hF.rdiff (hF.rinj.mono subset_closure) (N27_3Fin.pairLift_mono hρ subset_closure)).1.add
      ((N59_2Fin.lift_cover S.q_mem).1.comp hF.rdiff.continuousOn hF.rmaps)
  have hB : ContinuousOn e.ar H := he.2.diag.1.1
  have hME : Conf (Mo d F ∘ e.f) := ⟨hM.hol.comp hE.hol hE.maps, hM.inj.comp hE.inj hE.maps, hM.maps.comp hE.maps⟩
  set k := dual d.K with hk
  have e2 : coordField hWin e.f e.ar (chi k) (ofl d) =
      coordField hWin (Mo d F ∘ e.f) (fun z => dg ρ (e.f z) + coverArgument (Rch F (e.f z)) + e.ar z) (chi k) (centeredOut k d.g) := by
    rw [hfld]
    refine (hM.pullAdd_comp hE (a := fun z => -chi k * (dg ρ z + coverArgument (Rch F z))) (b := fun z => -chi k * e.ar z)
      (continuousOn_const.mul hA) (continuousOn_const.mul hB) _).trans (N14_1.pullAdd_congrOn (V := hWin) (fun _ _ => rfl) (fun z _ => ?_) _)
    show -chi k * (dg ρ (e.f z) + coverArgument (Rch F (e.f z))) + -chi k * e.ar z = -chi k * _
    ring
  have hAB : ContinuousOn (fun z => dg ρ (e.f z) + coverArgument (Rch F (e.f z)) + e.ar z) H :=
    (hA.comp hE.hol.continuousOn hE.maps).add hB
  have e3 : c.coverField d.K d.q d.g = signedIn k (coordField hWin (fun z => (Mo d F ∘ e.f) (a * z))
      (fun z => dg ρ (e.f (a * z)) + coverArgument (Rch F (e.f (a * z))) + e.ar (a * z)) (chi k) (centeredOut k d.g)) := by
    show signedIn k (coordField hWin (localCoord ((c.projected d.q).chart d.q)) (c.projected d.q).arg (chi k) (centeredOut k d.g)) = _
    congr 1
    refine N14_1.pullAdd_congrOn (V := hWin) (fun z hz => ?_) (fun z hz => ?_) _
    · have h1 := hE.maps (hD.maps hz)
      have h2 : c.f (pt z) = pt (Rch F (e.f (a * z))) := by
        rw [hF.val (subset_closure h1), hc]
        show (F ∘ exchange) (e.sp (pt ((a : ℂ) * z))) = _
        rw [he.2.val _ (subset_closure (hD.maps hz))]
      show value (coverOut d.q (c.f (pt z))) = Mo d F (e.f (a * z))
      rw [h2, coverOut_pt S.q_mem (hF.rmaps h1)]; rfl
    · show -chi k * _ = -chi k * _
      rw [inner_arg hF he hρ hτ ha hc ht hz]
  have e4 : e.act d.K (ofl d) = dilField (inv_pos.2 ha) (c.coverField d.K d.q d.g) := by
    show signedIn k (coordField hWin e.f e.ar (chi k) (ofl d)) = _
    rw [e2, act_dil hME hAB ha, e3]
  rw [e4]
  exact (dilField_inv_dilField (inv_pos.2 ha) _).symm

end IGBlueprint.Lib.N50_2Fin
