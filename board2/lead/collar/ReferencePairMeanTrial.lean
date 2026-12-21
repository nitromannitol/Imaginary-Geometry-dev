import IGBlueprint.Lib.N4_1ReferenceRewordEq
import IGBlueprint.Lib.N4_1ReferenceMeanScale
import InteractingSLE.Spec.Ito.Loewner
import IGBlueprint.Lib.N15_1Markov
import IGBlueprint.Lib.N61_1S
import IGBlueprint.Lib.N4_1AmbientAffineRead

set_option autoImplicit false
noncomputable section
open Set Complex QuantumZipper InteractingSLE IGBlueprint
open scoped NNReal Real
namespace IGBlueprint.Lib.N4_1
open N61_1 N15_1M InteractingSLE.Sec7.Dilation

/-- Terminal force coordinates scale exactly with the actual dilated
stage, including zero gaps and the last closed force position. -/
theorem reword_sdil_eq {c : ℝ≥0} (hc : c≠0) (a : Stage) (w : Word) (T : ℝ≥0) :
    (sdil c a).reword (wdil (√(c:ℝ))⁻¹ w) (T/c)=wdil (√(c:ℝ))⁻¹ (a.reword w T) := by
  let k := (√(c:ℝ))⁻¹
  have ht : c*(T/c)=T := by rw [←mul_div_assoc,mul_div_cancel_left₀ _ hc]
  unfold Stage.reword wdil
  congr 1
  · rw [List.map_ofFn]
    apply List.ext_get
    · simp
    · intro n hn₁ hn₂
      simp only [List.get_ofFn,Prod.fst,Prod.snd]
      apply Prod.ext
      · change k*a.V .left n (c*(T/c))-k*a.W (c*(T/c))=
          k*(a.V .left n T-a.W T)
        rw [ht,mul_sub]
      · change (wdil k w).ρL _=w.ρL _
        rw [ρL_wdil]
        rfl
  · rw [List.map_ofFn]
    apply List.ext_get
    · simp
    · intro n hn₁ hn₂
      simp only [List.get_ofFn,Prod.fst,Prod.snd]
      apply Prod.ext
      · change k*a.V .right n (c*(T/c))-k*a.W (c*(T/c))=
          k*(a.V .right n T-a.W T)
        rw [ht,mul_sub]
      · change (wdil k w).ρR _=w.ρR _
        rw [ρR_wdil]
        rfl

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.reword_sdil_eq

open scoped ENNReal
namespace IGBlueprint.Lib.N4_1
open N61_1 InteractingSLE.Sec7.Dilation

/-- Positive capacity dilation of a stopped reference stage preserves
the restarted harmonic value and the actual logarithmic winding. -/
theorem reference_sdil_mean {c : ℝ≥0} (hc : c≠0) (a : Stage) (w : Word) (T : ℝ≥0)
    (q : ℝ) (hw : (a.reword w T).ordered) {z : ℂ}
    (hz : fwdMap (fun r : ℝ => a.W r.toNNReal) T z∈H) :
    let k := (√(c:ℝ))⁻¹
    let a' := sdil c a
    let W := fun r : ℝ => a.W r.toNNReal
    let W' := fun r : ℝ => a'.W r.toNNReal
    (a'.reword (wdil k w) (T/c)).mean q (fwdMap W' (T/c) ((k:ℂ)*z))-
      chi q*(logDerivFwd W' (T/c) ((k:ℂ)*z)).im =
    (a.reword w T).mean q (fwdMap W T z)-chi q*(logDerivFwd W T z).im := by
  intro k a' W W'
  let d := √(c:ℝ)
  have hd : 0<d := Real.sqrt_pos.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc))
  have hk : 0<k := inv_pos.2 hd
  have hd2 : d^2=(c:ℝ) := Real.sq_sqrt c.coe_nonneg
  let U := fun r => W (d^2*r)/d
  have hEq : EqOn W' U (Icc 0 ((T/c:ℝ≥0):ℝ)) := by
    intro r hr
    have he : c*r.toNNReal=(d^2*r).toNNReal := by
      apply NNReal.coe_injective
      rw [NNReal.coe_mul,Real.coe_toNNReal _ hr.1,Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) hr.1),hd2]
    change (√(c:ℝ))⁻¹*a.W (c*r.toNNReal)=a.W (d^2*r).toNNReal/d
    rw [he,div_eq_mul_inv,mul_comm]
  have ht : d^2*((T/c:ℝ≥0):ℝ)=T := by
    rw [hd2,NNReal.coe_div,←mul_div_assoc,mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 hc)]
  have hz' : (d:ℂ)*((k:ℂ)*z)=z := by
    change (d:ℂ)*(((d⁻¹:ℝ):ℂ)*z)=z
    rw [←mul_assoc,←ofReal_mul,mul_inv_cancel₀ hd.ne',ofReal_one,one_mul]
  have hmap : fwdMap W' (T/c) ((k:ℂ)*z)=(k:ℂ)*fwdMap W T z := by
    change fwdMap W' ((T/c:ℝ≥0):ℝ) ((k:ℂ)*z)=_
    rw [Ito.fwdMap_congr_of_eqOn hEq,B3d.fwdMap_scale_of W hd (T/c).coe_nonneg,hz',ht]
    change fwdMap W T z/(d:ℂ)=((d⁻¹:ℝ):ℂ)*fwdMap W T z
    rw [div_eq_mul_inv,ofReal_inv,mul_comm]
  have hlog : logDerivFwd W' (T/c) ((k:ℂ)*z)=logDerivFwd W T z := by
    change logDerivFwd W' ((T/c:ℝ≥0):ℝ) ((k:ℂ)*z)=_
    rw [Ito.logDerivFwd_congr_of_eqOn hEq (T/c).coe_nonneg le_rfl,
      Theorem14.GW2Sdl.logDerivFwd_scale_of W hd (T/c).coe_nonneg,hz',ht]
  change ((sdil c a).reword (wdil (√(c:ℝ))⁻¹ w) (T/c)).mean q (fwdMap W' (T/c) ((k:ℂ)*z))-
    chi q*(logDerivFwd W' (T/c) ((k:ℂ)*z)).im = _
  rw [reword_sdil_eq hc,hmap,hlog]
  exact congrArg (fun m : ℝ => m-chi q*(logDerivFwd W T z).im) (word_mean_wdil hk hw q hz)

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.reference_sdil_mean

open scoped ENNReal
namespace IGBlueprint.Lib.N4_1
open N61_1

/-- The reference restarted mean and winding, read at a common
reference point, are unchanged by the positive dilation used to
identify the successful physical records. -/
theorem reference_pair_mean_same_prefix {q : ℝ}
    {c : ℝ≥0} (hc : c≠0) {a b : Stage} {w : Word} {T : ℝ≥0} {β β' : ℝ≥0 → ℝ}
    (hT : 0<T)
    (hTa : ((T/c:ℝ≥0):ℝ≥0∞)≤a.life) (hTb : ((T/c:ℝ≥0):ℝ≥0∞)≤(sdil c b).life)
    (ha : IsIntegratedSLEPath q (wdil (√(c:ℝ))⁻¹ w).xL (wdil (√(c:ℝ))⁻¹ w).xR
      (wdil (√(c:ℝ))⁻¹ w).ρL (wdil (√(c:ℝ))⁻¹ w).ρR a.W
      (fun i => a.toDrive.left (wdil (√(c:ℝ))⁻¹ w) i)
      (fun i => a.toDrive.right (wdil (√(c:ℝ))⁻¹ w) i) β a.life)
    (hb : IsIntegratedSLEPath q (wdil (√(c:ℝ))⁻¹ w).xL (wdil (√(c:ℝ))⁻¹ w).xR
      (wdil (√(c:ℝ))⁻¹ w).ρL (wdil (√(c:ℝ))⁻¹ w).ρR (sdil c b).W
      (fun i => (sdil c b).toDrive.left (wdil (√(c:ℝ))⁻¹ w) i)
      (fun i => (sdil c b).toDrive.right (wdil (√(c:ℝ))⁻¹ w) i) β' (sdil c b).life)
    (hWa : Continuous a.W) (hWb : Continuous (sdil c b).W)
    (haL : ∀ i, Continuous (a.toDrive.left (wdil (√(c:ℝ))⁻¹ w) i))
    (haR : ∀ i, Continuous (a.toDrive.right (wdil (√(c:ℝ))⁻¹ w) i))
    (hbL : ∀ i, Continuous ((sdil c b).toDrive.left (wdil (√(c:ℝ))⁻¹ w) i))
    (hbR : ∀ i, Continuous ((sdil c b).toDrive.right (wdil (√(c:ℝ))⁻¹ w) i))
    (he : EqOn a.W (sdil c b).W (Icc 0 (T/c)))
    (hw : (b.reword w T).ordered) {z : ℂ}
    (hz : fwdMap (fun r : ℝ => b.W r.toNNReal) T z∈H) :
    let k := (√(c:ℝ))⁻¹
    let Wa := fun r : ℝ => a.W r.toNNReal
    let Wb := fun r : ℝ => b.W r.toNNReal
    (a.reword (wdil k w) (T/c)).mean q (fwdMap Wa (T/c:ℝ≥0) ((k:ℂ)*z))-
      chi q*(logDerivFwd Wa (T/c:ℝ≥0) ((k:ℂ)*z)).im =
      (b.reword w T).mean q (fwdMap Wb T z)-chi q*(logDerivFwd Wb T z).im := by
  intro k Wa Wb
  have hs : 0<T/c := div_pos hT (pos_iff_ne_zero.2 hc)
  have heW := reference_stopped_reword_eq ha hb hWa hWb haL haR hbL hbR hs hTa hTb he
  have hc' : EqOn Wa (fun r : ℝ => (sdil c b).W r.toNNReal) (Icc 0 ((T/c:ℝ≥0):ℝ)) :=
    fun t ht => he ⟨bot_le,Real.toNNReal_le_iff_le_coe.2 ht.2⟩
  rw [heW]
  change ((sdil c b).reword (wdil k w) (T/c)).mean q (fwdMap Wa ((T/c:ℝ≥0):ℝ) ((k:ℂ)*z))-
    chi q*(logDerivFwd Wa ((T/c:ℝ≥0):ℝ) ((k:ℂ)*z)).im = _
  rw [Ito.fwdMap_congr_of_eqOn hc',Ito.logDerivFwd_congr_of_eqOn hc' (T/c).coe_nonneg le_rfl]
  exact reference_sdil_mean hc b w T q hw hz

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.reference_pair_mean_same_prefix
