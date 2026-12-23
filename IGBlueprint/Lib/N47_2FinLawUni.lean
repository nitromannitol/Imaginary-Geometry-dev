import IGBlueprint.Lib.N47_2FinLawPair
import IGBlueprint.Lib.N29_7FinScale

/-!
# Node 47.2, step `LawStep`: the lift of the secants is unique up to full turns

`pair_const`: two lifts of the secants of one map differ by a constant. `sec_pair`: the lift with the prescribed values on the diagonal
extends to the closed half-plane. `pair_dil`: the lift for a dilated chart.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N47_2FinLaw

open IGBlueprint

theorem preconnected_punctured {z : ℂ} (hz : z ∈ H) : IsPreconnected (H \ {z}) := by
  have hz' : 0 < z.im := hz
  have cA : IsPreconnected {w : ℂ | z.im < w.im} := (convex_halfSpace_im_gt _).isPreconnected
  have cB : IsPreconnected (H ∩ {w : ℂ | z.re < w.re}) := (convex_H.inter (convex_halfSpace_re_gt _)).isPreconnected
  have cC : IsPreconnected (H ∩ {w : ℂ | w.im < z.im}) := (convex_H.inter (convex_halfSpace_im_lt _)).isPreconnected
  have cD : IsPreconnected (H ∩ {w : ℂ | w.re < z.re}) := (convex_H.inter (convex_halfSpace_re_lt _)).isPreconnected
  have n1 : ({w : ℂ | z.im < w.im} ∩ (H ∩ {w : ℂ | z.re < w.re})).Nonempty :=
    ⟨⟨z.re + 1, z.im + 1⟩, show z.im < z.im + 1 by linarith, show (0 : ℝ) < z.im + 1 by linarith, show z.re < z.re + 1 by linarith⟩
  have h1 := cA.union' n1 cB
  have n2 : (({w : ℂ | z.im < w.im} ∪ H ∩ {w : ℂ | z.re < w.re}) ∩ (H ∩ {w : ℂ | w.im < z.im})).Nonempty :=
    ⟨⟨z.re + 1, z.im / 2⟩, Or.inr ⟨show (0 : ℝ) < z.im / 2 by linarith, show z.re < z.re + 1 by linarith⟩,
      show (0 : ℝ) < z.im / 2 by linarith, show z.im / 2 < z.im by linarith⟩
  have h2 := h1.union' n2 cC
  have n3 : ((({w : ℂ | z.im < w.im} ∪ H ∩ {w : ℂ | z.re < w.re}) ∪ H ∩ {w : ℂ | w.im < z.im}) ∩ (H ∩ {w : ℂ | w.re < z.re})).Nonempty :=
    ⟨⟨z.re - 1, z.im / 2⟩, Or.inr ⟨show (0 : ℝ) < z.im / 2 by linarith, show z.im / 2 < z.im by linarith⟩,
      show (0 : ℝ) < z.im / 2 by linarith, show z.re - 1 < z.re by linarith⟩
  have h3 := h2.union' n3 cD
  convert h3 using 1
  ext w
  simp only [Set.mem_sdiff, mem_singleton_iff, mem_union, mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨h, hne⟩
    rcases lt_trichotomy z.im w.im with h4 | h4 | h4
    · exact Or.inl (Or.inl (Or.inl h4))
    · rcases lt_trichotomy z.re w.re with h5 | h5 | h5
      · exact Or.inl (Or.inl (Or.inr ⟨h, h5⟩))
      · exact absurd (Complex.ext h5.symm h4.symm) hne
      · exact Or.inr ⟨h, h5⟩
    · exact Or.inl (Or.inr ⟨h, h4⟩)
  · rintro (((h | h) | h) | h)
    · exact ⟨show 0 < w.im from hz'.trans h, fun e => h.ne (by rw [e])⟩
    · exact ⟨h.1, fun e => h.2.ne (by rw [e])⟩
    · exact ⟨h.1, fun e => h.2.ne (by rw [e])⟩
    · exact ⟨h.1, fun e => h.2.ne (by rw [e])⟩

variable {g : ℂ → ℂ} {a : ℂ → ℝ} {S : ℂ × ℂ → ℝ} {L M : ℂ → ℂ → ℝ}

theorem pair_const_H (hL : PairLift H g L) (hM : PairLift H g M) {z w z' w' : ℂ} (hz : z ∈ H) (hw : w ∈ H) (hzw : z ≠ w) (hz' : z' ∈ H)
    (hw' : w' ∈ H) (hzw' : z' ≠ w') : L z w - M z w = L z' w' - M z' w' := by
  have hsl : ∀ z ∈ H, ∀ w ∈ H, z ≠ w → ∀ w' ∈ H, z ≠ w' → L z w - M z w = L z w' - M z w' := fun z hz w hw hzw w' hw' hzw' => by
    refine N29_1.connected_turn_constant (preconnected_punctured hz) (d := fun w => L z w - M z w) ?_ (fun w hw =>
      N27_1Fin.argOf_diff (hL.2 z hz w hw.1 fun e => hw.2 e.symm).1 (hM.2 z hz w hw.1 fun e => hw.2 e.symm).1)
      ⟨hw, fun e => hzw e.symm⟩ ⟨hw', fun e => hzw' e.symm⟩
    have h1 : ∀ {N : ℂ → ℂ → ℝ}, PairLift H g N → ContinuousOn (fun w => N z w) (H \ {z}) := fun hN =>
      hN.1.comp (f := fun w : ℂ => (z, w)) (continuous_const.prodMk continuous_id).continuousOn fun w hw => ⟨hz, hw.1, fun e => hw.2 e.symm⟩
    exact (h1 hL).sub (h1 hM)
  have hsy : ∀ z ∈ H, ∀ w ∈ H, z ≠ w → L z w - M z w = L w z - M w z := fun z hz w hw hzw => by
    rw [(hL.2 z hz w hw hzw).2, (hM.2 z hz w hw hzw).2]
  obtain ⟨v, hv, h1, h2⟩ : ∃ v ∈ H, v ≠ z ∧ v ≠ z' := by
    refine ⟨((z.im + z'.im : ℝ) : ℂ) * Complex.I, mem_mulI (add_pos hz hz'), fun h => ?_, fun h => ?_⟩
    · have h3 := congrArg Complex.im h
      rw [im_mulI] at h3
      have : 0 < z'.im := hz'
      linarith
    · have h3 := congrArg Complex.im h
      rw [im_mulI] at h3
      have : 0 < z.im := hz
      linarith
  rw [hsl z hz w hw hzw v hv h1.symm, hsy z hz v hv h1.symm, hsl v hv z hz h1 z' hz' h2, hsy v hv z' hz' h2,
    hsl z' hz' v hv h2.symm w' hw' hzw']

/-- **Two lifts of the secants differ by a constant.** -/
theorem pair_const (hL : PairLift (closure H) g L) (hM : PairLift (closure H) g M) {z w z' w' : ℂ} (hz : z ∈ closure H)
    (hw : w ∈ closure H) (hzw : z ≠ w) (hz' : z' ∈ closure H) (hw' : w' ∈ closure H) (hzw' : z' ≠ w') :
    L z w - M z w = L z' w' - M z' w' := by
  have hLH := N27_3Fin.pairLift_mono hL subset_closure
  have hMH := N27_3Fin.pairLift_mono hM subset_closure
  set S : Set (ℂ × ℂ) := {p | p.1 ∈ H ∧ p.2 ∈ H ∧ p.1 ≠ p.2} with hS
  set T' : Set (ℂ × ℂ) := {p | p.1 ∈ closure H ∧ p.2 ∈ closure H ∧ p.1 ≠ p.2} with hT'
  have hopen : IsOpen {p : ℂ × ℂ | p.1 ≠ p.2} := isOpen_ne_fun continuous_fst continuous_snd
  have hST : S ⊆ T' := fun p hp => ⟨subset_closure hp.1, subset_closure hp.2.1, hp.2.2⟩
  have hTS : T' ⊆ closure S := by
    intro p hp
    have h1 : p ∈ closure (H ×ˢ H) := by rw [closure_prod_eq]; exact ⟨hp.1, hp.2.1⟩
    rw [_root_.mem_closure_iff] at h1 ⊢
    intro o hoo hpo
    obtain ⟨q, ⟨hq1, hq2⟩, hq3⟩ := h1 _ (hoo.inter hopen) ⟨hpo, hp.2.2⟩
    exact ⟨q, hq1, hq3.1, hq3.2, hq2⟩
  obtain ⟨p₀, hp₀⟩ : S.Nonempty := ⟨(Complex.I, 2 * Complex.I), by show (0 : ℝ) < Complex.I.im; simp, by show (0 : ℝ) < (2 * Complex.I).im; simp,
    fun h => by have := congrArg Complex.im h; norm_num at this⟩
  have h1 : EqOn (fun p : ℂ × ℂ => L p.1 p.2 - M p.1 p.2) (fun _ => L p₀.1 p₀.2 - M p₀.1 p₀.2) T' :=
    EqOn.of_subset_closure (fun p hp => pair_const_H hLH hMH hp.1 hp.2.1 hp.2.2 hp₀.1 hp₀.2.1 hp₀.2.2) (hL.1.sub hM.1) continuousOn_const hST hTS
  exact (h1 (show (z, w) ∈ T' from ⟨hz, hw, hzw⟩)).trans (h1 (show (z', w') ∈ T' from ⟨hz', hw', hzw'⟩)).symm

theorem Sec.pair (h : Sec g a S) : PairLift H g fun z w => S (z, w) := by
  have hsym : ∀ z ∈ H, ∀ w ∈ H, S (z, w) = S (w, z) := fun z hz w hw => by
    have h1 := N29_1.connected_turn_constant (convex_H.prod convex_H).isPreconnected (d := fun p => S p - S p.swap)
      (h.cont.sub (h.cont.comp continuous_swap.continuousOn fun q hq => ⟨hq.2, hq.1⟩)) (fun q hq =>
        N27_1Fin.argOf_diff (h.arg q.1 hq.1 q.2 hq.2) (by rw [N29_5Fin.dslope_symm]; exact h.arg q.2 hq.2 q.1 hq.1))
      (x := (z, w)) (y := (z, z)) ⟨hz, hw⟩ ⟨hz, hz⟩
    have h2 : S (z, w) - S (w, z) = S (z, z) - S (z, z) := h1
    linarith
  refine ⟨h.cont.mono fun p hp => ⟨hp.1, hp.2.1⟩, fun z hz w hw hzw => ⟨?_, hsym z hz w hw⟩⟩
  have h1 := h.arg z hz w hw
  rwa [dslope_of_ne _ hzw.symm, slope_def_field] at h1

/-- **The lift with prescribed values on the diagonal extends to the closed half-plane.** -/
theorem sec_pair (h : Sec g a S) (hd : DifferentiableOn ℂ g H) (hc : ContinuousOn g (closure H)) (hi : InjOn g (closure H)) :
    ∃ L, PairLift (closure H) g L ∧ ∀ z ∈ H, ∀ w ∈ H, z ≠ w → S (z, w) = L z w := by
  obtain ⟨L₀, hL₀⟩ := N29_5Fin.exists_pairLift convex_H isOpen_H ⟨Complex.I, by show (0 : ℝ) < Complex.I.im; simp⟩ subset_closure Subset.rfl hd hc hi
  have hI : Complex.I ∈ H := by show (0 : ℝ) < Complex.I.im; simp
  have h2I : 2 * Complex.I ∈ H := by show (0 : ℝ) < (2 * Complex.I).im; simp
  have hne : Complex.I ≠ 2 * Complex.I := fun h => by have := congrArg Complex.im h; norm_num at this
  have hLH := N27_3Fin.pairLift_mono hL₀ subset_closure
  obtain ⟨n, hn⟩ := N27_1Fin.argOf_diff (hLH.2 _ hI _ h2I hne).1 (h.pair.2 _ hI _ h2I hne).1
  refine ⟨_, N29_7Fin.pairLift_sub hL₀ n, fun z hz w hw hzw => ?_⟩
  have h1 := pair_const_H hLH h.pair hz hw hzw hI h2I hne
  have h2 : L₀ z w - S (z, w) = n * fullTurn := h1.trans hn
  have h3 : fullTurn = 2 * π := rfl
  rw [h3] at h2
  show S (z, w) = L₀ z w - n * (2 * π)
  linarith

theorem dil_mem {β : ℝ} (hβ : 0 < β) {z : ℂ} (hz : z ∈ closure H) : (β : ℂ) * z ∈ closure H := by
  rw [cl_iff] at hz ⊢
  rw [Complex.im_ofReal_mul]; exact mul_nonneg hβ.le hz

theorem dil_memH {β : ℝ} (hβ : 0 < β) {z : ℂ} (hz : z ∈ H) : (β : ℂ) * z ∈ H := by
  show 0 < ((β : ℂ) * z).im
  rw [Complex.im_ofReal_mul]; exact mul_pos hβ hz

/-- **The lift of a dilated chart.** -/
theorem pair_dil {f : ℂ → ℂ} {β : ℝ} (hβ : 0 < β) (hL : PairLift (closure H) f L) (he : ∀ z ∈ closure H, g z = f (β * z)) :
    PairLift (closure H) g fun z w => L (β * z) (β * w) := by
  have hβ' : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ.ne'
  have hc : ContinuousOn (fun p : ℂ × ℂ => ((β : ℂ) * p.1, (β : ℂ) * p.2)) {p | p.1 ∈ closure H ∧ p.2 ∈ closure H ∧ p.1 ≠ p.2} := by fun_prop
  refine ⟨hL.1.comp hc fun p hp => ⟨dil_mem hβ hp.1, dil_mem hβ hp.2.1, fun h => hp.2.2 (mul_left_cancel₀ hβ' h)⟩, fun z hz w hw hzw => ?_⟩
  obtain ⟨h1, h2⟩ := hL.2 _ (dil_mem hβ hz) _ (dil_mem hβ hw) fun h => hzw (mul_left_cancel₀ hβ' h)
  refine ⟨?_, h2⟩
  rw [he z hz, he w hw]
  have h3 : (f (β * w) - f (β * z)) / (w - z) = (β : ℂ) * ((f (β * w) - f (β * z)) / (β * w - β * z)) := by
    have : w - z ≠ 0 := sub_ne_zero.2 hzw.symm
    rw [← mul_sub]
    field_simp
  rw [h3]
  have h4 : ArgOf 0 (β : ℂ) := ⟨hβ', by simp [cis, abs_of_pos hβ]⟩
  simpa using argMul h4 h1

end IGBlueprint.Lib.N47_2FinLaw
