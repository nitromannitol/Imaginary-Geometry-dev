import IGBlueprint.Lib.N68_1FinWnd
import IGBlueprint.Lib.N68_1FinBas
import IGBlueprint.Lib.N68_1FinOrd
import IGBlueprint.Lib.N49_3FinHlf

/-!
# Node 68.1: the designated visits of a bank

`Win e y`: the boundary point `e` of the witness is not between `0` and `y`. `old_win`: the path before the fusion is over the shore point `y` at the principal
place iff `Win e y`. `des_iff`: the bank `s` visits the principal place over `y` iff `Win e y` and the past visits `y`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N68_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (wp lc lc_exp lc_im lc_cont lc_zero liftC liftF Is)
open IGBlueprint.Lib.N59_2Fin (wc)

local notation "I" => unitInterval

variable {d : TargetFrame} {u : ℂ} {C : Chamber} {D₀ : RoundCell} {s : Side} {y : ℝ}

/-- `e` is not between `0` and `y`. -/
def Win (e : Sph) (y : ℝ) : Prop := e = pole ∨ ∃ p : ℝ, e = realPt p ∧ 0 < p * (p - y)

theorem front_real {x : Sph} (hx : x ∈ frontier half) (h : x ≠ pole) : ∃ p : ℝ, x = realPt p := by
  have h1 := N47_2Fin.pt_value h
  have h2 : 0 ≤ (value x).im := N47_2Fin.mem_chalf.1 (h1.symm ▸ hx.1)
  have h3 : ¬ 0 < (value x).im := fun h3 => by
    have h4 := (N1_1.isOpen_half.frontier_eq ▸ hx).2
    rw [← h1] at h4; exact h4 (N57_2Fin.pt_half.2 h3)
  exact ⟨(value x).re, h1.symm.trans (congrArg pt (Complex.ext (by simp) (by rw [Complex.ofReal_im]; linarith)))⟩

/-- The fusion of the target. -/
abbrev Fus (d : TargetFrame) (u : ℂ) : Fusion := fusedAt d.K d.w d.g u

namespace Sit

variable (S : Sit d u C D₀)
include S

theorem whl : N47_2Fin.Whole (Fusion.r (Fus d u)) := S.run.whole
theorem agn : N23_1Fin.AllGen (Fusion.r (Fus d u)).W := S.run.gen
theorem str : (Fusion.r (Fus d u)).W 0 = 2 * u.arg := S.w0

theorem lift_eq : fullLift d.K d.w u d.g = liftC (Fusion.r (Fus d u)) := N57_2Fin.trace_eq S.whl S.agn u S.str

theorem disc_lc (t : ℝ≥0) : coverDisk u (wp (lc (Fusion.r (Fus d u)) t)) = pt ((Fusion.r (Fus d u)).tip t) := by
  rw [N57_2Fin.cover_wp, lc_exp S.agn u S.str]

theorem lc_mem (t : ℝ≥0) : wp (lc (Fusion.r (Fus d u)) t) ∈ (fullLift d.K d.w u d.g).trace := by
  rw [S.lift_eq]
  have hF := N57_2Fin.liftF_cont S.whl S.agn
  unfold liftC
  rw [N5_2.trace_ofFun hF]
  have h1 : (0:ℝ) < 1 + t := by positivity
  refine ⟨t / (1 + t), ⟨by positivity, (div_le_one h1).2 (by linarith)⟩, ?_⟩
  have h2 : (t : ℝ) / (1 + t) < 1 := (div_lt_one h1).2 (by linarith)
  unfold liftF
  rw [ite_eq_left h2]
  congr 2
  have h3 : (t : ℝ) / (1 + t) / (1 - t / (1 + t)) = t := by field_simp; ring
  rw [h3, Real.toNNReal_coe]

/-- **The shore visits of the path before the fusion.** -/
theorem old_win {t : ℝ≥0} (ht : t ≤ Fusion.time (Fus d u)) {β : ℝ} (hβ : lc (Fusion.r (Fus d u)) t = β) (e : coverIn u (wp β) = realPt y) :
    β = ps u y ↔ Win d.e y := by
  set r := Fusion.r (Fus d u) with hr
  set T := Fusion.time (Fus d u) with hT
  have hA := S.agn
  have hw := S.whl
  have hti : Continuous fun q : ℝ => ((t : ℝ) * q).toNNReal := continuous_real_toNNReal.comp (by fun_prop)
  have hP : Pth u (fun q => wp (lc r ((t : ℝ) * q).toNNReal)) β y := by
    refine ⟨S.hu, (N57_2Fin.wp_cont.comp ((lc_cont hA).comp hti)).continuousOn, ?_, ?_, fun q _ => N57_2Fin.wp_closure (lc_im hA _), fun q _ => N57_2Fin.wp_ne _,
      fun q _ => S.gd.miss _ (S.lc_mem _), e⟩
    · show wp (lc r ((t : ℝ) * 0).toNNReal) = _
      rw [mul_zero, Real.toNNReal_zero, lc_zero hA]; exact N57_2Fin.wp_zero
    · show wp (lc r ((t : ℝ) * 1).toNNReal) = _
      rw [mul_one, Real.toNNReal_coe, hβ]
  -- the clock of the past
  have hc := N49_3Fin.cut_cont hw S.hu T
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hc
  have eP : Fusion.past (Fus d u) = Curve.ofFun (diskToHalf u ∘ N47_2Fin.arcF r T) := N49_3Fin.cut_eq hw S.hu T
  have hrun : ∀ q : ℝ≥0, q ≤ T → ∃ v ∈ I, (v:ℝ) * T = q ∧ (Fusion.past (Fus d u)).run (φ v) = coverIn u (wp (lc r q)) := fun q hq => by
    have hv : ((q : ℝ) / T) ∈ I ∧ (q : ℝ) / T * T = q := by
      rcases eq_or_ne T 0 with h0 | h0
      · have h1 : q = 0 := le_antisymm (h0 ▸ hq) zero_le
        rw [h0, h1]; simp
      · have h1 : (0:ℝ) < T := lt_of_le_of_ne T.2 (fun h => h0 (NNReal.coe_eq_zero.1 h.symm))
        exact ⟨⟨by positivity, (div_le_one h1).2 hq⟩, div_mul_cancel₀ _ h1.ne'⟩
    refine ⟨_, hv.1, hv.2, ?_⟩
    rw [eP, hφ.run _ hv.1]
    show diskToHalf u (pt (r.tip ((T : ℝ) * (q / T)).toNNReal)) = diskToHalf u (coverDisk u _)
    rw [S.disc_lc, mul_comm, hv.2, Real.toNNReal_coe]
  obtain ⟨v, hv, hvT, hvr⟩ := hrun t ht
  rw [hβ, e] at hvr
  have hρ : φ v < 1 := lt_of_le_of_ne (hφ.maps hv).2 fun h => by
    rw [h] at hvr
    exact N59_1Fin.real_not_half y (hvr ▸ S.gd.inner)
  obtain ⟨-, w2, -, -, w5, -, -⟩ := S.wit
  obtain ⟨b1, b2, A, ⟨z, hz, hAz⟩, hA1, hA2⟩ := w5 (φ v) ⟨(hφ.maps hv).1, hρ⟩
  set B := ((Fusion.past (Fus d u)).part 0 (φ v)).trace with hB
  have hBt : B = (Fusion.past (Fus d u)).run '' Icc 0 (φ v) := N15_1.trace_part _ le_rfl (hφ.maps hv).1 hρ.le
  have hAs : A ⊆ half \ B := hAz ▸ connectedComponentIn_subset _ _
  have huA : pt u ∈ A := by
    have h1 : pt u ∈ half \ B := ⟨N57_2Fin.pt_half.2 S.hu, b2⟩
    rw [hAz] at hA2 ⊢; exact N57_2Fin.comp_adh hA2 h1 hz
  have hΓ : IsPreconnected (insert d.e A) := (hAz ▸ isPreconnected_connectedComponentIn : IsPreconnected A).subset_closure (subset_insert _ _)
    (insert_subset hA1 subset_closure)
  have hΓh : insert d.e A ⊆ closure half := insert_subset S.he.1 ((hAs.trans sdiff_subset).trans subset_closure)
  have hoff : ∀ q ∈ I, coverIn u (wp (lc r ((t : ℝ) * q).toNNReal)) ∉ insert d.e A := fun q hq => by
    have h1 : ((t : ℝ) * q).toNNReal ≤ t := by
      rw [Real.toNNReal_le_iff_le_coe]; exact mul_le_of_le_one_right t.2 hq.2
    obtain ⟨v', hv', e1, e2⟩ := hrun _ (h1.trans ht)
    have h2 : coverIn u (wp (lc r ((t : ℝ) * q).toNNReal)) ∈ B := by
      rw [hBt, ← e2]
      rcases eq_or_ne (T : ℝ) 0 with h0 | h0
      · have h4 : ((t : ℝ) * q).toNNReal = t := by
          have h5 : t = 0 := by
            have : (t : ℝ) ≤ T := ht
            rw [h0] at this; exact NNReal.coe_eq_zero.1 (le_antisymm this t.2)
          rw [h5]; simp
        rw [e2, h4, hβ, e, ← hvr]; exact ⟨φ v, ⟨(hφ.maps hv).1, le_rfl⟩, rfl⟩
      · have h3 : v' ≤ v := by
          have h4 : v' * (T:ℝ) ≤ v * T := by rw [e1, hvT]; exact h1
          exact le_of_mul_le_mul_right h4 (lt_of_le_of_ne T.2 (Ne.symm h0))
        exact ⟨φ v', ⟨(hφ.maps hv').1, hφ.mono hv' hv h3⟩, rfl⟩
    rintro (h3 | h3)
    · exact b1 (h3 ▸ h2)
    · exact (hAs h3).2 h2
  constructor
  · intro h1
    by_contra hn
    unfold Win at hn
    push Not at hn
    obtain ⟨n1, n2⟩ := hn
    obtain ⟨p, hp⟩ : ∃ p : ℝ, d.e = realPt p := front_real S.he n1
    have hp0 : p ≠ 0 := fun h => S.he0 (by rw [hp, h]; exact N7_3Fin.realPt_zero)
    have hpy : p - y ≠ 0 := fun h => by
      refine b1 ?_
      rw [hBt, hp, sub_eq_zero.1 h, ← hvr]; exact ⟨φ v, ⟨(hφ.maps hv).1, le_rfl⟩, rfl⟩
    exact hP.princ_not hΓ hΓh hoff (Or.inr huA) (hp ▸ Or.inl rfl) (lt_of_le_of_ne (n2 p hp) (mul_ne_zero hp0 hpy)) h1
  · intro h1
    exact hP.princ hΓ hΓh hoff (Or.inr huA) (Or.inl rfl) h1

omit S in
theorem ray_iff (hu : u ∈ H) : y ∈ s.opp.ray ↔ 0 < s.opp.sign * ps u y := by
  have h0 := ps_zero hu
  have hm := ps_mono hu
  unfold Side.ray
  cases s <;> simp only [Side.opp, Side.sign, mem_ofPred_eq]
  · rw [one_mul, one_mul]; nth_rw 2 [← h0]; exact hm.lt_iff_lt.symm
  · rw [show (0 < -1 * y) = (y < 0) from propext ⟨fun h => by linarith, fun h => by linarith⟩,
      show (0 < -1 * ps u y) = (ps u y < 0) from propext ⟨fun h => by linarith, fun h => by linarith⟩]
    nth_rw 2 [← h0]; exact hm.lt_iff_lt.symm

theorem banks_is : Is (geometricBanks d.K d.w u d.g) (fullLift d.K d.w u d.g) := is_of S.gd.shape.2.2.2.2

theorem past_real {x : Sph} (hx : x ∈ (Fusion.past (Fus d u)).trace) : ∃ t ≤ Fusion.time (Fus d u), coverIn u (wp (lc (Fusion.r (Fus d u)) t)) = x := by
  have h1 := N49_3Fin.cut_trace S.whl S.hu (Fusion.time (Fus d u))
  rw [show Fusion.past (Fus d u) = ((Fusion.r (Fus d u)).arc (Fusion.time (Fus d u))).map (diskToHalf u) from rfl, h1] at hx
  obtain ⟨-, ⟨t, ht, rfl⟩, rfl⟩ := hx
  exact ⟨t, ht.2, by show diskToHalf u (coverDisk u _) = _; rw [S.disc_lc]; rfl⟩

theorem real_past {t : ℝ≥0} (ht : t ≤ Fusion.time (Fus d u)) : coverIn u (wp (lc (Fusion.r (Fus d u)) t)) ∈ (Fusion.past (Fus d u)).trace := by
  rw [show Fusion.past (Fus d u) = ((Fusion.r (Fus d u)).arc (Fusion.time (Fus d u))).map (diskToHalf u) from rfl, N49_3Fin.cut_trace S.whl S.hu]
  exact ⟨_, ⟨t, ⟨zero_le, ht⟩, rfl⟩, by show _ = diskToHalf u (coverDisk u _); rw [S.disc_lc]; rfl⟩

/-- A real place of the lifted path on the side of the ray is on the bank. -/
theorem wall {β : ℝ} (hβ : 0 < s.opp.sign * β) (h : wp β ∈ (fullLift d.K d.w u d.g).trace) : wp β ∈ (geometricBanks d.K d.w u d.g s).trace := by
  have hI := S.banks_is
  have hb0 : β ≠ 0 := fun h => by rw [h, mul_zero] at hβ; exact lt_irrefl _ hβ
  have e : wp β = realPt (-β⁻¹) := N47_2Fin.exch_real hb0
  have h1 : wp β ∈ (geometricBanks d.K d.w u d.g).closed := N47_2Fin.trace_closed (N47_2Fin.pre_of_ordered hI.ord) h
  have h2 : wp β ∈ (geometricBanks d.K d.w u d.g).rim := h1.resolve_left fun h3 => by
    obtain ⟨B, hB, h4⟩ := mem_iUnion₂.1 h3
    exact N59_1Fin.real_not_half _ (e ▸ hI.disk B hB h4)
  have h0 : (fullLift d.K d.w u d.g).start = pole := S.lifted.2.1
  have hf : (fullLift d.K d.w u d.g).finish = pt 0 := S.gd.shape.2.1
  rw [e] at h2 ⊢
  cases s
  · refine h2.elim id fun h3 => wall_neg hI h0 hf (x := -β⁻¹) ?_ h3
    simp only [Side.opp, Side.sign, one_mul] at hβ
    exact neg_neg_of_pos (inv_pos.2 hβ)
  · refine h2.elim (fun h3 => wall_pos hI h0 hf (x := -β⁻¹) ?_ h3) id
    simp only [Side.opp, Side.sign] at hβ
    exact neg_pos.2 (inv_lt_zero.2 (by linarith))

/-- **The designated visits.** -/
theorem des_iff (hy : y ∈ s.opp.ray) : wp (ps u y) ∈ (geometricBanks d.K d.w u d.g s).trace ↔ Win d.e y ∧ realPt y ∈ (Fusion.past (Fus d u)).trace := by
  have hy0 : y ≠ 0 := fun h => by
    rw [h] at hy; unfold Side.ray at hy; rw [mem_ofPred_eq, mul_zero] at hy; exact lt_irrefl _ hy
  have hσ := (ray_iff S.hu).1 hy
  have hb0 : ps u y ≠ 0 := fun h => by rw [h, mul_zero] at hσ; exact lt_irrefl _ hσ
  have hI := S.banks_is
  constructor
  · rintro ⟨t, ht, e⟩
    have h0 : t ≠ 0 := fun h => by
      rw [h, show (geometricBanks d.K d.w u d.g s).run 0 = pt 0 from (hI.ord.1 s).2.1.trans S.gd.shape.2.1] at e
      exact N57_2Fin.wp_ne _ e.symm
    have h1 : t ≠ 1 := fun h => by
      rw [h, show (geometricBanks d.K d.w u d.g s).run 1 = pole from (hI.ord.1 s).2.2.trans S.lifted.2.1, ← N57_2Fin.wp_zero] at e
      exact hb0 (Complex.ofReal_injective (N57_2Fin.wp_inj e).symm)
    obtain ⟨t', ht', e'⟩ := S.gd.old' s t ⟨lt_of_le_of_ne ht.1 h0.symm, lt_of_le_of_ne ht.2 h1⟩ _ e (ps_des S.hu hy) ⟨y, hy, ps_cover S.hu y⟩
    exact ⟨(S.old_win ht' e' (ps_cover S.hu y)).1 rfl, by rw [← ps_cover S.hu y, ← e']; exact S.real_past ht'⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨t, ht, e⟩ := S.past_real h2
    have h3 : (lc (Fusion.r (Fus d u)) t).im = 0 := by
      have h4 := N57_2Fin.real_of (x := wp (lc (Fusion.r (Fus d u)) t)) (N57_2Fin.wp_closure (lc_im S.agn _))
        (fun h => N59_1Fin.real_not_half y (e ▸ cin_half S.hu h)) (N57_2Fin.wp_ne _)
      rwa [N57_2Fin.wc_wp] at h4
    have h5 : lc (Fusion.r (Fus d u)) t = ((lc (Fusion.r (Fus d u)) t).re : ℝ) := Complex.ext (by simp) (by simp [h3])
    have h6 := (S.old_win ht h5 (h5 ▸ e)).2 h1
    refine S.wall hσ ?_
    rw [← h6, ← h5]; exact S.lc_mem t

end Sit

end IGBlueprint.Lib.N68_1Fin
