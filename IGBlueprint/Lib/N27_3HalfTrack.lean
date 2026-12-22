import IGBlueprint.Lib.N27_3StartMobius
import IGBlueprint.Lib.N27_3Track
import IGBlueprint.Lib.N27_3TrackSecants

/-!
The preimage of an arm piece in the half plane: the disk preimage moved by the inverse of the
start Mobius map, together with its secant argument.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib

def startInv (c τ w : ℂ) : ℂ := (w * conj τ - c * τ) / (w - c)

theorem startMob_startInv {c τ w : ℂ} (hc : c ≠ 0) (hτ : 0 < τ.im) (hw : w ≠ c) :
    startMob c τ (startInv c τ w) = w := by
  have h0 : w - c ≠ 0 := sub_ne_zero.2 hw
  have h1 : conj τ - τ ≠ 0 := by
    refine sub_ne_zero.2 fun h => ?_
    have := congrArg Complex.im h
    rw [conj_im] at this
    linarith
  have hA : startInv c τ w - τ = w * (conj τ - τ) / (w - c) := by
    unfold startInv
    field_simp
    ring
  have hB : startInv c τ w - conj τ = c * (conj τ - τ) / (w - c) := by
    unfold startInv
    field_simp
    ring
  unfold startMob
  rw [hA, hB]
  field_simp

theorem startInv_im {c τ w : ℂ} (hc : ‖c‖ = 1) (hw : w ≠ c) :
    (startInv c τ w).im = τ.im * (1 - normSq w) / normSq (w - c) := by
  have h0 : normSq (w - c) ≠ 0 := (normSq_pos.2 (sub_ne_zero.2 hw)).ne'
  have hc1 : c.re * c.re + c.im * c.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, hc, one_pow]
  unfold startInv
  rw [div_im, ← sub_div]
  congr 1
  simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im]
  linear_combination τ.im * hc1

theorem continuousOn_startInv (c τ : ℂ) : ContinuousOn (startInv c τ) {c}ᶜ :=
  ((continuous_id.mul continuous_const).sub continuous_const).continuousOn.div
    (continuous_id.sub continuous_const).continuousOn fun _ hw => sub_ne_zero.2 hw

theorem exists_half_track {c τ x : ℂ} {s u r : ℝ} {P : ℝ → ℂ} (hur : u < r)
    (hc : ‖c‖ = 1) (hτ : 0 < τ.im) (hx : ‖x‖ = 1) (hxc : x ≠ c)
    (hs : startMob c τ s = x) (hP : ContinuousOn P (Icc u r)) (hPi : InjOn P (Icc u r))
    (hPu : P u = x) (hPD : MapsTo P (Ioc u r) (ball 0 1)) :
    ∃ p : ℝ → ℂ, ContinuousOn p (Icc u r) ∧ InjOn p (Icc u r) ∧ p u = (s : ℂ) ∧
      MapsTo p (Ioc u r) H ∧ (∀ t ∈ Icc u r, startMob c τ (p t) = P t) ∧
      ∃ L : ℝ → ℝ → ℝ, liftedSecants (Icc u r) p L ∧
        ∀ i ∈ Ioc u r, L u i = (p i - p u).arg := by
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [hc]; exact one_ne_zero)
  have hsplit : ∀ t ∈ Icc u r, t = u ∨ t ∈ Ioc u r := fun t ht =>
    ht.1.eq_or_lt.imp Eq.symm fun h => ⟨h, ht.2⟩
  have hPc : ∀ t ∈ Icc u r, P t ≠ c := by
    intro t ht h
    rcases hsplit t ht with h' | h'
    · rw [h', hPu] at h
      exact hxc h
    · have := mem_ball_zero_iff.1 (hPD h')
      rw [h, hc] at this
      exact lt_irrefl _ this
  set p : ℝ → ℂ := fun t => startInv c τ (P t) with hp
  have hmob : ∀ t ∈ Icc u r, startMob c τ (p t) = P t := fun t ht =>
    startMob_startInv hc0 hτ (hPc t ht)
  have hpc : ContinuousOn p (Icc u r) := (continuousOn_startInv c τ).comp hP hPc
  have hpi : InjOn p (Icc u r) := by
    intro a ha b hb hab
    refine hPi ha hb ?_
    rw [← hmob a ha, ← hmob b hb, hab]
  have hpu : p u = (s : ℂ) := by
    have hsτ : (s : ℂ) - conj τ ≠ 0 := by
      refine sub_ne_zero.2 fun h => ?_
      have := congrArg Complex.im h
      rw [conj_im, ofReal_im] at this
      linarith
    have h1 : x * ((s : ℂ) - conj τ) = c * ((s : ℂ) - τ) := by
      rw [← hs]
      unfold startMob
      rw [div_mul_cancel₀ _ hsτ]
    show startInv c τ (P u) = _
    rw [hPu]
    unfold startInv
    rw [div_eq_iff (sub_ne_zero.2 hxc)]
    linear_combination (-1 : ℂ) * h1
  have hpH : MapsTo p (Ioc u r) H := by
    intro t ht
    have htI := Ioc_subset_Icc_self ht
    show 0 < (p t).im
    rw [hp]
    simp only
    rw [startInv_im hc (hPc t htI)]
    have h1 := mem_ball_zero_iff.1 (hPD ht)
    have h2 : normSq (P t) < 1 := by
      rw [normSq_eq_norm_sq]
      exact pow_lt_one₀ (norm_nonneg _) h1 two_ne_zero
    exact div_pos (mul_pos hτ (sub_pos.2 h2)) (normSq_pos.2 (sub_ne_zero.2 (hPc t htI)))
  refine ⟨p, hpc, hpi, hpu, hpH, hmob, ?_⟩
  exact exists_track_secants hur hpc hpi (by rw [hpu, ofReal_im]) fun t ht => hpH ht

end IGBlueprint.Lib.N27_3
