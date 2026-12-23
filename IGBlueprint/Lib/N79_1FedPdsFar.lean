import IGBlueprint.Lib.N79_1FedPdsStg
import IGBlueprint.Lib.N79_1FedPdsSgn

/-!
# The repaired rule for two lines of node 79.1

`StayEdge` is false for `|n| = 1` when the line of the larger angle starts on the right and the contact is between the roots (argument on paper). `stay_good`: the rule
holds at a contact `x` if `n (y - y') ≤ 0`, or if `x` is on the same side of both roots. No open part is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1FedPds

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1FedPsd (flat flatLine)
open IGBlueprint.Lib.N79_1FedRwf (Apart)
open IGBlueprint.Lib.N79_1FedRwl (flat_valid flat_spec restrict_twice small_win small_le)
open IGBlueprint.Lib.N79_1Edge (halfD)
open IGBlueprint.Lib.N79_1FedCon (disc_le)
open IGBlueprint.AnnularCut (halfDisc)

variable {q v : ℝ}

/-- `A` starts on the right with the larger angle. No common arc with one clock ends at a real point beyond both roots. -/
theorem cross_far (hq : flowing q) {x₁ x₂ θ₁ θ₂ : ℝ} (hx : x₂ < x₁) (hθ : θ₂ + π ≤ θ₁)
    (h1 : ((flat v).word q x₁ θ₁).ready) (h2 : ((flat v).word q x₂ θ₂).ready) :
    ∀ᵐ h ∂(flat v).law, ∀ (a b : ℝ → ℝ) (p : ℝ), 0 < (p - x₁) * (p - x₂) → ¬ Ride ((flat v).line q x₁ θ₁ h) ((flat v).line q x₂ θ₂ h) a b p := by
  have hv := flat_valid v
  have r1 : ∀ z : ℚ, ((flat v).word q z θ₂).ready := fun z => ready_root hq h2
  have r2 : ∀ z : ℚ, ((flat v).word q z θ₁).ready := fun z => ready_root hq h1
  have hlt : θ₂ < θ₁ := by linarith [Real.pi_pos]
  have b1 : ∀ᵐ h ∂(flat v).law, ∀ z : ℚ, x₁ ≤ z → Apart ((flat v).line q x₁ θ₁ h) ((flat v).line q z θ₂ h) := ae_all_iff.2 fun z => by
    by_cases hz : x₁ ≤ z
    · exact (ordered_apart hq hz hlt (r1 z) h1).mono fun _ a _ => a.2
    · exact .of_forall fun _ h => absurd h hz
  have b2 : ∀ᵐ h ∂(flat v).law, ∀ z : ℚ, (z:ℝ) ≤ x₂ → Apart ((flat v).line q x₂ θ₂ h) ((flat v).line q z θ₁ h) := ae_all_iff.2 fun z => by
    by_cases hz : (z:ℝ) ≤ x₂
    · exact (ordered_apart hq hz hlt h2 (r2 z)).mono fun _ a _ => a.1
    · exact .of_forall fun _ h => absurd h hz
  filter_upwards [meet_near hq hx.ne h2, meet_near hq hx.ne' h1,
    ae_all_iff.2 fun z : ℚ => N79_1Cov.pair_join hq hv h2 (r1 z), ae_all_iff.2 fun z : ℚ => N79_1Cov.pair_join hq hv h1 (r2 z), b1, b2,
    flat_ln hq h1, flat_ln hq h2, ae_all_iff.2 fun z : ℚ => flat_ln hq (r1 z), ae_all_iff.2 fun z : ℚ => flat_ln hq (r2 z)] with h m2 m1 j2 j1 a1 a2 l1 l2 l1' l2' a b p hs R
  have i1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have eA := (R.on 1 i1).trans R.last
  have ia : InjOn a (Icc 0 1) := R.da.elim (fun d => d.injOn) fun d => d.injOn
  have ib : InjOn b (Icc 0 1) := R.db.elim (fun d => d.injOn) fun d => d.injOn
  rcases lt_trichotomy p x₂ with hp | hp | hp
  · obtain ⟨z, hz, t', ht', hm⟩ := m1 (a 1) (R.ma i1) p eA (mul_pos_of_neg_of_neg (by linarith) (by linarith))
    have hz' : (z:ℝ) ≤ x₂ := by nlinarith
    exact ride_far R.cb R.ca R.mb R.ma ib (fun σ hσ => (R.on σ hσ).symm) ht'.2 (joins_tail (j1 z) (flat_facts hq h1).1 l1 (l2' z) ht'.1 hm) (a2 z hz')
  · subst hp; simp at hs
  have hp' : x₁ < p := by
    by_contra hn
    nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 hn)) (sub_pos.2 hp).le]
  · obtain ⟨z, hz, t', ht', hm⟩ := m2 (b 1) (R.mb i1) p R.last (mul_pos (by linarith) (by linarith))
    have hz' : x₁ ≤ z := by nlinarith
    exact ride_far R.ca R.cb R.ma R.mb ia R.on ht'.2 (joins_tail (j2 z) (flat_facts hq h2).1 l2 (l1' z) ht'.1 hm) (a1 z hz')

/-- **Two lines whose angles differ by whole turns:** `X` does not run along `M` up to a real point beyond both roots. -/
theorem turn_far (hq : flowing q) {x x' θ θ' : ℝ} {n : ℤ} (hn : n ≠ 0) (hθ : θ' = θ + n * (2 * π))
    (h : ((flat v).word q x θ).ready) (h' : ((flat v).word q x' θ').ready) : ∀ᵐ g ∂(flat v).law, ∀ t₁ t₂ p : ℝ, 0 < (p - x) * (p - x') → 0 ≤ t₁ → t₁ < t₂ → t₂ < 1 →
      ((flat v).line q x' θ' g).run t₂ = pt (p : ℂ) → ¬ ∀ t ∈ Icc t₁ t₂, ((flat v).line q x' θ' g).run t ∈ ((flat v).line q x θ g).trace := by
  have hp := Real.two_pi_pos
  have clk : ∀ g, Ln ((flat v).line q x' θ' g) x' → Ln ((flat v).line q x θ g) x → ∀ t₁ t₂ p : ℝ, 0 ≤ t₁ → t₁ < t₂ → t₂ < 1 →
      ((flat v).line q x' θ' g).run t₂ = pt (p : ℂ) → (∀ t ∈ Icc t₁ t₂, ((flat v).line q x' θ' g).run t ∈ ((flat v).line q x θ g).trace) →
      ∃ a b : ℝ → ℝ, Ride ((flat v).line q x' θ' g) ((flat v).line q x θ g) a b p ∧ Ride ((flat v).line q x θ g) ((flat v).line q x' θ' g) b a p := by
    intro g l l' t₁ t₂ p h0 h1 h2 e hon
    set X := (flat v).line q x' θ' g
    set M := (flat v).line q x θ g
    set a : ℝ → ℝ := fun σ => t₁ + (t₂ - t₁) * σ with ha
    have d : 0 < t₂ - t₁ := sub_pos.2 h1
    have ma : StrictMono a := fun s t hst => by simp only [ha]; nlinarith
    have ra : ∀ σ ∈ Icc (0:ℝ) 1, a σ ∈ Icc t₁ t₂ := fun σ hσ => ⟨by simp only [ha]; nlinarith [mul_nonneg d.le hσ.1], by simp only [ha]; nlinarith [mul_le_mul_of_nonneg_left hσ.2 d.le]⟩
    have ra' : MapsTo a (Icc 0 1) (Ico 0 1) := fun σ hσ => ⟨h0.trans (ra σ hσ).1, (ra σ hσ).2.trans_lt h2⟩
    have ca : Continuous a := by fun_prop
    have a1 : a 1 = t₂ := by simp only [ha]; ring
    have i1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have sub : ∀ σ ∈ Icc (0:ℝ) 1, a σ ∈ Icc (0:ℝ) 1 := fun σ hσ => ⟨(ra' hσ).1, (ra' hσ).2.le⟩
    obtain ⟨b, cb, mb, db, eb⟩ := clock_on l'.simple l'.finish (c := fun σ => X.run (a σ)) ((N17_2Window.continuous_run X).comp ca).continuousOn
      (fun σ hσ τ hτ h => ma.injective (l.simple (sub σ hσ) (sub τ hτ) h)) (fun σ hσ => hon _ (ra σ hσ))
      fun σ hσ h => (ra' hσ).2.ne (l.simple (sub σ hσ) i1 (h.trans l.finish.symm))
    have e' : X.run (a 1) = pt (p : ℂ) := by rw [a1]; exact e
    exact ⟨a, b, ⟨ca.continuousOn, cb, ra', mb, .inl (ma.strictMonoOn _), db, .inl (ma.strictMonoOn _), eb, (eb 1 i1).symm.trans e'⟩,
      ⟨cb, ca.continuousOn, mb, ra', db, .inl (ma.strictMonoOn _), .inr (ma.strictMonoOn _), fun σ hσ => (eb σ hσ).symm, e'⟩⟩
  have ap : ∀ g, Apart ((flat v).line q x' θ' g) ((flat v).line q x θ g) → ∀ t₁ t₂ p : ℝ, 0 ≤ t₁ → t₁ < t₂ → t₂ < 1 →
      ((flat v).line q x' θ' g).run t₂ = pt (p : ℂ) → ¬ ∀ t ∈ Icc t₁ t₂, ((flat v).line q x' θ' g).run t ∈ ((flat v).line q x θ g).trace := by
    intro g H t₁ t₂ p h0 h1 h2 _ hon
    obtain ⟨t, ht, h3⟩ := H t₁ t₂ h0 h1 h2.le
    exact h3 (hon t ⟨ht.1.le, ht.2.le⟩)
  have hπ := Real.pi_pos
  rcases lt_or_gt_of_ne hn with h1 | h1
  · have m1 : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    have hd : θ' + π ≤ θ := by rw [hθ]; nlinarith
    rcases le_or_gt x x' with h2 | h2
    · exact (ordered_apart hq h2 (by linarith) h' h).mono fun g a t₁ t₂ p _ => ap g a.1 t₁ t₂ p
    · filter_upwards [cross_far hq h2 hd h h', flat_ln hq h', flat_ln hq h] with g c l l' t₁ t₂ p ks k0 k1 k2 e hon
      obtain ⟨a, b, -, R⟩ := clk g l l' t₁ t₂ p k0 k1 k2 e hon
      exact c b a p ks R
  · have m1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hd : θ + π ≤ θ' := by rw [hθ]; nlinarith
    rcases le_or_gt x' x with h2 | h2
    · exact (ordered_apart hq h2 (by linarith) h h').mono fun g a t₁ t₂ p _ => ap g a.2 t₁ t₂ p
    · filter_upwards [cross_far hq h2 hd h' h, flat_ln hq h', flat_ln hq h] with g c l l' t₁ t₂ p ks k0 k1 k2 e hon
      obtain ⟨a, b, R, -⟩ := clk g l l' t₁ t₂ p k0 k1 k2 e hon
      exact c a b p (by rwa [mul_comm]) R

/-- Stopped curves: the common arc of the whole curves. -/
theorem no_edge_at {A B : Curve} {S S' : Set Sph} (hT : 0 < A.firstTime S')
    {x : ℝ} (H : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ < t₂ → t₂ < 1 → A.run t₂ = pt (x : ℂ) → ¬ ∀ t ∈ Icc t₁ t₂, A.run t ∈ B.trace) {σ₁ σ₂ : ℝ} (h0 : 0 ≤ σ₁) (h1 : σ₁ < σ₂)
    (h2 : σ₂ < 1) (hx : (A.through S').run σ₂ = pt (x : ℂ)) (hon : ∀ σ ∈ Icc σ₁ σ₂, (A.through S').run σ ∈ (B.through S).trace) : False := by
  have hTA := N37_3.firstTime_mem A S'
  have hTB := N37_3.firstTime_mem B S
  have rA : ∀ s ∈ unitInterval, (A.through S').run s = A.run (A.firstTime S' * s) := fun s hs => N1_1.part_run A hTA hs
  have k : A.firstTime S' * σ₂ < A.firstTime S' := mul_lt_of_lt_one_right hT h2
  refine H (A.firstTime S' * σ₁) (A.firstTime S' * σ₂) (mul_nonneg hT.le h0) (mul_lt_mul_of_pos_left h1 hT) (k.trans_le hTA.2)
    (by rw [← rA σ₂ ⟨h0.trans h1.le, h2.le⟩]; exact hx) fun t ht => ?_
  have e : A.firstTime S' * (t / A.firstTime S') = t := mul_div_cancel₀ _ hT.ne'
  have i : t / A.firstTime S' ∈ Icc σ₁ σ₂ := ⟨(le_div_iff₀ hT).2 (by linarith [ht.1]), (div_le_iff₀ hT).2 (by linarith [ht.2])⟩
  obtain ⟨s, hs, h3⟩ := hon _ i
  rw [rA _ ⟨h0.trans i.1, i.2.trans h2.le⟩, e] at h3
  have h5 : (B.through S).run s = B.run (B.firstTime S * s) := N1_1.part_run B hTB hs
  exact ⟨B.firstTime S * s, ⟨mul_nonneg hTB.1 hs.1, (mul_le_of_le_one_right hTB.1 hs.2).trans hTB.2⟩, by rw [← h5, h3]⟩

/-- **The repaired `StayEdge`:** at the contact `x`, the roots are ordered with the angles, or `x` is on the same side of both roots. -/
def StayGood : Prop := ∀ q : ℝ, flowing q → ∀ (v : ℝ) (n : ℤ) (c ε y c' ε' y' : ℚ), 0 < ε → 0 < ε' → |(c' : ℝ) - c| + ε' ≤ ε → |(y : ℝ) - c| < ε → |(y' : ℝ) - c'| < ε' →
  ((flat (v - n * (2 * π * chi q))).word q (-(y : ℝ)) 0).ready → ((flat v).word q (-(y' : ℝ)) 0).ready →
    ∀ᵐ h ∂(flat v).law,
      let g := restrictField (halfDisc c ε) h
      let L := flatLine q (v - n * (2 * π * chi q)) c ε y (shift g (-(n * (2 * π * chi q))))
      let L' := flatLine q v c' ε' y' (restrictField (halfDisc c' ε') g)
      ∀ σ₁ σ₂ : ℝ, 0 ≤ σ₁ → σ₁ < σ₂ → σ₂ < 1 → (∃ x : ℝ, L'.run σ₂ = pt x ∧ ((n : ℝ) * ((y : ℝ) - y') ≤ 0 ∨ 0 < (x + y) * (x + y'))) → (∀ σ ∈ Icc σ₁ σ₂, L'.run σ ∈ L.trace) →
        ∃ σ₃, σ₂ < σ₃ ∧ σ₃ ≤ 1 ∧ ∀ σ ∈ Icc σ₂ σ₃, L'.run σ ∈ L.trace

/-- **The repaired rule holds.** -/
theorem stay_good : StayGood := by
  intro q hq v n c ε y c' ε' y' hε hε' hcc hy hy' hr hr'
  have hv := flat_valid v
  have r1 := flat_ready hq hr
  obtain ⟨t1, f1⟩ := flat_facts hq r1
  obtain ⟨t2, f2⟩ := flat_facts hq hr'
  have hS : halfD c' ε' ⊆ halfD c ε := image_mono fun ζ hζ => ⟨hζ.1, by simpa using small_le hcc (ζ := ζ) (r := 0) (by simpa using hζ.2)⟩
  have hχ : 0 < chi q := N43_1Fin.chi_pos hq
  have hang : -(n * (2 * π * chi q)) / chi q = -(n * (2 * π)) := by field_simp
  have hpos : ∀ h, ((flat v).line q (-(y' : ℝ)) 0 h).start = pt ((-(y' : ℝ) : ℝ) : ℂ) → ((flat v).line q (-(y' : ℝ)) 0 h).trace ⊆ closure half →
      0 < ((flat v).line q (-(y' : ℝ)) 0 h).firstTime (halfD c' ε')ᶜ := fun h h1 h2 => N79Edges.firstTime_pos h1 h2 (N79_1Clo.neg_near hy')
  have key : ∀ᵐ h ∂(flat v).law, ∀ σ₁ σ₂ : ℝ, 0 ≤ σ₁ → σ₁ < σ₂ → σ₂ < 1 →
      (∃ x : ℝ, (((flat v).line q (-(y' : ℝ)) 0 h).through (halfD c' ε')ᶜ).run σ₂ = pt x ∧ ((n : ℝ) * ((y : ℝ) - y') ≤ 0 ∨ 0 < (x + y) * (x + y'))) →
      (∀ σ ∈ Icc σ₁ σ₂, (((flat v).line q (-(y' : ℝ)) 0 h).through (halfD c' ε')ᶜ).run σ ∈
        (((flat v).line q (-(y : ℝ)) (-(n * (2 * π * chi q)) / chi q) h).through (halfD c ε)ᶜ).trace) →
      ∃ σ₃, σ₂ < σ₃ ∧ σ₃ ≤ 1 ∧ ∀ σ ∈ Icc σ₂ σ₃, (((flat v).line q (-(y' : ℝ)) 0 h).through (halfD c' ε')ᶜ).run σ ∈
        (((flat v).line q (-(y : ℝ)) (-(n * (2 * π * chi q)) / chi q) h).through (halfD c ε)ᶜ).trace := by
    by_cases hn : n = 0
    · subst hn
      simp only [Int.cast_zero, zero_mul, neg_zero, zero_div] at r1 t1 f1 ⊢
      filter_upwards [f1, f2, N79_1Cov.pair_join hq hv hr' r1] with h a1 a2 a3 σ₁ σ₂ h0 h1 h2 _ hon
      exact go_on a3 t2 a2.1 a1.1 a2.2.1 a1.2.1 a1.2.2.2 hS (hpos h a2.2.2.1 a2.2.2.2) h0 h1 h2 hon
    · have e : (0:ℝ) = -(n * (2 * π * chi q)) / chi q + n * (2 * π) := by rw [hang]; ring
      have key2 : ∀ᵐ h ∂(flat v).law, (n : ℝ) * ((y : ℝ) - y') ≤ 0 → Apart ((flat v).line q (-(y' : ℝ)) 0 h) ((flat v).line q (-(y : ℝ)) (-(n * (2 * π * chi q)) / chi q) h) := by
        by_cases ho : (n : ℝ) * ((y : ℝ) - y') ≤ 0
        · exact (turn_apart hq hn e r1 hr' (by linarith)).mono fun _ a _ => a
        · exact .of_forall fun _ a => absurd a ho
      filter_upwards [f2, turn_far hq hn e r1 hr', key2] with h a2 a3 a4 σ₁ σ₂ h0 h1 h2 hx hon
      obtain ⟨x, hx, ho | hs⟩ := hx
      · exact (no_arc (a4 ho) (hpos h a2.2.2.1 a2.2.2.2) h0 h1 h2 hon).elim
      · exact (no_edge_at (hpos h a2.2.2.1 a2.2.2.2) (fun t₁ t₂ => a3 t₁ t₂ x (by simpa only [sub_neg_eq_add] using hs)) h0 h1 h2 hx hon).elim
  filter_upwards [key, flat_shift hq v _ hy hr, (flat_spec hq v hy' hr').2] with h k1 k2 k3
  simp only
  rw [k2, restrict_twice (small_win hcc) (disc_le _ _), k3]
  exact k1

end IGBlueprint.Lib.N79_1FedPds
