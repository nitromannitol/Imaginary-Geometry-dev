import IGBlueprint.Lib.N79_1FedPdsRid
import IGBlueprint.Lib.N79_1FedPdsMet
import IGBlueprint.Lib.N79_1FedStg

/-!
# `StayEdge` of node 79.1 from `TipPart`

`clock_on`: a path on a simple curve has a clock of this curve. `joins_tail`: from a contact on a line stays on the line of the same angle. `cross_edge`: on the crossing side
no common arc ends at a real point. `turn_edge`: the same for two lines whose angles differ by whole turns.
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

theorem clock_on {M : Curve} (hM : M.Simple) (h1 : M.run 1 = pole) {c : ℝ → Sph} (hc : ContinuousOn c (Icc 0 1)) (hi : InjOn c (Icc 0 1))
    (hon : ∀ σ ∈ Icc (0:ℝ) 1, c σ ∈ M.trace) (hp : ∀ σ ∈ Icc (0:ℝ) 1, c σ ≠ pole) :
    ∃ b : ℝ → ℝ, ContinuousOn b (Icc 0 1) ∧ MapsTo b (Icc 0 1) (Ico 0 1) ∧ (StrictMonoOn b (Icc 0 1) ∨ StrictAntiOn b (Icc 0 1)) ∧
      ∀ σ ∈ Icc (0:ℝ) 1, c σ = M.run (b σ) := by
  have cM := N17_2Window.continuous_run M
  have hE : IsClosedEmbedding (fun s : Icc (0:ℝ) 1 => M.run s) :=
    (cM.comp continuous_subtype_val).isClosedEmbedding fun s t e => Subtype.ext (hM s.2 t.2 e)
  choose! b hb e using hon
  have hcb : ContinuousOn b (Icc 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h2 : Continuous fun σ : Icc (0:ℝ) 1 => (⟨b σ, hb σ σ.2⟩ : Icc (0:ℝ) 1) := by
      refine hE.isInducing.continuous_iff.2 ?_
      have h3 : ((fun s : Icc (0:ℝ) 1 => M.run s) ∘ fun σ : Icc (0:ℝ) 1 => (⟨b σ, hb σ σ.2⟩ : Icc (0:ℝ) 1)) = (Icc (0:ℝ) 1).domRestrict c :=
        funext fun σ => e σ σ.2
      rw [h3]; exact continuousOn_iff_continuous_domRestrict.1 hc
    exact continuous_subtype_val.comp h2
  refine ⟨b, hcb, fun σ hσ => ⟨(hb σ hσ).1, (hb σ hσ).2.lt_of_ne fun h => hp σ hσ (by rw [← e σ hσ, h, h1])⟩, ?_, fun σ hσ => (e σ hσ).symm⟩
  exact hcb.strictMonoOn_of_injOn_Icc' zero_le_one fun σ hσ τ hτ h => hi hσ hτ (by rw [← e σ hσ, ← e τ hτ, h])

/-- After a contact a line stays on the other line of the same angle. -/
theorem joins_tail {k θ x x' : ℝ} {A B : Curve} (hJ : N79_1Cov.Joins (flat v) k θ A B) (hθ : |v + θ * chi k| < lam k) (hA : Ln A x) (hB : Ln B x') {t' : ℝ}
    (h0 : 0 ≤ t') (hm : A.run t' ∈ B.trace) : ∀ t ∈ Ico t' 1, A.run t ∈ B.trace := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | h1
  · exact hm
  obtain ⟨s, hs, e⟩ := hm
  have hs1 : s < 1 := hs.2.lt_of_ne fun h => (h1.trans ht.2).ne (hA.simple ⟨h0, (h1.trans ht.2).le⟩ ⟨zero_le_one, le_rfl⟩ (by rw [← e, h, hB.finish, hA.finish]))
  obtain ⟨ρ, hρ, H⟩ := hJ t' s t h0 h1 ht.2 hs.1 hs1 e.symm fun _ _ y _ => ⟨v, hθ, Eventually.of_forall fun _ => rfl⟩
  obtain ⟨r', hr⟩ := exists_between hρ.1
  obtain ⟨s', hs', E⟩ := H r' hr
  obtain ⟨w, hw, e1, -⟩ := part_match hB.simple (h1.trans hr.1) hs.1 hs'.1 hs'.2.le E (x := t) ⟨h1.le, hr.1.le⟩
  exact ⟨w, ⟨hs.1.trans hw.1, hw.2.trans hs'.2.le⟩, e1.symm⟩

theorem flat_ln (hq : flowing q) {x θ : ℝ} (hr : ((flat v).word q x θ).ready) : ∀ᵐ h ∂(flat v).law, Ln ((flat v).line q x θ h) x :=
  (flat_facts hq hr).2.mono fun _ a => ⟨a.1, a.2.2.1, a.2.1, a.2.2.2⟩

/-- **The crossing side.** `A` starts on the right with the larger angle. No common arc with one clock ends at a real point. -/
theorem cross_edge (hT : TipPart) (hq : flowing q) {x₁ x₂ θ₁ θ₂ : ℝ} (hx : x₂ < x₁) (hθ : θ₂ + π ≤ θ₁)
    (h1 : ((flat v).word q x₁ θ₁).ready) (h2 : ((flat v).word q x₂ θ₂).ready) :
    ∀ᵐ h ∂(flat v).law, ∀ (a b : ℝ → ℝ) (p : ℝ), ¬ Ride ((flat v).line q x₁ θ₁ h) ((flat v).line q x₂ θ₂ h) a b p := by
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
  filter_upwards [hT q hq v x₁ x₂ θ₁ θ₂ hx hθ h1 h2, meet_near hq hx.ne h2, meet_near hq hx.ne' h1,
    ae_all_iff.2 fun z : ℚ => N79_1Cov.pair_join hq hv h2 (r1 z), ae_all_iff.2 fun z : ℚ => N79_1Cov.pair_join hq hv h1 (r2 z), b1, b2,
    flat_ln hq h1, flat_ln hq h2, ae_all_iff.2 fun z : ℚ => flat_ln hq (r1 z), ae_all_iff.2 fun z : ℚ => flat_ln hq (r2 z), N79_1Clo.ae_miss hq hv h1 hx.ne,
    N79_1Clo.ae_miss hq hv h2 hx.ne'] with h t1 m2 m1 j2 j1 a1 a2 l1 l2 l1' l2' n1 n2 a b p R
  have i1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have eA := (R.on 1 i1).trans R.last
  have ia : InjOn a (Icc 0 1) := R.da.elim (fun d => d.injOn) fun d => d.injOn
  have ib : InjOn b (Icc 0 1) := R.db.elim (fun d => d.injOn) fun d => d.injOn
  rcases lt_trichotomy p x₂ with hp | hp | hp
  · obtain ⟨z, hz, t', ht', hm⟩ := m1 (a 1) (R.ma i1) p eA (mul_pos_of_neg_of_neg (by linarith) (by linarith))
    have hz' : (z:ℝ) ≤ x₂ := by nlinarith
    exact ride_far R.cb R.ca R.mb R.ma ib (fun σ hσ => (R.on σ hσ).symm) ht'.2 (joins_tail (j1 z) (flat_facts hq h1).1 l1 (l2' z) ht'.1 hm) (a2 z hz')
  · exact n1 (a 1) (R.ma i1) (hp ▸ eA)
  rcases lt_trichotomy p x₁ with hp' | hp' | hp'
  · exact ride_mid l1 l2 R hp hp' t1
  · exact n2 (b 1) (R.mb i1) (hp' ▸ R.last)
  · obtain ⟨z, hz, t', ht', hm⟩ := m2 (b 1) (R.mb i1) p R.last (mul_pos (by linarith) (by linarith))
    have hz' : x₁ ≤ z := by nlinarith
    exact ride_far R.ca R.cb R.ma R.mb ia R.on ht'.2 (joins_tail (j2 z) (flat_facts hq h2).1 l2 (l1' z) ht'.1 hm) (a1 z hz')

/-- **Two lines whose angles differ by whole turns:** `X` does not run along `M` up to a real point. -/
theorem turn_edge (hT : TipPart) (hq : flowing q) {x x' θ θ' : ℝ} {n : ℤ} (hn : n ≠ 0) (hθ : θ' = θ + n * (2 * π))
    (h : ((flat v).word q x θ).ready) (h' : ((flat v).word q x' θ').ready) : ∀ᵐ g ∂(flat v).law, ∀ t₁ t₂ p : ℝ, 0 ≤ t₁ → t₁ < t₂ → t₂ < 1 →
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
    · exact (ordered_apart hq h2 (by linarith) h' h).mono fun g a => ap g a.1
    · filter_upwards [cross_edge hT hq h2 hd h h', flat_ln hq h', flat_ln hq h] with g c l l' t₁ t₂ p k0 k1 k2 e hon
      obtain ⟨a, b, -, R⟩ := clk g l l' t₁ t₂ p k0 k1 k2 e hon
      exact c b a p R
  · have m1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hd : θ + π ≤ θ' := by rw [hθ]; nlinarith
    rcases le_or_gt x' x with h2 | h2
    · exact (ordered_apart hq h2 (by linarith) h h').mono fun g a => ap g a.2
    · filter_upwards [cross_edge hT hq h2 hd h' h, flat_ln hq h', flat_ln hq h] with g c l l' t₁ t₂ p k0 k1 k2 e hon
      obtain ⟨a, b, R, -⟩ := clk g l l' t₁ t₂ p k0 k1 k2 e hon
      exact c a b p R

end IGBlueprint.Lib.N79_1FedPds
