import IGBlueprint.Lib.N56_4FinDsk
import IGBlueprint.Lib.N56_1FinMir

/-!
# Node 56.4: reflection and turns

`MirStep`: 38.3 at the gap `2π`, and its reflection at the gap `0`, as in 56.1 (`N56_1FinMir`). `TurnStep`: an almost surely empty level.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N56_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N38_6Fin (Vis)
open IGBlueprint.Lib.N56_1Fin (ae_reflect_gap mk mk_gap conj_circle ae_turn tn tn_tn tn_zero)

/-- The clauses of 38.3 for `K < 8`. -/
def Fst (K ρ : ℝ) (r : Radial) : Prop :=
  dimH (r.firstCircle true) = ENNReal.ofReal (forcedDim K ρ) ∧ dimH (r.firstCircle false) = ENNReal.ofReal (2-8/K)

theorem fst_mk {K ρ : ℝ} {r : Radial} : Fst K ρ (mk r.W r.oneGap) ↔ Fst K ρ r := by
  have h : ∀ b, (mk r.W r.oneGap).firstCircle b = r.firstCircle b := fun b => by
    unfold Radial.firstCircle; rw [mk_gap]; rfl
  unfold Fst
  rw [h, h]

/-- **The first visits after the reflection.** -/
theorem fst_neg {K ρ : ℝ} {r : Radial} (hA : AllGen r.W) (h : Fst K ρ (mk (fun t => -r.W t) fun t => 2 * π - r.oneGap t)) : Fst K ρ r := by
  set s := mk (fun t => -r.W t) fun t => 2 * π - r.oneGap t with hs
  have hA' : AllGen s.W := N66_2Fin.allGen_neg hA
  have ht : ∀ t, s.tip t = conj (r.tip t) := fun t => N20_2.radialTip_neg (hA.gen0 t) (hA'.gen0 t)
  have hgap : ∀ t, s.oneGap t = 2 * π - r.oneGap t := fun t => congrFun (mk_gap _ _) t
  have hinj : Function.Injective (conj : ℂ → ℂ) := (starRingEnd ℂ).injective
  have hf : ∀ b, r.firstCircle b = conj '' s.firstCircle b := fun b => by
    ext z
    rw [show z ∈ conj '' s.firstCircle b ↔ conj z ∈ s.firstCircle b from
      ⟨by rintro ⟨u, hu, rfl⟩; rwa [Complex.conj_conj], fun h => ⟨_, h, Complex.conj_conj z⟩⟩]
    unfold Radial.firstCircle
    refine and_congr conj_circle.symm (and_congr ?_ (exists_congr fun t => and_congr ?_ (and_congr ?_ ?_)))
    · show _ ↔ conj z ≠ cis (-r.W 0)
      rw [N20_2.cis_neg_eq_conj]; exact hinj.ne_iff.symm
    · rw [ht]; exact hinj.eq_iff.symm
    · exact forall₂_congr fun u _ => by rw [ht]; exact hinj.ne_iff.symm
    · rw [hgap, show fullTurn = 2 * π from rfl]
      refine iff_congr Iff.rfl ⟨fun h => h.symm.imp (fun h => by rw [h, sub_self]) fun h => by rw [h, sub_zero],
        fun h => h.symm.imp (fun h => by linarith) fun h => by linarith⟩
  unfold Fst
  rw [hf, hf, Complex.isometry_conj.dimH_image, Complex.isometry_conj.dimH_image]
  exact h

/-- **Step 8.** -/
theorem mirStep : MirStep := by
  intro K ρ μ w v hK hr h0 hv
  have hK4 := hK.1
  have hK0 : 0 < K := by linarith
  have hρ : -2 < ρ := by unfold crit at hr; linarith
  have full : ∀ μ w, ∀ᵐ r ∂OneRadial K ρ μ w fullTurn, Fst K ρ r := fun μ w => by
    filter_upwards [N38_3Fin.n38_3 K ρ μ w hK4 hr] with r h
    exact ⟨h.2.1 (by unfold avoid; linarith), h.2.2.1 hK.2⟩
  rcases hv with rfl | rfl
  · exact full μ w
  · have hx : (0 : ℝ) ∈ Icc 0 (2 * π) := ⟨le_rfl, by positivity⟩
    have h1 : ∀ᵐ r ∂OneRadial K ρ (-μ) (-w) (2 * π - 0), Fst K ρ (mk r.W r.oneGap) := by
      rw [sub_zero]; exact (full (-μ) (-w)).mono fun r h => fst_mk.2 h
    filter_upwards [ae_reflect_gap (p := fun W X => Fst K ρ (mk W X)) hK0 hρ hx h1, N23_1Fin.ae_allGen (w := w) (μ := μ) hK0 hρ hx] with r a1 a2
    exact fst_neg a2 a1

/-- The levels after the reflection. -/
theorem lv_neg {W : Angle} (hA : AllGen W) (m : ℕ) {z : ℂ} (hz : z ∈ Lv W m) : conj z ∈ Lv (fun t => -W t) m := by
  obtain ⟨h1, h2, t, ht, h3⟩ := hz
  refine ⟨conj_circle.2 h1, fun e => h2 ?_, t, ht, fun i => ?_⟩
  · rw [N20_2.cis_neg_eq_conj] at e
    exact (starRingEnd ℂ).injective e
  · rw [N20_2.radialTip_neg (hA.gen0 _) ((N66_2Fin.allGen_neg hA).gen0 _), h3]

/-- **Step 10.** -/
theorem turnStep : TurnStep := by
  intro q ρ μ w x m hq hρ hx h
  have turn : ∀ (μ x : ℝ), x ∈ Icc 0 (2 * π) → ∀ w, (∀ᵐ r ∂OneRadial q ρ μ w x, Lv r.W m = ∅) → ∀ w', ∀ᵐ r ∂OneRadial q ρ μ w' x, Lv r.W m = ∅ :=
    fun μ x hx w h w' => ae_turn hq hρ hx (p := fun r => Lv r.W m = ∅) (fun c r hA hA' he => eq_empty_iff_forall_notMem.2 fun z hz => by
      have h1 := (lv_turn hA hA' rfl m (cis (-c) * z)).2 (by
        rw [← mul_assoc, ← N38_6Fin.cis_mul, add_neg_cancel, N56_1Fin.cis_zero', one_mul]; exact hz)
      rw [he] at h1; exact h1) h w'
  refine ⟨turn μ x hx w h, ?_⟩
  have hx' : 2 * π - x ∈ Icc 0 (2 * π) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  refine turn (-μ) _ hx' (-w) ?_
  have h1 : ∀ᵐ r ∂OneRadial q ρ (- -μ) (- -w) (2 * π - (2 * π - x)), Lv r.W m = ∅ := by
    rw [neg_neg, neg_neg, sub_sub_cancel]; exact h
  filter_upwards [ae_reflect_gap (p := fun W _ => Lv W m = ∅) hq hρ hx' h1, N23_1Fin.ae_allGen (w := -w) (μ := -μ) hq hρ hx'] with r a1 a2
  exact eq_empty_iff_forall_notMem.2 fun z hz => by
    have := lv_neg a2 m hz
    rw [a1] at this; exact this

end IGBlueprint.Lib.N56_4Fin
