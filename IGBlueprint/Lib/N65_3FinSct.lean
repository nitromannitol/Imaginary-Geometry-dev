import IGBlueprint.Lib.N65_3FinBiD
import IGBlueprint.Lib.N65_4FinC3
import IGBlueprint.Lib.N65_3FinTac
import IGBlueprint.Lib.N65_3FinRoo
import IGBlueprint.Lib.N61_2Fin
import IGBlueprint.Lib.N57_2Fin
import IGBlueprint.Lib.N64_4Fin
import IGBlueprint.Lib.N64_5Fin

/-!
# Node 65.3: the contacts of the old part for the bare word (`BareContact`)

`bare_reading`: the readings of the outward data of the bare word are above `-2` off `0`, on both sides and for both colours, for `4 < K < 8`. So the walks of the
comparisons have no stage along the line, and each real point of a walk is an inner time of one flow stage (`N65_4Fin.walk_stage`). The old part of a bank is, from any
positive time on, the end of the front of a comparison before the fusion (`rest_word`). `bareContact_of` puts this together.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (clean clean_value exists_loaded)
open IGBlueprint.Lib.N64_5Fin (Trk)

/-- The heights of the bare word. -/
theorem bare_heights (K y : ℝ) : Word.bare.heights K y = if y < 0 then -lam K else lam K := by
  have h1 : Word.bare.heights K y = if y < 0 then -(π / Real.sqrt K) * (1 + 0) else π / Real.sqrt K * (1 + 0) := by
    unfold Word.heights InteractingSLE.forceBoundaryData
    split_ifs <;> congr 2
  rw [h1]
  unfold lam InteractingSLE.sleLambda
  split_ifs <;> ring

/-- The outward data of the bare word have the only change `0`. -/
theorem bare_changes (K : ℝ) : (Word.bare.outerSteps K).changes = {0} := by
  show insert 0 (Finset.image (fun x => -x⁻¹) Word.bare.breaks) = {0}
  simp [Word.breaks, Word.bare]

/-- **The readings of the outward data of the bare word are above `-2`.** -/
theorem bare_reading {K : ℝ} (hK : narrow K) (s σ : Side) {x : ℝ} (hx : x ≠ 0) :
    -2 < (clean (Word.bare.outerSteps K)).reading (dual K) s.θ σ x := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := N64_4Fin.per_facts hK
  unfold Steps.reading
  rw [clean_value (N47_2Fin.outerSteps_valid K _) (by rw [bare_changes]; simpa using hx)]
  have e1 : π * chi (dual K) = period (dual K) / 2 := by unfold period; ring
  have e2 : s.θ * chi (dual K) = -s.sign * (period (dual K) / 4) := by unfold Side.θ; linear_combination -s.sign/2 * e1
  have h6 : 0 < (dual K - 2) * lam (dual K) := mul_pos (by linarith) h1
  have e3 : (Word.bare.outerSteps K).value x = if x < 0 then -lam (dual K) + 3 * period (dual K) / 4 else lam (dual K) - 3 * period (dual K) / 4 := by
    show -Word.bare.heights K (-x⁻¹) + (if x < 0 then -(-π * chi (dual K)) else -π * chi (dual K)) = _
    rw [bare_heights, N64_4Fin.lam_dual hK]
    rcases lt_or_gt_of_ne hx with h | h
    · rw [ite_eq_right (by have := inv_neg''.2 h; linarith : ¬ -x⁻¹ < 0), ite_eq_left h, ite_eq_left h]; linear_combination e1
    · rw [ite_eq_left (by have := inv_pos.2 h; linarith : -x⁻¹ < 0), ite_eq_right (not_lt.2 h.le), ite_eq_right (not_lt.2 h.le)]; linear_combination -e1
  rw [e2, e3]
  have key : -1 < σ.sign * ((if x < 0 then -lam (dual K) + 3 * period (dual K) / 4 else lam (dual K) - 3 * period (dual K) / 4) +
      -s.sign * (period (dual K) / 4)) / lam (dual K) := by
    rw [lt_div_iff₀ h1]
    split_ifs <;> cases σ <;> cases s <;> simp only [Side.sign] <;> nlinarith
  linarith

/-- **A real point of the old part of a bank** is an inner time of one flow stage, if no reading is at most `-2` (deterministic). -/
theorem old_stage {C : Set N62_8Fin.Sample} {E : Set (Word × (Stage × HField))} {d : Fusion} (hu : d.u ∈ H) (hg : glue d) (hR : Rooted d)
    (hW : ∀ c ∈ radialComparisons d.K d.w d.u, ∀ s : Side, c.available d.K d.w d.g → ∃ o N,
      N59_1Fin.Wlk (dual d.K) C (clean (d.w.outerSteps d.K)) s c.root o (shift (centeredOut (dual d.K) d.g) (s.θ * chi (dual d.K))) (centeredOut (dual d.K) d.g)
        (c.stem d.K d.w d.g) (c.front d.K d.w d.g s) N ∧ N65_4Fin.AllIn E (dual d.K) s o)
    (hF : ∀ c ∈ radialComparisons d.K d.w d.u, ∀ s : Side, c.available d.K d.w d.g → ∀ t ∈ Ioo (0 : ℝ) 1, (c.front d.K d.w d.g s).run t ≠ realPt c.root)
    (hb : ∀ (s σ : Side) (x : ℝ), x ≠ 0 → -2 < (clean (d.w.outerSteps d.K)).reading (dual d.K) s.θ σ x) {s : Side} {p q : ℝ} {χ κ ψ : ℝ → ℝ}
    (hS : N65_4Fin.Split d s p q χ κ ψ) {x : ℝ} (hx : x ∈ Ioo p 1) {y : ℝ} (hy : (N65_4Fin.parentArm d s).run x = realPt y) :
    ∃ σ : Side, N65_4Fin.HasStage E (dual d.K) s σ (centeredOut (dual d.K) d.g) (N65_4Fin.parentArm d s) x y := by
  set e := (Fusion.side d).orient s with he
  have hes : col d e = s := orient_orient _ _
  have hs := (fits hu hg hR e).simple
  have h0 := (rest_ends hg e).2
  have hc : ContinuousOn (coverOut d.u) (rest d e).trace := fun z hz =>
    (N59_2Fin.continuousAt_coverOut hu fun e' => h0 (e' ▸ hz)).continuousWithinAt
  have k2 := hS.old
  obtain ⟨t, ht', rfl⟩ := k2.surj (Ioo_subset_Icc_self hx)
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have ht : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨(k2.lt_iff m0 ht').1 (by rw [k2.left]; exact hx.1), (k2.lt_iff ht' m1).1 (by rw [k2.right]; exact hx.2)⟩
  have hz : t / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.1, ht.2]⟩
  have hzt : t / 2 < t := by linarith [ht.1]
  -- the comparison
  obtain ⟨c, hcm, hbf, hword⟩ := rest_word hu hg e hs hz
  have hav : c.available d.K d.w d.g := by obtain ⟨T, -, hrep⟩ := id hbf; exact hrep.1
  rw [hes] at hword
  obtain ⟨o, N, hWlk, hAll⟩ := hW c hcm s hav
  obtain ⟨p', hp', hsub⟩ := hword hWlk.simple
  obtain ⟨ξ, hξ⟩ := N65_4Fin.cover_trk hu hs (fun r hr hr0 => h0 ⟨r, ⟨hr.1.le, hr.2⟩, hr0⟩) hc hWlk.simple hz.1.le hz.2 le_rfl hp'.1 hp'.2 le_rfl hsub
  obtain ⟨ρ, hρ, hρe⟩ := N65_4Fin.trk_quot (k2.sub (Ioo_subset_Icc_self hz) m1 hz.2) hξ
  have htI : t ∈ Ioo (t / 2) 1 := ⟨hzt, ht.2⟩
  have hξt := hξ.mapsO htI
  have hAy : (c.front d.K d.w d.g s).run (ξ t) = realPt y :=
    (hξ.run _ (Ioo_subset_Icc_self htI)).trans ((k2.run t ht').symm.trans hy)
  have hne : y - c.root ≠ 0 := fun h1 =>
    hF c hcm s hav (ξ t) ⟨hp'.1.trans_lt hξt.1, hξt.2⟩ (by rw [hAy, sub_eq_zero.1 h1])
  obtain ⟨σ, hσ⟩ := N42_1Fin.exists_side hne
  refine ⟨σ, ?_⟩
  rw [← hρe _ (Ioo_subset_Icc_self htI)]
  exact N65_4Fin.walk_stage hWlk hAll (hb s) hAy hσ hρ hξt

/-- **`BareContact`** from the four inputs of 65.3. -/
theorem bareContact_of (h35 : Open35_3) (h47 : N47_2Fin.Statement) (h50 : N57_2Fin.Used50_2) (h63 : N63_7Fin.Goal) : BareContact := by
  intro K hK E hE hEf v hv
  have hw : Word.bare.branching K := N36_2Fin.bare_branching hK.1
  have hk := N47_2Fin.dual_flowing hK.1
  have h57 := N57_2Fin.n57_2_of h35 h50
  obtain ⟨C, hC, -⟩ := exists_loaded hk.1
  obtain ⟨hfam, -⟩ := N60_1Fin.family_ae h47 hK hw hv
  have hval := hfam.2.1
  filter_upwards [N64_5Fin.n64_5_of h35 h47 h57 (N64_4Fin.n64_4_of h35 h57 h63) K _ v hK hw hv, rootStep h35 h57 K _ v hK hw hv,
    (ae_ball_iff hfam.1).2 fun c hc => ae_all_iff.2 fun s => N65_4Fin.ae_walk hK.1 hC hE hEf hw (hval c hc) s,
    (ae_ball_iff hfam.1).2 fun c hc => ae_all_iff.2 fun s => N65_4Fin.ae_front hK.1 hC hw (hval c hc) s] with h h1 h2 h3 h4
  intro d s p q χ κ ψ hS x hx y hy
  exact old_stage (d := d) hv h1 h2 h3 (fun c hc s ha => (h4 c hc s ha).1.root) (fun s σ x hx => bare_reading hK s σ hx) hS hx hy

end IGBlueprint.Lib.N65_3Fin
