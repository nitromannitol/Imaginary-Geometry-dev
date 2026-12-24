import IGBlueprint.Lib.N74_3FinKrn
import IGBlueprint.Lib.N74_3FinTra
import IGBlueprint.Lib.N53_5FinFrt
import IGBlueprint.Lib.N47_2FinSliPer

/-!
# Node 74.3: reversal from the two source banks

`n74_3_of`: the frozen statement, from 53.5 (only the law of the projected path) and 74.0 (only its first two clauses). Nodes 46.1 and 74.2 are
not needed, and the hypothesis of the second clause of the statement is not used: `reversal` holds for `K / 2 - 4 ≤ ρ`, `4 < K ≤ 8`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N74_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N53_5Fin (map_inv_inv two_ae)

variable {K : ℝ} {p : Seed}

/-- The part of 53.5 that is used: the law of the projected path. -/
def TraceLaw : Prop := ∀ (K : ℝ) (p : Seed), p.sector K → conicalTraceLaw K p (conicalPath K p)

/-- **The projection is invariant under inversion with reversal.** -/
theorem projStep : ProjStep := by
  intro h K p hp h8 hm
  have := N40_4Fin.prob_wp hp
  obtain ⟨hS,hM⟩ := pairStep h K p hp
  obtain ⟨κ,h1,h2⟩ := kerStep K p hp hm
  exact transfer (N40_4Fin.stdAe_wp (N21_2.seed_r_pos hp.2.2.1)) h1 hS h2 (fun x ν ν' => uniqStep K x ν ν' hp.1) (fun x ν => symStep K x ν hp.1 h8) hM

/-- The path stays in the closed strip. -/
theorem path_in (hp : p.sector K) : ∀ᵐ x ∂wpField p.r, (conicalPath K p x.rep).map (invert ∘ expPacked) = (prj K p x).map invert := by
  have h1 : ∀ᵐ x ∂wpField p.r, sectorFrontiers p (sectorWalls p x.rep) (conicalPath K p x.rep) := by
    rcases lt_or_ge K 8 with h8 | h8
    · filter_upwards [(N48_6Fin.n48_6_low ⟨hp.1,h8⟩ hp).2.2] with x hx
      have h2 := (hx 0).1
      rw [show ((0:ℤ):ℝ)*p.r = 0 by simp,N25_2Pin.shift_zero] at h2
      unfold conicalPath
      rw [ite_eq_left h8]; exact h2.2.1
    · filter_upwards [N53_5Fin.frontStep K p h8 hp] with x hx
      unfold conicalPath
      rw [ite_eq_right (not_lt.2 h8)]; exact hx
  filter_upwards [h1,two_ae hp] with x h2 ⟨H,_⟩
  have h3 : (conicalPath K p x.rep).trace ⊆ pt '' N29_5Fin.Adm (wallLines p (sectorWalls p x.rep)).1.pos (wallLines p (sectorWalls p x.rep)).2.pos := by
    rw [←N46_3Fin.packed_adm H.str.la H.str.lc]; exact h2.2.2.2.1
  exact (N17_2Chart.map_map ((N42_4Fin.isCompact_adm H.str.la H.str.lc).image OnePoint.continuous_coe) isCompact_univ h3
    (exp_cont _ _) (mapsTo_univ _ _) SphereTopology.continuous_invert.continuousOn).symm

theorem rev_inv (c : Curve) : invertedReverse (c.map invert) = (invertedReverse c).map invert := by
  unfold invertedReverse
  rw [N3_2.rev_map isCompact_univ (subset_univ _) SphereTopology.continuous_invert.continuousOn]

/-- **The law of the projection is reversible.** -/
theorem law_rev (ht : conicalTraceLaw K p (conicalPath K p)) (h : IGBlueprint.Lib.N74_0Fin.Goal) (hp : p.sector K) (h8 : K ≤ 8) :
    (wpTrace K (p.r/lam K-2) (-p.b/Real.sqrt K)).map invertedReverse = wpTrace K (p.r/lam K-2) (-p.b/Real.sqrt K) := by
  have mi : Measurable fun c : Curve => c.map invert := N61_1.measurable_cmap SphereTopology.continuous_invert
  have mr := N77_2Fin.meas_inv
  obtain ⟨t1,t2⟩ := ht
  have h1 := path_in hp
  have hm : AEMeasurable (prj K p) (wpField p.r) := (mi.comp_aemeasurable t1).congr (h1.mono fun x hx => by
    show ((conicalPath K p x.rep).map (invert ∘ expPacked)).map invert = prj K p x
    rw [hx,map_inv_inv])
  have h2 := projStep h K p hp h8 hm
  rw [←t2,Measure.map_congr h1]
  have h3 : (wpField p.r).map (fun x => (prj K p x).map invert) = ((wpField p.r).map (prj K p)).map fun c => c.map invert :=
    (AEMeasurable.map_map_of_aemeasurable mi.aemeasurable hm).symm
  rw [h3,Measure.map_map mr mi,show invertedReverse ∘ (fun c : Curve => c.map invert) = (fun c => c.map invert) ∘ invertedReverse from
    funext rev_inv,←Measure.map_map mi mr,h2]

/-- The seed of the strip with the given path law. -/
theorem exists_seed {ρ : ℝ} (μ : ℝ) (hK : 4 < K) (hρ : K/2-4 ≤ ρ) : ∃ p : Seed, p.sector K ∧ p.r/lam K-2 = ρ ∧ -p.b/Real.sqrt K = μ := by
  have hK0 : 0 < K := by linarith
  have hd : 0 < dual K := by unfold dual; positivity
  have hl := N14_1.lam_pos' hK0
  have hl' := N14_1.lam_pos' hd
  obtain ⟨c1,c2,-⟩ := N47_2Fin.consts hK
  have hr : (⟨dual K,(ρ+2)*lam K/lam (dual K)-2,-(Real.sqrt K*μ)⟩ : Seed).r = (ρ+2)*lam K := by
    show ((ρ+2)*lam K/lam (dual K)-2+2)*lam (dual K) = _
    field_simp; ring
  have hq : 0 < (ρ+2)*lam K := mul_pos (by linarith) hl
  refine ⟨⟨dual K,(ρ+2)*lam K/lam (dual K)-2,-(Real.sqrt K*μ)⟩,⟨hK,rfl,⟨hd,?_⟩,?_⟩,?_,?_⟩
  · show -2 < (ρ+2)*lam K/lam (dual K)-2
    have := div_pos hq hl'
    linarith
  · rw [hr]
    show period (dual K)/2 ≤ _
    unfold period
    rw [show 2*π*chi (dual K)/2 = π*chi (dual K) by ring,c2,c1]
    have e : (2-dual K/2) ≤ (ρ+2)*(dual K/4) := by
      unfold dual
      have : (2-16/K/2) = (2*K-8)/K := by field_simp; ring
      rw [this,show (ρ+2)*(16/K/4) = (ρ+2)*4/K by ring]
      exact div_le_div_of_nonneg_right (by linarith) hK0.le
    calc _ ≤ (ρ+2)*(dual K/4)*lam (dual K) := mul_le_mul_of_nonneg_right e hl'.le
      _ = _ := by ring
  · rw [hr,mul_div_cancel_right₀ _ hl.ne']; ring
  · show - -(Real.sqrt K*μ)/Real.sqrt K = μ
    rw [neg_neg,mul_div_cancel_left₀ _ (Real.sqrt_pos.2 hK0).ne']

/-- **Reversal for all these forces.** -/
theorem reversal (ht : TraceLaw) (h : IGBlueprint.Lib.N74_0Fin.Goal) {ρ : ℝ} (μ : ℝ) (hK : 4 < K) (h8 : K ≤ 8) (hρ : K/2-4 ≤ ρ) :
    ordinaryReverse K ρ μ := by
  obtain ⟨p,hp,e1,e2⟩ := exists_seed μ hK hρ
  have h1 := law_rev (ht K p hp) h hp h8
  rw [e1,e2] at h1
  refine ⟨h1,?_⟩
  have mc : Measurable conjugateCurve := N61_1.measurable_cmap N74_0Fin.continuous_star
  show (wpTrace K ρ μ).map (conjugateCurve ∘ invertedReverse) = _
  rw [←Measure.map_map mc N77_2Fin.meas_inv,h1]
  exact conjStep K ρ μ (by linarith) (by linarith)

/-- Node 74.3 from the law of the projected path and 74.0. -/
theorem n74_3_of_trace (ht : TraceLaw) (h : IGBlueprint.Lib.N74_0Fin.Goal) : IGBlueprint.Lib.N74_3Fin.Statement := fun _ _ μ hK =>
  ⟨fun hρ => reversal ht h μ hK.1 hK.2 (by linarith [hK.2]),fun _ hρ _ _ => reversal ht h μ hK.1 hK.2 hρ⟩

/-- **74.3. Reversal from the two source banks.** -/
theorem n74_3_of (h53 : N53_5Fin.Shared53_5) (h74 : IGBlueprint.Lib.N74_0Fin.Goal) : IGBlueprint.Lib.N74_3Fin.Statement :=
  n74_3_of_trace (fun K p hp => (h53 K p hp).2.1) h74

end IGBlueprint.Lib.N74_3Fin
