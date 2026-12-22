import IGBlueprint.ContourCells
import IGBlueprint.S34CellsData
import IGBlueprint.Lib.N34_3_Center

/-! The recentred pair of walls (piece cofinalBanks of node 34.4): the two ordinary samples at
`z` with angles `π/2` and `-π/2` are one conic pair at `0` with angles `π/2` and `3π/2`, the
second ray lifted once. The proof is that of `N34_3.Center`, which states it for `k ≤ 2`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint.Lib.N34_3

variable {Ω : Type} [MeasurableSpace Ω]

theorem chi_pos_of_lt {k : ℝ} (hk : 0 < k) (hu : k < 4) : 0 < chi k := by
  have h0 : 0 < Real.sqrt k := Real.sqrt_pos.2 hk
  have h2 : Real.sqrt k < 2 := by
    nlinarith [Real.sq_sqrt hk.le]
  have h3 : Real.sqrt k / 2 < 2 / Real.sqrt k := by
    rw [div_lt_div_iff₀ (by norm_num) h0]
    nlinarith [Real.sq_sqrt hk.le]
  exact sub_pos.2 h3

theorem flow_r_period {k : ℝ} (hk : 0 < k) : (Seed.flow k 0 0).r = period k := by
  have h0 : 0 < Real.sqrt k := Real.sqrt_pos.2 hk
  have hs := Real.sq_sqrt hk.le
  show (2 - k + fullTurn * 0 / lam k + 2) * (π / Real.sqrt k) =
    2 * π * (2 / Real.sqrt k - Real.sqrt k / 2)
  rw [mul_zero, zero_div, add_zero]
  field_simp
  linear_combination hs

theorem pair_of_samples (k : ℝ) (P : Measure Ω)
    (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (h28_3 : ∀ (k α β : ℝ), flowing k → -chi k < α →
      let p := Seed.flow k α β
      p.good ∧ p.r = fullTurn*(chi k+α) ∧ PlaneGraph p ∧ (∃ F, PlaneVersion p F) ∧
      ∀ U m, properData U m → ProperGraph p U m ∧
        ∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O → ExitGraph p m V O U)
    (hk : 0 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R) :
    let p := Seed.flow k 0 0
    ∃ H : Ω → PlaneField, ∃ γ : Ω → Fin 2 → Ray,
      conicPair p P ![π/2,3*π/2] H γ ∧
      ∀ᵐ x ∂P, (γ x 0).ground = (L x).ground ∧
        (γ x 0).companion (γ x 1) = ((L x).companion (R x)).addIndex 1 ∧
        (γ x 0).groundField p (H x) = moveField ⊤ z 0 (wallSection k L h x) := by
  intro p
  haveI := hp
  have hflow : flowing k := ⟨hk, hu⟩
  have hchi : 0 < chi k := chi_pos_of_lt hk hu
  have hper : (Seed.flow k 0 0).r = period k := flow_r_period hk
  have hgood : p.good := PlaneTurn.flow_good hflow
  have hrpos : 0 < p.r := N21_2.seed_r_pos hgood
  have hperp : p.r = period k := hper
  have hF : ∃ F, PlaneVersion p F := by
    refine (h28_3 k 0 0 hflow ?_).2.2.2.1
    linarith
  obtain ⟨F, hF⟩ := hF
  have hsl : RaySample (.plane p.r) p P z (π/2) h L := by
    rw [hperp]; exact hl.2.2
  have hsr : RaySample (.plane p.r) p P z (-π/2) h R := by
    rw [hperp]; exact hr.2.2
  have hA : PlaneTurn.AlignTurn p := PlaneTurn.alignTurn p hgood
  have hsr' : RaySample (.plane p.r) p P z (-π/2 + 2*π) h (fun x => Ray.addIndex (R x) 1) := by
    rw [hperp] at hsr ⊢
    exact PlaneTurn.raySample_turn hk hA hsr
  -- the translated field and its canonical representative
  let H₀ : Ω → PlaneField := fun x => moveField ⊤ z 0 (h x)
  let J : Ω → ℤ := fun x => -⌊(H₀ x) (unitTest ⊤) / p.r⌋
  let H : Ω → PlaneField := fun x => N21_2.canon p.r (H₀ x)
  have hHJ : ∀ x, H x = shift (moveField ⊤ z 0 (h x)) ((J x : ℝ) * p.r) := fun x => rfl
  have hHrep : ∀ x, (reduceField p.r (H x)).rep = H x := by
    intro x
    have e1 : reduceField p.r (H x) = reduceField p.r (H₀ x) := by
      rw [hHJ x, reduceField_shift_int]
    rw [e1, N21_2.rep_reduce hrpos]
  have hhm : AEMeasurable h P := by
    have h1 := hl.2.1
    exact h1.1
  set c : ℝ := π/2 * p.σ with hc
  have hsl' := hsl.2.2
  have hU : (Background.plane p.r).U = ⊤ := rfl
  simp only [hU, ite_true, ← hc] at hsl'
  obtain ⟨e, hlaw, -⟩ := hsl'
  let Y : Ω → WPField p.r := fun x => reduceField p.r (moveField ⊤ z c (h x))
  have hYm : AEMeasurable Y P := hlaw.1.snd
  have hYlaw : P.map Y = wpField p.r := by
    have h1 : (P.map (fun x => (e x, Y x))).map Prod.snd = P.map Y :=
      AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hlaw.1
    rw [← h1, show P.map (fun x => (e x, Y x)) = entrance p from hlaw.2,
      N24_5.map_snd_entrance hgood]
  have hQY : ∀ x, reduceField p.r (H x) = (Y x).raise (-c) := by
    intro x
    change _ = (reduceField p.r (moveField ⊤ z c (h x))).raise (-c)
    rw [N29_1.modField_raise_reduce hrpos, hHJ x, reduceField_shift_int]
    have h1 := PlaneTurn.moveField_add z 0 c (h x)
    rw [zero_add] at h1
    rw [h1, N25_2Pin.shift_shift, add_neg_cancel, N25_2Pin.shift_zero]
  have hraise := N29_1.measurable_modField_raise hrpos (-c)
  have hQ : AEMeasurable (fun x => reduceField p.r (H x)) P :=
    (hraise.comp_aemeasurable hYm).congr (ae_of_all _ fun x => (hQY x).symm)
  have hQlaw : P.map (fun x => reduceField p.r (H x)) = wpField p.r := by
    rw [show (fun x => reduceField p.r (H x)) = (fun Z : WPField p.r => Z.raise (-c)) ∘ Y from
      funext hQY, ← AEMeasurable.map_map_of_aemeasurable hraise.aemeasurable hYm, hYlaw,
      N29_1.wpField_map_raise hgood]
  have hHm : AEMeasurable H P :=
    ((N21_2.measurable_rep hrpos).comp_aemeasurable hQ).congr (ae_of_all _ hHrep)
  have hHlaw : HasLawOn P H (Background.plane p.r).law := by
    refine ⟨hHm, ?_⟩
    rw [N28_3.plane_background_law hgood, ← hQlaw,
      AEMeasurable.map_map_of_aemeasurable (N21_2.measurable_rep hrpos).aemeasurable hQ]
    exact Measure.map_congr (ae_of_all _ fun x => (hHrep x).symm)
  obtain ⟨h0, S0, hS0, hread0⟩ := recenter hgood hF hsl J H hHJ hQ hQlaw hHrep
  obtain ⟨h1, S1, hS1, hread1⟩ := recenter hgood hF hsr' J H hHJ hQ hQlaw hHrep
  let γ : Ω → Fin 2 → Ray := fun x =>
    ![Ray.addIndex (L x) (J x), Ray.addIndex (Ray.addIndex (R x) 1) (J x)]
  have hfits : (Background.plane p.r).fits p := by
    refine ⟨Or.inr ⟨rfl, rfl, hrpos⟩, ?_, fun _ => rfl⟩
    change IsConnected (univ : Set ℂ)
    exact isConnected_univ
  have hind : IndependentOver P H γ := by
    have hG : Measurable (fun g : PlaneField =>
        ![S0 (reduceField p.r g), S1 (reduceField p.r g)]) := by
      refine measurable_pi_iff.2 fun i => ?_
      fin_cases i
      · exact hS0.comp (N21_2.measurable_reduce _)
      · exact hS1.comp (N21_2.measurable_reduce _)
    refine independentOver_of_ae_comp hHm hG ?_
    filter_upwards [hread0, hread1] with x a b
    change ![_, _] = ![_, _]
    rw [a, b]
  refine ⟨H, γ, ⟨hfits, hp, hHlaw, ?_, hind⟩, ae_of_all _ fun x => ?_⟩
  · rw [Fin.forall_fin_two]
    refine ⟨h0, ?_⟩
    have e3 : (3 * π / 2 : ℝ) = -π/2 + 2*π := by ring
    change RaySample (.plane p.r) p P 0 (3*π/2) H
      (fun x => Ray.addIndex (Ray.addIndex (R x) 1) (J x))
    rw [e3]
    exact h1
  · have hg : Ray.groundIndex (γ x 0) = Ray.groundIndex (L x) - J x := groundIndex_addIndex _ _
    refine ⟨?_, ?_, ?_⟩
    · unfold Ray.ground
      rw [hg]
      change Ray.addIndex (Ray.addIndex (L x) (J x)) _ = _
      rw [ray_addIndex_addIndex]
      congr 1
      ring
    · unfold Ray.companion
      rw [hg]
      change Ray.addIndex (Ray.addIndex (Ray.addIndex (R x) 1) (J x)) _ = _
      rw [ray_addIndex_addIndex, ray_addIndex_addIndex, ray_addIndex_addIndex]
      congr 1
      ring
    · have hw : wallSection k L h x = shift (h x) ((Ray.groundIndex (L x) : ℝ) * p.r) := rfl
      unfold Ray.groundField
      rw [hg, hw, moveField_zero_shift, hHJ x, N25_2Pin.shift_shift]
      have h2 := PlaneTurn.moveField_add z 0 ((Ray.groundIndex (L x) : ℝ) * p.r) (h x)
      rw [zero_add] at h2
      rw [h2]
      congr 1
      push_cast
      ring

end IGBlueprint.Lib.N34_4
