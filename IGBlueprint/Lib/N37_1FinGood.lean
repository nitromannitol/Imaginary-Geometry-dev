import IGBlueprint.Lib.N37_1FinDefs
import IGBlueprint.Lib.N31_2FinCopy

/-!
# Node 37.1, step `GoodStep`: the fields are good almost surely

The two angles of the walls are `ψ ± π/2`, where `ψ` is not in a countable set. The contour for these angles is the contour of node
32.2 of the shifted field (`ae_rot`). The plane fields and their goodness go to the domain by `ae_lift` and `ae_carry` of 29.12.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N37_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N32_1Fin (World rays)
open IGBlueprint.Lib.N32_2Fin (Full rays_rep)

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay}

theorem nf_zero (r c : ℝ) (g : PlaneField) : nf r 0 c g = reduceField r (shift g c) := by
  show reduceField r (moveField ⊤ 0 c g) = _
  rw [N29_12Fin.move_zero le_rfl, N28_2Fin.restrict_self]

/-- A property of the rays of a random plane field holds also for the shifted field. -/
theorem ae_rot (hk : flowing k) (θ θ' c : ℝ) {Q : (ℂ → PlaneRay) → (ℂ → PlaneRay) → Prop}
    (h : ∀ᵐ g ∂plaw (sd k), Q (rays F θ g) (rays F θ' g)) :
    ∀ᵐ g ∂plaw (sd k), Q (rays F θ (shift g c)) (rays F θ' (shift g c)) := by
  have hr := N21_2.seed_r_pos (good hk)
  have h1 := h
  unfold plaw at h1
  rw [N28_3.plane_background_law (good hk)] at h1
  have h2 := ae_of_ae_map (N21_2.measurable_rep hr).aemeasurable h1
  rw [← law_nf (good hk) 0 c] at h2
  have h3 := ae_of_ae_map (measurable_nf _ _ _).aemeasurable h2
  filter_upwards [h3] with g hg
  rw [nf_zero, rays_rep hk, rays_rep hk] at hg
  exact hg

theorem rays_turned (hk : flowing k) (θ ψ : ℝ) (g : PlaneField) :
    rays F θ (shift g (ψ * (sd k).σ)) = rays F (θ + ψ) g := by
  have hσ : (sd k).σ ≠ 0 := (chi_pos' hk).ne'
  funext z
  have h1 := ray_shift (F := F) hk θ (ψ * (sd k).σ) z (shift g (ψ * (sd k).σ))
  rw [N25_2Pin.shift_shift, add_neg_cancel, N25_2Pin.shift_zero, mul_div_assoc, div_self hσ, mul_one] at h1
  exact h1.symm

/-- The two angles of the walls. -/
theorem exists_angle (p : Seed) (hσ : p.σ ≠ 0) : ∃ ψ : ℝ, Generic p (π / 2 + ψ) ∧ Generic p (-π / 2 + ψ) := by
  let c : ℝ → ℤ × ℤ → ℝ := fun a x => (x.1 * p.r + x.2 * period p.q) / p.σ - a
  have h1 : (range (c (π / 2)) ∪ range (c (-π / 2))).Countable := (countable_range _).union (countable_range _)
  obtain ⟨ψ, hψ⟩ := (h1.dense_compl ℝ).nonempty
  refine ⟨ψ, fun m n h => hψ (Or.inl ⟨(m, n), ?_⟩), fun m n h => hψ (Or.inr ⟨(m, n), ?_⟩)⟩
  · show (m * p.r + n * period p.q) / p.σ - π / 2 = ψ
    rw [← h, mul_div_cancel_right₀ _ hσ]; ring
  · show (m * p.r + n * period p.q) / p.σ - -π / 2 = ψ
    rw [← h, mul_div_cancel_right₀ _ hσ]; ring

/-- The source as a sample ray. -/
theorem sample_source {p : Seed} {U : Window} {m : ℂ → ℝ} (hp : p.good) (hu : properData U m) :
    HasLawOn (maximal p U m) Prod.snd (Background.proper U m).law ∧
      RaySample (.proper U m) p (maximal p U m) 0 0 Prod.snd Prod.fst := by
  have hE := N25_1Fin.exitLaws_of N22_1Fin.n22_1_of hp hu
  refine ⟨⟨measurable_snd.aemeasurable, ?_⟩, hu.2.2.1, measurable_fst.aemeasurable, ?_⟩
  · have h1 : (Background.proper U m).law = gffLaw U m := ite_eq_right hu.2.2.2.1
    rw [h1]; exact N28_2Fin.maximal_snd hE
  · have key : ∀ (V : Window) (m' : ℂ → ℝ), V = U → m' = m →
        HasLawOn (maximal p U m) (fun x => (x.1, moveField V 0 (0 * p.σ) x.2)) (maximal p V m') := by
      rintro V m' rfl rfl
      have h2 : (fun x : Ray × Fld V => (x.1, moveField V 0 (0 * p.σ) x.2)) = id := funext fun x =>
        Prod.ext rfl (N31_2Fin.move_zero x.2 p.σ)
      rw [h2]; exact ⟨aemeasurable_id, Measure.map_id⟩
    have h3 := key (around U 0) (fun w => m (w + 0) + 0 * p.σ) (N25_6Fin.around_zero U) (funext fun w => by simp)
    dsimp only
    rw [ite_eq_right (show ¬ (Background.proper U m).U = ⊤ from hu.2.2.2.1)]
    exact h3

/-- **Step `GoodStep`.** -/
theorem goodStep : GoodStep := by
  intro p U m hp hk hu
  have h28 : Frozen28_2 := N28_2Proof.n28_2
  have h27 : N28_4Fin.Frozen27_5 := frozen27_5
  have h273 : Frozen27_3 := frozen27_3
  have h29 : N29_11Fin.Frozen29_2 := N29_2Closed.n29_2_of @h27 h28
  obtain ⟨hG, ⟨F, hF⟩, -⟩ := graph28_3 h27 h28 hk
  obtain ⟨Φ, hΦ⟩ := N29_2Closed.exists_planeVersion_of_good h27 h28 hp hk.2
  choose S hS using fun α => exists_smp hp hk.2 hΦ α
  obtain ⟨ψ, h1, h2⟩ := exists_angle p (σ_pos hp hk.2).ne'
  refine ⟨hG, F, π / 2 + ψ, -π / 2 + ψ, Φ, S, h1, h2, ?_⟩
  have hb : (Background.proper U m).fits p :=
    ⟨Or.inl ⟨hu.1, hu.2.2.2.1, hu.2.2.2.2, rfl⟩, hu.2.1, fun h => absurd h hu.2.2.2.1⟩
  obtain ⟨hh, hs⟩ := sample_source hp hu
  have hdc : (dyadicSeeds ⊤).Countable := N31_2Fin.dy_countable
  -- the plane conic field
  have hoff : ∀ v : ℂ, ∀ᵐ H ∂plaw p, ∀ t, pos (con Φ 0 H) 0 t ≠ v := fun v => by
    by_cases hv : v = 0
    · subst hv
      filter_upwards [ae_con hp hk.2 hΦ 0] with H hH t
      exact hH.ne_seed t
    · have a1 : IsEntrance p (entrance p) := Classical.epsilon_spec (IGBlueprint.n21_2 _ hp).2
      have a2 : ∀ᵐ y ∂entrance p, v ∉ range y.1.η :=
        ae_of_ae_map (f := Prod.fst) measurable_fst.aemeasurable (a1.1.1 ▸ ae_notMem_range hp hk.2 hv)
      filter_upwards [ae_read hp hΦ 0 (0 * p.σ) a2] with H hH t ht
      exact hH ⟨t, by rw [← ht]; exact (add_zero _).symm⟩
  have hsrc : ∀ᵐ H ∂plaw p, Src hk hG F (π / 2 + ψ) (-π / 2 + ψ) Φ S H := by
    filter_upwards [ae_all_iff.2 fun i : ℤ => ae_pln h273 h27 h28 h29 hp hk hG hF hΦ hS (π / 2 + ψ + i * period p.q / p.σ) 0 0,
      ae_all_iff.2 fun i : ℤ => ae_pln h273 h27 h28 h29 hp hk hG hF hΦ hS (-π / 2 + ψ + i * period p.q / p.σ) 0 0,
      (ae_ball_iff hdc).2 fun v _ => hoff v] with H a1 a2 a3 using ⟨a1, a2, a3⟩
  -- the ordinary plane field
  have hwal : ∀ᵐ g ∂plaw (sd p.q), Wal hk hG F (π / 2 + ψ) (-π / 2 + ψ) g := by
    have a1 := ae_rot (F := F) hk (π / 2) (-π / 2) (ψ * (sd p.q).σ)
      (Q := fun e e' => World p.q e e' (dyadicSeeds ⊤) ∧ ∃ c T, Full e e' (dyadicSeeds ⊤) c T)
      (N32_2Fin.good_ae N32_2Fin.gapStep N32_2Fin.lineStep N32_2Fin.fillStep N32_2Fin.clockStep N32_2Fin.nullStep
        N32_2Fin.areaStep hk hF subset_rfl hdc)
    filter_upwards [a1, ae_gd h273 h27 h28 hk hG hF (π / 2 + ψ) 0, ae_gd h273 h27 h28 hk hG hF (-π / 2 + ψ) 0]
      with g a1 a2 a3
    rw [rays_turned hk, rays_turned hk] at a1
    exact ⟨a2, a3, a1.1, a1.2⟩
  have hlift := ae_lift hk hp hb hwal
  rw [← hh.2] at hlift
  filter_upwards [ae_carry hp hk.2 hΦ hb hsrc hh hs, ae_rg_one hp hb hs,
    ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 hp hk.2 hb hs, ae_of_ae_map hh.1 hlift] with x b1 b2 b3 b4
  exact ⟨b1, b2, b3, b4⟩

end IGBlueprint.Lib.N37_1Fin
