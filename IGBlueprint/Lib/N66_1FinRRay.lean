import IGBlueprint.Lib.N66_1FinRFrsB
import IGBlueprint.Lib.N65_3FinBnk

/-!
# Node 66.1, `ReadStep`: a ray has its heights and side charts at every visit

`ray_seat`: the rays of an ordinary family of rays of one field. `list_seat`: the listed rays of the half-plane in the outward
field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N62_8Fin (Banked shadow_any exists_disc2 banked_carry Carries coord_id)

variable {k : ℝ}

/-- Twins have the same heights and side charts. -/
theorem Seat.twin {O : Window} {h : Fld O} {a A : Passage} {s u : ℝ} (t : Twin a A s u) (hs : a.pos s ∈ points O)
    (H : Seat k h A u) : Seat k h a s := by
  have hN : ∀ᶠ r in 𝓝 s, a.pos r ∈ points O := (N27_5Fin.Path.contAt t.pa t.ha).eventually (O.isOpen.mem_nhds hs)
  obtain ⟨ε, hε, σ, e1, e2, e3, e4, e5, e6, e7⟩ := push_small t.fwd hN H
  filter_upwards [Ioo_mem_nhds (show s - ε < s by linarith) (show s < s + ε by linarith)] with r hr
  have hr' := Ioo_subset_Icc_self hr
  have hI : Icc (s - ε) (s + ε) ∈ 𝓝 r := Icc_mem_nhds hr.1 hr.2
  have hT : PairLift (points O) id fun _ _ => (0 : ℝ) := ⟨continuousOn_const, fun z _ w _ hzw => ⟨by
    show ArgOf 0 ((w - z) / (w - z))
    rw [div_self (sub_ne_zero.2 (Ne.symm hzw))]
    exact ⟨one_ne_zero, by simp [cis]⟩, rfl⟩⟩
  have C : Carries k 0 (points O) id (fun _ _ => 0) a A (Icc (s - ε) (s + ε)) σ :=
    ⟨fun y hy => (e2 hy).1, fun y hy => (e3 hy).1, e5, e4, fun y hy => ⟨by rw [e6 y hy]; exact (e2 hy).2, e6 y hy⟩,
      fun y hy w hw hyw => by rw [e7 y hy w hw hyw, t.fwd.1, add_zero, add_zero]⟩
  refine ⟨banked_carry (V := O) (W := O) (f := id) (β := fun _ => 0) (T := fun _ _ => 0) (c := 0) le_rfl differentiableOn_id
    (injOn_id _) (fun z hz => hz) continuousOn_const hT (fun _ _ => tendsto_const_nhds) ?_ C hI rfl (e3 hr').2.1,
    sided_carry (k := k) (V := points O) (f := id) (β := fun _ => 0) (T := fun _ _ => 0) (c := 0) O.isOpen differentiableOn_id
    (injOn_id _) (fun z hz => hz) hT (fun _ _ => tendsto_const_nhds) C hI rfl (e3 hr').2.2⟩
  rw [N25_2Pin.shift_zero, coord_id le_rfl]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The visits in one disc.** -/
theorem ray_disc (hk : flowing k) (hP : IsProbabilityMeasure P) {b : Background} (hb : b.fits (sd k)) {z₀ : ℂ} {θ₀ : ℝ}
    {h : Ω → Fld b.U} {γ₀ : Ω → Ray} (hh : HasLawOn P h b.law) (hs₀ : RaySample b (sd k) P z₀ θ₀ h γ₀)
    {q : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hqU : closedBall q ρ ⊆ points b.U) (h₀ : z₀ ∉ ball q ρ) :
    ∀ᵐ x ∂P, ∀ s ∈ (Passage.ray b.U z₀ (γ₀ x) k θ₀).I, (Passage.ray b.U z₀ (γ₀ x) k θ₀).pos s ∈ ball q (ρ / 2) →
      Seat k (h x) (Passage.ray b.U z₀ (γ₀ x) k θ₀) s := by
  obtain ⟨n, hn⟩ := shadow_any hk hP hb hh hs₀ hρ hqU h₀ Ω
  suffices H : ∀ n₀, ∀ᵐ x ∂P, n x = n₀ → ∀ s ∈ (Passage.ray b.U z₀ (γ₀ x) k θ₀).I,
      (Passage.ray b.U z₀ (γ₀ x) k θ₀).pos s ∈ ball q (ρ / 2) → Seat k (h x) (Passage.ray b.U z₀ (γ₀ x) k θ₀) s from
    (ae_all_iff.2 H).mono fun x hx => hx _ rfl
  intro n₀
  obtain ⟨W₀, S₀, _, _, J₀, Z₀, Y₀, Λ₀, c₀, w₀, g₀, δ₀, H₀⟩ := hn n₀ P id measurable_id Measure.map_id
  have p₀ := H₀.prob
  have l₀ := H₀.probΛ
  set O := ballWin q (ρ / 2) with hO
  have F₀ := ae_all_iff.2 fun i => ae_of_ae_map H₀.mY.aemeasurable
    (H₀.snd.ae_le (ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 (good hk) hk.2 H₀.fits (H₀.ray i)))
  have key := ae_all_iff.2 fun i₀ : ℕ => ae_all_iff.2 fun q' : ℚ × ℚ => ae_all_iff.2 fun r : ℚ =>
    ae_all_iff.2 fun N₀ : ℤ => ae_all_iff.2 fun hr : 0 < (r : ℝ) =>
    ae_all_iff.2 fun e : ballWin (ratC q') r ≤ O => ae_all_iff.2 fun u₀ : w₀ i₀ ∉ ball (ratC q') r =>
      ae_of_ae_map H₀.mY.aemeasurable (H₀.snd.ae_le (fresh_sheet hk l₀ (l := discSheet (w₀ i₀) (ratC q') N₀)
        ⟨good hk, rfl, H₀.fits, H₀.law, H₀.ray i₀, e.trans H₀.le, discSheet_over hr u₀ N₀⟩))
  refine (H₀.back _ ?_).mono fun x ⟨e, he, h1⟩ => he ▸ h1
  filter_upwards [F₀, H₀.field, H₀.near, key] with e f₀ v₀ near₀ hK k₀ s hs hsD
  have hsO : (Passage.ray b.U z₀ (γ₀ (Z₀ e)) k θ₀).pos s ∈ points O := by rw [hO, points_ball]; exact hsD
  obtain ⟨i₀, s', T₀, fr₀⟩ := near₀ k₀ s hs hsO
  have x₀ : (Passage.ray b.U z₀ (γ₀ (Z₀ e)) k θ₀).pos s ≠ w₀ i₀ := T₀.pos ▸ Fine.ray_ne (f₀ i₀) T₀.hb k θ₀
  obtain ⟨q', r, hr, r1, r2, -, r4⟩ := exists_disc2 O.isOpen hsO x₀ x₀
  have r5 : ballWin (ratC q') r ≤ O := fun y hy => r1 (ball_subset_closedBall (by rw [← points_ball]; exact hy))
  have r6 : (Passage.ray b.U z₀ (γ₀ (Z₀ e)) k θ₀).pos s ∈ points (ballWin (ratC q') r) := by
    rw [points_ball]; exact ball_subset_ball (by linarith) r4
  have y₀ : (Passage.ray c₀.U (w₀ i₀) (δ₀ (Y₀ e) i₀) k θ₀).pos s' ∈ points (ballWin (ratC q') r) := T₀.pos ▸ r6
  obtain ⟨N₀, hN₀⟩ := exists_marked hr r2 (f₀ i₀) T₀.hb (by rw [Fine.ray_atPoint (f₀ i₀) T₀.hb k θ₀]; exact y₀) 0
  have hOU : O ≤ b.U := fun y hy => hqU (by
    have : y ∈ ball q (ρ / 2) := by rw [← points_ball]; exact hy
    exact ball_subset_closedBall (ball_subset_ball (by linarith) this))
  have E₀ : restrictField (ballWin (ratC q') r) (g₀ (Y₀ e)) = restrictField (ballWin (ratC q') r) (h (Z₀ e)) := by
    rw [← restrict_restrict r5 H₀.le, v₀ k₀, restrict_restrict r5 hOU]; rfl
  have L := hK i₀ q' r N₀ hr r5 r2 0 s' fr₀ y₀ hN₀
  rw [flow_field hk.1, E₀] at L
  exact (L.up (r5.trans hOU) T₀.pb T₀.hb y₀).twin T₀ (r5.trans hOU r6)

/-- **The heights and the side charts of a ray.** -/
theorem ray_seat {ι : Type} [Countable ι] {B : Background} {z : ι → ℂ} {θ : ι → ℝ} {h : Ω → Fld B.U} {γ : Ω → ι → Ray}
    (hf : SameField B k P z θ h γ) :
    ∀ᵐ x ∂P, ∀ i, Fine (around B.U (z i)) (γ x i) ∧ ∀ s ∈ (Passage.ray B.U (z i) (γ x i) k (θ i)).I, Seat k (h x) (Passage.ray B.U (z i) (γ x i) k (θ i)) s := by
  obtain ⟨hk, hb, hP, hh, hr⟩ := hf
  have hF := ae_all_iff.2 fun i => ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 (good hk) hk.2 hb (hr i)
  have hD := ae_all_iff.2 fun i => ae_all_iff.2 fun q : ℚ × ℚ => ae_all_iff.2 fun ρ : ℚ =>
    ae_all_iff.2 fun hρ : 0 < (ρ : ℝ) => ae_all_iff.2 fun hq : closedBall (ratC q) ρ ⊆ points B.U =>
    ae_all_iff.2 fun h₀ : z i ∉ ball (ratC q) ρ => ray_disc hk hP hb hh (hr i) hρ hq h₀
  filter_upwards [hF, hD] with x hx hd i
  refine ⟨hx i, fun s hs => ?_⟩
  have h1 : (Passage.ray B.U (z i) (γ x i) k (θ i)).pos s ∈ points B.U := by
    obtain ⟨n, h1, -, h2⟩ := (hx i).at_live hs
    have h3 := (hx i).walks.inside n s h1
    rw [← h2 s le_rfl] at h3
    rw [show (Passage.ray B.U (z i) (γ x i) k (θ i)).pos s = _ from (hx i).pos_eq hs]
    exact N25_1Fin.mem_around.1 h3
  obtain ⟨q, ρ, hρ, h2, h3, -, h5⟩ := exists_disc2 B.U.isOpen h1 (Fine.ray_ne (hx i) hs k (θ i)) (Fine.ray_ne (hx i) hs k (θ i))
  exact hd i q ρ hρ h2 h3 s hs h5

/-- **The listed rays of the half-plane.** -/
theorem list_seat {K : ℝ} {w : Word} (u : ℂ) (hK : narrow K) : ∀ᵐ g ∂w.field K, let d := fusedAt K w g u
    ∀ (i : ℕ) (s : Side), planeList i ∈ H →
      Fine (around hWin (planeList i)) (halfRay (dual K) s.θ (w.outerSteps K) (planeList i) (centeredOut (dual K) g)) ∧ ∀ τ ∈ (N65_3Fin.lray d s i).I,
      Seat (dual K) (N65_3Fin.originalField d) (N65_3Fin.lray d s i) τ := by
  obtain ⟨n, hn, hn'⟩ := N65_3Fin.exists_list
  have hk := N47_2Fin.dual_flowing hK.1
  have hb := N47_2Fin.outerSteps_valid K w
  obtain ⟨-, h1, h2, h3, -⟩ := N43_4Fin.same_field (θ := 0) hk hb hn
  have hS : SameField (.proper hWin (w.outerSteps K).mean) (dual K) (w.outerSteps K).law (fun i : ℕ × Side => planeList (n i.1)) (fun i => i.2.θ) id
      fun h i => halfRay (dual K) i.2.θ (w.outerSteps K) (planeList (n i.1)) h :=
    ⟨hk, h1, h2, h3, fun i => (N43_4Fin.same_field (θ := i.2.θ) hk hb hn).2.2.2.2 i.1⟩
  have h4 := ray_seat hS
  rw [← N56_9Fin.out_law] at h4
  filter_upwards [ae_of_ae_map (N56_9Fin.meas_out (dual K)).aemeasurable h4] with g hg
  intro d i s hi
  have h5 := hg (i, s)
  simp only [hn' i hi] at h5
  exact h5

end IGBlueprint.Lib.N66_1Fin
