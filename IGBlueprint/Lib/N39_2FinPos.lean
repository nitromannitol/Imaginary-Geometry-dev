import IGBlueprint.Lib.N39_2FinGood
import IGBlueprint.Lib.N39_2FinEv
import IGBlueprint.Lib.N39_2FinImg
import IGBlueprint.Lib.N26_1FinRead
import IGBlueprint.Lib.N8_1FinSb

/-!
# Node 39.2: a good pocket with positive probability

`DuoStep`: the two rays from `0` of the angles `θ + π ∓ π/4` have lifts in the sense of `Duo`, almost surely.
`pocket_of_duo`: this implies `PocketStep`, by scaling and translation.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Bornology
open scoped ENNReal Real

namespace IGBlueprint.Lib.N39_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin

/-- Two rays with lifts in the sense of `Duo`. -/
def IsDuo (e : Fin 2 → PlaneRay) : Prop :=
  ∃ f g : ℝ → ℂ, Duo f g ∧ (∀ t, Complex.exp (f t) = (e 0).η t) ∧ ∀ t, Complex.exp (g t) = (e 1).η t

/-- **Step for the pocket: the lifts of the two rays.** -/
def DuoStep : Prop := ∀ (θ : ℝ) (F : WPField (sd 2).r → PlaneRay), PlaneVersion (sd 2) F →
  ∀ᵐ g ∂plaw (sd 2), IsDuo fun i => ray F (ang θ (π / 4) i) 0 g

theorem KL_eq {e : Fin 2 → PlaneRay} {f g : ℝ → ℂ} (h0 : ∀ t, Complex.exp (f t) = (e 0).η t)
    (h1 : ∀ t, Complex.exp (g t) = (e 1).η t) (z : ℂ) (T : ℝ) : KT z f g T = KL z (fun i => pos (e i) z) T := by
  have e0 : (fun s => Complex.exp (f s) + z) = pos (e 0) z := funext fun s => by rw [h0]; rfl
  have e1 : (fun s => Complex.exp (g s) + z) = pos (e 1) z := funext fun s => by rw [h1]; rfl
  unfold KT KL
  rw [e0, e1]

/-- A rational disc in a pocket. -/
theorem exists_rat {e : Fin 2 → PlaneRay} (h : IsDuo e) (hp : Paths 0 fun i => pos (e i) 0) :
    ∃ (x y ρ : ℚ) (M n : ℕ), 0 < ρ ∧ Ev 0 ((x : ℝ) + (y : ℝ) * Complex.I) ρ M n (n + 1) fun i => pos (e i) 0 := by
  obtain ⟨f, g, D, h0, h1⟩ := h
  obtain ⟨c, r, hr, T, h2, h3⟩ := exists_disc (z := 0) D
  simp only [KL_eq h0 h1] at h2 h3
  obtain ⟨x, hx1, hx2⟩ := exists_rat_btwn (show c.re - r / 8 < c.re + r / 8 by linarith)
  obtain ⟨y, hy1, hy2⟩ := exists_rat_btwn (show c.im - r / 8 < c.im + r / 8 by linarith)
  obtain ⟨ρ, hρ1, hρ2⟩ := exists_rat_btwn (show (0 : ℝ) < r / 2 by linarith)
  set c' : ℂ := (x : ℝ) + (y : ℝ) * Complex.I with hc'
  have hcc : ‖c' - c‖ < r / 4 + r / 100 := by
    have h4 := Complex.norm_le_abs_re_add_abs_im (c' - c)
    have h5 : (c' - c).re = x - c.re := by simp [hc']
    have h6 : (c' - c).im = y - c.im := by simp [hc']
    rw [h5, h6] at h4
    have h7 : |(x : ℝ) - c.re| ≤ r / 8 := abs_le.2 ⟨by linarith, by linarith⟩
    have h8 : |(y : ℝ) - c.im| ≤ r / 8 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  obtain ⟨n, hn⟩ := exists_nat_ge T
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 (hp.compact ((n : ℝ) + 1)).isBounded
  obtain ⟨M, hM⟩ := exists_nat_gt (R + ‖c'‖)
  refine ⟨x, y, ρ, M, n, by exact_mod_cast hρ1, fun v hv => ⟨?_, ?_⟩, ?_⟩
  · have h4 := h2 (n + 1) (by linarith) v hv
    have h5 : ‖v - c‖ ≤ ‖v - c'‖ + ‖c' - c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    linarith
  · calc ‖v - c'‖ ≤ ‖v‖ + ‖c'‖ := norm_sub_le _ _
      _ < M := by linarith [hR v hv]
  · have hK := KL_mono (z := 0) (L := fun i => pos (e i) 0) hn
    have hfree : closedBall c (r / 2) ⊆ (KL 0 (fun i => pos (e i) 0) T)ᶜ := fun v hv hv' => by
      have h4 := h2 T le_rfl v hv'
      rw [mem_closedBall, dist_eq_norm] at hv; linarith
    have h5 : c' ∈ closedBall c (r / 2) := by rw [mem_closedBall, dist_eq_norm]; linarith
    have h6 := (convex_closedBall c (r / 2)).isPreconnected.subset_connectedComponentIn
      (mem_closedBall_self (by linarith)) hfree h5
    refine h3.subset ?_
    rw [connectedComponentIn_eq h6]
    exact connectedComponentIn_mono _ (compl_subset_compl.2 hK)

/-- A null set stays null when the seed is moved. -/
theorem seed_null {Q : (Fin 2 → ℝ → ℂ) → Prop} {F : WPField (sd 2).r → PlaneRay} {a : Fin 2 → ℝ} {z : ℂ}
    (h : ∀ᵐ g ∂plaw (sd 2), Q (Lp F a z g)) : ∀ᵐ g ∂plaw (sd 2), Q fun i t => Lp F a 0 g i t + z := by
  filter_upwards [ae_moved (-z) h] with g hg
  have e : Lp F a z (nf (sd 2).r (-z) 0 g).rep = fun i t => Lp F a 0 g i t + z := by
    funext i t
    change (F (nf _ z _ (nf _ (-z) 0 g).rep)).η t + z = (F (nf _ 0 _ g)).η t + 0 + z
    rw [nf_nf r_pos, add_neg_cancel, add_zero]
  rwa [e] at hg

/-- The rays from `z` are the rays from `0` of the moved field. -/
theorem duo_move {F : WPField (sd 2).r → PlaneRay} {a : Fin 2 → ℝ} (z : ℂ)
    (h : ∀ᵐ g ∂plaw (sd 2), IsDuo fun i => ray F (a i) 0 g) : ∀ᵐ g ∂plaw (sd 2), IsDuo fun i => ray F (a i) z g := by
  filter_upwards [ae_moved z h] with g hg
  have e : (fun i => ray F (a i) 0 (nf (sd 2).r z 0 g).rep) = fun i => ray F (a i) z g := by
    funext i
    change F (nf _ 0 _ (nf _ z 0 g).rep) = F (nf _ z _ g)
    rw [nf_nf r_pos, zero_add]
  rwa [e] at hg

/-- **The event has positive probability at a normal place.** -/
theorem exists_ev {F : WPField (sd 2).r → PlaneRay} (hF : PlaneVersion (sd 2) F) {a : Fin 2 → ℝ}
    (h : ∀ᵐ g ∂plaw (sd 2), IsDuo fun i => ray F (a i) 0 g) :
    ∃ (z : ℂ) (M T T' : ℝ), 0 ≤ M ∧ T < T' ∧ plaw (sd 2) {g | Ev z 0 2 M T T' (Lp F a z g)} ≠ 0 := by
  have hprob := isProb_plaw (good hk2)
  have h1 : ∀ᵐ g ∂plaw (sd 2), ∃ p : ℚ × ℚ × ℚ × ℕ × ℕ, 0 < p.2.2.1 ∧
      Ev 0 ((p.1 : ℝ) + (p.2.1 : ℝ) * Complex.I) p.2.2.1 p.2.2.2.1 p.2.2.2.2 (p.2.2.2.2 + 1) (Lp F a 0 g) := by
    filter_upwards [h, ae_paths hF a 0] with g h2 h3
    obtain ⟨x, y, ρ, M, n, h4, h5⟩ := exists_rat h2 h3
    exact ⟨(x, y, ρ, M, n), h4, h5⟩
  by_contra hcon
  push Not at hcon
  have h2 : ∀ p : ℚ × ℚ × ℚ × ℕ × ℕ, ∀ᵐ g ∂plaw (sd 2), ¬ (0 < p.2.2.1 ∧
      Ev 0 ((p.1 : ℝ) + (p.2.1 : ℝ) * Complex.I) p.2.2.1 p.2.2.2.1 p.2.2.2.2 (p.2.2.2.2 + 1) (Lp F a 0 g)) := by
    rintro ⟨x, y, ρ, M, n⟩
    by_cases hρ : 0 < ρ
    swap
    · exact ae_of_all _ fun g hg => hρ hg.1
    set c : ℂ := (x : ℝ) + (y : ℝ) * Complex.I with hc
    have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
    set l : ℝ := 2 / ρ with hl
    have hl0 : 0 < l := by positivity
    set d := Real.log (ρ / 2) with hd
    have hed : Real.exp d = l⁻¹ := by rw [hd, Real.exp_log (by positivity), hl, inv_div]
    have h3 := hcon (-(l * c)) (l * M) (n - d) (n + 1 - d) (by positivity) (by linarith)
    have h4 : ∀ᵐ g ∂plaw (sd 2), ¬ Ev (-(l * c)) 0 2 (l * M) (n - d) (n + 1 - d) (Lp F a (-(l * c)) g) := by
      rw [ae_iff]; simpa using h3
    have h5 := seed_null (Q := fun L => ¬ Ev (-(l * c)) 0 2 (l * M) (n - d) (n + 1 - d) L) h4
    have h6 := (dilP_law hk2 d).quasiMeasurePreserving.ae h5
    filter_upwards [h6, ln_dil hk2 hF (a 0) d 0, ln_dil hk2 hF (a 1) d 0] with g h7 h8 h9
    rintro ⟨-, h10⟩
    apply h7
    have h11 := h10.affine hl0 (-(l * c)) (d := d) (L' := fun i t => Lp F a 0 (dilP 2 d g) i t + -(l * c)) (by
      have key : ∀ i, (∀ t, (Real.exp d : ℂ) * ln F (a i) 0 (dilP 2 d g) t = ln F (a i) (Real.exp d * 0) g (t + d)) →
          ∀ t, Lp F a 0 (dilP 2 d g) i t + -(l * c) = (l : ℂ) * Lp F a 0 g i (t + d) + -(l * c) := by
        intro i hi t
        have h12 := hi t
        rw [mul_zero] at h12
        change ln F (a i) 0 (dilP 2 d g) t + _ = l * ln F (a i) 0 g (t + d) + _
        rw [← h12, hed, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hl0.ne', Complex.ofReal_one, one_mul]
      intro i
      fin_cases i
      · exact key 0 h8
      · exact key 1 h9)
    have e1 : (l : ℂ) * c + -(l * c) = 0 := add_neg_cancel _
    have e2 : l * (ρ : ℝ) = 2 := by rw [hl]; field_simp
    rw [e1, e2, mul_zero, zero_add] at h11
    exact h11
  have h3 := ae_all_iff.2 h2
  obtain ⟨g, ⟨p, hp⟩, h4⟩ := (h1.and h3).exists
  exact h4 p hp

/-- The measurable form of the pair of stopped rays. -/
def pm (F : WPField (sd 2).r → PlaneRay) (a : Fin 2 → ℝ) (T : ℝ) (z : ℂ) (g : PlaneField) : Fork :=
  fun i => (N26_1Fin.prefCurve (fun _ => T) (ray F (a i) z g)).map (translate z)

theorem measurable_pm {F : WPField (sd 2).r → PlaneRay} (hF : PlaneVersion (sd 2) F) (a : Fin 2 → ℝ) (T : ℝ) (z : ℂ) :
    Measurable (pm F a T z) := by
  refine Measurable.of_eval fun i => ?_
  exact measurable_map_tr.comp (measurable_const.prodMk
    ((N26_1Fin.measurable_prefCurve measurable_const).comp (hF.1.comp (measurable_nf _ _ _))))

theorem pm_eq {F : WPField (sd 2).r → PlaneRay} {a : Fin 2 → ℝ} {T : ℝ} {z : ℂ} {g : PlaneField}
    (h : ∀ i, Nice (ray F (a i) z g)) : pm F a T z g = pf F a T z g :=
  funext fun i => by unfold pm pf; rw [N26_1Fin.prefCurve_eq _ (h i).full.st]

/-- **`PocketStep` from the lifts.** -/
theorem pocket_of_duo (hD : DuoStep) (hF : ∃ F, PlaneVersion (sd 2) F) : PocketStep := by
  intro θ
  obtain ⟨F, hF⟩ := hF
  have hprob := isProb_plaw (good hk2)
  set a := ang θ (π / 4) with ha
  obtain ⟨z, M, T, T', hM, hTT, h0⟩ := exists_ev hF (hD θ F hF)
  have hnice : ∀ᵐ g ∂plaw (sd 2), (∀ i, Nice (ray F (a i) z g)) ∧ IsDuo fun i => ray F (a i) z g :=
    (ae_all_iff.2 fun i => ae_ray hk2 hF (a i) z).and (duo_move z (hD θ F hF))
  set E := {g | Ev z 0 2 M T T' (Lp F a z g)} with hE
  set S := {g | (∀ i, Nice (ray F (a i) z g)) ∧ IsDuo fun i => ray F (a i) z g} with hS
  have hES : (E ∩ S : Set PlaneField) =ᵐ[plaw (sd 2)] E := by
    filter_upwards [hnice] with g hg
    exact propext ⟨fun h => h.1, fun h => ⟨h, hg⟩⟩
  have hm : NullMeasurableSet (E ∩ S) (plaw (sd 2)) := (nullMeas_ev hF a z 0 2 hM hTT.le).congr hES.symm
  obtain ⟨A, hAE, hA, hAeq⟩ := hm.exists_measurable_subset_ae_eq
  have hA0 : 0 < plaw (sd 2) A := by
    rw [measure_congr hAeq, measure_congr hES]; exact pos_iff_ne_zero.2 h0
  have i1 : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  obtain ⟨G, hGA, hG, hG0⟩ := exists_meas_image (measurable_pm hF a T' z) hA hA0
  have key : ∀ Y ∈ G, Good z T' Y ∧ Y.union ⊆ {v | 2 < ‖v‖ ∧ ‖v‖ < M} ∧ 2 < ‖z‖ ∧ ‖z‖ < M := by
    intro Y hY
    obtain ⟨g, hg, rfl⟩ := hGA hY
    obtain ⟨hev, hn, f, u, D, h1, h2⟩ := hAE hg
    have hfree : ∀ v ∈ KL z (Lp F a z g) T', 2 < ‖v‖ ∧ ‖v‖ < M := fun v hv => by
      have := hev.free v hv; rwa [sub_zero] at this
    have hK := fun S => KL_eq (e := fun i => ray F (a i) z g) h1 h2 z S
    obtain ⟨h3, h4⟩ := good_of (z := z) D (e := fun i => ray F (a i) z g) hn h1 h2 hTT (Y := pm F a T' z g)
      (fun i => by rw [pm_eq hn]; rfl) (fun v hv => one_lt_two.trans (hfree v (hK T' ▸ hv)).1) (by
        rw [hK T]; exact hev.bd)
    refine ⟨h4, fun v hv => hfree v (hK T' ▸ h3 ▸ hv), hfree z (mem_KL.2 (Or.inl rfl))⟩
  obtain ⟨Y, hY⟩ : G.Nonempty := by
    rw [nonempty_iff_ne_empty]; rintro rfl; simp at hG0
  refine ⟨π / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, z, T', 2, M, G, one_lt_two, (key Y hY).2.2.1,
    (key Y hY).2.2.2, hG, fun Y hY => ⟨(key Y hY).1, (key Y hY).2.1⟩, F, hF, ?_⟩
  refine hG0.trans_le (measure_mono_ae ?_)
  filter_upwards [hnice] with g hg h
  change pm F a T' z g ∈ G at h
  rw [pm_eq hg.1] at h
  exact h

end IGBlueprint.Lib.N39_2Fin
