import IGBlueprint.Lib.N27_1FinSees
import IGBlueprint.Lib.N27_1FinRdD
import IGBlueprint.Lib.N27_1Q13Arg
import IGBlueprint.Lib.N27_1Q13Map
import IGBlueprint.Lib.N27_1Q13Side
import IGBlueprint.Lib.N26_2

/-!
# Node 27.1, piece Q13: a helper ray lands on the bank

`helper_end`: a helper ray which follows a landing model ray through the bank chart reaches a real point `x` of
the chart at a live time `τ`. Before `τ` it is in the open half disc, and its late secants up to `τ` are read in
the chart, with the terminal integer of the landing.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_1Q13

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (Bank shd Sees Lands LandsP lands_iff LogArc)
open IGBlueprint.Lib.N28_2Fin (Fine low_alive)
open IGBlueprint.Lib.N25_6Fin (Alive posAt endTime_alive)

local notation "V₀" => around hWin Complex.I

theorem deck_zero (w : ℂ) : deck 0 w = w := by simp [deck]

/-- The value of the wall gap determines the terminal integer. -/
theorem wall_index {k : ℝ} (hk : flowing k) {d : Side} {j : ℤ}
    (h : (0 : ℝ) = 0 + j * period k + d.select (-lam k) (lam k - period k) - d.sign * lam k) :
    j = d.select 0 1 := by
  have hp : period k ≠ 0 := by
    have h1 : Real.sqrt k ≠ 0 := (Real.sqrt_pos.2 hk.1).ne'
    have h2 : chi k ≠ 0 := by
      have h3 : 0 < Real.sqrt k := Real.sqrt_pos.2 hk.1
      have h4 : Real.sqrt k < 2 := by
        rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_lt_sqrt hk.1.le hk.2
      unfold chi
      have h5 : Real.sqrt k / 2 < 2 / Real.sqrt k := by
        rw [div_lt_div_iff₀ two_pos h3]; nlinarith
      exact (sub_pos.2 h5).ne'
    unfold period
    exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) h2
  cases d
  · simp only [Side.select, Side.sign, ite_true] at h ⊢
    have h1 : (j : ℝ) * period k = 0 := by linarith
    exact_mod_cast (mul_eq_zero.1 h1).resolve_right hp
  · simp only [Side.select, Side.sign, reduceCtorEq, ite_false] at h ⊢
    have h1 : ((j : ℝ) - 1) * period k = 0 := by linarith
    have h2 := (mul_eq_zero.1 h1).resolve_right hp
    have h3 : (j : ℝ) = 1 := by linarith
    exact_mod_cast h3

variable {k θ : ℝ} {d : Side} {U : Window} {z z' : ℂ} {γ' g : Ray} {e : PlaneRay} {F : ℂ ≃ₜ ℂ} {L : ℂ → ℂ → ℝ}
  {q s r : ℝ} {φ : ℂ → ℂ} {A : ℂ → ℂ → ℝ} {T : ℝ → ℝ} {w₀ : ℂ}

/-- **A helper ray lands on the bank.** -/
theorem helper_end (hk : flowing k) (hγ' : Fine (around U z') γ') (hg : Fine V₀ g) (hB : Bank d e F L q s r φ A T)
    (hw₀ : 0 < w₀.im) (hsm : |w₀.re| + 2 * w₀.im < r) {O : Set ℂ} (hO : IsOpen O) (hOU : closure O ⊆ points U)
    (hφO' : ∀ x ∈ Ioo (-(|w₀.re| + 2 * w₀.im)) (|w₀.re| + 2 * w₀.im), φ (x : ℂ) + z ∈ O)
    (hland : Lands k d univ g)
    (hsee : Sees k U z' θ (hCap 2) (fun u => φ (w₀.im * u + w₀.re) + z)
      (fun u => A (w₀.im * u + w₀.re) (w₀.im * u + w₀.re)) g γ') :
    z' = φ w₀ + z ∧ ∃ x ∈ Ioo (-(|w₀.re| + 2 * w₀.im)) (|w₀.re| + 2 * w₀.im), ∃ τ ∈ Alive (around U z') γ',
      (Passage.ray U z' γ' k θ).pos τ = φ (x : ℂ) + z ∧
      (∀ v < τ, ∃ u ∈ halfDisk (|w₀.re| + 2 * w₀.im), (Passage.ray U z' γ' k θ).pos v = φ u + z) ∧
      ∀ᶠ v in 𝓝[<] τ, ∃ u ∈ halfDisk (|w₀.re| + 2 * w₀.im), (Passage.ray U z' γ' k θ).pos v = φ u + z ∧
        (Passage.ray U z' γ' k θ).arg v τ =
          ((x : ℂ) - u).arg + ((d.select (0 : ℤ) 1 : ℤ) : ℝ) * fullTurn + A u x := by
  obtain ⟨hball, -, x, -, hx2, j, ⟨hpos, hterm⟩, hgap⟩ := (lands_iff hg).1 hland
  set m := Passage.ray hWin Complex.I g k 0 with hm
  set b := Passage.ray U z' γ' k θ with hb
  set J := Alive V₀ g with hJ
  set v := deck 0 ∘ Ray.logPath V₀ g with hv
  set w := deck 0 ∘ Ray.logPath (around U z') γ' with hw
  have hvA : LogArc J v := hg.logArc 0
  have hwA : LogArc (Alive (around U z') γ') w := hγ'.logArc 0
  have hn : J.Nonempty := ⟨_, endTime_alive 0⟩
  have hNB := late_neBot hvA.op hn
  have hj : j = d.select 0 1 := by
    refine wall_index hk (d := d) ?_
    have h1 : (0 : ℝ) = (-0 * _ - ((0 : ℤ) : ℝ) * _) + (j : ℝ) * period k +
      d.select (-lam k) (lam k - period k) - d.sign * lam k := hgap
    simpa using h1
  -- the model ray
  have hme : ∀ t, m.pos t = Complex.exp (v t) + Complex.I := fun t => rfl
  have hmH : ∀ t ∈ J, m.pos t ∈ halfDisk 2 := fun t ht => by
    refine ⟨?_, mem_ball_zero_iff.2 (hball t ht)⟩
    rw [show m.pos t = _ from hg.pos_eq ht]
    exact N25_6Fin.mem_around_hWin.1 (hg.walks.pos_mem ht)
  have hcap : points (hCap 2) = halfDisk 2 := (N26_2.isOpen_halfDisk 2).interior_eq
  have hJe : {t | t ∈ m.I ∧ ∀ s ≤ t, m.pos s ∈ points (hCap 2)} = J := by
    ext t
    exact ⟨fun h => h.1, fun h => ⟨h, fun s hs => by rw [hcap]; exact hmH s (low_alive h hs)⟩⟩
  -- the change of time
  obtain ⟨ω, o1, o2, o3, o4, o5, G, G1, G2, G3, G4⟩ := hsee
  change StrictMonoOn ω {t | t ∈ m.I ∧ ∀ s ≤ t, m.pos s ∈ points (hCap 2)} at o1
  change ContinuousOn ω {t | t ∈ m.I ∧ ∀ s ≤ t, m.pos s ∈ points (hCap 2)} at o2
  change ∀ t ∈ {t | t ∈ m.I ∧ ∀ s ≤ t, m.pos s ∈ points (hCap 2)}, ω t ∈ Alive (around U z') γ' at o4
  change ∀ t ∈ {t | t ∈ m.I ∧ ∀ s ≤ t, m.pos s ∈ points (hCap 2)}, b.pos (ω t) = φ (seat w₀ (m.pos t)) + z at o5
  change ∀ t ∈ {t | t ∈ m.I ∧ ∀ s ≤ t, m.pos s ∈ points (hCap 2)},
    Ray.logPath (around U z') γ' (ω t) = Ray.logPath V₀ g t + G (m.pos t) at G4
  change ∀ u ∈ points (hCap 2), (u - Complex.I) * Complex.exp (G u) = φ (seat w₀ u) + z - z' at G2
  change (G Complex.I).im = A (seat w₀ Complex.I) (seat w₀ Complex.I) at G3
  rw [hJe] at o1 o2 o4 o5 G4
  rw [hcap] at G1 G2
  have hI2 : Complex.I ∈ halfDisk 2 := by simpa [modelU] using zero_modelU
  have hz' : z' = φ w₀ + z := by
    have h1 := G2 _ hI2
    rw [sub_self, zero_mul, seat_I] at h1
    exact (sub_eq_zero.1 h1.symm).symm
  -- the landing point
  set x' : ℝ := w₀.im * x + w₀.re with hx'
  have hsx : seat w₀ x = (x' : ℂ) := seat_real w₀ x
  have hxR : x' ∈ Ioo (-(|w₀.re| + 2 * w₀.im)) (|w₀.re| + 2 * w₀.im) := by
    have h1 := seat_norm hw₀ (u := (x : ℂ)) (by rwa [Complex.norm_real, Real.norm_eq_abs])
    rw [hsx, Complex.norm_real, Real.norm_eq_abs] at h1
    exact abs_lt.1 h1
  have hxr : (x' : ℂ) ∈ shd r := shd_mono hsm.le (ofReal_mem_shd hxR)
  have hseat : Tendsto (fun t => seat w₀ (m.pos t)) (late J) (𝓝 (x' : ℂ)) := by
    rw [← hsx]; exact ((seat_cont w₀).tendsto _).comp hpos
  have hsH : ∀ t ∈ J, seat w₀ (m.pos t) ∈ halfDisk r := fun t ht => half_mono hsm.le (seat_half hw₀ (hmH t ht))
  have hlateJ : ∀ᶠ t in late J, t ∈ J := by
    obtain ⟨t, ht⟩ := hn
    exact mem_of_superset (N25_6Fin.late_mem ht) inter_subset_left
  have hblim : Tendsto (fun t => b.pos (ω t)) (late J) (𝓝 (φ (x' : ℂ) + z)) := by
    have h1 : Tendsto (fun t => φ (seat w₀ (m.pos t)) + z) (late J) (𝓝 (φ (x' : ℂ) + z)) := by
      refine Tendsto.add_const z ((hB.cont _ hxr).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hseat, ?_⟩))
      filter_upwards [hlateJ] with t ht using half_shd (hsH t ht)
    refine h1.congr' ?_
    filter_upwards [hlateJ] with t ht using (o5 t ht).symm
  have hbp : ∀ t ∈ Alive (around U z') γ', b.pos t = posAt (around U z') γ' t + z' := fun t ht => hγ'.pos_eq ht
  -- the landing time
  have hxO := hφO' x' hxR
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO _ hxO
  obtain ⟨n, hn'⟩ := exists_bound hγ' hn hvA.low o1 o2 o3 o4 (isCompact_closedBall (φ (x' : ℂ) + z) (ε / 2))
    ((closedBall_subset_ball (by linarith)).trans (hεO.trans (subset_closure.trans hOU))) (by
      filter_upwards [hblim.eventually (closedBall_mem_nhds _ (half_pos hε)), hlateJ] with t ht htJ
      rwa [← hbp _ (o4 t htJ)])
  obtain ⟨τ, hτn, him, hωτ⟩ := exists_end hvA.op hvA.low hn o1 o2 o3 hn'
  have hτ : τ ∈ Alive (around U z') γ' := ⟨n, hτn⟩
  refine ⟨hz', x', hxR, τ, hτ, ?_, fun y hy => ?_, ?_⟩
  · refine tendsto_nhds_unique ?_ hblim
    have h1 : Tendsto (fun t => posAt (around U z') γ' (ω t) + z') (late J) (𝓝 (posAt (around U z') γ' τ + z')) :=
      ((hγ'.walks.continuousAt_pos hτ).tendsto.comp (hωτ.mono_right nhdsWithin_le_nhds)).add_const z'
    rw [← hbp τ hτ] at h1
    refine h1.congr' ?_
    filter_upwards [hlateJ] with t ht using (hbp _ (o4 t ht)).symm
  · have h1 : y ∈ ω '' J := by rw [him]; exact hy
    obtain ⟨t, ht, rfl⟩ := h1
    exact ⟨_, seat_half hw₀ (hmH t ht), o5 t ht⟩
  -- the secants
  refine eventually_left hn o1 him ?_
  have hx0 : (x : ℂ) - Complex.I ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
  have hexp : ∀ t, Complex.exp (v t) = m.pos t - Complex.I := fun t => by rw [hme]; ring
  have hend := arg_end hwA hvA hn o1 o2 o3 hτ him hωτ hx0
    (by simp only [hexp]; exact hpos.sub_const Complex.I)
    modelU_open modelU_sc zero_modelU (mdl_diff hB hw₀ hsm) (mdl_inj hB hw₀ hsm)
    (fun t ht => by show Complex.exp (v t) + Complex.I ∈ halfDisk 2; rw [← hme]; exact hmH t ht)
    (lift_cont hB hw₀ hsm) (lift_arg hB hw₀ hsm) (g := fun u => G (u + Complex.I))
    (log_diff modelU_open modelU_sc zero_modelU (mdl_diff hB hw₀ hsm) (mdl_inj hB hw₀ hsm)
      (G1.comp (by fun_prop) fun u hu => hu) fun u hu => by
        have h1 := G2 _ hu
        rw [add_sub_cancel_right, hz'] at h1
        rw [h1]; unfold mdl; ring)
    (fun u hu => by
        have h1 := G2 _ hu
        rw [add_sub_cancel_right, hz'] at h1
        rw [h1]; unfold mdl; ring)
    (by show (G (0 + Complex.I)).im = A (seat w₀ (0 + Complex.I)) (seat w₀ (0 + Complex.I))
        rw [zero_add]; exact G3)
    (fun t ht => by
      show deck 0 (Ray.logPath (around U z') γ' (ω t)) = deck 0 (Ray.logPath V₀ g t) + G (Complex.exp (v t) + Complex.I)
      rw [deck_zero, deck_zero, G4 t ht, hme])
  filter_upwards [hend, hterm, hlateJ] with t h1 h2 ht
  refine ⟨_, seat_half hw₀ (hmH t ht), o5 t ht, ?_⟩
  have hsi := (hsH t ht).1
  have h3 := h1 _ (A (seat w₀ (m.pos t)) (x' : ℂ)) h2.2 (by
    show Tendsto (fun y => A (seat w₀ (m.pos t)) (seat w₀ (m.pos y))) (late J) _
    have h4 := hB.acont (seat w₀ (m.pos t), (x' : ℂ)) ⟨half_shd (hsH t ht), hxr, fun _ => hsi⟩
    refine h4.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.prodMk_nhds hseat, ?_⟩)
    filter_upwards [hlateJ] with y hy using ⟨half_shd (hsH t ht), half_shd (hsH y hy), fun _ => hsi⟩)
  have h5 : ((x' : ℂ) - seat w₀ (m.pos t)).arg = ((x : ℂ) - m.pos t).arg := by
    rw [← hsx, seat_sub, Complex.arg_real_mul _ hw₀]
  rw [h5, ← hj]
  exact h3

end IGBlueprint.Lib.N27_1Q13
