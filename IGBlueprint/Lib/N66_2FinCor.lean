import IGBlueprint.Lib.N66_2FinOpn
import IGBlueprint.Lib.N23_1FinExclude

/-!
# Node 66.2: no force is read on the right of the local driver

`Loc.track`: along a real solution between the edges the inclusion reads the backward flow of the global driver, which stays strictly between
the driver and its next turn. `Loc.right_case`: if a force is read at a point `x₀` on the right of the driver, take two points further on the
right. Backward in time the first one stays at a positive distance from the force, and at a positive distance from the second one, so its global
angle stays off the driver. But its local position reaches the local driver, where the inclusion reads the global driver.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N66_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.RadSew
open IGBlueprint.Lib.N23_1Fin (AllGen ForceEq coverStep coverStep_exp coverStep_self continuousOn_coverStep cis_eq_exp gap_mono_right back_integral cot_half_le continuousOn_backcot continuousOn_backre)
open IGBlueprint.Lib.N47_2Fin (norm_exp_I)

theorem cis_turn (x : ℝ) (n : ℤ) : cis (x + 2 * π * n) = cis x := by
  unfold cis
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨n, by push_cast; ring⟩

/-- A quantity which grows backward as long as it is positive does not vanish. -/
theorem boot {a b : ℝ} {D : ℝ → ℝ} (hc : ContinuousOn D (Icc a b)) (h0 : 0 < D b)
    (h : ∀ c ∈ Icc a b, (∀ u ∈ Icc c b, 0 < D u) → D b ≤ D c) : ∀ c ∈ Icc a b, D b ≤ D c := by
  have key : ∀ c ∈ Icc a b, 0 < D c := by
    by_contra! hno
    let S := {c ∈ Icc a b | D c ∈ Iic 0}
    have hSc : IsCompact S := by
      have : S = Icc a b ∩ D ⁻¹' (Iic 0) := rfl
      rw [this]
      exact isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
    have hSn : S.Nonempty := by obtain ⟨c, hc, h⟩ := hno; exact ⟨c, hc, h⟩
    have hm := hSc.sSup_mem hSn
    set m := sSup S
    have hmb : m < b := lt_of_le_of_ne hm.1.2 fun e => by
      have := hm.2; rw [e] at this; exact absurd h0 (not_lt.2 this)
    have hlow : ∀ c ∈ Ioc m b, D b ≤ D c := fun c hc' => h c ⟨hm.1.1.trans hc'.1.le, hc'.2⟩ fun u hu => by
      by_contra hu0
      exact absurd (le_csSup hSc.bddAbove ⟨⟨hm.1.1.trans (hc'.1.le.trans hu.1), hu.2⟩, not_lt.1 hu0⟩) (not_le.2 (hc'.1.trans_le hu.1))
    have hcl : m ∈ closure (Ioc m b) := by rw [closure_Ioc hmb.ne]; exact ⟨le_rfl, hmb.le⟩
    have hcm : ContinuousWithinAt D (Ioc m b) m := (hc m hm.1).mono fun u hu => ⟨hm.1.1.trans hu.1.le, hu.2⟩
    have := closure_minimal (s := D '' Ioc m b) (t := Ici (D b)) (by rintro _ ⟨u, hu, rfl⟩; exact hlow u hu) isClosed_Ici (hcm.mem_closure_image hcl)
    have h1 : D m ≤ 0 := hm.2
    have h2 : D b ≤ D m := this
    linarith
  exact fun c hc' => h c hc' fun u hu => key u ⟨hc'.1.trans hu.1, hu.2⟩

section
variable {W L R : ℝ≥0 → ℝ} {w : Angle} {σ : ℝ≥0 → ℝ≥0} {G : ℝ≥0 → ℂ → ℂ} (hL : Loc W L R w σ G)
include hL

/-- **The inclusion along a real solution reads the backward flow of the global driver.** -/
theorem Loc.track {s T : ℝ≥0} (hsT : s ≤ T) {X : ℝ → ℝ} (hX : RFlow W s T X) (hin : ∀ t : ℝ≥0, s ≤ t → t ≤ T → X t ∈ Ioo (L t) (R t))
    {θ : ℝ} (hθ : cis θ = G T (X T)) (h1 : w (σ T) < θ) (h2 : θ < w (σ T) + 2 * π) :
    (∀ u ∈ Icc (σ s) (σ T), (coverStep w u (σ T) θ).im = 0 ∧ (coverStep w u (σ T) θ).re - w u ∈ Ioo 0 (2 * π)) ∧
      G s (X s) = cis (coverStep w (σ s) (σ T) θ).re := by
  have hA := hL.gen
  have key : ∀ t : ℝ≥0, s ≤ t → t ≤ T → (coverStep w (σ t) (σ T) θ).im = 0 ∧ G t (X t) = cis (coverStep w (σ t) (σ T) θ).re := by
    intro t ht1 ht2
    have e1 := hL.real ht2 (hX.mono ht1 le_rfl)
    have e2 := coverStep_exp hA (u := σ t) (v := σ T) (z := (θ : ℂ)) (by simp)
    rw [← cis_eq_exp, hθ, ← e1] at e2
    have e3 := congrArg norm e2
    rw [norm_exp_I, mem_sphere_zero_iff_norm.1 (hL.circ t _ (hin t ht1 ht2)), Real.exp_eq_one_iff] at e3
    have e4 : (coverStep w (σ t) (σ T) θ).im = 0 := by linarith
    refine ⟨e4, ?_⟩
    rw [← e2, cis_eq_exp]
    congr 2
    exact Complex.ext (by simp) (by simp [e4])
  have hne : ∀ u ∈ Icc (σ s) (σ T), ∀ n : ℤ, (coverStep w u (σ T) θ).re - w u ≠ 2 * π * n := by
    intro u hu n he
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hsT hL.clockC.continuousOn hu
    have hW : W t < X t := by
      have := (hX t ⟨NNReal.coe_le_coe.2 ht.1, NNReal.coe_le_coe.2 ht.2⟩).1
      rwa [Real.toNNReal_coe] at this
    refine hL.no_return (hin t ht.1 ht.2) hW.ne' ?_
    rw [(key t ht.1 ht.2).2, ← cis_turn (w (σ t)) n, ← he]
    congr 1; ring
  have hcont : ContinuousOn (fun u => (coverStep w u (σ T) θ).re - w u) (Icc (σ s) (σ T)) :=
    (Complex.continuous_re.comp_continuousOn ((continuousOn_coverStep hA (σ T) (z := (θ : ℂ)) (by simp)).mono Icc_subset_Iic_self)).sub hA.cont.continuousOn
  have hend : (coverStep w (σ T) (σ T) θ).re - w (σ T) ∈ Ioo 0 (2 * π) := by
    rw [coverStep_self hA _ (by simp), Complex.ofReal_re]; exact ⟨by linarith, by linarith⟩
  refine ⟨fun u hu => ⟨?_, ?_, ?_⟩, (key s le_rfl hsT).2⟩
  · obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hsT hL.clockC.continuousOn hu
    exact (key t ht.1 ht.2).1
  · by_contra! h
    obtain ⟨q, hq, he⟩ := intermediate_value_Icc hu.2 (hcont.mono (Icc_subset_Icc_left hu.1)) ⟨h, hend.1.le⟩
    exact hne q ⟨hu.1.trans hq.1, hq.2⟩ 0 (by simpa using he)
  · by_contra! h
    obtain ⟨q, hq, he⟩ := intermediate_value_Icc' hu.2 (hcont.mono (Icc_subset_Icc_left hu.1)) ⟨hend.2.le, h⟩
    exact hne q ⟨hu.1.trans hq.1, hq.2⟩ 1 (by simpa using he)

/-- **The first point keeps its distance from the force and from the second point.** -/
theorem Loc.apart {v : Angle} (hv : ForceEq w v) {s T : ℝ≥0} (hsT : s ≤ T) {X Y : ℝ → ℝ} (hX : RFlow W s T X) (hY : RFlow W s T Y)
    (hXi : ∀ t : ℝ≥0, s ≤ t → t ≤ T → X t ∈ Ioo (L t) (R t)) (hYi : ∀ t : ℝ≥0, s ≤ t → t ≤ T → Y t ∈ Ioo (L t) (R t))
    {θ η : ℝ} (hθ : cis θ = G T (X T)) (hη : cis η = G T (Y T)) (h1 : w (σ T) + v (σ T) < θ) (h2 : θ < η) (h3 : η < w (σ T) + 2 * π) :
    ∃ f : ℝ, G s (X s) = cis (w (σ s) + f) ∧ θ - w (σ T) - v (σ T) ≤ f ∧ f ≤ 2 * π - (η - θ) := by
  have hA := hL.gen
  have hv0 := (hv.mem (σ T)).1
  obtain ⟨a1, a2⟩ := hL.track hsT hX hXi hθ (by linarith) (by linarith)
  obtain ⟨b1, -⟩ := hL.track hsT hY hYi hη (by linarith) h3
  have hs0 : (0 : ℝ) ≤ σ s := (σ s).2
  have hsT' : (σ s : ℝ) ≤ σ T := NNReal.coe_le_coe.2 (hL.clock.monotone hsT)
  have hmem : ∀ u ∈ Icc (σ s : ℝ) (σ T), u.toNNReal ∈ Icc (σ s) (σ T) := fun u hu =>
    ⟨NNReal.coe_le_coe.1 (by rw [Real.coe_toNNReal _ (hs0.trans hu.1)]; exact hu.1), Real.toNNReal_le_iff_le_coe.2 hu.2⟩
  have cA : ContinuousOn (fun u : ℝ => (coverStep w u.toNNReal (σ T) θ).re) (Icc (σ s : ℝ) (σ T)) := continuousOn_backre hA _ _ le_rfl
  have cB : ContinuousOn (fun u : ℝ => (coverStep w u.toNNReal (σ T) η).re) (Icc (σ s : ℝ) (σ T)) := continuousOn_backre hA _ _ le_rfl
  have e1 : (coverStep w (σ T) (σ T) θ).re = θ := by rw [coverStep_self hA _ (by simp), Complex.ofReal_re]
  have e2 : (coverStep w (σ T) (σ T) η).re = η := by rw [coverStep_self hA _ (by simp), Complex.ofReal_re]
  have k1 := boot (D := fun u : ℝ => (coverStep w u.toNNReal (σ T) θ).re - w u.toNNReal - v u.toNNReal)
    ((cA.sub (cont_real hA.cont).continuousOn).sub (cont_real hv.cont).continuousOn) (by simp only [Real.toNNReal_coe, e1]; linarith)
    (fun c hc hpos => gap_mono_right hA hv (σ T) θ (hs0.trans hc.1) hc.2 le_rfl (fun u hu => (a1 _ (hmem u ⟨hc.1.trans hu.1, hu.2⟩)).1)
      fun u hu => ⟨by have := hpos u hu; linarith, (a1 _ (hmem u ⟨hc.1.trans hu.1, hu.2⟩)).2.2⟩)
    (σ s) ⟨le_rfl, hsT'⟩
  have k2 := boot (D := fun u : ℝ => (coverStep w u.toNNReal (σ T) η).re - (coverStep w u.toNNReal (σ T) θ).re)
    (cB.sub cA) (by simp only [Real.toNNReal_coe, e1, e2]; linarith)
    (fun c hc hpos => by
      have hs' : ∀ u ∈ Icc c (σ T : ℝ), u.toNNReal ∈ Icc (σ s) (σ T) := fun u hu => hmem u ⟨hc.1.trans hu.1, hu.2⟩
      have i1 := back_integral hA (σ T) θ (hs0.trans hc.1) hc.2 le_rfl (fun u hu => (a1 _ (hs' u hu)).1) fun u hu => (a1 _ (hs' u hu)).2
      have i2 := back_integral hA (σ T) η (hs0.trans hc.1) hc.2 le_rfl (fun u hu => (b1 _ (hs' u hu)).1) fun u hu => (b1 _ (hs' u hu)).2
      have i3 := intervalIntegral.integral_mono_on (μ := volume) hc.2
        ((continuousOn_backcot hA (σ T) η le_rfl fun u hu => (b1 _ (hs' u hu)).2).intervalIntegrable_of_Icc hc.2)
        ((continuousOn_backcot hA (σ T) θ le_rfl fun u hu => (a1 _ (hs' u hu)).2).intervalIntegrable_of_Icc hc.2)
        fun u hu => cot_half_le (a1 _ (hs' u hu)).2 (b1 _ (hs' u hu)).2 (by have := hpos u hu; linarith)
      rw [i1, i2] at i3
      linarith) (σ s) ⟨le_rfl, hsT'⟩
  simp only [Real.toNNReal_coe, e1, e2] at k1 k2
  refine ⟨(coverStep w (σ s) (σ T) θ).re - w (σ s), by rw [a2]; congr 1; ring, ?_, ?_⟩
  · linarith [(hv.mem (σ s)).1]
  · linarith [(b1 (σ s) ⟨le_rfl, hL.clock.monotone hsT⟩).2.2]

end

/-- An angle which stays off the full turns gives a point at a positive distance from `1`. -/
theorem cis_far {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ∃ m > (0 : ℝ), ∀ q f : ℝ, a ≤ f → f ≤ 2 * π - b → m ≤ ‖cis (q + f) - cis q‖ := by
  let κ := min (min a b / 2) (π / 2)
  have hκ : 0 < κ := lt_min (half_pos (lt_min ha hb)) (half_pos Real.pi_pos)
  have h1 : κ ≤ a / 2 := (min_le_left _ _).trans (by linarith [min_le_left a b])
  have h2 : κ ≤ b / 2 := (min_le_left _ _).trans (by linarith [min_le_right a b])
  have h3 : κ ≤ π / 2 := min_le_right _ _
  have hpi := Real.pi_pos
  refine ⟨2 * Real.sin κ, by have := Real.sin_pos_of_pos_of_lt_pi hκ (by linarith); linarith, fun q f hf1 hf2 => ?_⟩
  have e : cis (q + f) - cis q = cis q * (Complex.exp (Complex.I * f) - 1) := by
    unfold cis; rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
  have hn : ‖cis q‖ = 1 := Complex.norm_exp_ofReal_mul_I q
  rw [e, norm_mul, hn, one_mul, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  have : Real.sin κ ≤ Real.sin (f / 2) := by
    rcases le_total (f / 2) (π / 2) with h | h
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h (by linarith)
    · rw [← Real.sin_pi_sub (f / 2)]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  linarith

end IGBlueprint.Lib.N66_2Fin
