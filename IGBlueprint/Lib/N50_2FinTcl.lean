import IGBlueprint.Lib.N50_2FinPhi
import IGBlueprint.Lib.N50_2FinLft
import IGBlueprint.Lib.N57_2FinCov

/-!
# Node 50.2: the lifted path is the image of the strip path

`liftF_clock`: the clock of the lifted radial path is strictly increasing. `late_deck`: if the strip path `S` after the level `s₀` has the same
projection as the chart `M` of the lifted tip, then the lifted path is the image of `S` by one map `lamMap h j`. `late_pm`: hence the lifted
curve runs along `gs (lamMap h j) S` on `[σ s₀, 1]`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N57_2Fin IGBlueprint.Lib.N60_2Fin
open IGBlueprint.Lib.N47_2Fin (Whole pathF)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N62_7Fin (Clocked exists_clocked)
open IGBlueprint.Lib.N29_5Fin (lt pk)
open IGBlueprint.Lib.N48_4Fin (stp stp_mid stp_one stp_sig lt_sig sig_mem sig_lt)

variable {r : Radial}

theorem liftF_clock (h : Whole r) (hA : AllGen r.W) (u : ℂ) (h0 : r.W 0 = 2 * u.arg) :
    ∃ χ, Clocked (liftF r) χ ∧ StrictMonoOn χ (Icc 0 1) := by
  obtain ⟨φ, hφ⟩ := exists_clocked (liftF_cont h hA)
  refine ⟨φ, hφ, hφ.strict fun a b ha hab hb => ?_⟩
  have h1a : 0 < 1 - a := by linarith
  set m := (a + b) / 2
  have hm : a < m ∧ m < b := ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
  have h1m : 0 < 1 - m := by linarith
  have hlt : a / (1 - a) < m / (1 - m) := by rw [div_lt_div_iff₀ h1a h1m]; nlinarith [hm.1]
  have hnn : (a / (1 - a)).toNNReal < (m / (1 - m)).toNNReal :=
    (Real.toNNReal_lt_toNNReal_iff_of_nonneg (div_nonneg ha h1a.le)).2 hlt
  obtain ⟨x, hx, hne⟩ := h.moves hnn
  have hx1 : a / (1 - a) ≤ x := Real.toNNReal_le_iff_le_coe.1 hx.1
  have hx2 : (x:ℝ) ≤ m / (1 - m) := by
    have := NNReal.coe_le_coe.2 hx.2
    rwa [Real.coe_toNNReal _ (div_nonneg (by linarith [hm.1]) h1m.le)] at this
  have hx0 : (0:ℝ) < 1 + x := by positivity
  have e1 : (x:ℝ) / (1 + x) / (1 - x / (1 + x)) = x := by field_simp; ring
  have e2 : (x:ℝ) / (1 + x) < 1 := (div_lt_one hx0).2 (by linarith)
  refine ⟨x / (1 + x), ⟨?_, ?_⟩, fun e => ?_⟩
  · rw [le_div_iff₀ hx0]; rw [div_le_iff₀ h1a] at hx1; nlinarith
  · refine le_trans ?_ hm.2.le
    rw [div_le_iff₀ hx0]; rw [le_div_iff₀ h1m] at hx2; nlinarith
  · have h2 : pathF r (x / (1 + x)) = pathF r a := by rw [← liftF_cover hA u h0, e, liftF_cover hA u h0]
    unfold pathF at h2
    rw [ite_eq_left e2, ite_eq_left (by linarith), e1, Real.toNNReal_coe] at h2
    exact hne (OnePoint.coe_injective h2)

variable {M Λ : ℂ → ℂ} {S : ℝ → ℂ} {s₀ : ℝ}

/-- **The lifts agree up to one deck translation.** -/
theorem late_deck (hA : AllGen r.W) (h : Lam M Λ) (hS : Continuous S) (he : ∀ t : ℝ≥0, Complex.exp (S (s₀ + t)) = M (Complex.exp (Complex.I * lc r t))) :
    ∃ j : ℤ, ∀ t : ℝ≥0, lamMap h j (pt (pk (S (s₀ + t)))) = wp (lc r t) := by
  have hL : ∀ t : ℝ≥0, Complex.I * lc r t ∈ Lh := fun t => by
    show (Complex.I * lc r t).re ≤ 0
    have := lc_im hA t
    simpa using this
  have hz := h.ex _ (hL 0)
  rw [← he 0] at hz
  obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 hz
  refine ⟨j, fun t => ?_⟩
  have hc1 : Continuous fun x : ℝ => S (s₀ + x.toNNReal) := hS.comp (by fun_prop)
  have hc2 : Continuous fun x : ℝ => Λ (Complex.I * lc r x.toNNReal) := by
    refine h.cont.comp_continuous (continuous_const.mul ((lc_cont hA).comp continuous_real_toNNReal)) fun x => hL _
  have h1 := N49_3Fin.lift_const (s := t) (t := t) t.2 hc1.continuousOn hc2.continuousOn (fun x _ => by
    rw [h.ex _ (hL _)]; exact he _) ⟨t.2, le_rfl⟩
  rw [Real.toNNReal_coe, Real.toNNReal_zero, hj] at h1
  have h2 : S (s₀ + t) + j * (2 * π * Complex.I) = Λ (Complex.I * lc r t) := by linear_combination -h1
  rw [lamMap_pk, h2, h.ri_eq (hL t), wp_up]

/-- The time change. -/
def tmc (s₀ ρ : ℝ) : ℝ := if ρ < 1 then (lt ρ - s₀) / (1 + (lt ρ - s₀)) else 1

theorem frac_lt {x y : ℝ} (hx : 0 ≤ x) (h : x < y) : x / (1 + x) < y / (1 + y) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

theorem lt_ge {ρ : ℝ} (h : ρ ∈ Ico (Real.sigmoid s₀) 1) : ρ ∈ Ioo (0:ℝ) 1 ∧ 0 ≤ lt ρ - s₀ := by
  have h1 : ρ ∈ Ioo (0:ℝ) 1 := ⟨(sig_mem s₀).1.trans_le h.1, h.2⟩
  refine ⟨h1, sub_nonneg.2 (Real.sigmoid_strictMono.le_iff_le.1 ?_)⟩
  rw [sig_lt h1]; exact h.1

theorem tmc_mono : StrictMonoOn (tmc s₀) (Icc (Real.sigmoid s₀) 1) := by
  intro x hx y hy hxy
  have hx1 : x < 1 := hxy.trans_le hy.2
  obtain ⟨h1, h2⟩ := lt_ge ⟨hx.1, hx1⟩
  unfold tmc
  rw [ite_eq_left hx1]
  split_ifs with h
  · obtain ⟨h3, h4⟩ := lt_ge ⟨hy.1, h⟩
    refine frac_lt h2 (sub_lt_sub_right (Real.sigmoid_strictMono.lt_iff_lt.1 ?_) _)
    rwa [sig_lt h1, sig_lt h3]
  · rw [div_lt_one (by linarith)]; linarith

theorem tmc_maps : MapsTo (tmc s₀) (Icc (Real.sigmoid s₀) 1) (Icc 0 1) := by
  intro x hx
  unfold tmc
  split_ifs with h
  · obtain ⟨h1, h2⟩ := lt_ge ⟨hx.1, h⟩
    exact ⟨div_nonneg h2 (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
  · exact ⟨zero_le_one, le_rfl⟩

theorem tmc_sig (t : ℝ≥0) : tmc s₀ (Real.sigmoid (s₀ + t)) = t / (1 + t) := by
  unfold tmc; rw [ite_eq_left (sig_mem _).2, lt_sig, add_sub_cancel_left]

theorem tmc_surj : SurjOn (tmc s₀) (Icc (Real.sigmoid s₀) 1) (Icc 0 1) := by
  intro y hy
  rcases hy.2.lt_or_eq with h | rfl
  · have h1 : 0 < 1 - y := by linarith
    have h2 : 0 ≤ y / (1 - y) := div_nonneg hy.1 h1.le
    refine ⟨Real.sigmoid (s₀ + (⟨_, h2⟩ : ℝ≥0)), ⟨Real.sigmoid_strictMono.monotone (by simpa using h2), (sig_mem _).2.le⟩, ?_⟩
    refine (tmc_sig (s₀ := s₀) ⟨_, h2⟩).trans ?_
    show y / (1 - y) / (1 + y / (1 - y)) = y
    field_simp; ring
  · exact ⟨1, ⟨(sig_mem _).2.le, le_rfl⟩, ite_eq_right (lt_irrefl _)⟩

/-- **The lifted curve runs along the image of the strip path.** -/
theorem late_pm (hW : Whole r) (hA : AllGen r.W) (u : ℂ) (h0 : r.W 0 = 2 * u.arg) (h : Lam M Λ) {j : ℤ}
    (hj : ∀ t : ℝ≥0, lamMap h j (pt (pk (S (s₀ + t)))) = wp (lc r t)) :
    ∃ χ, Pm (liftC r) (gs (lamMap h j) S) (Real.sigmoid s₀) 1 χ ∧
      ∃ χ₀, Clocked (liftF r) χ₀ ∧ StrictMonoOn χ₀ (Icc 0 1) ∧ ∀ t : ℝ≥0, χ (Real.sigmoid (s₀ + t)) = χ₀ (t / (1 + t)) := by
  obtain ⟨χ, X, hX⟩ := liftF_clock hW hA u h0
  refine ⟨χ ∘ tmc s₀, ⟨(sig_mem _).2, fun x hx y hy hxy => hX (tmc_maps hx) (tmc_maps hy) (tmc_mono hx hy hxy),
    fun x hx => X.maps (tmc_maps hx), fun y hy => ?_, fun x hx => ?_⟩, χ, X, hX, fun t => congrArg χ (tmc_sig t)⟩
  · obtain ⟨v, hv, rfl⟩ := X.surj hy
    obtain ⟨x, hx, rfl⟩ := tmc_surj (s₀ := s₀) hv
    exact ⟨x, hx, rfl⟩
  · refine (X.run _ (tmc_maps hx)).trans ?_
    unfold gs tmc
    split_ifs with h1
    · obtain ⟨h2, h3⟩ := lt_ge ⟨hx.1, h1⟩
      have h4 := hj ⟨_, h3⟩
      rw [stp_mid S h2]
      have e : s₀ + ((⟨lt x - s₀, h3⟩ : ℝ≥0) : ℝ) = lt x := by show s₀ + (lt x - s₀) = _; ring
      have h4 := (congrArg (fun y => lamMap h j (pt (pk (S y)))) e).symm.trans h4
      refine Eq.trans ?_ h4.symm
      have h5 : 0 < 1 + (lt x - s₀) := by linarith
      unfold liftF
      rw [ite_eq_left ((div_lt_one h5).2 (by linarith))]
      congr 2
      refine NNReal.eq ?_
      have e2 : (lt x - s₀) / (1 + (lt x - s₀)) / (1 - (lt x - s₀) / (1 + (lt x - s₀))) = lt x - s₀ := by field_simp; ring
      rw [e2, Real.coe_toNNReal _ h3]; rfl
    · rw [le_antisymm hx.2 (not_lt.1 h1), stp_one, liftF_one, lamMap_end]

end IGBlueprint.Lib.N50_2Fin
