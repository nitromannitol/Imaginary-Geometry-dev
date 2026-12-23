import IGBlueprint.Lib.N78_2Host

/-! The first part of the chamber data of 78.2 for a receiver given by a boundary angle.

The receiver is the set of points `M + y i` of the far edge whose boundary angle `e y`
lies in an interval. The angle is strictly increasing and is read from a function with
period `2 π i`, so it is unbounded and the receiver stays away from the pole. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N78_2Chamber1

open MeasureTheory Set Filter Metric Complex IGBlueprint.Lib.N78_2Host
open scoped Topology Real

/-- A strictly increasing boundary angle of a function with period `2 π i` is unbounded. -/
theorem edge_unbounded {m : ℝ} (hm : 0 < m) (Φ : ℂ → ℂ)
    (hper : ∀ w, Φ (w + (2 * π : ℝ) * I) = Φ w) (e : ℝ → ℝ) (hmono : StrictMono e)
    (hlim : ∀ y : ℝ, Tendsto Φ (𝓝[{w : ℂ | w.re ∈ Ioo 0 m}] ((m : ℂ) + y * I))
      (𝓝 (Complex.exp ((e y : ℂ) * I)))) :
    (∀ B : ℝ, ∃ y, B < e y) ∧ ∀ B : ℝ, ∃ y, e y < B := by
  have hne : ∀ y : ℝ, (𝓝[{w : ℂ | w.re ∈ Ioo 0 m}] ((m : ℂ) + y * I)).NeBot := by
    intro y
    refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun ε hε => ?_)
    have h1 : 0 < min ε m / 2 := half_pos (lt_min hε hm)
    have h2 : min ε m / 2 < ε := by linarith [min_le_left ε m]
    have h3 : min ε m / 2 < m := by linarith [min_le_right ε m]
    refine ⟨((m - min ε m / 2 : ℝ) : ℂ) + y * I, ?_, ?_⟩
    · have hre : (((m - min ε m / 2 : ℝ) : ℂ) + y * I).re = m - min ε m / 2 := by
        simp
      show _ ∈ Ioo 0 m
      rw [hre]
      exact ⟨by linarith, by linarith⟩
    · rw [dist_eq_norm,
        show (m : ℂ) + y * I - (((m - min ε m / 2 : ℝ) : ℂ) + y * I)
          = ((min ε m / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg h1.le]
      exact h2
  have hstep : ∀ y : ℝ, e y + 2 * π ≤ e (y + 2 * π) := by
    intro y
    have hshift : Tendsto (fun w : ℂ => w + (2 * π : ℝ) * I)
        (𝓝[{w : ℂ | w.re ∈ Ioo 0 m}] ((m : ℂ) + y * I))
        (𝓝[{w : ℂ | w.re ∈ Ioo 0 m}] ((m : ℂ) + (y + 2 * π : ℝ) * I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h : (m : ℂ) + (y + 2 * π : ℝ) * I = (m : ℂ) + y * I + (2 * π : ℝ) * I := by
          push_cast
          ring
        rw [h]
        exact ((continuous_id.add continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw
        have hre : (w + (2 * π : ℝ) * I).re = w.re := by simp
        show _ ∈ Ioo 0 m
        rw [hre]
        exact hw
    have h1 := (hlim (y + 2 * π)).comp hshift
    have h2 : Φ ∘ (fun w : ℂ => w + (2 * π : ℝ) * I) = Φ := funext hper
    rw [h2] at h1
    haveI := hne y
    have h3 := tendsto_nhds_unique h1 (hlim y)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
    have h4 : e (y + 2 * π) = e y + n * (2 * π) := by
      have h5 := congrArg Complex.im hn
      simpa using h5
    have hlt : e y < e (y + 2 * π) := hmono (by linarith [Real.pi_pos])
    have h6 : (0 : ℝ) < n := by
      by_contra h
      have : (n : ℝ) * (2 * π) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (by positivity)
      linarith
    have h7 : (1 : ℝ) ≤ n := by exact_mod_cast (show (0 : ℤ) < n by exact_mod_cast h6)
    have h8 := mul_le_mul_of_nonneg_right h7 (show (0 : ℝ) ≤ 2 * π by positivity)
    linarith
  have hup : ∀ k : ℕ, e 0 + k * (2 * π) ≤ e (k * (2 * π)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h := hstep (k * (2 * π))
      have e1 : ((k + 1 : ℕ) : ℝ) * (2 * π) = k * (2 * π) + 2 * π := by
        push_cast
        ring
      rw [e1]
      linarith
  have hdown : ∀ k : ℕ, e (-(k * (2 * π))) ≤ e 0 - k * (2 * π) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h := hstep (-(((k + 1 : ℕ) : ℝ) * (2 * π)))
      have e1 : -(((k + 1 : ℕ) : ℝ) * (2 * π)) + 2 * π = -(k * (2 * π)) := by
        push_cast
        ring
      rw [e1] at h
      have e2 : ((k + 1 : ℕ) : ℝ) * (2 * π) = k * (2 * π) + 2 * π := by
        push_cast
        ring
      linarith
  have h2π : (0 : ℝ) < 2 * π := by positivity
  refine ⟨fun B => ?_, fun B => ?_⟩
  · obtain ⟨k, hk⟩ := exists_nat_gt ((B - e 0) / (2 * π))
    rw [div_lt_iff₀ h2π] at hk
    exact ⟨k * (2 * π), lt_of_lt_of_le (by linarith) (hup k)⟩
  · obtain ⟨k, hk⟩ := exists_nat_gt ((e 0 - B) / (2 * π))
    rw [div_lt_iff₀ h2π] at hk
    exact ⟨-(k * (2 * π)), lt_of_le_of_lt (hdown k) (by linarith)⟩

/-- The points of the far edge whose boundary angle lies in `(c + a, c + b)`. -/
def angleSet (M : ℝ) (e : ℝ → ℝ) (c a b : ℝ) : Set Sph :=
  (fun y : ℝ => pt ((M : ℂ) + y * I)) '' {y | e y - c ∈ Ioo a b}

theorem angleSet_relOpen (M : ℝ) {e : ℝ → ℝ} (he : Continuous e) (c a b : ℝ) :
    ∃ O : Set Sph, IsOpen O ∧ angleSet M e c a b = O ∩ line M := by
  refine ⟨pt '' (Complex.im ⁻¹' {y | e y - c ∈ Ioo a b}),
    OnePoint.isOpenEmbedding_coe.isOpenMap _
      ((isOpen_Ioo.preimage (he.sub continuous_const)).preimage Complex.continuous_im), ?_⟩
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    have h1 : ((M : ℂ) + y * I).im = y := by simp
    have h2 : ((M : ℂ) + y * I).re = M := by simp
    refine ⟨⟨_, ?_, rfl⟩, ⟨_, h2, rfl⟩⟩
    show e ((M : ℂ) + y * I).im - c ∈ Ioo a b
    rw [h1]
    exact hy
  · rintro ⟨⟨w, hw, rfl⟩, ⟨w', hw', h⟩⟩
    have hww : w' = w := OnePoint.coe_injective h
    subst hww
    refine ⟨w'.im, hw, ?_⟩
    have h1 : (M : ℂ) + w'.im * I = w' := by
      have h2 : w'.re = M := hw'
      rw [← h2]
      exact Complex.re_add_im w'
    simp only [h1]

theorem pole_notMem_closure_angleSet (M : ℝ) {e : ℝ → ℝ} (hmono : StrictMono e)
    (hup : ∀ B : ℝ, ∃ y, B < e y) (hdown : ∀ B : ℝ, ∃ y, e y < B) (c a b : ℝ) :
    pole ∉ closure (angleSet M e c a b) := by
  obtain ⟨y1, hy1⟩ := hdown (c + a)
  obtain ⟨y2, hy2⟩ := hup (c + b)
  have hK : IsCompact ((fun y : ℝ => pt ((M : ℂ) + y * I)) '' Icc y1 y2) :=
    isCompact_Icc.image (OnePoint.continuous_coe.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
  have hsub : angleSet M e c a b ⊆ (fun y : ℝ => pt ((M : ℂ) + y * I)) '' Icc y1 y2 := by
    refine image_mono fun y hy => ?_
    have h1 := hy.1
    have h2 := hy.2
    exact ⟨(hmono.lt_iff_lt.1 (by linarith)).le, (hmono.lt_iff_lt.1 (by linarith)).le⟩
  intro h
  obtain ⟨y, _, hy⟩ := closure_minimal hsub hK.isClosed h
  exact OnePoint.coe_ne_infty _ hy

/-- The two receiver sums that a matched constant gives are above the critical value. -/
theorem matched_sums {q c : ℝ} (hq : q ∈ Ioo (0 : ℝ) 4)
    (hc : c = π * chi q / 2 - lam q ∨ c = lam q - 3 * π * chi q / 2) :
    crit q < (c - π * chi q / 2) / lam q - 1 ∧ crit q < -(c + 3 * π * chi q / 2) / lam q - 1 := by
  have hq0 : 0 < q := hq.1
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hq0
  have hs2 : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq0.le
  have hlam : lam q = π / Real.sqrt q := by
    unfold lam InteractingSLE.sleLambda
    rfl
  have hchi : chi q = 2 / Real.sqrt q - Real.sqrt q / 2 := by
    unfold chi QuantumZipper.chiC
    rfl
  have hl0 : lam q ≠ 0 := by
    rw [hlam]
    exact div_ne_zero Real.pi_ne_zero hs.ne'
  have key : π * chi q = (2 - q / 2) * lam q := by
    rw [hlam, hchi]
    field_simp
    linear_combination (-(1 : ℝ)) * hs2
  unfold crit
  have h3 : 3 * π * chi q = 3 * ((2 - q / 2) * lam q) := by
    rw [← key]
    ring
  rcases hc with rfl | rfl
  · have e1 : (π * chi q / 2 - lam q - π * chi q / 2) / lam q = -1 := by
      field_simp
      ring
    have e2 : -(π * chi q / 2 - lam q + 3 * π * chi q / 2) / lam q = q - 3 := by
      rw [h3, key]
      field_simp
      ring
    rw [e1, e2]
    exact ⟨by linarith [hq.2], by linarith [hq.1]⟩
  · have e1 : (lam q - 3 * π * chi q / 2 - π * chi q / 2) / lam q = q - 3 := by
      rw [h3, key]
      field_simp
      ring
    have e2 : -(lam q - 3 * π * chi q / 2 + 3 * π * chi q / 2) / lam q = -1 := by
      field_simp
      ring
    rw [e1, e2]
    exact ⟨by linarith [hq.1], by linarith [hq.2]⟩

/-- A ready word with the sums `β` on the flanks on the base and `ρ` on the flanks on the
receiver. -/
theorem exists_chamberWord {M : ℝ} (hM : 0 < M) {e : ℝ → ℝ} (hmono : StrictMono e)
    (hup : ∀ B : ℝ, ∃ y, B < e y) (hdown : ∀ B : ℝ, ∃ y, e y < B) (c a b : ℝ)
    (Z : Ribbon) (hZ : Z.valid) (hentry : Z.entry ∈ line 0)
    (hm : trueLanding (line M) (angleSet M e c a b) Z.model)
    (β ρ : Side → ℝ) (hβ : ∀ s, -2 < β s) :
    ∃ w : Word, w.ready ∧ ∀ s r, 0 ≤ r →
      (Z.chart (realPt (s.sign*r)) ∈ line 0 → w.cum s r = β s) ∧
      (Z.chart (realPt (s.sign*r)) ∈ angleSet M e c a b → w.cum s r = ρ s) := by
  obtain ⟨⟨⟨⟨_, _, _, _, _⟩, hcont⟩, hc0, hc1⟩, _, _, _, _, _, hfin, _⟩ := hZ
  have hsub : angleSet M e c a b ⊆ line M := by
    rintro z ⟨y, _, rfl⟩
    exact ⟨_, by simp, rfl⟩
  refine exists_chartWord hM hsub (pole_notMem_closure_angleSet M hmono hup hdown c a b) hcont
    ?_ ?_ β ρ hβ
  · rw [hc0]
    exact hentry
  · rw [hc1, ← hfin]
    exact hm.1

/-- The first part of the chamber data: finiteness of the stopped law and the data of the
one-step map. -/
theorem chamber_first {M : ℝ} (hM : 0 < M) {e : ℝ → ℝ} (he : Continuous e) (hmono : StrictMono e)
    (hup : ∀ B : ℝ, ∃ y, B < e y) (hdown : ∀ B : ℝ, ∃ y, e y < B) (c a b : ℝ)
    {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 4) (Z : Ribbon) (hZ : Z.valid) (houter : Z.outer ⊆ N78_2Host.band M)
    (hentry : Z.entry ∈ line 0) (hflank : Z.endFlanks ⊆ line 0 ∪ angleSet M e c a b)
    (hsector : ∃ ε > 0, ∀ᶠ t in 𝓝[<] (1:ℝ),
      connectedComponentIn (sBall Z.exit ε \ (line 0 ∪ line M)) (Z.model.run t) ⊆ Z.inner)
    (hfull : ∀ u ∈ closure half \ half, Z.chart u ∈ Z.endFlanks → ∃ δ > 0, ∀ᶠ x in 𝓝[half] u,
      connectedComponentIn (sBall (Z.chart u) δ \ (line 0 ∪ line M)) (Z.chart x) ⊆ Z.outer)
    (hm : trueLanding (line M) (angleSet M e c a b) Z.model)
    (β ρ : Side → ℝ) (hβ : ∀ s, -2 < β s) (hρ : ∀ s, crit q < ρ s)
    (w : Word) (hr : w.ready) (hw : ∀ s r, 0 ≤ r →
      (Z.chart (realPt (s.sign*r)) ∈ line 0 → w.cum s r = β s) ∧
      (Z.chart (realPt (s.sign*r)) ∈ angleSet M e c a b → w.cum s r = ρ s)) :
    IsFiniteMeasure (Z.stopped (closure (line M)) (angleSet M e c a b) Z.chart q w) ∧
    ∃ (G : Region) (f : SphereMap) (v : Word),
      Z.sitsIn f G ∧ v.ready ∧ Disjoint (closure (line M)) G ∧
      (∃ O, IsOpen O ∧ angleSet M e c a b = O ∩ closure (line M) ∩ frontier G) ∧
      trueLanding (closure (line M)) (angleSet M e c a b) Z.model ∧
      (∀ᶠ r : ℝ in atTop, ∀ s : Side,
        Z.chart (realPt (s.sign*r)) ∈ closure (line M) ∨ -2 < w.cum s r) ∧
      (∀ (s : Side) (r t : ℝ), 0 ≤ r → 0 ≤ t → Z.chart (realPt (s.sign*r)) ∈ Z.endFlanks →
        Z.access f (realPt (s.sign*r)) (realPt (s.sign*t)) →
          crit q < w.cum s r ∧ w.cum s r = v.cum s t) := by
  refine ⟨finite_stopped Z _ _ _ hq.1 hr, ?_⟩
  refine exists_host hM (angleSet_relOpen M he c a b)
    (pole_notMem_closure_angleSet M hmono hup hdown c a b) Z hZ houter hentry hflank hsector hfull
    hm β ρ hβ w hw (crit q) (fun s => ?_) hρ
  have h1 : crit q < -2 := by
    unfold crit
    linarith [hq.2]
  exact h1.trans (hβ s)

end IGBlueprint.Lib.N78_2Chamber1
