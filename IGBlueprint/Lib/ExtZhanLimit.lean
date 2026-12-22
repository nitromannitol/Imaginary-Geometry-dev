import IGBlueprint.Lib.ExtZhanMain

/-! # The limit of the tilted expectations, and the inversion symmetry of the limit law -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (drive)
open QuantumZipper.RS (CPath canonBM)
open scoped NNReal

namespace IGBlueprint.Lib.ExtZhan

variable {κ l : ℝ} {μ : Measure CPath} {ι : Type} [Fintype ι] [DecidableEq ι] {r : CPath → CPath}
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ} {a b c : ι}

theorem TFrame.lim_Q (tf : TFrame κ P 𝓕 B) (hκ : 0 < κ) (hκ4 : κ < 4) (hl : lc κ ≤ l)
    (hr : LimR κ l μ r) {K : ℝ} (hK : 0 ≤ K) {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 l))
    (hp : ∀ n, Par κ K (u n)) {m : ι → ι → ℝ}
    (hm : ∀ i j, 0 ≤ m i j) (hmid : Mid a b m) {z : ι → ℝ} (hz : ∀ i, 0 < z i) (hca : c ≠ a) (hcb : c ≠ b)
    (hmax : ∀ i, i ≠ a → i ≠ b → i = c ∨ z i < z c)
    {y : ℕ → ι → ℝ} (hy : ∀ n, y n ∈ Cfg a b) (hyz : ∀ n i, i ≠ a → i ≠ b → y n i = z i)
    (hya : Tendsto (fun n => y n a) atTop (𝓝 0)) (hyb : Tendsto (fun n => y n b) atTop atTop) :
    Tendsto (fun n => ∫ ω, Real.exp (-Lam (drive κ B ω) m (y n)) ∂Qm κ (u n) P B a b (y n)) atTop
      (𝓝 (∫ c, Ai (WP κ l (r c)) m z ∂μ)) := by
  have hμP : IsProbabilityMeasure μ := hr.bm.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  obtain ⟨s, hs, hs1, hsκ⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ κ * s ≤ 4 - κ := by
    refine ⟨min 1 ((4 - κ) / κ), lt_min one_pos (div_pos (by linarith) hκ), min_le_left _ _, ?_⟩
    calc κ * min 1 ((4 - κ) / κ) ≤ κ * ((4 - κ) / κ) := by gcongr; exact min_le_right _ _
      _ = 4 - κ := by field_simp
  have hw := wt_nonneg m
  set C := K ^ 2 * (2 + 8 * wt m / (s * κ)) with hC
  have hC0 : 0 ≤ C := by positivity
  rw [Metric.tendsto_atTop]
  intro ε0 hε0
  set ε := ε0 / (2 * (3 + 3 * C)) with hε
  have hε1 : 0 < ε := by positivity
  -- the level
  obtain ⟨R, hR1, hR⟩ : ∃ R : ℝ, 1 < R ∧ (z c / (R - 1)) ^ s ≤ ε := by
    have h1 : Tendsto (fun R : ℝ => (z c / (R - 1)) ^ s) atTop (𝓝 0) := by
      have h2 : Tendsto (fun R : ℝ => z c / (R - 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ (-1) tendsto_id)
      simpa [Real.zero_rpow hs.ne'] using h2.rpow_const (Or.inr hs.le)
    obtain ⟨R, h3, h4⟩ := ((h1.eventually_lt_const hε1).and (eventually_gt_atTop 1)).exists
    exact ⟨R, h4, h3.le⟩
  -- the time
  obtain ⟨T0, -, hT0⟩ := gap_escape hκ hl hr.bm R hε1
  obtain ⟨N, hN1, hN2⟩ := (((Metric.tendsto_nhds.1 (hr.tendsto_int hκ hl hm hz)) ε hε1).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop T0)).exists
  have hesc := hT0 N hN2
  set T : ℝ≥0 := (N : ℝ≥0) with hTd
  have hTN : (T : ℝ) = N := by simp [hTd]
  -- the box
  obtain ⟨S', hS'0, E, hE, hEε, hbox'⟩ := box (μ := μ) (T := (T : ℝ)) T.coe_nonneg
    (Y := fun t p => |WP κ l (r p) t| + UP κ l (r p) t + ∑ i, 1 / X (WP κ l (r p)) (z i) t)
    (fun t ht => ((((measurable_WP hκ hl t).comp hr.meas).abs.add ((measurable_UP hκ hl t).comp hr.meas)).add
      (Finset.measurable_fun_sum _ fun i _ => measurable_const.div (hr.measurable_X hκ hl (hz i) ht.1))))
    (fun p => by
      have hg := hr.good p
      refine (((continuous_abs.comp hg.contW).add hg.contU).continuousOn.add
        (continuousOn_finsetSum _ fun i _ => ?_))
      have := (hg.alive.contOn_div (hz i) 1 1).mono (Icc_subset_Ici_self : Icc (0 : ℝ) T ⊆ Ici 0)
      simpa using this) hε1
  set S := S' + 1 with hSd
  have hS : 0 < S := by linarith
  have hbox : ∀ p ∈ E, ∀ t ∈ Icc (0 : ℝ) T, |WP κ l (r p) t| ≤ S ∧ UP κ l (r p) t ≤ S ∧
      ∀ i, i ≠ a → i ≠ b → 1 / X (WP κ l (r p)) (z i) t ≤ S := fun p hp t ht => by
    have hg := hr.good p
    have h1 := hbox' p hp t ht
    have h2 := abs_nonneg (WP κ l (r p) t)
    have h3 := hg.nonneg ht.1
    have h4 : ∀ i ∈ Finset.univ, 0 ≤ 1 / X (WP κ l (r p)) (z i) t := fun i _ =>
      (one_div_pos.2 (hg.alive.X_pos (hz i) ht.1)).le
    have h5 := Finset.sum_nonneg h4
    refine ⟨by linarith, by linarith, fun i _ _ => ?_⟩
    have h6 := Finset.single_le_sum h4 (Finset.mem_univ i)
    linarith
  -- the error
  let A : ℕ → ℝ := fun n => y n a + κ * |u n - l| * S + 2 * cE' κ K * T / y n b
  have hA : Tendsto A atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => |u n - l|) atTop (𝓝 0) := by
      simpa using (hu.sub_const l).abs
    have h2 : Tendsto (fun n => 2 * cE' κ K * T / y n b) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hyb
    simpa using (hya.add ((h1.const_mul κ).mul_const S)).add h2
  have small : ∀ q e : ℝ, 0 < e → ∀ᶠ n in atTop, q * A n < e := fun q e he => by
    have := hA.const_mul q
    rw [mul_zero] at this
    exact this.eventually_lt_const he
  have hZ : 0 < cZ κ K := by have := cM_ge (κ := κ) hK; unfold cZ; positivity
  have ev : ∀ᶠ n in atTop, 1 * A n < 1 ∧ 2 * (S + 2 + 8 / κ) < y n b ∧ 2 * (S + 1) < cZ κ K * y n b ∧
      (4 * (2 + 8 / κ) * S) * A n < 1 ∧ (2 * (2 + 8 / κ)) * A n < 1 ∧
      ((T : ℝ) * (wt m * (48 * S ^ 3 * (2 + 8 / κ)))) * A n < ε :=
    (small _ _ one_pos).and ((hyb.eventually_gt_atTop _).and (((hyb.const_mul_atTop hZ).eventually_gt_atTop _).and
      ((small _ _ one_pos).and ((small _ _ one_pos).and (small _ _ hε1)))))
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 ev
  refine ⟨n0, fun n hn => ?_⟩
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hn0 n hn
  obtain ⟨s1, s2⟩ := tf.step (c := c) hκ hκ4 hl hr hK (hp n) hm hmid hz hca hcb (hy n) (hyz n) (T := T) hS hE hbox
    (A := A n) (ε := ε) (R := R) (s := s) le_rfl (by linarith) g2 g3 (by linarith) (by linarith) (by linarith)
    hR1 hs.le
  have hmax' : ∀ i, i ≠ a → i ≠ b → i = c ∨ y n i < y n c := fun i h1 h2 => by
    rw [hyz n i h1 h2, hyz n c hca hcb]; exact hmax i h1 h2
  obtain ⟨t1, t2⟩ := tf.tail_Q hκ hκ4 (hp n) hK hs hs1 hsκ (hy n) hca hcb hm hmid hmax' T
  rw [← hC] at t1
  rw [hTN] at s2
  have h1 := abs_le.1 s1
  rw [Real.dist_eq] at hN1 ⊢
  have h2 := abs_lt.1 hN1
  rw [hTN] at h1 t1 t2
  have h3 := mul_le_mul_of_nonneg_left (s2.trans (show _ ≤ 3 * ε by linarith)) hC0
  have h4 : ε0 = 2 * (3 * ε + C * (3 * ε)) := by rw [hε]; field_simp
  have h5 : 0 ≤ C * (3 * ε) := by positivity
  rw [abs_lt]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The weights on the enlarged index set. -/
def mUp (m : ι → ι → ℝ) : Option (Option ι) → Option (Option ι) → ℝ
  | some (some i), some (some j) => m i j
  | _, _ => 0

def zUp (p q : ℝ) (z : ι → ℝ) : Option (Option ι) → ℝ
  | none => p
  | some none => q
  | some (some i) => z i

omit [DecidableEq ι] in
theorem Ai_up (W : ℝ → ℝ) (m : ι → ι → ℝ) (p q : ℝ) (z : ι → ℝ) :
    Ai W (mUp m) (zUp p q z) = Ai W m z := by
  have : ∀ y : Option (Option ι) → ℝ, lamR (mUp m) y = lamR m fun i => y (some (some i)) := fun y => by
    simp [lamR, Fintype.sum_option, mUp]
  simp only [Ai, acc, this]; rfl

/-- **Inversion symmetry of the joint moments of the two-point invariants.** -/
theorem LimR.sym (hκ : 0 < κ) (hκ4 : κ < 4) (hl : lc κ ≤ l) (hr : LimR κ l μ r) [Nonempty ι]
    {m : ι → ι → ℝ} (hm : ∀ i j, 0 ≤ m i j) {z : ι → ℝ} (hz : ∀ i, 0 < z i) (hinj : Function.Injective z) :
    ∫ c, Ai (WP κ l (r c)) m z ∂μ = ∫ c, Ai (WP κ l (r c)) m z⁻¹ ∂μ := by
  obtain ⟨Ω, mΩ, P, 𝓕, B, tf⟩ := exists_tframe hκ hκ4
  obtain ⟨K, hK, u, hu, hp⟩ := exists_params hκ hκ4 hl
  have hK0 : 0 ≤ K := by linarith
  let a : Option (Option ι) := none
  let b : Option (Option ι) := some none
  have hab : a ≠ b := by simp [a, b]
  have hm' : ∀ i j, 0 ≤ mUp m i j := by
    rintro (_ | _ | i) (_ | _ | j) <;> simp [mUp, hm]
  have hmid : Mid a b (mUp m) := by
    rintro (_ | _ | i) (_ | _ | j) h <;> simp_all [mUp, a, b]
  have hmid' : Mid b a (mUp m) := fun i j h => ⟨(hmid i j h).1.symm, (hmid i j h).2.symm⟩
  set M := 1 + ∑ i, (z i + 1 / z i) with hM
  have hM1 : ∀ i, z i < M ∧ 1 / z i < M := fun i => by
    have h1 : ∀ i ∈ Finset.univ, 0 ≤ z i + 1 / z i := fun i _ => by have := hz i; positivity
    have h2 := Finset.single_le_sum h1 (Finset.mem_univ i)
    have h3 := hz i
    have h4 := one_div_pos.2 h3
    constructor <;> linarith
  have hM0 : 1 ≤ M := by
    have : 0 ≤ ∑ i, (z i + 1 / z i) := Finset.sum_nonneg fun i _ => by have := hz i; positivity
    linarith
  let L : ℕ → ℝ := fun n => M + n + 1
  have hLM : ∀ n, M < L n := fun n => by have : (0 : ℝ) ≤ n := n.cast_nonneg; simp only [L]; linarith
  have hL0 : ∀ n, 1 < L n := fun n => hM0.trans_lt (hLM n)
  have hLt : Tendsto L atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  let y : ℕ → Option (Option ι) → ℝ := fun n => zUp (L n)⁻¹ (L n) z
  have hy : ∀ n, y n ∈ Cfg a b := fun n => by
    have h1 := hL0 n
    have h0 : 0 < L n := by linarith
    refine ⟨inv_pos.2 h0, (inv_lt_one_of_one_lt₀ h1).trans h1, ?_⟩
    rintro (_ | _ | i) h2 h3
    · exact absurd rfl h2
    · exact absurd rfl h3
    · refine ⟨?_, (hM1 i).1.trans (hLM n)⟩
      have h4 := (hM1 i).2.trans (hLM n)
      show (L n)⁻¹ < z i
      rw [inv_lt_comm₀ h0 (hz i), ← one_div]; exact h4
  have hz' : ∀ i, 0 < zUp 1 1 z i := by rintro (_ | _ | i) <;> simp [zUp, hz]
  obtain ⟨c, hc⟩ := Finite.exists_max z
  obtain ⟨d, hd⟩ := Finite.exists_min z
  have l1 := tf.lim_Q (c := some (some c)) hκ hκ4 hl hr hK0 hu hp hm' hmid hz' (by simp [a]) (by simp [b])
    (by
      rintro (_ | _ | i) h2 h3
      · exact absurd rfl h2
      · exact absurd rfl h3
      · rcases (hc i).eq_or_lt with h | h
        · left; rw [hinj h]
        · right; exact h) hy
    (by
      rintro n (_ | _ | i) h2 h3
      · exact absurd rfl h2
      · exact absurd rfl h3
      · rfl) (tendsto_inv_atTop_zero.comp hLt) hLt
  have l2 := tf.lim_Q (a := b) (b := a) (c := some (some d)) (y := fun n => (y n)⁻¹) (z := (zUp 1 1 z)⁻¹)
    hκ hκ4 hl hr hK0 hu hp hm' hmid'
    (fun i => inv_pos.2 (hz' i)) (by simp [b]) (by simp [a])
    (by
      rintro (_ | _ | i) h2 h3
      · exact absurd rfl h3
      · exact absurd rfl h2
      · rcases (hd i).eq_or_lt with h | h
        · left; rw [hinj h]
        · right; exact inv_strictAnti₀ (hz d) h) (fun n => Cfg.inv (hy n))
    (by
      rintro n (_ | _ | i) h2 h3
      · exact absurd rfl h3
      · exact absurd rfl h2
      · rfl) (tendsto_inv_atTop_zero.comp hLt)
    (hLt.congr fun n => (inv_inv (L n)).symm)
  have e : ∀ n, ∫ ω, Real.exp (-Lam (drive κ B ω) (mUp m) (y n)) ∂Qm κ (u n) P B a b (y n) =
      ∫ ω, Real.exp (-Lam (drive κ B ω) (mUp m) (y n)⁻¹) ∂Qm κ (u n) P B b a (y n)⁻¹ := fun n =>
    tf.sym_Q hκ hκ4 (hp n).lt (hy n) hm'
  simp only [e] at l1
  have e2 : (zUp 1 1 z)⁻¹ = zUp 1 1 z⁻¹ := by
    funext i; rcases i with (_ | _ | i) <;> simp [zUp]
  have h := tendsto_nhds_unique l1 l2
  rw [e2] at h
  simpa only [Ai_up] using h

end IGBlueprint.Lib.ExtZhan
