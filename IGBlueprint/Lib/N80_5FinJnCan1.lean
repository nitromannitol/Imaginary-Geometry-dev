import IGBlueprint.Lib.N80_5FinJnStb
import IGBlueprint.Lib.N80_5FinLvlExt
import IGBlueprint.S77OrderedData
import IGBlueprint.S77SupportData
import IGBlueprint.S78AnnulusData
import IGBlueprint.S79GaussianData
import IGBlueprint.S80ClockData
import IGBlueprint.S80EntranceData
import IGBlueprint.S81EndsData
import IGBlueprint.Lib.N22_1ProperExitWitness
import IGBlueprint.Lib.N22_1FullLocalUnique
import IGBlueprint.Lib.N26_1FinRead
import IGBlueprint.Lib.N20_0EntranceLaw
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.CurveMeas
import IGBlueprint.Lib.N5_4PrefixLanding
import IGBlueprint.Lib.N21_2Projective
import IGBlueprint.Lib.N27_1PrefixState
import QuantumZipper.Proofs.Probability.BMExistence
import QuantumZipper.Proofs.Probability.BrownianPathMeas
import IGBlueprint.Marks
import IGBlueprint.Lib.N21_3Meas
import IGBlueprint.Lib.RMkFlow
import IGBlueprint.Lib.N17_2
import IGBlueprint.Lib.N20_1
import IGBlueprint.Lib.N24_3CapacityRead
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.N27_1HullRead
import IGBlueprint.Lib.N27_1DiskCongr
import IGBlueprint.CompactExits
import IGBlueprint.S76LimitData
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData

/-! # Node 80.5: `CanonicalReading`: the initial path is read canonically (1 of 3)

Taken over from the other group, `80.5/CanonicalReading.lean`; names and statements unchanged. Declarations which other
modules of the tree have already are imported in place of repeated. -/

noncomputable section PartsAll

set_option autoImplicit false

section PartSep

set_option autoImplicit false

open Set Filter Topology MeasureTheory

open scoped NNReal Real

namespace IGBlueprint.Piece.Sep

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath IGBlueprint.Lib.N21_3 IGBlueprint.Lib.RMk

theorem cot_pi_half : Real.cot (π / 2) = 0 := by
  rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div]

/-! ## The clamped drift -/

def drf (n m : ℕ) (z : ℝ) : ℝ :=
  gDrift 1 0 (min (epsK n) (epsK m)) (max (epsK n) (min z (2 * π - epsK m)))

theorem epsK_le_half (n : ℕ) : epsK n ≤ π / 2 := by
  unfold epsK
  have := Real.pi_pos
  have h : (2 : ℝ) ≤ n + 2 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  exact div_le_div_of_nonneg_left this.le two_pos h

theorem epsK_anti {n n' : ℕ} (h : n ≤ n') : epsK n' ≤ epsK n := by
  unfold epsK
  have : (n : ℝ) ≤ n' := by exact_mod_cast h
  exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)

theorem clamp_mem (n m : ℕ) (z : ℝ) :
    max (epsK n) (min z (2 * π - epsK m)) ∈ Icc (epsK n) (2 * π - epsK m) := by
  refine ⟨le_max_left _ _, max_le ?_ (min_le_right _ _)⟩
  have := epsK_le_half n
  have := epsK_le_half m
  have := Real.pi_pos
  linarith

theorem drf_eq (n m : ℕ) (z : ℝ) :
    drf n m z = Real.cot (max (epsK n) (min z (2 * π - epsK m)) / 2) := by
  have h := clamp_mem n m z
  unfold drf
  rw [gDrift_of_mem ⟨(min_le_left _ _).trans h.1, h.2.trans (by
    have := min_le_right (epsK n) (epsK m); linarith)⟩]
  ring

theorem admissible_drf (n m : ℕ) : Admissible (drf n m) := by
  have hε : 0 < min (epsK n) (epsK m) := lt_min (epsK_pos n) (epsK_pos m)
  have hεπ : min (epsK n) (epsK m) < π := (min_le_left _ _).trans_lt (epsK_lt n)
  refine ⟨⟨_, (lipschitzWith_gDrift zero_le_one hε hεπ).comp
    ((LipschitzWith.id.min_const (2 * π - epsK m)).const_max (epsK n))⟩, ⟨_, fun y =>
    abs_gDrift_le zero_le_one hε hεπ _⟩⟩

theorem continuous_drf (n m : ℕ) : Continuous (drf n m) :=
  (admissible_drf n m).1.choose_spec.continuous

theorem antitone_drf (n m : ℕ) : Antitone (drf n m) := by
  have hε : 0 < min (epsK n) (epsK m) := lt_min (epsK_pos n) (epsK_pos m)
  have hεπ : min (epsK n) (epsK m) ≤ π := ((min_le_left _ _).trans_lt (epsK_lt n)).le
  intro x y h
  exact antitone_gDrift zero_le_one hε hεπ (max_le_max le_rfl (min_le_min h le_rfl))

theorem cot_half_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 2 * π) :
    Real.cot (b / 2) ≤ Real.cot (a / 2) :=
  antitoneOn_cot_half' ⟨ha, hab.trans_lt hb⟩ ⟨ha.trans_le hab, hb⟩ hab

theorem clamp_Ioo (n m : ℕ) (z : ℝ) :
    0 < max (epsK n) (min z (2 * π - epsK m)) ∧
      max (epsK n) (min z (2 * π - epsK m)) < 2 * π :=
  ⟨(epsK_pos n).trans_le (clamp_mem n m z).1,
    (clamp_mem n m z).2.trans_lt (by have := epsK_pos m; linarith)⟩

theorem drf_mono_left {n n' : ℕ} (h : n ≤ n') (m : ℕ) (z : ℝ) : drf n m z ≤ drf n' m z := by
  rw [drf_eq, drf_eq]
  exact cot_half_anti (clamp_Ioo n' m z).1 (max_le_max (epsK_anti h) le_rfl) (clamp_Ioo n m z).2

theorem drf_anti_right (n : ℕ) {m m' : ℕ} (h : m ≤ m') (z : ℝ) : drf n m' z ≤ drf n m z := by
  rw [drf_eq, drf_eq]
  refine cot_half_anti (clamp_Ioo n m z).1 (max_le_max le_rfl (min_le_min le_rfl ?_))
    (clamp_Ioo n m' z).2
  have := epsK_anti h
  linarith

theorem drf_of_mem {n m : ℕ} {z δ : ℝ} (hn : epsK n ≤ δ) (hm : epsK m ≤ δ)
    (hz : z ∈ Icc δ (2 * π - δ)) : drf n m z = Real.cot (z / 2) := by
  have h1 : min z (2 * π - epsK m) = z := min_eq_left (by have := hz.2; linarith)
  rw [drf_eq, h1, max_eq_right (hn.trans hz.1)]

/-! ## Comparison and last exit -/

theorem integral_sub_split {f : ℝ → ℝ} {T : ℝ} (hf : ContinuousOn f (Icc 0 T)) {r t : ℝ}
    (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ T) :
    (∫ v in (0 : ℝ)..t, f v) - ∫ v in (0 : ℝ)..r, f v = ∫ v in r..t, f v := by
  have h : ∀ a c : ℝ, 0 ≤ a → a ≤ c → c ≤ T → IntervalIntegrable f volume a c := fun a c ha hac hc =>
    (hf.mono (Icc_subset_Icc ha hc)).intervalIntegrable_of_Icc hac
  rw [← intervalIntegral.integral_add_adjacent_intervals (h 0 r le_rfl hr (hrt.trans ht))
    (h r t hr hrt ht)]
  ring

/-- the last time in `[0,t]` with `z ≤ L` -/
theorem last_time {z : ℝ → ℝ} {T : ℝ} (hz : ContinuousOn z (Icc 0 T)) (L : ℝ) {t : ℝ}
    (ht : t ∈ Icc 0 T) (h : ∃ r ∈ Icc 0 t, z r ≤ L) :
    ∃ r ∈ Icc 0 t, z r ≤ L ∧ ∀ v ∈ Ioc r t, L < z v := by
  have hc : IsCompact (Icc 0 t ∩ z ⁻¹' Iic L) := by
    refine isCompact_Icc.of_isClosed_subset ?_ inter_subset_left
    exact (hz.mono (Icc_subset_Icc le_rfl ht.2)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Iic
  obtain ⟨r, hr⟩ := hc.exists_isGreatest (by
    obtain ⟨r, hr, hrL⟩ := h
    exact ⟨r, hr, hrL⟩)
  refine ⟨r, hr.1.1, hr.1.2, fun v hv => ?_⟩
  by_contra hc'
  have hv' : v ∈ Icc 0 t ∩ z ⁻¹' Iic L :=
    ⟨⟨hr.1.1.1.trans hv.1.le, hv.2⟩, not_lt.1 hc'⟩
  exact absurd (hr.2 hv') (not_le.2 hv.1)

theorem cmp {b₁ b₂ w X Y : ℝ → ℝ} {x y T : ℝ} (hb₁ : Antitone b₁) (hc₁ : Continuous b₁)
    (hc₂ : Continuous b₂) (h12 : ∀ z, b₁ z ≤ b₂ z) (hxy : x ≤ y)
    (hXc : ContinuousOn X (Icc 0 T)) (hYc : ContinuousOn Y (Icc 0 T))
    (hX : ∀ t ∈ Icc (0 : ℝ) T, X t = x + w t + ∫ s in (0 : ℝ)..t, b₁ (X s))
    (hY : ∀ t ∈ Icc (0 : ℝ) T, Y t = y + w t + ∫ s in (0 : ℝ)..t, b₂ (Y s))
    (hw0 : w 0 = 0) : ∀ t ∈ Icc (0 : ℝ) T, X t ≤ Y t := by
  intro t ht
  by_contra hcon
  have hT : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have h0 : X 0 - Y 0 ≤ 0 := by
    rw [hX 0 hT, hY 0 hT, intervalIntegral.integral_same, intervalIntegral.integral_same, hw0]
    linarith
  obtain ⟨r, hr, hrL, hpos⟩ := last_time (z := fun v => X v - Y v) (hXc.sub hYc) 0 ht
    ⟨0, ⟨le_rfl, ht.1⟩, h0⟩
  have h1 := integral_sub_split (f := fun s => b₁ (X s)) (hc₁.comp_continuousOn hXc) hr.1 hr.2 ht.2
  have h2 := integral_sub_split (f := fun s => b₂ (Y s)) (hc₂.comp_continuousOn hYc) hr.1 hr.2 ht.2
  have hsub : Icc r t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc hr.1 ht.2
  have hi1 : IntervalIntegrable (fun s => b₁ (X s)) volume r t :=
    ((hc₁.comp_continuousOn hXc).mono hsub).intervalIntegrable_of_Icc hr.2
  have hi2 : IntervalIntegrable (fun s => b₂ (Y s)) volume r t :=
    ((hc₂.comp_continuousOn hYc).mono hsub).intervalIntegrable_of_Icc hr.2
  have hle : ∫ s in r..t, b₁ (X s) ≤ ∫ s in r..t, b₂ (Y s) := by
    refine intervalIntegral.integral_mono_ae_restrict hr.2 hi1 hi2 ?_
    have hne : ∀ᵐ v ∂volume.restrict (Icc r t), v ≠ r := by
      refine ae_restrict_of_ae ?_
      simp [ae_iff, measure_singleton]
    filter_upwards [hne, ae_restrict_mem measurableSet_Icc] with v hv hvI
    have h := hpos v ⟨lt_of_le_of_ne hvI.1 (Ne.symm hv), hvI.2⟩
    exact (hb₁ (by linarith : Y v ≤ X v)).trans (h12 _)
  have hrT : r ∈ Icc (0 : ℝ) T := ⟨hr.1, hr.2.trans ht.2⟩
  have e1 := hX t ht
  have e2 := hY t ht
  have e3 := hX r hrT
  have e4 := hY r hrT
  have : X r - Y r ≤ 0 := hrL
  exact hcon (by linarith)

theorem last_exit {b w z : ℝ → ℝ} {x T L C : ℝ} (hb : Continuous b)
    (hzc : ContinuousOn z (Icc 0 T))
    (hz : ∀ t ∈ Icc (0 : ℝ) T, z t = x + w t + ∫ s in (0 : ℝ)..t, b (z s)) (hw0 : w 0 = 0)
    (hC : ∀ y, L < y → b y ≤ C) :
    ∀ t ∈ Icc (0 : ℝ) T, ∃ r ∈ Icc 0 t, z t ≤ max x L + (w t - w r) + C * (t - r) := by
  intro t ht
  have key : ∀ r ∈ Icc (0 : ℝ) t, (∀ v ∈ Ioc r t, L < z v) →
      ∫ s in r..t, b (z s) ≤ C * (t - r) := by
    intro r hr hpos
    have hi : IntervalIntegrable (fun s => b (z s)) volume r t :=
      ((hb.comp_continuousOn hzc).mono (Icc_subset_Icc hr.1 ht.2)).intervalIntegrable_of_Icc hr.2
    have : ∫ s in r..t, b (z s) ≤ ∫ _ in r..t, C := by
      refine intervalIntegral.integral_mono_ae_restrict hr.2 hi intervalIntegrable_const ?_
      have hne : ∀ᵐ v ∂volume.restrict (Icc r t), v ≠ r := by
        refine ae_restrict_of_ae ?_
        simp [ae_iff, measure_singleton]
      filter_upwards [hne, ae_restrict_mem measurableSet_Icc] with v hv hvI
      exact hC _ (hpos v ⟨lt_of_le_of_ne hvI.1 (Ne.symm hv), hvI.2⟩)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith [mul_comm C (t - r)]
  by_cases h : ∃ r ∈ Icc 0 t, z r ≤ L
  · obtain ⟨r, hr, hrL, hpos⟩ := last_time hzc L ht h
    refine ⟨r, hr, ?_⟩
    have h1 := integral_sub_split (f := fun s => b (z s)) (hb.comp_continuousOn hzc) hr.1 hr.2 ht.2
    have e1 := hz t ht
    have e2 := hz r ⟨hr.1, hr.2.trans ht.2⟩
    have h2 := key r hr hpos
    have h3 := le_max_right x L
    linarith
  · refine ⟨0, ⟨le_rfl, ht.1⟩, ?_⟩
    push Not at h
    have h2 := key 0 ⟨le_rfl, ht.1⟩ fun v hv => h v ⟨hv.1.le, hv.2⟩
    have e1 := hz t ht
    have h3 := le_max_left x L
    rw [hw0]
    linarith

theorem last_exit_lower {b w z : ℝ → ℝ} {x T L C : ℝ} (hb : Continuous b)
    (hzc : ContinuousOn z (Icc 0 T))
    (hz : ∀ t ∈ Icc (0 : ℝ) T, z t = x + w t + ∫ s in (0 : ℝ)..t, b (z s)) (hw0 : w 0 = 0)
    (hC : ∀ y, y < L → C ≤ b y) :
    ∀ t ∈ Icc (0 : ℝ) T, ∃ r ∈ Icc 0 t, min x L + (w t - w r) + C * (t - r) ≤ z t := by
  intro t ht
  obtain ⟨r, hr, h⟩ := last_exit (b := fun y => -b (-y)) (w := fun v => -w v) (z := fun v => -z v)
    (x := -x) (T := T) (L := -L) (C := -C) (hb.comp continuous_neg).neg hzc.neg
    (fun v hv => by
      simp only [neg_neg, intervalIntegral.integral_neg]
      rw [hz v hv]; ring)
    (by simp [hw0]) (fun y hy => neg_le_neg (hC _ (by linarith))) t ht
  refine ⟨r, hr, ?_⟩
  rw [max_neg_neg] at h
  linarith

/-! ## The clamped flow -/

variable {U : ℝ → ℝ}

def incr (U : ℝ → ℝ) (s : ℝ) : ℝ → ℝ := fun r => U (s + r) - U s

theorem continuous_incr (hU : Continuous U) (s : ℝ) : Continuous (incr U s) :=
  (hU.comp (continuous_const.add continuous_id)).sub continuous_const

theorem incr_zero (U : ℝ → ℝ) (s : ℝ) : incr U s 0 = 0 := by simp [incr]

def P (U : ℝ → ℝ) (n m : ℕ) (s t x : ℝ) : ℝ := pathSol (drf n m) x (incr U s) (t - s)

theorem P_eq (hU : Continuous U) (n m : ℕ) (s x : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    pathSol (drf n m) x (incr U s) r =
      x + incr U s r + ∫ v in (0 : ℝ)..r, drf n m (pathSol (drf n m) x (incr U s) v) :=
  pathSol_eq (admissible_drf n m) (continuous_incr hU s) hr

theorem P_cont (hU : Continuous U) (n m : ℕ) (s x : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (pathSol (drf n m) x (incr U s)) (Icc 0 T) :=
  continuousOn_pathSol (admissible_drf n m) (continuous_incr hU s) hT

theorem P_self (hU : Continuous U) (n m : ℕ) (s x : ℝ) : P U n m s s x = x := by
  unfold P
  rw [sub_self, P_eq hU n m s x le_rfl, intervalIntegral.integral_same, incr_zero]
  ring

theorem P_lip (hU : Continuous U) (n m : ℕ) {s t : ℝ} (hst : s ≤ t) (x y : ℝ) :
    |P U n m s t x - P U n m s t y| ≤ |x - y| :=
  abs_pathSol_sub_le (admissible_drf n m) (antitone_drf n m) (continuous_incr hU s) x y
    (sub_nonneg.2 hst)

theorem P_cmp (hU : Continuous U) {n n' m m' : ℕ} (h : ∀ z, drf n m z ≤ drf n' m' z) {s t x y : ℝ}
    (hst : s ≤ t) (hxy : x ≤ y) : P U n m s t x ≤ P U n' m' s t y := by
  have hT : 0 ≤ t - s := sub_nonneg.2 hst
  exact cmp (antitone_drf n m) (continuous_drf n m) (continuous_drf n' m') h hxy
    (P_cont hU n m s x hT) (P_cont hU n' m' s y hT) (fun r hr => P_eq hU n m s x hr.1)
    (fun r hr => P_eq hU n' m' s y hr.1) (incr_zero U s) _ ⟨hT, le_rfl⟩

theorem P_flow (hU : Continuous U) (n m : ℕ) {s u t : ℝ} (hsu : s ≤ u) (hut : u ≤ t) (x : ℝ) :
    P U n m s t x = P U n m u t (P U n m s u x) := by
  unfold P
  have h := pathSol_add (admissible_drf n m) (continuous_incr hU s) x (T := u - s)
    (sub_nonneg.2 hsu) (s := t - u) (sub_nonneg.2 hut)
  rw [show u - s + (t - u) = t - s by ring] at h
  rw [h]
  congr 1
  funext v
  simp only [incr]
  rw [show s + (u - s + v) = u + v by ring, show s + (u - s) = u by ring]
  ring

theorem P_abs (hU : Continuous U) {s t : ℝ} (hst : s ≤ t) (x : ℝ) :
    ∃ B, ∀ n m, |P U n m s t x| ≤ B := by
  have hT : 0 ≤ t - s := sub_nonneg.2 hst
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t - s)).exists_bound_of_continuousOn
    (continuous_incr hU s).continuousOn
  refine ⟨|x| + π + 2 * M, fun n m => ?_⟩
  have hπ := Real.pi_pos
  have hmem : t - s ∈ Icc (0 : ℝ) (t - s) := ⟨hT, le_rfl⟩
  have hM' : ∀ r ∈ Icc (0 : ℝ) (t - s), |incr U s r| ≤ M := fun r hr => by
    simpa [Real.norm_eq_abs] using hM r hr
  have h1 := last_exit (L := π) (C := 0) (continuous_drf n m) (P_cont hU n m s x hT)
    (fun r hr => P_eq hU n m s x hr.1) (incr_zero U s) (fun y hy => by
      rw [drf_eq]
      have h2 : π ≤ max (epsK n) (min y (2 * π - epsK m)) := by
        refine le_max_of_le_right (le_min hy.le ?_)
        have := epsK_le_half m; linarith
      have := cot_half_anti hπ h2 (clamp_Ioo n m y).2
      rwa [cot_pi_half] at this) _ hmem
  have h3 := last_exit_lower (L := π) (C := 0) (continuous_drf n m) (P_cont hU n m s x hT)
    (fun r hr => P_eq hU n m s x hr.1) (incr_zero U s) (fun y hy => by
      rw [drf_eq]
      have h2 : max (epsK n) (min y (2 * π - epsK m)) ≤ π := by
        refine max_le ?_ ((min_le_left _ _).trans hy.le)
        have := epsK_le_half n; linarith
      have := cot_half_anti (clamp_Ioo n m y).1 h2 (by linarith)
      rwa [cot_pi_half] at this) _ hmem
  obtain ⟨r, hr, h1⟩ := h1
  obtain ⟨r', hr', h3⟩ := h3
  have a1 := abs_le.1 (hM' _ hmem)
  have a2 := abs_le.1 (hM' r ⟨hr.1, hr.2⟩)
  have a3 := abs_le.1 (hM' r' ⟨hr'.1, hr'.2⟩)
  have a4 : max x π ≤ |x| + π := max_le (by linarith [le_abs_self x])
    (by linarith [abs_nonneg x])
  have a5 : -(|x|) ≤ min x π := le_min (neg_abs_le x) (by linarith [abs_nonneg x])
  unfold P
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

/-! ## The limit flow -/

def F₁ (U : ℝ → ℝ) (m : ℕ) (s t x : ℝ) : ℝ := ⨆ n, P U n m s t x

def F (U : ℝ → ℝ) (s t x : ℝ) : ℝ := ⨅ m, F₁ U m s t x

theorem bddA (hU : Continuous U) (m : ℕ) {s t : ℝ} (hst : s ≤ t) (x : ℝ) :
    BddAbove (range fun n => P U n m s t x) := by
  obtain ⟨B, hB⟩ := P_abs hU hst x
  exact ⟨B, by rintro _ ⟨n, rfl⟩; exact (le_abs_self _).trans (hB n m)⟩

theorem tendsto_F₁ (hU : Continuous U) (m : ℕ) {s t : ℝ} (hst : s ≤ t) (x : ℝ) :
    Tendsto (fun n => P U n m s t x) atTop (𝓝 (F₁ U m s t x)) :=
  tendsto_atTop_ciSup (fun _ _ h => P_cmp hU (drf_mono_left h m) hst le_rfl) (bddA hU m hst x)

theorem bddB (hU : Continuous U) {s t : ℝ} (hst : s ≤ t) (x : ℝ) :
    BddBelow (range fun m => F₁ U m s t x) := by
  obtain ⟨B, hB⟩ := P_abs hU hst x
  refine ⟨-B, ?_⟩
  rintro _ ⟨m, rfl⟩
  exact (neg_le_of_abs_le (hB 0 m)).trans (le_ciSup (bddA hU m hst x) 0)

theorem tendsto_F (hU : Continuous U) {s t : ℝ} (hst : s ≤ t) (x : ℝ) :
    Tendsto (fun m => F₁ U m s t x) atTop (𝓝 (F U s t x)) :=
  tendsto_atTop_ciInf (fun _ _ h => ciSup_mono (bddA hU _ hst x) fun n =>
    P_cmp hU (drf_anti_right n h) hst le_rfl) (bddB hU hst x)

theorem lim_lip {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (hf : ∀ n x y, |f n x - f n y| ≤ |x - y|)
    (h : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) {y : ℕ → ℝ} {z : ℝ}
    (hy : Tendsto y atTop (𝓝 z)) : Tendsto (fun n => f n (y n)) atTop (𝓝 (g z)) := by
  have h1 : Tendsto (fun n => f n (y n) - f n z) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => |y n - z|) (fun n => ?_) ?_
    · rw [Real.norm_eq_abs]; exact hf n _ _
    · have := (hy.sub_const z).abs
      simpa using this
  have h2 := h1.add (h z)
  simpa using h2

theorem F₁_lip (hU : Continuous U) (m : ℕ) {s t : ℝ} (hst : s ≤ t) (x y : ℝ) :
    |F₁ U m s t x - F₁ U m s t y| ≤ |x - y| :=
  le_of_tendsto' ((tendsto_F₁ hU m hst x).sub (tendsto_F₁ hU m hst y)).abs
    fun n => P_lip hU n m hst x y

theorem F_lip (hU : Continuous U) {s t : ℝ} (hst : s ≤ t) (x y : ℝ) :
    |F U s t x - F U s t y| ≤ |x - y| :=
  le_of_tendsto' ((tendsto_F hU hst x).sub (tendsto_F hU hst y)).abs
    fun m => F₁_lip hU m hst x y

theorem F_mono (hU : Continuous U) {s t : ℝ} (hst : s ≤ t) {x y : ℝ} (h : x ≤ y) :
    F U s t x ≤ F U s t y :=
  le_of_tendsto_of_tendsto' (tendsto_F hU hst x) (tendsto_F hU hst y) fun m =>
    le_of_tendsto_of_tendsto' (tendsto_F₁ hU m hst x) (tendsto_F₁ hU m hst y)
      fun n => P_cmp hU (fun _ => le_rfl) hst h

theorem F_cont (hU : Continuous U) {s t : ℝ} (hst : s ≤ t) : Continuous (F U s t) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  exact F_lip hU hst x y

theorem F_flow (hU : Continuous U) {s u t : ℝ} (hsu : s ≤ u) (hut : u ≤ t) (x : ℝ) :
    F U s t x = F U u t (F U s u x) := by
  have h1 : ∀ m, F₁ U m s t x = F₁ U m u t (F₁ U m s u x) := fun m => by
    have h := lim_lip (f := fun n => P U n m u t) (g := F₁ U m u t)
      (fun n => P_lip hU n m hut) (tendsto_F₁ hU m hut) (tendsto_F₁ hU m hsu x)
    refine tendsto_nhds_unique (tendsto_F₁ hU m (hsu.trans hut) x) (h.congr fun n => ?_)
    exact (P_flow hU n m hsu hut x).symm
  have h := lim_lip (f := fun m => F₁ U m u t) (g := F U u t)
    (fun m => F₁_lip hU m hut) (tendsto_F hU hut) (tendsto_F hU hsu x)
  exact tendsto_nhds_unique (tendsto_F hU (hsu.trans hut) x) (h.congr fun m => (h1 m).symm)

/-! ## Uniform estimates -/

theorem F_near (hU : Continuous U) {s t x ε O : ℝ} (hst : s ≤ t) (hε : 0 < ε) (hεπ : ε < π)
    (hx : x ∈ Icc 0 (2 * π)) (hO : ∀ r ∈ Icc s t, ∀ r' ∈ Icc s t, |U r - U r'| ≤ O) :
    |F U s t x - x| ≤ ε + O + Real.cot (ε / 2) * (t - s) := by
  have hπ := Real.pi_pos
  have hT : 0 ≤ t - s := sub_nonneg.2 hst
  have hC : 0 ≤ Real.cot (ε / 2) := by
    have := cot_half_anti hε hεπ.le (by linarith)
    rwa [cot_pi_half] at this
  have hsmall : ∀ᶠ n in atTop, epsK n ≤ ε :=
    (tendsto_epsK.eventually (gt_mem_nhds hε)).mono fun _ h => h.le
  have hP : ∀ᶠ m in atTop, ∀ᶠ n in atTop,
      |P U n m s t x - x| ≤ ε + O + Real.cot (ε / 2) * (t - s) := by
    filter_upwards [hsmall] with m hm
    filter_upwards [hsmall] with n hn
    have hmem : t - s ∈ Icc (0 : ℝ) (t - s) := ⟨hT, le_rfl⟩
    have hosc : ∀ r ∈ Icc (0 : ℝ) (t - s), |incr U s (t - s) - incr U s r| ≤ O := fun r hr => by
      have h := hO t ⟨hst, le_rfl⟩ (s + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩
      simp only [incr]
      rw [show s + (t - s) = t by ring, sub_sub_sub_cancel_right]
      exact h
    obtain ⟨r, hr, h1⟩ := last_exit (L := ε) (C := Real.cot (ε / 2)) (continuous_drf n m)
      (P_cont hU n m s x hT) (fun r hr => P_eq hU n m s x hr.1) (incr_zero U s) (fun y hy => by
        rw [drf_eq]
        refine cot_half_anti hε (le_max_of_le_right (le_min hy.le ?_)) (clamp_Ioo n m y).2
        have := epsK_le_half m; linarith) _ hmem
    obtain ⟨r', hr', h3⟩ := last_exit_lower (L := 2 * π - ε) (C := -Real.cot (ε / 2))
      (continuous_drf n m) (P_cont hU n m s x hT) (fun r hr => P_eq hU n m s x hr.1)
      (incr_zero U s) (fun y hy => by
        rw [drf_eq, ← cot_half_two_pi_sub]
        refine cot_half_anti (clamp_Ioo n m y).1 (max_le ?_ ((min_le_left _ _).trans hy.le))
          (by linarith)
        linarith) _ hmem
    have a1 := abs_le.1 (hosc r hr)
    have a2 := abs_le.1 (hosc r' hr')
    have a3 : max x ε ≤ x + ε := max_le (by linarith) (by linarith [hx.1])
    have a4 : x - ε ≤ min x (2 * π - ε) := le_min (by linarith) (by linarith [hx.2])
    have b1 : Real.cot (ε / 2) * (t - s - r) ≤ Real.cot (ε / 2) * (t - s) :=
      mul_le_mul_of_nonneg_left (by linarith [hr.1]) hC
    have b2 : Real.cot (ε / 2) * (t - s - r') ≤ Real.cot (ε / 2) * (t - s) :=
      mul_le_mul_of_nonneg_left (by linarith [hr'.1]) hC
    unfold P
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have h2 : ∀ᶠ m in atTop, |F₁ U m s t x - x| ≤ ε + O + Real.cot (ε / 2) * (t - s) := by
    filter_upwards [hP] with m hm
    exact le_of_tendsto ((tendsto_F₁ hU m hst x).sub_const x).abs hm
  exact le_of_tendsto ((tendsto_F hU hst x).sub_const x).abs h2

/-! ## The strip `[0, 2π]` is preserved -/

theorem F_range (hU : Continuous U) {s t x : ℝ} (hst : s ≤ t) (hx : x ∈ Icc 0 (2 * π)) :
    F U s t x ∈ Icc 0 (2 * π) := by
  have hπ := Real.pi_pos
  have hT : 0 ≤ t - s := sub_nonneg.2 hst
  have key : ∀ δ > 0, -δ ≤ F U s t x ∧ F U s t x ≤ 2 * π + δ := by
    intro δ hδ
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t - s)).exists_bound_of_continuousOn
      (continuous_incr hU s).continuousOn
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hT⟩)
    have huc := (isCompact_Icc (a := (0 : ℝ)) (b := t - s)).uniformContinuousOn_of_continuous
      (continuous_incr hU s).continuousOn
    obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.1 huc δ hδ
    have hcot : Tendsto (fun k => Real.cot (epsK k / 2)) atTop atTop := by
      have h0 : Tendsto (fun k => epsK k / 2) atTop (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_epsK.div_const 2,
          Eventually.of_forall fun k => ?_⟩
        exact div_pos (epsK_pos k) two_pos
      have hs : Tendsto (fun v => Real.sin v) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have := (Real.continuous_sin.tendsto 0).mono_left
            (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
          simpa using this
        · filter_upwards [Ioo_mem_nhdsGT hπ] with v hv
          exact Real.sin_pos_of_pos_of_lt_pi hv.1 hv.2
      have hc : Tendsto (fun v => Real.cos v) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have := (Real.continuous_cos.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using this
      have h1 := hc.pos_mul_atTop one_pos hs.inv_tendsto_nhdsGT_zero
      refine (h1.comp h0).congr fun k => ?_
      simp [Real.cot_eq_cos_div_sin, div_eq_mul_inv]
    have hsmall : ∀ᶠ k in atTop, epsK k < π ∧ 2 * M ≤ Real.cot (epsK k / 2) * η :=
      (Eventually.of_forall epsK_lt).and
        ((hcot.atTop_mul_const hη).eventually_ge_atTop (2 * M))
    obtain ⟨k, hkπ, hkM⟩ := hsmall.exists
    set ε := epsK k with hεdef
    have hε : 0 < ε := epsK_pos k
    have hC : 0 ≤ Real.cot (ε / 2) := by
      have := cot_half_anti hε hkπ.le (by linarith)
      rwa [cot_pi_half] at this
    have hsm : ∀ᶠ n in atTop, epsK n ≤ ε :=
      (tendsto_epsK.eventually (gt_mem_nhds hε)).mono fun _ h => h.le
    have hmem : t - s ∈ Icc (0 : ℝ) (t - s) := ⟨hT, le_rfl⟩
    have hdrop : ∀ r ∈ Icc (0 : ℝ) (t - s),
        -δ ≤ (incr U s (t - s) - incr U s r) + Real.cot (ε / 2) * (t - s - r) ∧
          (incr U s (t - s) - incr U s r) - Real.cot (ε / 2) * (t - s - r) ≤ δ := by
      intro r hr
      by_cases h : t - s - r < η
      · have h1 := huc (t - s) hmem r hr (by
          rw [Real.dist_eq, abs_of_nonneg (by linarith [hr.2])]; exact h)
        rw [Real.dist_eq, abs_lt] at h1
        have h2 : 0 ≤ Real.cot (ε / 2) * (t - s - r) := mul_nonneg hC (by linarith [hr.2])
        constructor <;> linarith [h1.1, h1.2]
      · have h2 : Real.cot (ε / 2) * η ≤ Real.cot (ε / 2) * (t - s - r) :=
          mul_le_mul_of_nonneg_left (not_lt.1 h) hC
        have a1 := abs_le.1 (by simpa [Real.norm_eq_abs] using hM _ hmem :
          |incr U s (t - s)| ≤ M)
        have a2 := abs_le.1 (by simpa [Real.norm_eq_abs] using hM r hr : |incr U s r| ≤ M)
        constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    have hlo : ∀ m, ∀ᶠ n in atTop, -δ ≤ P U n m s t x := by
      intro m
      filter_upwards [hsm] with n hn
      obtain ⟨r, hr, h1⟩ := last_exit_lower (L := ε) (C := Real.cot (ε / 2)) (continuous_drf n m)
        (P_cont hU n m s x hT) (fun r hr => P_eq hU n m s x hr.1) (incr_zero U s) (fun y hy => by
          rw [drf_eq]
          refine cot_half_anti (clamp_Ioo n m y).1
            (max_le hn ((min_le_left _ _).trans hy.le)) (by linarith)) _ hmem
      have h2 := (hdrop r hr).1
      have h3 : 0 ≤ min x ε := le_min hx.1 hε.le
      unfold P
      linarith
    have hhi : ∀ᶠ m in atTop, ∀ n, P U n m s t x ≤ 2 * π + δ := by
      filter_upwards [hsm] with m hm
      intro n
      obtain ⟨r, hr, h1⟩ := last_exit (L := 2 * π - ε) (C := -Real.cot (ε / 2)) (continuous_drf n m)
        (P_cont hU n m s x hT) (fun r hr => P_eq hU n m s x hr.1) (incr_zero U s) (fun y hy => by
          rw [drf_eq, ← cot_half_two_pi_sub]
          refine cot_half_anti (by linarith) (le_max_of_le_right (le_min hy.le ?_))
            (clamp_Ioo n m y).2
          linarith) _ hmem
      have h2 := (hdrop r hr).2
      have h3 : max x (2 * π - ε) ≤ 2 * π := max_le hx.2 (by linarith)
      unfold P
      linarith
    constructor
    · refine ge_of_tendsto' (tendsto_F hU hst x) fun m => ?_
      exact ge_of_tendsto (tendsto_F₁ hU m hst x) (hlo m)
    · refine le_of_tendsto (tendsto_F hU hst x) ?_
      filter_upwards [hhi] with m hm
      exact le_of_tendsto' (tendsto_F₁ hU m hst x) hm
  constructor
  · refine le_of_forall_pos_le_add fun δ hδ => ?_
    linarith [(key δ hδ).1]
  · exact le_of_forall_pos_le_add fun δ hδ => (key δ hδ).2

theorem F_self (hU : Continuous U) (s x : ℝ) : F U s s x = x := by
  have h1 : ∀ m, F₁ U m s s x = x := fun m => by
    unfold F₁; simp only [P_self hU, ciSup_const]
  unfold F; simp only [h1, ciInf_const]

/-! ## Exact solutions -/

/-- `z` solves the gap equation on `[s,t]` from `x` and stays inside `(0, 2π)` -/
def Sol (U : ℝ → ℝ) (s t x : ℝ) (z : ℝ → ℝ) : Prop :=
  ContinuousOn z (Icc s t) ∧ (∀ r ∈ Icc s t, z r ∈ Ioo 0 (2 * π)) ∧
    ∀ r ∈ Icc s t, z r = x + (U r - U s) + ∫ v in s..r, Real.cot (z v / 2)

theorem Sol.mono {s t x u : ℝ} {z : ℝ → ℝ} (h : Sol U s t x z) (hu : u ≤ t) : Sol U s u x z :=
  ⟨h.1.mono (Icc_subset_Icc le_rfl hu), fun r hr => h.2.1 r (Icc_subset_Icc le_rfl hu hr),
    fun r hr => h.2.2 r (Icc_subset_Icc le_rfl hu hr)⟩

theorem Sol.margin {s t x : ℝ} {z : ℝ → ℝ} (h : Sol U s t x z) (hst : s ≤ t) :
    ∃ δ > 0, ∀ r ∈ Icc s t, z r ∈ Icc δ (2 * π - δ) := by
  have hne : (Icc s t).Nonempty := nonempty_Icc.2 hst
  obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn hne h.1
  obtain ⟨b, hb, hmax⟩ := isCompact_Icc.exists_isMaxOn hne h.1
  refine ⟨min (z a) (2 * π - z b), lt_min (h.2.1 a ha).1 (by linarith [(h.2.1 b hb).2]),
    fun r hr => ⟨(min_le_left _ _).trans (hmin hr), ?_⟩⟩
  have h1 : z r ≤ z b := hmax hr
  have h2 := min_le_right (z a) (2 * π - z b)
  linarith

theorem F_sol (hU : Continuous U) {s t x : ℝ} {z : ℝ → ℝ} (h : Sol U s t x z) (hst : s ≤ t) :
    F U s t x = z t := by
  obtain ⟨δ, hδ, hm⟩ := h.margin hst
  have hsm : ∀ᶠ n in atTop, epsK n ≤ δ :=
    (tendsto_epsK.eventually (gt_mem_nhds hδ)).mono fun _ h => h.le
  have hP : ∀ n m, epsK n ≤ δ → epsK m ≤ δ → P U n m s t x = z t := by
    intro n m hn hm'
    have hT : 0 ≤ t - s := sub_nonneg.2 hst
    have hmem : ∀ v ∈ Icc (0 : ℝ) (t - s), s + v ∈ Icc s t := fun v hv =>
      ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have h1 := eq_pathSol (x := x) (admissible_drf n m) (continuous_incr hU s) hT
      (X := fun v => z (s + v))
      (h.1.comp (continuous_const.add continuous_id).continuousOn hmem) (fun r hr => by
        have e := h.2.2 _ (hmem r hr)
        have i : ∫ v in s..s + r, Real.cot (z v / 2) = ∫ v in (0 : ℝ)..r, drf n m (z (s + v)) := by
          have := intervalIntegral.integral_comp_add_left (a := 0) (b := r)
            (fun v => Real.cot (z v / 2)) s
          rw [add_zero] at this
          rw [← this]
          refine intervalIntegral.integral_congr fun v hv => ?_
          rw [uIcc_of_le hr.1] at hv
          exact (drf_of_mem hn hm' (hm _ (hmem v ⟨hv.1, hv.2.trans hr.2⟩))).symm
        rw [e, i]; rfl) (t - s) ⟨hT, le_rfl⟩
    unfold P
    rw [← h1, add_sub_cancel]
  have h1 : ∀ᶠ m in atTop, F₁ U m s t x = z t := by
    filter_upwards [hsm] with m hm'
    refine tendsto_nhds_unique (tendsto_F₁ hU m hst x) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hsm] with n hn
    exact (hP n m hn hm').symm
  refine tendsto_nhds_unique (tendsto_F hU hst x) (tendsto_const_nhds.congr' ?_)
  filter_upwards [h1] with m hm' using hm'.symm

theorem F_solr (hU : Continuous U) {s t x r : ℝ} {z : ℝ → ℝ} (h : Sol U s t x z)
    (hr : r ∈ Icc s t) : F U s r x = z r :=
  F_sol hU (h.mono hr.2) hr.1

/-- a solution from a nearby point, with half the margin -/
theorem Sol.near (hU : Continuous U) {s t x m δ : ℝ} {z : ℝ → ℝ} (h : Sol U s t x z)
    (hδ : 0 < δ) (hm : ∀ r ∈ Icc s t, z r ∈ Icc δ (2 * π - δ)) (hst : s ≤ t)
    (hxm : |m - x| ≤ δ / 2) :
    ∃ y : ℝ → ℝ, Sol U s t m y ∧ (∀ r ∈ Icc s t, y r ∈ Icc (δ / 2) (2 * π - δ / 2)) ∧
      (x ≤ m → ∀ r ∈ Icc s t, z r ≤ y r) ∧ (m ≤ x → ∀ r ∈ Icc s t, y r ≤ z r) := by
  obtain ⟨n, hn⟩ : ∃ n, epsK n ≤ δ / 4 :=
    ((tendsto_epsK.eventually (gt_mem_nhds (by positivity : 0 < δ / 4))).mono
      fun _ h => h.le).exists
  have hmem : ∀ r ∈ Icc s t, r - s ∈ Icc (0 : ℝ) (t - s) := fun r hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hPx : ∀ r ∈ Icc s t, P U n n s r x = z r := by
    intro r hr
    have hT : 0 ≤ t - s := sub_nonneg.2 hst
    have hmem' : ∀ v ∈ Icc (0 : ℝ) (t - s), s + v ∈ Icc s t := fun v hv =>
      ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have h1 := eq_pathSol (x := x) (admissible_drf n n) (continuous_incr hU s) hT
      (X := fun v => z (s + v))
      (h.1.comp (continuous_const.add continuous_id).continuousOn hmem') (fun q hq => by
        have e := h.2.2 _ (hmem' q hq)
        have i : ∫ v in s..s + q, Real.cot (z v / 2) = ∫ v in (0 : ℝ)..q, drf n n (z (s + v)) := by
          have := intervalIntegral.integral_comp_add_left (a := 0) (b := q)
            (fun v => Real.cot (z v / 2)) s
          rw [add_zero] at this
          rw [← this]
          refine intervalIntegral.integral_congr fun v hv => ?_
          rw [uIcc_of_le hq.1] at hv
          exact (drf_of_mem (δ := δ) (hn.trans (by linarith)) (hn.trans (by linarith))
            (hm _ (hmem' v ⟨hv.1, hv.2.trans hq.2⟩))).symm
        rw [e, i]; rfl) (r - s) (hmem r hr)
    unfold P
    rw [← h1, add_sub_cancel]
  have hPm : ∀ r ∈ Icc s t, P U n n s r m ∈ Icc (δ / 2) (2 * π - δ / 2) := by
    intro r hr
    have h1 := (P_lip hU n n hr.1 m x).trans hxm
    rw [hPx r hr, abs_le] at h1
    have h2 := hm r hr
    exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  set y : ℝ → ℝ := fun r => P U n n s r m with hy
  have hyc : ContinuousOn y (Icc s t) :=
    (P_cont hU n n s m (sub_nonneg.2 hst)).comp (continuous_id.sub continuous_const).continuousOn
      hmem
  refine ⟨y, ⟨hyc, fun r hr => ?_, fun r hr => ?_⟩, hPm, fun hle r hr => ?_, fun hle r hr => ?_⟩
  · have := hPm r hr
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · have e := P_eq hU n n s m (r := r - s) (sub_nonneg.2 hr.1)
    have i : ∫ v in s..r, Real.cot (y v / 2) =
        ∫ v in (0 : ℝ)..r - s, drf n n (pathSol (drf n n) m (incr U s) v) := by
      have := intervalIntegral.integral_comp_add_left (a := 0) (b := r - s)
        (fun v => Real.cot (y v / 2)) s
      rw [add_zero, add_sub_cancel] at this
      rw [← this]
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [uIcc_of_le (sub_nonneg.2 hr.1)] at hv
      have hv' : s + v ∈ Icc s t := ⟨by linarith [hv.1], by linarith [hv.2, hr.2]⟩
      have h1 := hPm _ hv'
      have h2 : P U n n s (s + v) m = pathSol (drf n n) m (incr U s) v := by
        unfold P; rw [add_sub_cancel_left]
      show Real.cot (P U n n s (s + v) m / 2) = _
      rw [h2] at h1 ⊢
      exact (drf_of_mem (δ := δ / 2) (hn.trans (by linarith)) (hn.trans (by linarith)) h1).symm
    rw [i]
    show pathSol (drf n n) m (incr U s) (r - s) = _
    rw [e]
    simp only [incr, add_sub_cancel]
  · rw [← hPx r hr]
    exact P_cmp hU (fun _ => le_rfl) hr.1 hle
  · rw [← hPx r hr]
    exact P_cmp hU (fun _ => le_rfl) hr.1 hle

theorem Sol.strict {s t x x' δ : ℝ} {z z' : ℝ → ℝ} (h : Sol U s t x z) (h' : Sol U s t x' z')
    (hst : s ≤ t) (hδ : 0 < δ) (hδπ : δ < π) (hm : ∀ r ∈ Icc s t, z r ∈ Icc δ (2 * π - δ))
    (hm' : ∀ r ∈ Icc s t, z' r ∈ Icc δ (2 * π - δ)) (hle : ∀ r ∈ Icc s t, z r ≤ z' r)
    (hx : x < x') : z t < z' t := by
  obtain ⟨K, hK⟩ : ∃ K, LipschitzOnWith K (fun v => Real.cot (v / 2)) (Icc δ (2 * π - δ)) :=
    ⟨_, lipschitzOnWith_cot_half hδ hδπ⟩
  set D : ℝ → ℝ := fun r => z' r - z r with hD
  set g : ℝ → ℝ := fun r => Real.cot (z' r / 2) - Real.cot (z r / 2) with hg
  have hcot : ∀ w : ℝ → ℝ, ContinuousOn w (Icc s t) → (∀ r ∈ Icc s t, w r ∈ Icc δ (2 * π - δ)) →
      ContinuousOn (fun r => Real.cot (w r / 2)) (Icc s t) := fun w hw hwm =>
    hK.continuousOn.comp hw hwm
  have hgc : ContinuousOn g (Icc s t) := (hcot z' h'.1 hm').sub (hcot z h.1 hm)
  have hDeq : ∀ r ∈ Icc s t, D r = (x' - x) + ∫ v in s..r, g v := by
    intro r hr
    have i1 : IntervalIntegrable (fun v => Real.cot (z' v / 2)) volume s r :=
      ((hcot z' h'.1 hm').mono (Icc_subset_Icc le_rfl hr.2)).intervalIntegrable_of_Icc hr.1
    have i2 : IntervalIntegrable (fun v => Real.cot (z v / 2)) volume s r :=
      ((hcot z h.1 hm).mono (Icc_subset_Icc le_rfl hr.2)).intervalIntegrable_of_Icc hr.1
    simp only [hD, hg]
    rw [intervalIntegral.integral_sub i1 i2, h.2.2 r hr, h'.2.2 r hr]
    ring
  set E : ℝ → ℝ := fun r => ((x' - x) + ∫ v in s..r, g v) * Real.exp (K * r) with hE
  have hder : ∀ r ∈ Ioo s t, HasDerivAt E ((g r + K * D r) * Real.exp (K * r)) r := by
    intro r hr
    have hrI : r ∈ Icc s t := Ioo_subset_Icc_self hr
    have hn : Icc s t ∈ 𝓝 r := Icc_mem_nhds hr.1 hr.2
    have h1 : HasDerivAt (fun r => ∫ v in s..r, g v) (g r) r :=
      intervalIntegral.integral_hasDerivAt_right
        ((hgc.mono (Icc_subset_Icc le_rfl hr.2.le)).intervalIntegrable_of_Icc hr.1.le)
        ((hgc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr)
        (hgc.continuousAt hn)
    have h2 : HasDerivAt (fun r => Real.exp (K * r)) (Real.exp (K * r) * K) r := by
      have := ((hasDerivAt_id r).const_mul (K : ℝ)).exp
      simpa using this
    have h3 := (h1.const_add (x' - x)).mul h2
    refine h3.congr_deriv ?_
    rw [hDeq r hrI]
    ring
  have hEc : ContinuousOn E (Icc s t) := by
    refine ContinuousOn.mul (continuousOn_const.add ?_) (Continuous.continuousOn (by fun_prop))
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := g) (a := s)
      (b := t) (by rw [uIcc_of_le hst]; exact hgc.integrableOn_Icc)
    rwa [uIcc_of_le hst] at this
  have hmono : MonotoneOn E (Icc s t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun r => (g r + K * D r) * Real.exp (K * r))
      (convex_Icc s t) hEc (fun r hr => ?_) (fun r hr => ?_)
    · rw [interior_Icc] at hr ⊢
      exact (hder r hr).hasDerivWithinAt
    · rw [interior_Icc] at hr
      have hrI : r ∈ Icc s t := Ioo_subset_Icc_self hr
      refine mul_nonneg ?_ (Real.exp_pos _).le
      have h1 := hK.dist_le_mul _ (hm' r hrI) _ (hm r hrI)
      have h2 := hle r hrI
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h2)] at h1
      have := neg_le_of_abs_le h1
      simp only [hg, hD]
      linarith
  have h1 := hmono ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  have h2 : 0 < E s := by
    simp only [hE, intervalIntegral.integral_same, add_zero]
    exact mul_pos (sub_pos.2 hx) (Real.exp_pos _)
  have h3 : 0 < D t * Real.exp (K * t) := by
    have h4 := hDeq t ⟨hst, le_rfl⟩
    rw [h4]
    exact h2.trans_le h1
  exact sub_pos.1 (pos_of_mul_pos_left h3 (Real.exp_pos _).le)

/-! ## The separator -/

def cutv (U : ℝ → ℝ) (t : ℝ) : ℝ := ⨆ n : ℕ, F U (t - n) t 0

theorem zero_mem : (0 : ℝ) ∈ Icc 0 (2 * π) := ⟨le_rfl, by positivity⟩

theorem F0_anti (hU : Continuous U) {r r' t : ℝ} (h : r ≤ r') (h' : r' ≤ t) :
    F U r' t 0 ≤ F U r t 0 := by
  rw [F_flow hU h h' 0]
  exact F_mono hU h' (F_range hU h zero_mem).1

theorem tendsto_cutv (hU : Continuous U) (t : ℝ) :
    Tendsto (fun n : ℕ => F U (t - n) t 0) atTop (𝓝 (cutv U t)) := by
  have hn : ∀ n : ℕ, t - n ≤ t := fun n => by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  refine tendsto_atTop_ciSup (fun a b hab => ?_) ⟨2 * π, ?_⟩
  · have : (a : ℝ) ≤ b := by exact_mod_cast hab
    exact F0_anti hU (by linarith) (hn a)
  · rintro _ ⟨n, rfl⟩
    exact (F_range hU (hn n) zero_mem).2

theorem cutv_mem (hU : Continuous U) (t : ℝ) : cutv U t ∈ Icc 0 (2 * π) := by
  refine isClosed_Icc.mem_of_tendsto (tendsto_cutv hU t) (Eventually.of_forall fun n => ?_)
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact F_range hU (by linarith) zero_mem

theorem cutv_flow (hU : Continuous U) {s t : ℝ} (hst : s ≤ t) :
    cutv U t = F U s t (cutv U s) := by
  have hn : ∀ n : ℕ, s - n ≤ s := fun n => by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have h1 : Tendsto (fun n : ℕ => F U (s - n) t 0) atTop (𝓝 (F U s t (cutv U s))) := by
    refine (((F_cont hU hst).tendsto _).comp (tendsto_cutv hU s)).congr fun n => ?_
    exact (F_flow hU (hn n) hst 0).symm
  refine le_antisymm ?_ ?_
  · refine le_of_tendsto' (tendsto_cutv hU t) fun k => ?_
    refine ge_of_tendsto h1 ?_
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    filter_upwards [eventually_ge_atTop ⌈(k : ℝ) + s - t⌉₊] with n hn'
    have := (Nat.le_ceil ((k : ℝ) + s - t)).trans (Nat.cast_le.2 hn')
    exact F0_anti hU (by linarith) (by linarith)
  · refine le_of_tendsto' h1 fun k => ?_
    refine ge_of_tendsto (tendsto_cutv hU t) ?_
    filter_upwards [eventually_ge_atTop ⌈(k : ℝ) + t - s⌉₊] with n hn'
    have := (Nat.le_ceil ((k : ℝ) + t - s)).trans (Nat.cast_le.2 hn')
    exact F0_anti hU (by linarith) ((hn k).trans hst)

theorem continuous_cutv (hU : Continuous U) : Continuous (cutv U) := by
  have hπ := Real.pi_pos
  refine Metric.continuous_iff.2 fun t₀ δ hδ => ?_
  set ε := min (δ / 4) 1 with hε
  have hε0 : 0 < ε := lt_min (by positivity) one_pos
  have hεπ : ε < π := (min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three])
  have hC : 0 ≤ Real.cot (ε / 2) := by
    have := cot_half_anti hε0 hεπ.le (by linarith)
    rwa [cot_pi_half] at this
  obtain ⟨η, hη, hU'⟩ := Metric.continuous_iff.1 hU t₀ (δ / 8) (by positivity)
  set η' := min (η / 2) (δ / (4 * (Real.cot (ε / 2) + 1))) with hη'
  have hη'0 : 0 < η' := lt_min (by positivity) (by positivity)
  refine ⟨η', hη'0, fun t ht => ?_⟩
  have key : ∀ a b : ℝ, a ≤ b → |a - t₀| < η' ∨ a = t₀ → |b - t₀| < η' ∨ b = t₀ → b - a < η' →
      |cutv U b - cutv U a| < δ := by
    intro a b hab ha hb hlen
    have hin : ∀ c, |c - t₀| < η' ∨ c = t₀ → t₀ - η' ≤ c ∧ c ≤ t₀ + η' := by
      rintro c (hc | rfl)
      · rw [abs_lt] at hc; exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
      · exact ⟨by linarith, by linarith⟩
    have hosc : ∀ r ∈ Icc a b, ∀ r' ∈ Icc a b, |U r - U r'| ≤ δ / 4 := by
      intro r hr r' hr'
      have hclose : ∀ c ∈ Icc a b, |U c - U t₀| < δ / 8 := by
        intro c hc
        have h1 := (hin a ha).1
        have h2 := (hin b hb).2
        have h3 : η' ≤ η / 2 := min_le_left _ _
        have := hU' c (by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [hc.1], by linarith [hc.2]⟩)
        rwa [Real.dist_eq] at this
      have h1 := abs_lt.1 (hclose r hr)
      have h2 := abs_lt.1 (hclose r' hr')
      rw [abs_le]
      exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    have h1 := F_near hU hab hε0 hεπ (cutv_mem hU a) hosc
    rw [← cutv_flow hU hab] at h1
    have h2 : Real.cot (ε / 2) * (b - a) ≤ δ / 4 := by
      have h3 : b - a ≤ δ / (4 * (Real.cot (ε / 2) + 1)) := hlen.le.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h3
      nlinarith [sub_nonneg.2 hab]
    have h4 : ε ≤ δ / 4 := min_le_left _ _
    linarith
  rw [Real.dist_eq] at ht ⊢
  rcases le_total t₀ t with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)] at ht
    exact key t₀ t h (Or.inr rfl) (Or.inl (by rwa [abs_of_nonneg (sub_nonneg.2 h)])) ht
  · rw [abs_of_nonpos (sub_nonpos.2 h)] at ht
    rw [abs_sub_comm]
    exact key t t₀ h (Or.inl (by rwa [abs_of_nonpos (sub_nonpos.2 h)])) (Or.inr rfl) (by linarith)

/-! ## Passivity -/

theorem oldPoint_of_sol (hU : Continuous U) {e : PlaneRay} (he : e.U = U) {s t x : ℝ} {z : ℝ → ℝ}
    (h : Sol U s t x z) (hst : s ≤ t) : e.oldPoint s t x (z t) := by
  have hcot : ContinuousOn (fun v => Real.cot (z v / 2)) (Icc s t) := by
    obtain ⟨δ, hδ, hm⟩ := h.margin hst
    have hδ' : 0 < min δ 1 := lt_min hδ one_pos
    have hδπ : min δ 1 < π := (min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three])
    refine (lipschitzOnWith_cot_half hδ' hδπ).continuousOn.comp h.1 fun r hr => ?_
    have := hm r hr
    have := min_le_left δ 1
    exact ⟨by linarith [(hm r hr).1], by linarith [(hm r hr).2]⟩
  set g : ℝ → ℝ := fun r => x - U s + ∫ v in s..r, Real.cot (z v / 2) with hg
  have hgz : ∀ r ∈ Icc s t, g r + U r = z r := fun r hr => by
    rw [h.2.2 r hr]; simp only [hg]; ring
  refine ⟨g, ?_, ?_, fun r hr => ?_⟩
  · simp only [hg, he, intervalIntegral.integral_same]; ring
  · rw [he]; exact hgz t ⟨hst, le_rfl⟩
  · rw [he, hgz r hr]
    refine ⟨h.2.1 r hr, ?_⟩
    have : Fact (r ∈ Icc s t) := ⟨hr⟩
    refine HasDerivWithinAt.const_add _ ?_
    exact intervalIntegral.integral_hasDerivWithinAt_right
      ((hcot.mono (Icc_subset_Icc le_rfl hr.2)).intervalIntegrable_of_Icc hr.1)
      (hcot.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r) (hcot r hr)

theorem sol_of_oldPoint (hU : Continuous U) {e : PlaneRay} (he : e.U = U) {s t x y : ℝ}
    (h : e.oldPoint s t x y) (hst : s ≤ t) : ∃ z, Sol U s t x z ∧ z t = y := by
  obtain ⟨g, hs, ht, hg⟩ := h
  rw [he] at hs ht hg
  have hgc : ContinuousOn g (Icc s t) := fun r hr => (hg r hr).2.continuousWithinAt
  have hzc : ContinuousOn (fun r => g r + U r) (Icc s t) := hgc.add hU.continuousOn
  have hcot : ContinuousOn (fun r => Real.cot ((g r + U r) / 2)) (Icc s t) := by
    intro r hr
    have h1 := (hg r hr).1
    have hsin : Real.sin ((g r + U r) / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [h1.1])
        (by have := h1.2; unfold fullTurn at this; linarith)).ne'
    have : ContinuousAt Real.cot ((g r + U r) / 2) := by
      have e1 : Real.cot = fun v => Real.cos v / Real.sin v := by
        funext v; exact Real.cot_eq_cos_div_sin v
      rw [e1]
      exact Real.continuous_cos.continuousAt.div Real.continuous_sin.continuousAt hsin
    have h2 : ContinuousWithinAt (fun v => (g v + U v) / 2) (Icc s t) r := (hzc r hr).div_const 2
    exact this.comp_continuousWithinAt (f := fun v => (g v + U v) / 2) h2
  refine ⟨fun r => g r + U r, ⟨hzc, fun r hr => (hg r hr).1, fun r hr => ?_⟩, ht⟩
  have h1 : ∫ v in s..r, Real.cot ((g v + U v) / 2) = g r - g s := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
      (hgc.mono (Icc_subset_Icc le_rfl hr.2)) (fun v hv => ?_)
      ((hcot.mono (Icc_subset_Icc le_rfl hr.2)).intervalIntegrable_of_Icc hr.1)
    have hv' : v ∈ Ioo s t := ⟨hv.1, hv.2.trans_le hr.2⟩
    exact (hg v (Ioo_subset_Icc_self hv')).2.hasDerivAt (Icc_mem_nhds hv'.1 hv'.2)
  dsimp only
  rw [h1]
  linarith

theorem sol_limit (hU : Continuous U) {s t x η : ℝ} (hst : s ≤ t) (hη : 0 < η) (hηπ : η < π)
    {a : ℕ → ℝ} {y : ℕ → ℝ → ℝ} (hy : ∀ k, Sol U s t (a k) (y k))
    (hm : ∀ k, ∀ r ∈ Icc s t, y k r ∈ Icc η (2 * π - η))
    (ha : ∀ r ∈ Icc s t, Tendsto (fun k => y k r) atTop (𝓝 (F U s r x)))
    (hax : Tendsto a atTop (𝓝 x)) : Sol U s t x (fun r => F U s r x) := by
  obtain ⟨K, hK⟩ : ∃ K, LipschitzOnWith K (fun v => Real.cot (v / 2)) (Icc η (2 * π - η)) :=
    ⟨_, lipschitzOnWith_cot_half hη hηπ⟩
  have hGm : ∀ r ∈ Icc s t, F U s r x ∈ Icc η (2 * π - η) := fun r hr =>
    isClosed_Icc.mem_of_tendsto (ha r hr) (Eventually.of_forall fun k => hm k r hr)
  have hint : ∀ r ∈ Icc s t, Tendsto (fun k => ∫ v in s..r, Real.cot (y k v / 2)) atTop
      (𝓝 (∫ v in s..r, Real.cot (F U s v x / 2))) := by
    intro r hr
    have hsub : uIoc s r ⊆ Icc s t := by
      rw [uIoc_of_le hr.1]
      exact Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl hr.2)
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => Real.cot (η / 2)) (Eventually.of_forall fun k => ?_)
      (Eventually.of_forall fun k => Eventually.of_forall fun v hv => ?_)
      intervalIntegrable_const (Eventually.of_forall fun v hv => ?_)
    · exact ((hK.continuousOn.comp (hy k).1 (hm k)).mono hsub).aestronglyMeasurable
        measurableSet_uIoc
    · rw [Real.norm_eq_abs]
      exact abs_cot_half_le_of_mem hη hηπ (hm k v (hsub hv))
    · exact (hK.continuousOn.continuousWithinAt (hGm v (hsub hv))).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨ha v (hsub hv), Eventually.of_forall fun k =>
          hm k v (hsub hv)⟩)
  have heq : ∀ r ∈ Icc s t, F U s r x = x + (U r - U s) + ∫ v in s..r, Real.cot (F U s v x / 2) := by
    intro r hr
    refine tendsto_nhds_unique (ha r hr) (((hax.add_const _).add (hint r hr)).congr fun k => ?_)
    exact ((hy k).2.2 r hr).symm
  refine ⟨?_, fun r hr => ?_, heq⟩
  · have hu : TendstoUniformlyOn (fun k r => y k r) (fun r => F U s r x) atTop (Icc s t) := by
      refine Metric.tendstoUniformlyOn_iff.2 fun δ hδ => ?_
      have hax' := Metric.tendsto_nhds.1 hax δ hδ
      filter_upwards [hax'] with k hk
      intro r hr
      rw [Real.dist_eq, abs_sub_comm, ← F_solr hU (hy k) hr]
      rw [Real.dist_eq] at hk
      exact (F_lip hU hr.1 (a k) x).trans_lt hk
    exact hu.continuousOn (Eventually.of_forall fun k => (hy k).1).frequently
  · have := hGm r hr
    exact ⟨by linarith [this.1], by linarith [this.2]⟩

end IGBlueprint.Piece.Sep

end PartSep

end PartsAll
