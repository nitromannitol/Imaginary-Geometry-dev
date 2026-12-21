import IGBlueprint.Lib.N24_2CanonOpening
import IGBlueprint.Lib.N24_1DiskSurvival
import IGBlueprint.Lib.N21_1DiskRestartRandomTest
import IGBlueprint.Lib.N24_1MeasurableCut
import IGBlueprint.Lib.N21_1ParamWord
import IGBlueprint.Lib.N21_1PairCodeRest
import IGBlueprint.Lib.N21_2DiskRechartRead
import IGBlueprint.Lib.N2_3Graph

/-! # Node 24.2 (Board-only draft): Jointly measurable canonical opening, rechart reader, and `iterDecode`

Connects all four Node 24.2 board modules (`N24_2CanonOpening`, `N24_2StepDecode`,
`N24_2RestartInvariance`, `N24_2Assembly`) into the complete end-to-end iterative proof:
1. `measurable_canonPoleIdx`, `measurable_canonInv`, `measurable_canonTimeM`: joint measurability
   of `canonOpening` and `(a', r) ↦ timeM (canonOpening a') r` via `N21_1Pair.measurable_word_of_fixedLength`.
2. `measurable_atCut_joint`: joint measurability of `(a', c, t) ↦ (decodeRadial c).atCut a' t`.
3. `exists_jointly_measurable_disk_rechart_read`: generalizes `N21_2.exists_disk_rechart_read` from
   fixed `t` to jointly measurable `(PCode × ℝ≥0) × DiskField → DiskField` for arbitrary
   `(α, σ, b) = (a.strength q, chi q, b)`.
4. `iterDecode` (`Nat.rec`) + induction on `n : ℕ` using `RestartInvarianceProp` and
   `exists_jointly_measurable_universal_decoder`: proves that ONE measurable `F : DiskField → Radial`
   (`glueRadial`) recovers `x.1` from `x.2` almost surely under EVERY `J` with `DiskSurvival q b C a J`,
   discharging `Recovers J Prod.snd Prod.fst ∧ J = diskK q b C a` (`n24_2`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N24_2

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1 IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.RMk LQGMetric
open InteractingSLE.Sec2.Assembly (PCode enc)

/-! ### Joint measurability of `canonPoleIdx`, `(canonOpening a).inv`, `timeM (canonOpening a)`, and `atCut` -/

theorem measurable_canonPoleIdx : Measurable canonPoleIdx := by
  refine measurable_word_of_fixedLength fun N => ?_
  refine measurable_to_countable' fun k => ?_
  have hpred (m : ℕ) : MeasurableSet {u : ParamWord N |
      m ≤ N ∧ ∀ i : Fin N, cis (u.2 i).1 ≠ cis u.1 * star ((m : ℂ) + Complex.I) / ((m : ℂ) + Complex.I)} := by
    refine (MeasurableSet.const _).inter (MeasurableSet.iInter fun i => ?_)
    have hm1 : Measurable fun u : ParamWord N => cis (u.2 i).1 :=
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_id).mul continuous_const)).measurable.comp
        (measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd))
    have hm2 : Measurable fun u : ParamWord N => cis u.1 * star ((m : ℂ) + Complex.I) / ((m : ℂ) + Complex.I) :=
      (((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_id).mul continuous_const)).measurable.comp
        measurable_fst).mul_const _).div_const _
    exact (measurableSet_eq_fun hm1 hm2).compl
  have heq : (canonPoleIdx ∘ paramWord N) ⁻¹' {k} =
      {u : ParamWord N | k ≤ N ∧ ∀ i : Fin N, cis (u.2 i).1 ≠ cis u.1 * star ((k : ℂ) + Complex.I) / ((k : ℂ) + Complex.I)} ∩
      ⋂ j : Fin k, {u : ParamWord N | j.1 ≤ N ∧ ∀ i : Fin N, cis (u.2 i).1 ≠ cis u.1 * star ((j.1 : ℂ) + Complex.I) / ((j.1 : ℂ) + Complex.I)}ᶜ := by
    ext u
    simp only [mem_preimage, Function.comp_apply, mem_singleton_iff, canonPoleIdx, Nat.find_eq_iff,
      mem_inter_iff, mem_setOf_eq, mem_iInter, mem_compl_iff]
    have hiff_m (m : ℕ) : (m ≤ (paramWord N u).data.length ∧ ∀ i : (paramWord N u).Idx,
        cis ((paramWord N u).v i) ≠ cis (paramWord N u).w * star ((m : ℂ) + Complex.I) / ((m : ℂ) + Complex.I)) ↔
        (m ≤ N ∧ ∀ i : Fin N, cis (u.2 i).1 ≠ cis u.1 * star ((m : ℂ) + Complex.I) / ((m : ℂ) + Complex.I)) := by
      simp only [paramWord_length, paramWord, CircleWord.v, CircleWord.w]
      constructor
      · rintro ⟨hm, hall⟩; refine ⟨hm, fun i => by simpa using hall ⟨i.1, by simp [i.2]⟩⟩
      · rintro ⟨hm, hall⟩; refine ⟨hm, fun i => by simpa using hall ⟨i.1, by simpa using i.2⟩⟩
    rw [hiff_m k]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun j hj => h2 j.1 j.2 ((hiff_m j.1).2 hj)⟩,
      fun ⟨h1, h2⟩ => ⟨h1, fun j hj h' => h2 ⟨j, hj⟩ ((hiff_m j).1 h')⟩⟩
  rw [heq]
  exact (hpred k).inter (MeasurableSet.iInter fun j => (hpred j.1).compl)

theorem measurable_canonInv : Measurable (fun p : CircleWord × ℂ => (canonOpening p.1).inv p.2) := by
  have hz_m : Measurable fun a : CircleWord => (canonOpening a).z :=
    ((Complex.continuous_ofReal.measurable.comp (measurable_from_top.comp measurable_canonPoleIdx)).add_const Complex.I)
  have hP_m : Measurable fun a : CircleWord => (canonOpening a).poleImage := by
    unfold Opening.poleImage
    have hcis_m : Measurable fun a : CircleWord => cis a.w :=
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_id).mul continuous_const)).measurable.comp
        measurable_cw
    exact (hcis_m.mul (Complex.continuous_conj.measurable.comp hz_m)).div hz_m
  unfold Opening.inv
  exact ((measurable_snd.mul ((Complex.continuous_conj.measurable.comp hz_m).comp measurable_fst)).sub
    ((hP_m.mul hz_m).comp measurable_fst)).div (measurable_snd.sub (hP_m.comp measurable_fst))

theorem measurable_canonTimeM :
    Measurable (fun p : CircleWord × Radial => timeM (canonOpening p.1) p.2) := by
  refine measurable_of_Iio fun a => ?_
  let cap : ℝ≥0 := (Real.log 2 + 1).toNNReal
  have heq : (fun p : CircleWord × Radial => timeM (canonOpening p.1) p.2) ⁻¹' Iio a =
      ({p : CircleWord × Radial | cap < a} ∪
        ⋃ (b : ℚ) (_ : 0 ≤ b ∧ (b : ℝ) < (a : ℝ)),
          ⋂ n : ℕ, ⋃ (q : ℚ) (_ : 0 ≤ q ∧ (q : ℝ) ≤ (b : ℝ)),
            {p : CircleWord × Radial | (1 / 16 : ℝ) - 1 / ((n : ℝ) + 1) <
              ‖(canonOpening p.1).inv (N20_1T.tipM (q : ℝ).toNNReal p.2.W)‖}) := by
    ext ⟨w, r⟩
    simp only [mem_preimage, mem_Iio, mem_union, mem_setOf_eq, mem_iUnion, mem_iInter, exists_prop]
    have hR : (canonOpening w).R = 1 / 16 := rfl
    have hne : (insert cap {x : ℝ≥0 | ∀ n : ℕ, ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) ≤ (x : ℝ) ∧
        (canonOpening w).R - 1 / ((n : ℝ) + 1) < ‖(canonOpening w).inv (N20_1T.tipM (q : ℝ).toNNReal r.W)‖}).Nonempty :=
      ⟨cap, mem_insert _ _⟩
    rw [timeM, csInf_lt_iff (OrderBot.bddBelow _) hne]
    simp_rw [hR]
    constructor
    · rintro ⟨x, hx, hxa⟩
      rcases mem_insert_iff.1 hx with rfl | hxS
      · exact Or.inl hxa
      · right
        obtain ⟨b, hxb, hba⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 hxa)
        have hb0 : (0 : ℚ) ≤ b := by exact_mod_cast (x.2.trans hxb.le)
        refine ⟨b, ⟨hb0, hba⟩, fun n => ?_⟩
        obtain ⟨q, hq0, hqx, hqn⟩ := hxS n
        exact ⟨q, hq0, hqx.trans hxb.le, hqn⟩
    · rintro (hcap | ⟨b, ⟨hb0, hba⟩, hb⟩)
      · exact ⟨cap, mem_insert _ _, hcap⟩
      · have hb_nn : ((b : ℝ).toNNReal : ℝ) = (b : ℝ) := Real.coe_toNNReal _ (by exact_mod_cast hb0)
        refine ⟨(b : ℝ).toNNReal, mem_insert_of_mem _ fun n => ?_,
          NNReal.coe_lt_coe.1 (by rwa [hb_nn])⟩
        obtain ⟨q, hq0, hqb, hqn⟩ := hb n
        exact ⟨q, hq0, by rwa [hb_nn], hqn⟩
  rw [heq]
  refine (MeasurableSet.const _).union (MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ => ?_)
  have hnorm_m : Measurable fun p : CircleWord × Radial =>
      ‖(canonOpening p.1).inv (N20_1T.tipM (q : ℝ).toNNReal p.2.W)‖ :=
    (measurable_canonInv.comp (measurable_fst.prodMk
      ((N20_1T.measurable_tipM _).comp (N20_1T.measurable_W.comp measurable_snd)))).norm
  exact measurableSet_lt measurable_const hnorm_m

/-- Joint measurability of `(a', c, t) ↦ (decodeRadial c).atCut a' t` across arbitrary `CircleWord`s. -/
theorem measurable_atCut_joint :
    Measurable (fun p : CircleWord × RadialCode × ℝ≥0 => (decodeRadial p.2.1).atCut p.1 p.2.2) := by
  -- Partition by `N = p.1.data.length` using `measurable_wordLength` and `readParamWord N`!
  let fN (N : ℕ) (p : CircleWord × RadialCode × ℝ≥0) : CircleWord :=
    paramWord N ((decodeRadial p.2.1).W p.2.2,
      fun i : Fin N => ((decodeRadial p.2.1).V i.1 p.2.2, ((readParamWord N p.1).2 i).2.1, ((readParamWord N p.1).2 i).2.2))
  have hfN_m (N : ℕ) : Measurable (fN N) := by
    refine (measurable_paramWord N).comp ((measurable_decodeRadial_W.comp measurable_snd).prodMk
      (measurable_pi_lambda _ fun i => ?_))
    have hV : Measurable fun p : CircleWord × RadialCode × ℝ≥0 => (decodeRadial p.2.1).V i.1 p.2.2 :=
      (measurable_decodeRadial_V i.1).comp measurable_snd
    have hu : Measurable fun p : CircleWord × RadialCode × ℝ≥0 => (readParamWord N p.1).2 i :=
      (measurable_pi_apply i).comp (measurable_snd.comp ((measurable_readParamWord N).comp measurable_fst))
    exact hV.prodMk ((measurable_fst.comp (measurable_snd.comp hu)).prodMk
      (measurable_snd.comp (measurable_snd.comp hu)))
  have heq : (fun p : CircleWord × RadialCode × ℝ≥0 => (decodeRadial p.2.1).atCut p.1 p.2.2) =
      fun p => fN p.1.data.length p := by
    funext ⟨a, c, t⟩
    have hread := paramWord_read a.data.length (a := a) rfl
    change CircleWord.mk ((decodeRadial c).W t) (List.ofFn fun i : a.Idx => ((decodeRadial c).V i.1 t, a.ρ i, a.turns i)) =
      CircleWord.mk ((decodeRadial c).W t) (List.ofFn fun i : Fin a.data.length =>
        ((decodeRadial c).V i.1 t, ((readParamWord a.data.length a).2 i).2.1, ((readParamWord a.data.length a).2 i).2.2))
    congr 1; refine congrArg List.ofFn (funext fun i => ?_)
    simp [readParamWord, CircleWord.ρ, CircleWord.turns, List.getElem?_eq_getElem i.2]
  rw [heq]
  intro S hS
  have hU : (fun p : CircleWord × RadialCode × ℝ≥0 => fN p.1.data.length p) ⁻¹' S =
      ⋃ N : ℕ, {p | p.1.data.length = N} ∩ fN N ⁻¹' S := by
    ext p; simp
  rw [hU]
  exact MeasurableSet.iUnion fun N =>
    ((measurable_wordLength.comp measurable_fst) (measurableSet_singleton N)).inter (hfN_m N hS)

/-! ### Jointly measurable `rechart` reader in `((PCode × ℝ≥0), DiskField)` -/

/-- Generalizes `N21_2.exists_disk_rechart_read` from fixed `t` to jointly measurable `(c, t, h)`:
for fixed constants `(α, σ, b)`, there is ONE jointly measurable `F : (PCode × ℝ≥0) × DiskField → DiskField`
such that for EVERY continuous `r`, EVERY `t : ℝ≥0`, and EVERY `h : DiskField`,
`F ((enc r.W, t), h) = r.rechart α σ b t h`. -/
theorem exists_jointly_measurable_rechart_read (a : CircleWord) (q b : ℝ) :
    ∃ F : (PCode × ℝ≥0) × DiskField → DiskField, Measurable F ∧
      ∀ (r : Radial), Continuous r.W → ∀ (t : ℝ≥0) (h : DiskField),
        F ((enc r.W, t), h) = r.rechart (a.strength q) (chi q) b t h := by
  let α := a.strength q
  let σ := chi q
  let X (c : PCode) : Radial := ⟨decodeAngle c, fun _ _ => 0, ⊤⟩
  -- For fixed `z ∈ D`, `(c, t) ↦ radialInv (decodeAngle c) t z` is Carathéodory (measurable in `c`, continuous in `t`),
  -- hence jointly measurable on `PCode × ℝ≥0` (limit of dyadic-in-`t` piecewise-constant measurable maps)!
  have hradInv_m : ∀ z ∈ D, Measurable (fun p : PCode × ℝ≥0 => radialInv (decodeAngle p.1) p.2 z) := by
    intro z hz
    -- Approximate `t` by dyadic `d_n t = ⌊t * 2^n⌋ / 2^n → t`
    let dn (n : ℕ) (t : ℝ≥0) : ℝ≥0 := ((⌊(t : ℝ) * (2 : ℝ) ^ n⌋₊ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n
    have hdn_tend (t : ℝ≥0) : Tendsto (fun n => dn n t) atTop (𝓝 t) := by
      rw [← NNReal.tendsto_coe]
      have hle (n : ℕ) : (dn n t : ℝ) ≤ (t : ℝ) := by
        simp only [dn, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
        exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)).2 (Nat.floor_le (by positivity))
      have hge (n : ℕ) : (t : ℝ) - (2 : ℝ)⁻¹ ^ n ≤ (dn n t : ℝ) := by
        simp only [dn, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
        have h1 : (t : ℝ) * 2 ^ n - 1 < (⌊(t : ℝ) * 2 ^ n⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one ((t : ℝ) * 2 ^ n)]
        have hpos : (0 : ℝ) < 2 ^ n := by positivity
        rw [le_div_iff₀ hpos]
        have hmul : (2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n = 1 := by rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
        nlinarith
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds hge hle
      simpa using tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num) : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0))
    have hmeas_fixed (t₀ : ℝ≥0) : Measurable (fun c : PCode => radialInv (decodeAngle c) t₀ z) := by
      let R (c : PCode) : C(ℝ≥0, ℝ) := ⟨decodeAngle c, continuous_decodeAngle c⟩
      have hRm : Measurable R := ContinuousMap.measurable_iff_eval.2 fun s =>
        (measurable_pi_apply s).comp measurable_decodeAngle
      exact (N20_1T.continuous_radialInv_point t₀ (mem_ball_zero_iff.1 hz)).measurable.comp hRm
    have hstep_m (n : ℕ) : Measurable (fun p : PCode × ℝ≥0 => radialInv (decodeAngle p.1) (dn n p.2) z) := by
      let kIdx : ℝ≥0 → ℕ := fun t => ⌊(t : ℝ) * (2 : ℝ) ^ n⌋₊
      have hk_m : Measurable kIdx := (fun a b hab => Nat.floor_mono
        (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hab) (by positivity)) : Monotone kIdx).measurable
      have h1 : Measurable (fun q : ℕ × PCode => radialInv (decodeAngle q.2) ((q.1 : ℝ≥0) / (2 : ℝ≥0) ^ n) z) :=
        measurable_from_prod_countable_right fun k => hmeas_fixed _
      exact h1.comp ((hk_m.comp measurable_snd).prodMk measurable_fst)
    refine measurable_of_tendsto_metrizable hstep_m (tendsto_pi_nhds.2 fun ⟨c, t⟩ => ?_)
    -- Continuity of `u ↦ radialInv (decodeAngle c) u z` at `t` from `RadGen.backward_exists` + `radialInv_stable`!
    have hcont_t : ContinuousAt (fun u : ℝ≥0 => radialInv (decodeAngle c) u z) t := by
      have hW_cont : Continuous (decodeAngle c) := continuous_decodeAngle c
      have hW1 : ContinuousOn (fun s : ℝ => decodeAngle c s.toNNReal) (Icc 0 ((t + 1 : ℝ≥0) : ℝ)) :=
        (hW_cont.comp continuous_real_toNNReal).continuousOn
      have hnorm_lt : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
      rw [Metric.continuousAt_iff]
      intro ε hε
      -- For `u` near `t`, `radialInv (decodeAngle c) u z` satisfies `radialInv W s₂ z = radialInv W s₁ (y2 s₁)`
      -- with `‖y2 s₁ - z‖ ≤ (2 / (1 - ‖z‖)) * (s₂ - s₁)`, then `N20_1T.radialInv_stable` gives Lipschitz continuity!
      let K : ℝ := 1 + 2 / ((1 - ‖z‖) * (1 - ‖z‖))
      let M : ℝ := (2 / (1 - ‖z‖)) * Real.exp (K * ((t + 1 : ℝ≥0) : ℝ))
      have hM : 0 < M := by positivity
      refine ⟨min 1 (ε / (4 * (1 + M))), by positivity, fun u hu => ?_⟩
      have h_le : ∀ (s₁ s₂ : ℝ≥0), s₁ ≤ s₂ → s₂ ≤ t + 1 →
          ‖radialInv (decodeAngle c) s₂ z - radialInv (decodeAngle c) s₁ z‖ ≤
            M * ((s₂ : ℝ) - (s₁ : ℝ)) := fun s₁ s₂ h12 h2t => by
        have hW2 := hW1.mono (Icc_subset_Icc_right (NNReal.coe_le_coe.2 h2t))
        have hW1' := hW1.mono (Icc_subset_Icc_right (NNReal.coe_le_coe.2 (h12.trans h2t)))
        obtain ⟨y2, hy2T, hy2⟩ := backward_exists hW2 hz
        have h1 : radialInv (decodeAngle c) s₂ z = y2 0 := radialInv_eq_of_solOn hW2 hz hy2 hy2T
        have hy2_sub : SolOn (decodeAngle c) 0 s₁ y2 := fun r hr =>
          ⟨(hy2 r ⟨hr.1, hr.2.trans (NNReal.coe_le_coe.2 h12)⟩).1,
           (hy2 r ⟨hr.1, hr.2.trans (NNReal.coe_le_coe.2 h12)⟩).2.mono
             (Icc_subset_Icc_right (NNReal.coe_le_coe.2 h12))⟩
        have hy2s1_D : y2 s₁ ∈ D := (hy2 s₁ ⟨s₁.2, NNReal.coe_le_coe.2 h12⟩).1
        have h1' : radialInv (decodeAngle c) s₁ (y2 s₁) = y2 0 :=
          radialInv_eq_of_solOn hW1' hy2s1_D hy2_sub rfl
        have hsub_y2 : ‖y2 s₁‖ ≤ ‖z‖ := by
          have := hy2.norm_mono ⟨s₁.2, NNReal.coe_le_coe.2 h12⟩ ⟨s₂.2, le_rfl⟩ (NNReal.coe_le_coe.2 h12)
          rwa [hy2T] at this
        have hvel : ∀ r ∈ Icc (s₁ : ℝ) (s₂ : ℝ), ‖derivWithin y2 (Icc (s₁ : ℝ) (s₂ : ℝ)) r‖ ≤ 2 / (1 - ‖z‖) := by
          intro r hr
          rcases eq_or_lt_of_le (NNReal.coe_le_coe.2 h12) with heq | hlt
          · have htriv : Icc (s₁ : ℝ) (s₂ : ℝ) = {r} := by
              rw [heq] at hr ⊢; simp [Icc_self, le_antisymm hr.2 hr.1]
            rw [htriv, derivWithin_singleton, norm_zero]; positivity
          · have hr' : r ∈ Icc 0 (s₂ : ℝ) := ⟨s₁.2.trans hr.1, hr.2⟩
            have hnorm_r : ‖y2 r‖ ≤ ‖z‖ := by
              have := hy2.norm_mono hr' ⟨s₂.2, le_rfl⟩ hr.2; rwa [hy2T] at this
            have hd := (hy2 r hr').2.mono (Icc_subset_Icc_left s₁.2)
            rw [hd.derivWithin (uniqueDiffOn_Icc hlt r hr)]
            unfold radField
            have hden : 1 - ‖z‖ ≤ ‖cis (decodeAngle c r.toNNReal) - y2 r‖ := by
              have := norm_sub_norm_le (cis (decodeAngle c r.toNNReal)) (y2 r)
              rw [norm_cis] at this; linarith
            have hnum : ‖cis (decodeAngle c r.toNNReal) + y2 r‖ ≤ 2 := by
              calc ‖cis (decodeAngle c r.toNNReal) + y2 r‖
                  ≤ ‖cis (decodeAngle c r.toNNReal)‖ + ‖y2 r‖ := norm_add_le _ _
                _ ≤ 1 + 1 := by rw [norm_cis]; linarith
                _ = 2 := by norm_num
            rw [norm_mul, norm_div]
            have hpos_den : 0 < 1 - ‖z‖ := by linarith
            calc ‖y2 r‖ * (‖cis (decodeAngle c r.toNNReal) + y2 r‖ / ‖cis (decodeAngle c r.toNNReal) - y2 r‖)
                ≤ 1 * (2 / (1 - ‖z‖)) :=
                  mul_le_mul (by linarith) (div_le_div₀ (by norm_num) hnum hpos_den hden) (by positivity) zero_le_one
              _ = 2 / (1 - ‖z‖) := one_mul _
        have hstep_dist : ‖y2 s₁ - z‖ ≤ (2 / (1 - ‖z‖)) * ((s₂ : ℝ) - (s₁ : ℝ)) := by
          rw [← hy2T, norm_sub_rev]
          have hmvt := (convex_Icc (s₁ : ℝ) (s₂ : ℝ)).norm_image_sub_le_of_norm_derivWithin_le
            (fun r hr => ((hy2 r ⟨s₁.2.trans hr.1, hr.2⟩).2.mono (Icc_subset_Icc_left s₁.2)).differentiableWithinAt)
            hvel (left_mem_Icc.2 (NNReal.coe_le_coe.2 h12)) (right_mem_Icc.2 (NNReal.coe_le_coe.2 h12))
          simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 h12))] using hmvt
        rw [h1, ← h1']
        have hstab := N20_1T.radialInv_stable hW1' hW1' hnorm_lt hsub_y2 le_rfl (ε := 0) (fun _ _ => by simp)
        simp only [mul_zero, gronwallBound_ε0, Real.coe_toNNReal _ (by positivity : 0 ≤ K)] at hstab
        calc ‖radialInv (decodeAngle c) s₁ (y2 s₁) - radialInv (decodeAngle c) s₁ z‖
            ≤ ‖y2 s₁ - z‖ * Real.exp (K * (s₁ : ℝ)) := hstab
          _ ≤ ((2 / (1 - ‖z‖)) * ((s₂ : ℝ) - (s₁ : ℝ))) * Real.exp (K * ((t + 1 : ℝ≥0) : ℝ)) :=
              mul_le_mul hstep_dist (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (h12.trans h2t)) (by positivity)))
                (Real.exp_pos _).le (by positivity)
          _ = M * ((s₂ : ℝ) - (s₁ : ℝ)) := by dsimp only [M]; ring
      rcases le_total u t with hut | htu
      · have := h_le u t hut (le_add_right le_rfl)
        rw [dist_eq_norm, norm_sub_rev]
        have hd : (t : ℝ) - (u : ℝ) < min 1 (ε / (4 * (1 + M))) := by
          rw [NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hut))] at hu; exact hu
        have hd2 : (t : ℝ) - (u : ℝ) < ε / (4 * (1 + M)) := hd.trans_le (min_le_right _ _)
        rw [lt_div_iff₀ (by positivity)] at hd2
        nlinarith [this, hM, hε]
      · have hu_le : u ≤ t + 1 := by
          rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_one]
          rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 htu))] at hu
          linarith [hu.trans_le (min_le_left _ _)]
        have := h_le t u htu hu_le
        rw [dist_eq_norm]
        have hd : (u : ℝ) - (t : ℝ) < ε / (4 * (1 + M)) := by
          rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 htu))] at hu
          exact hu.trans_le (min_le_right _ _)
        rw [lt_div_iff₀ (by positivity)] at hd
        nlinarith [this, hM, hε]
    exact hcont_t.tendsto.comp (hdn_tend t)
  -- The rest mirrors `N21_2.exists_disk_rechart_read` verbatim with `p : PCode × ℝ≥0`!
  let G (p : PCode × ℝ≥0) (z : ℂ) := if z ∈ D then radialInv (decodeAngle p.1) p.2 z else 0
  have hG (z : ℂ) : Measurable fun p : PCode × ℝ≥0 => G p z := by
    by_cases hz : z ∈ D
    · simpa [G, hz] using hradInv_m z hz
    · simpa [G, hz] using measurable_const
  choose d hdm hd using fun z => N4_6FieldRandom.exists_measurable_deriv_at hG z
  have hW (p : PCode × ℝ≥0) : ContinuousOn (fun s : ℝ => decodeAngle p.1 s.toNNReal) (Icc 0 (p.2 : ℝ)) :=
    ((continuous_decodeAngle p.1).comp continuous_real_toNNReal).continuousOn
  have hd' (z : ℂ) (hz : z ∈ D) (p : PCode × ℝ≥0) : d z p = deriv (radialInv (decodeAngle p.1) p.2) z := by
    have he : G p =ᶠ[𝓝 z] radialInv (decodeAngle p.1) p.2 :=
      Filter.mem_of_superset (RadGen.isOpen_D.mem_nhds hz) fun w hw => by simp [G, hw]
    have hdiff := ((radialInv_differentiableOn (hW p)).differentiableAt (RadGen.isOpen_D.mem_nhds hz)).congr_of_eventuallyEq he
    rw [hd z p hdiff, he.deriv_eq]
  have hlog_m : ∀ z ∈ D,
      Measurable (fun p : PCode × ℝ≥0 => logRatio D (radialInv (decodeAngle p.1) p.2) (-(p.2 : ℝ)) z) ∧
      Measurable (fun p : PCode × ℝ≥0 => logDeriv D (radialInv (decodeAngle p.1) p.2) (-(p.2 : ℝ)) z) := by
    intro z hz
    let L (p : PCode × ℝ≥0) (w : ℂ) := logRatio D (radialInv (decodeAngle p.1) p.2) (-(p.2 : ℝ)) w + (p.2 : ℂ)
    let M (p : PCode × ℝ≥0) (w : ℂ) := logDeriv D (radialInv (decodeAngle p.1) p.2) (-(p.2 : ℝ)) w + (p.2 : ℂ)
    let f (p : PCode × ℝ≥0) (w : ℂ) := (if w = 0 then d w p else G p w / w) * (Real.exp (p.2 : ℝ) : ℂ)
    let g (p : PCode × ℝ≥0) (w : ℂ) := d w p * (Real.exp (p.2 : ℝ) : ℂ)
    have hL (p : PCode × ℝ≥0) := logRatio_radialInv (hW p)
    have hM (p : PCode × ℝ≥0) := radialInv_logDeriv_spec (hW p)
    have hexp_m : Measurable fun p : PCode × ℝ≥0 => (Real.exp (p.2 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp
        (NNReal.continuous_coe.measurable.comp measurable_snd))
    have hfm (w : ℂ) (hw : w ∈ D) : Measurable fun p => f p w := by
      by_cases h0 : w = 0
      · simpa [f, h0] using (hdm w).mul hexp_m
      · simpa [f, h0] using ((hG w).div_const w).mul hexp_m
    have hgm (w : ℂ) (hw : w ∈ D) : Measurable fun p => g p w := (hdm w).mul hexp_m
    have hLm := N21_2.measurable_normalized_log (fun p => (hL p).1.continuousOn.add_const _)
      (fun p => by dsimp [L]; rw [(hL p).2.1]; simp)
      (fun p w hw => by
        dsimp [L, f]; rw [Complex.exp_add, (hL p).2.2 w hw, hd' w hw p, ← Complex.ofReal_exp]
        simp only [G, if_pos hw]; by_cases h : w = 0 <;> simp [h]) hfm hz
    have hMm := N21_2.measurable_normalized_log (fun p => (hM p).1.continuousOn.add_const _)
      (fun p => by dsimp [M]; rw [(hM p).2.1]; simp)
      (fun p w hw => by
        dsimp [M, g]; rw [Complex.exp_add, (hM p).2.2 w hw, hd' w hw p]; congr 1; exact (Complex.ofReal_exp _).symm)
      hgm hz
    have ht_m : Measurable fun p : PCode × ℝ≥0 => (p.2 : ℂ) :=
      Complex.continuous_ofReal.measurable.comp (NNReal.continuous_coe.measurable.comp measurable_snd)
    exact ⟨by simpa only [L, add_sub_cancel_right] using hLm.sub ht_m,
      by simpa only [M, add_sub_cancel_right] using hMm.sub ht_m⟩
  -- Build `ψ n (c, t)` and shift `B (c, t) z` exactly as in `N21_2.exists_disk_rechart_read`!
  choose R hRm hR using fun n => exists_diskRechartTestCode (diskGen n)
  choose ψ hψ hS hRead hP hM hCov using fun n (p : PCode × ℝ≥0) =>
    hR n (r := X p.1) (continuous_decodeAngle p.1) a q b 0 p.2
  have hψm (n : ℕ) (z : ℂ) : Measurable fun p : PCode × ℝ≥0 => ψ n p z := by
    have he : (fun p => ψ n p z) = fun p => R n (enc (decodeAngle p.1), p.2) z :=
      funext fun p => (hψ n p z).symm
    rw [he]
    exact (hRm n z).comp ((OneStrong.measurable_enc.comp (measurable_decodeAngle.comp measurable_fst)).prodMk measurable_snd)
  letI : LocallyCompactSpace D := RadGen.isOpen_D.locallyCompactSpace
  let l (p : PCode × ℝ≥0) : C(D, ℂ) :=
    ⟨fun z => logRatio D (radialInv (decodeAngle p.1) p.2) (-(p.2 : ℝ)) z,
      continuousOn_iff_continuous_restrict.1 (logRatio_radialInv (hW p)).1.continuousOn⟩
  let m (p : PCode × ℝ≥0) : C(D, ℂ) :=
    ⟨fun z => logDeriv D (radialInv (decodeAngle p.1) p.2) (-(p.2 : ℝ)) z,
      continuousOn_iff_continuous_restrict.1 (radialInv_logDeriv_spec (hW p)).1.continuousOn⟩
  have hlm : Measurable l := ContinuousMap.measurable_iff_eval.2 fun z => (hlog_m z z.2).1
  have hmm : Measurable m := ContinuousMap.measurable_iff_eval.2 fun z => (hlog_m z z.2).2
  let B (p : PCode × ℝ≥0) (z : ℂ) : ℝ :=
    if hz : z ∈ D then α * (l p ⟨z, hz⟩).im - σ * (m p ⟨z, hz⟩).im + b * (l p ⟨z, hz⟩).re else 0
  have hB : Measurable fun x : (PCode × ℝ≥0) × ℂ => B x.1 x.2 := by
    let b' (x : (PCode × ℝ≥0) × D) := α * (l x.1 x.2).im - σ * (m x.1 x.2).im + b * (l x.1 x.2).re
    have hb' : Measurable b' := by
      have h1 := continuous_eval.measurable.comp ((hlm.comp measurable_fst).prodMk measurable_snd)
      have h2 := continuous_eval.measurable.comp ((hmm.comp measurable_fst).prodMk measurable_snd)
      exact (((Complex.measurable_im.comp h1).const_mul α).sub ((Complex.measurable_im.comp h2).const_mul σ)).add
        ((Complex.measurable_re.comp h1).const_mul b)
    let I (z : ℂ) : D := if hz : z ∈ D then ⟨z, hz⟩ else ⟨0, Metric.mem_ball_self one_pos⟩
    have hI : Measurable I := Measurable.subtype_mk (by
      have he : (fun z : ℂ => (I z : ℂ)) = fun z => if z ∈ D then z else 0 := by funext z; by_cases h : z ∈ D <;> simp [I, h]
      change Measurable fun z : ℂ => (I z : ℂ); rw [he]
      exact Measurable.ite RadGen.isOpen_D.measurableSet measurable_id measurable_const)
    have he : (fun x : (PCode × ℝ≥0) × ℂ => B x.1 x.2) = fun x => if x.2 ∈ D then b' (x.1, I x.2) else 0 := by
      funext x; by_cases hx : x.2 ∈ D <;> simp [B, I, b', hx]
    rw [he]
    exact Measurable.ite (measurable_snd RadGen.isOpen_D.measurableSet) (hb'.comp (measurable_fst.prodMk (hI.comp measurable_snd))) measurable_const
  let V (x : (PCode × ℝ≥0) × DiskField) (n : ℕ) := x.2 (ψ n x.1) + ∫ z, B x.1 z * diskGen n z
  have hVm : Measurable V := by
    refine measurable_pi_lambda _ fun n => ?_
    have hInt : Measurable fun p : PCode × ℝ≥0 => ∫ z, B p z * diskGen n z :=
      ((hB.mul ((diskGen n).continuous.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right).measurable
    exact (measurable_diskRandomPairing (H := Prod.snd) measurable_snd (fun z => (hψm n z).comp measurable_fst)).add
      (hInt.comp measurable_fst)
  let F (x : (PCode × ℝ≥0) × DiskField) : DiskField := pairJInv dWin (diskGenLift (V x))
  refine ⟨F, (measurable_pairJInv dWin).comp (measurable_diskGenLift.comp hVm), fun r hr t h => ?_⟩
  let p : PCode × ℝ≥0 := (enc r.W, t)
  have hX : (X p.1).W = r.W := decodeAngle_enc hr
  have hEq (n : ℕ) : V (p, h) n = diskGenValues (r.rechart (a.strength q) (chi q) b t h) n := by
    have he := hRead n p h
    have hi : (X p.1).inv t = r.inv t := by unfold Radial.inv; rw [hX]
    have hB' : (∫ z, B p z * diskGen n z) = against (diskRechartShift (X p.1) a q b t) (diskGen n) := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ D
      · simp only [B, dif_pos hz, diskRechartShift, α, σ, l, m, p, Radial.inv, X]
        rfl
      · have hz' : z ∉ tsupport (diskGen n : ℂ → ℝ) := fun hm =>
          hz (by simpa [dWin, win, RadGen.isOpen_D.interior_eq] using (diskGen n).tsupport_subset hm)
        simp [image_eq_zero_of_notMem_tsupport hz']
    change h (ψ n p) + ∫ z, B p z * diskGen n z = (r.rechart (a.strength q) (chi q) b t h) (diskGen n)
    rw [hB', ← he]
    unfold Radial.rechart
    rw [hi]
  change pairJInv dWin (diskGenLift (V (p, h))) = _
  rw [funext hEq, diskGenLift_eval, pairJInv_pairJ]

end IGBlueprint.Lib.N24_2
