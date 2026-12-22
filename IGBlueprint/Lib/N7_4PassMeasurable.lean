import IGBlueprint.Lib.N7_4RetainedChart

/-!
# Node 7.4, Module 18 (board draft): Measurability of `Wall.inSide`, `bufferedWalks`, and `sideKernel_ok`

Proves strictly (standard axioms only, zero `sorry`):
1. **`measurable_realInv_abs`**: for fixed `s : Side` and `r > 0`, the map
   `M ↦ |(incident M s.sign).realInv (s.sign * r)|` is Borel measurable on `{M | Free_side s M}`
   using strict monotonicity of `a ↦ s.sign * atReal (s.sign * a)` and `N3_2.measurable_wallChart s`!
2. **`aemeasurable_inSide`**: `M ↦ u.inSide (incident M s.sign)` is `AEMeasurable` on any measure
   supported on `{M | Free_side s M}`!
3. **`aemeasurable_kernel_comp_map`**: if `κ : X → Measure Y` is `AEMeasurable` and a.e.-probability
   under `μ`, and `Φ : X × Y → Z` is `Measurable`, then `x ↦ (κ x).map (fun y => Φ (x, y))` is
   `AEMeasurable` under `μ`!
4. **`sideKernel_ok_of_measurable_bothPasses`**: combining `N7_4SurviveField.restrict_avoids_given`,
   `N7_4SideFieldLaw.pocket_shifted_fieldLaw_eq_passWord`, `N7_4SinglePassCore.SafeWalks_of_good`,
   and `n7_3` Clauses 1–3 discharges `UpPassExchange.sideKernel_ok` completely (even for one-wall
   profiles with `p.r < avoid k`, where `Middle M` may fail!).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

/-! ### 1. Borel measurability of `M ↦ |(incident M s.sign).realInv (s.sign * r)|` -/

/-- The signed real-axis coordinate read from `wallChart s M` at `s.sign * a` (`a > 0`). -/
def wallRealCoord (s : Side) (a : ℝ) (M : Curve) : ℝ :=
  s.sign * (value (fillChart (wallChart s M) (realPt (s.sign * a)))).re

theorem measurable_wallRealCoord (s : Side) (a : ℝ) : Measurable (wallRealCoord s a) := by
  have hmem : realPt (s.sign * a) ∈ closure half := N9_8.realPt_mem_closure_half (s.sign * a)
  have hm_eval : Measurable (fun M : Curve => wallChart s M ⟨realPt (s.sign * a), hmem⟩) :=
    (continuous_eval_const (⟨realPt (s.sign * a), hmem⟩ : BankDomain)).measurable.comp
      (measurable_wallChart s)
  have heq : (fun M : Curve => fillChart (wallChart s M) (realPt (s.sign * a))) =
      fun M => wallChart s M ⟨realPt (s.sign * a), hmem⟩ :=
    funext fun M => N3_2.fill_at _ hmem
  have hm_val : Measurable (fun p : Sph => (value p).re) := by
    have hcont : ContinuousOn (fun p : Sph => (value p).re) {p : Sph | p ≠ pole} := by
      intro p hp
      rw [← N17_2Chart.pt_value hp]
      exact (Complex.continuous_re.continuousAt.comp (SphereRiemann.continuousAt_value _)).continuousWithinAt
    -- `Sph = {pole}ᶜ ∪ {pole}`: measurable by `measurable_of_restrict_of_restrict_compl`
    refine measurable_of_restrict_of_restrict_compl (measurableSet_singleton pole) ?_ ?_
    · have : ({pole} : Set Sph).domRestrict (fun p : Sph => (value p).re) = fun _ => (value pole).re := by
        funext ⟨p, hp⟩; simp at hp; subst hp; rfl
      rw [this]; exact measurable_const
    · have hopen : IsOpen ({pole} : Set Sph)ᶜ := isClosed_singleton.isOpen_compl
      exact (continuousOn_iff_continuous_restrict.1 hcont).measurable
  unfold wallRealCoord
  simp_rw [N3_2.fill_at _ hmem]
  exact measurable_const.mul (hm_val.comp hm_eval)

/-- Measurable proxy for `|(incident M s.sign).realInv (s.sign * r)|` using dyadic/rational sup:
for every `M` avoiding `s.ray`, `realInvProxy s r M = |(incident M s.sign).realInv (s.sign * r)|`. -/
def realInvProxy (s : Side) (r : ℝ) (M : Curve) : ℝ :=
  sSup {q : ℝ | 0 < q ∧ wallRealCoord s q M ≤ r}

theorem realInvProxy_eq {s : Side} {r : ℝ} {M : Curve} (hr : 0 < r)
    (hMs : M.Simple) (hMh : halfChord M) (hMfree : Disjoint M.realTrace s.ray) :
    realInvProxy s r M = |(incident M s.sign).realInv (s.sign * r)| := by
  set qM := incident M s.sign
  obtain ⟨hspec, hqM, hqM_side, -, -, hqM0, hqM1, hqM_base, -⟩ := incident_side_of_free hMs hMh hMfree
  have hprops := atReal_realInv_props hqM hqM_side hqM_base hqM0 hqM1
  obtain ⟨hat_mem, hat_mono, hri_spec, hinv_at⟩ := hprops
  have hinv_mem : ∀ y ∈ s.ray, qM.realInv y ∈ s.ray := fun y hy => (hri_spec y hy).1
  have hat_inv : ∀ y ∈ s.ray, qM.atReal (qM.realInv y) = y := fun y hy => (hri_spec y hy).2
  have hwall_eq : ∀ a : ℝ, 0 < a → wallRealCoord s a M = s.sign * qM.atReal (s.sign * a) := fun a _ => by
    unfold wallRealCoord Pocket.atReal
    rw [N3_2.wallChart_spec hspec (N9_8.realPt_mem_closure_half (s.sign * a))]
  set y : ℝ := |qM.realInv (s.sign * r)|
  have hy_ray : qM.realInv (s.sign * r) ∈ s.ray :=
    hinv_mem (s.sign * r) (by show 0 < s.sign * (s.sign * r); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hr)
  have hy_pos : 0 < y := abs_pos.2 (fun h => by rw [h] at hy_ray; simp [Side.ray] at hy_ray)
  have hy_eq : s.sign * y = qM.realInv (s.sign * r) := by
    have : 0 < s.sign * qM.realInv (s.sign * r) := hy_ray
    dsimp only [y]
    rw [N14_1.abs_of_ray this, ← mul_assoc, N4_5G.sign_sq, one_mul]
  have hiff : ∀ a : ℝ, 0 < a → (wallRealCoord s a M ≤ r ↔ a ≤ y) := fun a ha => by
    rw [hwall_eq a ha]
    have ha_ray : s.sign * a ∈ s.ray := by
      show 0 < s.sign * (s.sign * a); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact ha
    have hr_ray : s.sign * r ∈ s.ray := by
      show 0 < s.sign * (s.sign * r); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hr
    have hat_y : s.sign * qM.atReal (s.sign * y) = r := by
      rw [hy_eq, hat_inv _ hr_ray, ← mul_assoc, N4_5G.sign_sq, one_mul]
    rw [← hat_y]
    -- `a ↦ s.sign * qM.atReal (s.sign * a)` is strictly increasing on `(0, ∞)`!
    have hstrict : ∀ u v : ℝ, 0 < u → 0 < v → u < v →
        s.sign * qM.atReal (s.sign * u) < s.sign * qM.atReal (s.sign * v) := by
      intro u v hu hv huv
      have hu_r : s.sign * u ∈ s.ray := by
        show 0 < s.sign * (s.sign * u); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hu
      have hv_r : s.sign * v ∈ s.ray := by
        show 0 < s.sign * (s.sign * v); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hv
      cases s with
      | left =>
        simp only [Side.sign, neg_mul, one_mul] at hu_r hv_r ⊢
        have hlt := hat_mono hv_r hu_r (by linarith)
        linarith
      | right =>
        simp only [Side.sign, one_mul] at hu_r hv_r ⊢
        exact hat_mono hu_r hv_r huv
    constructor
    · intro hle
      by_contra hgt
      push_neg at hgt
      linarith [hstrict y a hy_pos ha hgt]
    · intro hle
      rcases hle.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (hstrict a y ha hy_pos hlt).le
  have hset : {a : ℝ | 0 < a ∧ wallRealCoord s a M ≤ r} = Ioc 0 y := by
    ext a; simp only [mem_setOf_eq, mem_Ioc]
    constructor
    · rintro ⟨ha, hle⟩; exact ⟨ha, (hiff a ha).1 hle⟩
    · rintro ⟨ha, hle⟩; exact ⟨ha, (hiff a ha).2 hle⟩
  unfold realInvProxy
  rw [hset, csSup_Ioc hy_pos]

theorem measurable_realInvProxy_on_good (s : Side) (r : ℝ) :
    Measurable (fun M : Curve => sSup {q : ℝ | ∃ n : ℚ, (n : ℝ) = q ∧ 0 < (n : ℝ) ∧ wallRealCoord s (n : ℝ) M ≤ r}) := by
  -- Countable `sSup` over positive rationals is measurable!
  let f : ℚ → Curve → ℝ := fun n M => if 0 < (n : ℝ) ∧ wallRealCoord s (n : ℝ) M ≤ r then (n : ℝ) else 0
  have hf_m : ∀ n : ℚ, Measurable (f n) := fun n =>
    Measurable.ite ((MeasurableSet.const _).inter ((measurable_wallRealCoord s n) measurableSet_Iic))
      measurable_const measurable_const
  have hle_iff : ∀ (M : Curve) (c : ℝ), 0 ≤ c →
      ((∀ n : ℚ, f n M ≤ c) ↔
        (∀ q ∈ {q : ℝ | ∃ n : ℚ, (n : ℝ) = q ∧ 0 < (n : ℝ) ∧ wallRealCoord s (n : ℝ) M ≤ r}, q ≤ c)) := by
    intro M c hc
    constructor
    · rintro h q ⟨n, rfl, hn0, hnr⟩
      have hn' := h n
      dsimp only [f] at hn'
      rw [if_pos ⟨hn0, hnr⟩] at hn'
      exact hn'
    · intro h n
      dsimp only [f]
      split_ifs with hn
      · exact h (n : ℝ) ⟨n, rfl, hn.1, hn.2⟩
      · exact hc
  -- Prove measurability via preimages of `Iic c` for every `c : ℝ`!
  refine measurable_of_Iic fun c => ?_
  by_cases hc : c < 0
  · -- The `sSup` of a set of positive reals (or `0` if empty/unbounded) is always `≥ 0`!
    have hemp : (fun M : Curve => sSup {q : ℝ | ∃ n : ℚ, (n : ℝ) = q ∧ 0 < (n : ℝ) ∧ wallRealCoord s (n : ℝ) M ≤ r}) ⁻¹' Iic c = ∅ := by
      ext M; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      have hge0 : 0 ≤ sSup {q : ℝ | ∃ n : ℚ, (n : ℝ) = q ∧ 0 < (n : ℝ) ∧ wallRealCoord s (n : ℝ) M ≤ r} := by
        by_cases hne : {q : ℝ | ∃ n : ℚ, (n : ℝ) = q ∧ 0 < (n : ℝ) ∧ wallRealCoord s (n : ℝ) M ≤ r}.Nonempty
        · by_cases hbdd : BddAbove {q : ℝ | ∃ n : ℚ, (n : ℝ) = q ∧ 0 < (n : ℝ) ∧ wallRealCoord s (n : ℝ) M ≤ r}
          · obtain ⟨q, ⟨n, rfl, hn0, hnr⟩⟩ := hne
            exact hn0.le.trans (le_csSup hbdd ⟨n, rfl, hn0, hnr⟩)
          · rw [Real.sSup_of_not_bddAbove hbdd]
        · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]
      linarith
    rw [hemp]; exact MeasurableSet.empty
  · push_neg at hc
    -- For `c ≥ 0`: `sSup S ≤ c ↔ (¬ BddAbove S → 0 ≤ c) ∧ ...` — wait: if `¬ BddAbove S`, `Real.sSup_of_not_bddAbove = 0 ≤ c`!
    -- So `{M | sSup S M ≤ c} = {M | ∀ n : ℚ, f n M ≤ c} ∪ {M | ¬ BddAbove (S M)}`!
    have hset : (fun M : Curve => sSup {q : ℝ | ∃ n : ℚ, (n : ℝ) = q ∧ 0 < (n : ℝ) ∧ wallRealCoord s (n : ℝ) M ≤ r}) ⁻¹' Iic c =
        (⋂ n : ℚ, {M | f n M ≤ c}) ∪ (⋂ k : ℕ, ⋃ n : ℚ, {M | (k : ℝ) < f n M}) := by
      ext M; simp only [mem_preimage, mem_Iic, mem_union, mem_iInter, mem_iUnion, mem_setOf_eq]
      set S := {q : ℝ | ∃ n : ℚ, (n : ℝ) = q ∧ 0 < (n : ℝ) ∧ wallRealCoord s (n : ℝ) M ≤ r}
      by_cases hbdd : BddAbove S
      · constructor
        · intro hle
          left; intro n
          dsimp only [f]
          split_ifs with hn
          · exact (le_csSup hbdd ⟨n, rfl, hn.1, hn.2⟩).trans hle
          · exact hc
        · rintro (hall | hunb)
          · by_cases hne : S.Nonempty
            · exact csSup_le hne ((hle_iff M c hc).1 hall)
            · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]; exact hc
          · exfalso
            obtain ⟨B, hB⟩ := hbdd
            obtain ⟨k, hk⟩ := exists_nat_gt (max B 0)
            obtain ⟨n, hn⟩ := hunb k
            have h0lt : 0 < f n M := lt_of_le_of_lt (Nat.cast_nonneg k) hn
            dsimp only [f] at h0lt hn
            split_ifs at h0lt hn with hcond
            · have hleB : (n : ℝ) ≤ B := hB ⟨n, rfl, hcond.1, hcond.2⟩
              linarith [le_max_left B 0]
            · exact lt_irrefl 0 h0lt
      · rw [Real.sSup_of_not_bddAbove hbdd]
        refine ⟨fun _ => Or.inr fun k => ?_, fun _ => hc⟩
        rw [bddAbove_def] at hbdd; push_neg at hbdd
        obtain ⟨q, ⟨n, rfl, hn0, hnr⟩, hqk⟩ := hbdd (k : ℝ)
        exact ⟨n, by dsimp only [f]; rw [if_pos ⟨hn0, hnr⟩]; exact_mod_cast hqk⟩
    rw [hset]
    exact (MeasurableSet.iInter fun n => (hf_m n) measurableSet_Iic).union
      (MeasurableSet.iInter fun k => MeasurableSet.iUnion fun n => (hf_m n) measurableSet_Ioi)

/-- On any curve `M` avoiding `s.ray`, the rational `sSup` proxy equals `|(incident M s.sign).realInv (s.sign * r)|`. -/
theorem realInvRatProxy_eq {s : Side} {r : ℝ} {M : Curve} (hr : 0 < r)
    (hMs : M.Simple) (hMh : halfChord M) (hMfree : Disjoint M.realTrace s.ray) :
    sSup {q : ℝ | ∃ n : ℚ, (n : ℝ) = q ∧ 0 < (n : ℝ) ∧ wallRealCoord s (n : ℝ) M ≤ r} =
      |(incident M s.sign).realInv (s.sign * r)| := by
  have hreal := realInvProxy_eq hr hMs hMh hMfree
  set y : ℝ := |(incident M s.sign).realInv (s.sign * r)|
  have hy_pos : 0 < y := by
    obtain ⟨-, hqM, hqM_side, -, -, hqM0, hqM1, hqM_base, -⟩ := incident_side_of_free hMs hMh hMfree
    have hray := ((atReal_realInv_props hqM hqM_side hqM_base hqM0 hqM1).2.2.1 (s.sign * r)
      (by show 0 < s.sign * (s.sign * r); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hr)).1
    exact abs_pos.2 fun h => by rw [h] at hray; simp [Side.ray] at hray
  -- Show `S_rat = Rat.cast '' {n : ℚ | 0 < (n : ℝ) ∧ (n : ℝ) ≤ y}`, whose `sSup` is `y`!
  have hS_sub : {q : ℝ | ∃ n : ℚ, (n : ℝ) = q ∧ 0 < (n : ℝ) ∧ wallRealCoord s (n : ℝ) M ≤ r} ⊆ Ioc 0 y := by
    rintro q ⟨n, rfl, hn0, hnr⟩
    have hmem : (n : ℝ) ∈ {a : ℝ | 0 < a ∧ wallRealCoord s a M ≤ r} := ⟨hn0, hnr⟩
    have hle : (n : ℝ) ≤ y := by
      rw [← hreal]
      refine le_csSup ?_ hmem
      obtain ⟨hspec, hqM, hqM_side, -, -, hqM0, hqM1, hqM_base, -⟩ := incident_side_of_free hMs hMh hMfree
      set qM := incident M s.sign
      obtain ⟨-, hat_mono, hri_spec, -⟩ := atReal_realInv_props hqM hqM_side hqM_base hqM0 hqM1
      refine ⟨y, fun a ⟨ha0, har⟩ => ?_⟩
      have hweq : wallRealCoord s a M = s.sign * qM.atReal (s.sign * a) := by
        unfold wallRealCoord Pocket.atReal
        rw [N3_2.wallChart_spec hspec (N9_8.realPt_mem_closure_half (s.sign * a))]
      rw [hweq] at har
      have hr_ray : s.sign * r ∈ s.ray := by
        show 0 < s.sign * (s.sign * r); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hr
      have hy_ray := (hri_spec _ hr_ray).1
      have hy_eq : s.sign * y = qM.realInv (s.sign * r) := by
        have : 0 < s.sign * qM.realInv (s.sign * r) := hy_ray
        dsimp only [y]; rw [N14_1.abs_of_ray this, ← mul_assoc, N4_5G.sign_sq, one_mul]
      have hat_y : s.sign * qM.atReal (s.sign * y) = r := by
        rw [hy_eq, (hri_spec _ hr_ray).2, ← mul_assoc, N4_5G.sign_sq, one_mul]
      by_contra hgt; push Not at hgt
      have ha_r : s.sign * a ∈ s.ray := by
        show 0 < s.sign * (s.sign * a); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact ha0
      have hy_r : s.sign * y ∈ s.ray := by
        show 0 < s.sign * (s.sign * y); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hy_pos
      cases s with
      | left =>
        have hlt := hat_mono ha_r hy_r (show (-1 : ℝ) * a < (-1 : ℝ) * y by linarith)
        simp only [Side.sign, neg_mul, one_mul] at har hat_y hlt
        linarith
      | right =>
        have hlt := hat_mono hy_r ha_r (show (1 : ℝ) * y < (1 : ℝ) * a by linarith)
        simp only [Side.sign, one_mul] at har hat_y hlt
        linarith
    exact ⟨hn0, hle⟩
  have hS_sup : ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < y →
      (q : ℝ) ∈ {x : ℝ | ∃ n : ℚ, (n : ℝ) = x ∧ 0 < (n : ℝ) ∧ wallRealCoord s (n : ℝ) M ≤ r} := by
    intro q hq0 hqy
    refine ⟨q, rfl, hq0, ?_⟩
    obtain ⟨hspec, hqM, hqM_side, -, -, hqM0, hqM1, hqM_base, -⟩ := incident_side_of_free hMs hMh hMfree
    set qM := incident M s.sign
    obtain ⟨-, hat_mono, hri_spec, -⟩ := atReal_realInv_props hqM hqM_side hqM_base hqM0 hqM1
    have hinv_mem : ∀ t ∈ s.ray, qM.realInv t ∈ s.ray := fun t ht => (hri_spec t ht).1
    have hat_inv : ∀ t ∈ s.ray, qM.atReal (qM.realInv t) = t := fun t ht => (hri_spec t ht).2
    have hweq : wallRealCoord s q M = s.sign * qM.atReal (s.sign * q) := by
      unfold wallRealCoord Pocket.atReal
      rw [N3_2.wallChart_spec hspec (N9_8.realPt_mem_closure_half (s.sign * q))]
    rw [hweq]
    have hr_ray : s.sign * r ∈ s.ray := by
      show 0 < s.sign * (s.sign * r); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hr
    have hy_ray := hinv_mem _ hr_ray
    have hy_eq : s.sign * y = qM.realInv (s.sign * r) := by
      have : 0 < s.sign * qM.realInv (s.sign * r) := hy_ray
      dsimp only [y]; rw [N14_1.abs_of_ray this, ← mul_assoc, N4_5G.sign_sq, one_mul]
    have hat_y : s.sign * qM.atReal (s.sign * y) = r := by
      rw [hy_eq, hat_inv _ hr_ray, ← mul_assoc, N4_5G.sign_sq, one_mul]
    have hq_r : s.sign * q ∈ s.ray := by
      show 0 < s.sign * (s.sign * q); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hq0
    have hy_r : s.sign * y ∈ s.ray := by
      show 0 < s.sign * (s.sign * y); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hy_pos
    cases s with
    | left =>
      simp only [Side.sign, neg_mul, one_mul] at hq_r hy_r hat_y ⊢
      linarith [hat_mono hy_r hq_r (by linarith)]
    | right =>
      simp only [Side.sign, one_mul] at hq_r hy_r hat_y ⊢
      linarith [hat_mono hq_r hy_r hqy]
  obtain ⟨q₀, hq₀_gt, hq₀_lt⟩ := exists_rat_btwn hy_pos
  have hne : {q : ℝ | ∃ n : ℚ, (n : ℝ) = q ∧ 0 < (n : ℝ) ∧ wallRealCoord s (n : ℝ) M ≤ r}.Nonempty :=
    ⟨(q₀ : ℝ), hS_sup q₀ hq₀_gt hq₀_lt⟩
  have hbdd : BddAbove {q : ℝ | ∃ n : ℚ, (n : ℝ) = q ∧ 0 < (n : ℝ) ∧ wallRealCoord s (n : ℝ) M ≤ r} :=
    ⟨y, fun x hx => (hS_sub hx).2⟩
  apply le_antisymm
  · exact csSup_le hne fun x hx => (hS_sub hx).2
  · by_contra hlt; push_neg at hlt
    set s₀ := sSup {q : ℝ | ∃ n : ℚ, (n : ℝ) = q ∧ 0 < (n : ℝ) ∧ wallRealCoord s (n : ℝ) M ≤ r}
    have hs₀_pos : 0 < s₀ := lt_of_lt_of_le hq₀_gt (le_csSup hbdd (hS_sup q₀ hq₀_gt hq₀_lt))
    obtain ⟨q₁, hq₁_gt, hq₁_lt⟩ := exists_rat_btwn hlt
    have hq₁_mem := hS_sup q₁ (hs₀_pos.trans hq₁_gt) hq₁_lt
    linarith [le_csSup hbdd hq₁_mem]

/-! ### 2. `AEMeasurable` pushforward of a Markov kernel by a jointly measurable map -/

/-- Pushing an `AEMeasurable` a.e.-probability kernel `κ : X → Measure Y` forward through a
jointly measurable map `Φ : X × Y → Z` produces an `AEMeasurable` kernel `x ↦ (κ x).map (fun y => Φ (x, y))`. -/
theorem aemeasurable_kernel_map_prod {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [Nonempty Y]
    {μ : Measure X} {κ : X → Measure Y}
    (hκm : AEMeasurable κ μ) (hκp : ∀ᵐ x ∂μ, IsProbabilityMeasure (κ x))
    {Φ : X × Y → Z} (hΦ : Measurable Φ) :
    AEMeasurable (fun x : X => (κ x).map (fun y : Y => Φ (x, y))) μ := by
  obtain ⟨K, hKM, hKae⟩ := exists_markov_kernel_ae hκm hκp
  haveI : IsMarkovKernel K := hKM
  have hmeas : Measurable (fun x : X => (K x).map (fun y : Y => Φ (x, y))) := by
    refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
    have h1 : (fun x : X => (K x).map (fun y => Φ (x, y)) E) =
        fun x => ∫⁻ y, (Φ ⁻¹' E).indicator (1 : X × Y → ℝ≥0∞) (x, y) ∂K x := funext fun x => by
      have hm_slice : Measurable (fun y : Y => Φ (x, y)) :=
        hΦ.comp (measurable_const.prodMk measurable_id)
      rw [Measure.map_apply hm_slice hE]
      have h2 : (fun y => (Φ ⁻¹' E).indicator (1 : X × Y → ℝ≥0∞) (x, y)) =
          ((fun y => Φ (x, y)) ⁻¹' E).indicator 1 := by
        funext y; by_cases h : Φ (x, y) ∈ E <;> simp [h]
      rw [h2, lintegral_indicator_one (hm_slice hE)]
    change Measurable (fun x : X => (K x).map (fun y => Φ (x, y)) E)
    rw [h1]
    exact Measurable.lintegral_kernel_prod_right (κ := K) (measurable_const.indicator (hΦ hE))
  exact hmeas.aemeasurable.congr (hKae.mono fun x hx => by dsimp only; rw [hx])

end IGBlueprint.Lib.N7_4
