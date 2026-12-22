import IGBlueprint.Lib.N7_2Girsanov

/-!
# Node 7.2: density for a signed strip profile (`n7_2_of_reversal`)

Strict conditional assembly of `IGBlueprint.n7_2` taking only the reversal hypothesis
`∀ w : Word, w.legal → w.atMostOne → ReversalByPowers k w` (supplied by `n6_5` for `0 < k < 4`
and `n7_1` for `k = 4` in `IGBlueprint/S07.lean`).

All five clauses of `n7_2`:
1. `IsProbabilityMeasure (p.reference k)` (`N7_2Pocket.isProbabilityMeasure_reference`);
2. `∀ᵐ c ∂p.reference k, p.isMiddle c ∧ 0 < p.density k c` (`N7_2Pocket.ae_isMiddle_and_density_pos`);
3. `0 < p.weighted k univ` (`N7_2Pocket.weighted_univ_pos`);
4. `proportional (reverseLaw (p.weighted k)) (p.turned.weighted k)`, via `N7_2Girsanov` comparing
   `protWalls` ↔ `singWalls` on `p` and `p.turned`, bridged by `hrev` on the `atMostOne` word
   `p.singleProtectedWord k` and the exact identities `profileF_act_turned_eq` and
   `profileF_sing_div_turned_eq_powers`;
5. `p.endsOK → p.weighted k univ < ⊤ ∧ 0 < p.mass k ∧ proportional (p.weighted k) (p.restricted k)`,
   via `N7_2Girsanov` comparing `protWalls` ↔ `actWalls` directly.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N7_2

open IGBlueprint IGBlueprint.Lib.N7_2Algebra IGBlueprint.Lib.N7_2Pocket IGBlueprint.Lib.N7_2Girsanov

/-! ### Measure-theoretic weight helpers -/

private theorem weight_congr_ae {X : Type} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (h : f =ᵐ[μ] g) : weight μ f = weight μ g := by
  unfold weight
  exact withDensity_congr_ae (h.mono fun x hx => by dsimp only; rw [hx])

private theorem weight_smul {X : Type} [MeasurableSpace X] (μ : Measure X) (c : ℝ≥0∞) (f : X → ℝ) :
    weight (c • μ) f = c • weight μ f := by
  unfold weight
  exact withDensity_smul_measure c (fun x => ENNReal.ofReal (f x))

private theorem weight_weight {X : Type} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hf : AEMeasurable f μ) (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x) (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x) :
    weight (weight μ f) g = weight μ (fun x => f x * g x) := by
  unfold weight
  ext s hs
  rw [withDensity_apply _ hs, withDensity_apply _ hs]
  rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ μ
    (f := fun x => ENNReal.ofReal (f x))
    (ENNReal.measurable_ofReal.comp_aemeasurable hf.restrict) _ hs
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hf0, hg0] with x hfx hgx
  exact (ENNReal.ofReal_mul hfx).symm

private theorem map_weight_comp {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {φ : X → Y} (hφ : Measurable φ) {g : X → ℝ} {h : Y → ℝ}
    (hh : Measurable h) (hgh : ∀ᵐ x ∂μ, g x = h (φ x)) :
    (weight μ g).map φ = weight (μ.map φ) h := by
  rw [weight_congr_ae hgh]
  unfold weight
  ext s hs
  rw [Measure.map_apply hφ hs, withDensity_apply _ (hφ hs), withDensity_apply _ hs]
  exact (setLIntegral_map hs (ENNReal.measurable_ofReal.comp hh) hφ).symm

private theorem smul_weight_inv_cancel {X : Type} [MeasurableSpace X] {μ ν : Measure X}
    {C : ℝ} (hC : 0 < C) {f : X → ℝ} (hf : AEMeasurable f μ) (hfpos : ∀ᵐ x ∂μ, 0 < f x)
    (hν : ν = ENNReal.ofReal C • weight μ f) :
    μ = ENNReal.ofReal C⁻¹ • weight ν (fun x => (f x)⁻¹) := by
  rw [hν, weight_smul, weight_weight hf (hfpos.mono fun _ h => h.le)
    (hfpos.mono fun _ h => (inv_pos.2 h).le)]
  have h1 : (fun x => f x * (f x)⁻¹) =ᵐ[μ] fun _ => (1 : ℝ) :=
    hfpos.mono fun x hx => mul_inv_cancel₀ hx.ne'
  rw [weight_congr_ae h1]
  have hw1 : weight μ (fun _ => (1 : ℝ)) = μ := by
    unfold weight
    simp
  rw [hw1, smul_smul, ← ENNReal.ofReal_mul (inv_pos.2 hC).le, inv_mul_cancel₀ hC.ne',
    ENNReal.ofReal_one, one_smul]

/-! ### Wall family verifications -/

private theorem protWalls_props {k : ℝ} {p : Profile} (hp : p.valid) :
    ∀ s, p.required s → (protWalls p k s).valid ∧ ∀ r, avoid k ≤ (protWalls p k s).val r := by
  intro s _
  refine ⟨Wall.valid_change (hp.1 s) _, fun r => ?_⟩
  unfold protWalls
  rw [Wall.val_change_eq (hp.1 s)]
  linarith [abs_nonneg ((p.wall s).val r)]

private theorem singWalls_props {k : ℝ} {p : Profile} :
    ∀ s, p.required s → (singWalls p k s).valid := fun _ _ =>
  Profile.singleWall_valid k _

private theorem protWalls_bottom_eq_singWalls (p : Profile) (k : ℝ) (s : Side) :
    (protWalls p k s).bottom = (singWalls p k s).bottom := rfl

private theorem protWalls_top_eq_singWalls {k : ℝ} {p : Profile} (hp : p.valid) (s : Side) :
    (protWalls p k s).top = (singWalls p k s).top := by
  unfold protWalls singWalls Profile.singleWall
  rw [Wall.top_change_eq (hp.1 s)]
  simp [Wall.top, Wall.diff]

private theorem ae_isMiddle_sing {k : ℝ} {p : Profile} (hk : ordinary k) (hp : p.valid) :
    ∀ᵐ c ∂chordal k (Profile.singleProtectedWord p k), p.isMiddle c := by
  rw [← wallWord_singWalls]
  refine ae_isMiddle_wallWord hk hp fun s _ => ⟨Profile.singleWall_valid k _, fun r => ?_⟩
  unfold singWalls Profile.singleWall Wall.val Wall.pos Wall.diff
  have hlen : ([(1, |(p.wall s).top| - |(p.wall s).bottom|)] : Marks).length = 1 := rfl
  rw [show (∑ i : Fin _, _) = ∑ i : Fin 1, _ from
    Fintype.sum_equiv (finCongr hlen) _ _ fun _ => rfl, Fin.sum_univ_one]
  simp only [List.get_eq_getElem, List.getElem_cons_zero, Fin.val_zero]
  by_cases h1 : (1 : ℝ) ≤ r
  · simp only [h1, ↓reduceIte]; linarith [abs_nonneg (p.wall s).bottom, abs_nonneg (p.wall s).top]
  · simp only [h1, ↓reduceIte]; linarith [abs_nonneg (p.wall s).bottom, abs_nonneg (p.wall s).top]

private theorem restrict_avoids_eq_self_sing {k : ℝ} {p : Profile} (hk : ordinary k) (hp : p.valid) :
    (chordal k (wallWord p (singWalls p k))).restrict {c | p.avoids c} =
      chordal k (wallWord p (singWalls p k)) := by
  rw [wallWord_singWalls]
  exact Measure.restrict_eq_self_of_ae_mem ((ae_isMiddle_sing hk hp).mono fun _ hc => hc.2.2)

private def singleTiltMeas (p : Profile) (k : ℝ) (s : Side) (c : Curve) : ℝ :=
  if p.required s then
    sideDMeas s.opp (-(s.sign * 1)⁻¹) c ^
      reversalExponent k (-(|(p.wall s).top| - |(p.wall s).bottom|))
  else 1

private def singlePowersMeas (p : Profile) (k : ℝ) (c : Curve) : ℝ :=
  singleTiltMeas p k .right c * singleTiltMeas p k .left c

private theorem measurable_singlePowersMeas (p : Profile) (k : ℝ) :
    Measurable (singlePowersMeas p k) := by
  have hm : ∀ s, Measurable (singleTiltMeas p k s) := fun s => by
    unfold singleTiltMeas
    split_ifs
    · exact (measurable_sideDMeas s.opp _).pow_const _
    · exact measurable_const
  exact (hm .right).mul (hm .left)

private theorem singlePowersMeas_eq_and_pos {k : ℝ} {p : Profile} {d : Curve}
    (hd : p.turned.isMiddle d) :
    singlePowersMeas p k d = powers k (Profile.singleProtectedWord p k) d ∧
    0 < powers k (Profile.singleProtectedWord p k) d := by
  have hside : ∀ s : Side,
      singleTiltMeas p k s d = sideTilt k ((Profile.singleProtectedWord p k).atSide s) d ∧
      0 < sideTilt k ((Profile.singleProtectedWord p k).atSide s) d := by
    intro s
    have hat : (Profile.singleProtectedWord p k).atSide s =
        if p.required s then (Profile.singleWall k (p.wall s)).marks s else [(0, p.r)] := by
      cases s <;> rfl
    rw [hat]
    unfold singleTiltMeas
    split_ifs with hreq
    · unfold sideTilt Profile.singleWall Wall.marks
      have hlen : (((0, avoid k + |(p.wall s).bottom|) ::
          List.map (fun x : ℝ × ℝ => (s.sign * x.1, x.2)) [(1, |(p.wall s).top| - |(p.wall s).bottom|)]).length) = 2 := rfl
      rw [show (∏ i : Fin _, _) = ∏ i : Fin 2, _ from
        Fintype.prod_equiv (finCongr hlen) _ _ fun _ => rfl, Fin.prod_univ_two]
      have hne : s.sign * 1 ≠ 0 := by cases s <;> norm_num [Side.sign]
      simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ,
        List.map_cons, List.map_nil, Fin.val_zero, Fin.val_one, ↓reduceIte, hne, one_mul]
      have hreq' : p.turned.required s.opp := by
        rw [Profile.required_turned, Side.opp_opp]; exact hreq
      have hray' : -(s.sign * 1)⁻¹ ∈ s.opp.ray := by
        show 0 < s.opp.sign * -(s.sign * 1)⁻¹
        cases s <;> norm_num [Side.opp, Side.sign]
      have hDpos : 0 < sideD d (-(s.sign * 1)⁻¹) :=
        sideD_pos_of_avoid hd.2.1 hd.1 (hd.2.2.2 s.opp hreq') hray'
      rw [sideDMeas_eq hd.2.1 hd.1 (hd.2.2.2 s.opp hreq') hray']
      exact ⟨rfl, Real.rpow_pos_of_pos hDpos _⟩
    · unfold sideTilt; simp
  have hL := hside .left
  have hR := hside .right
  have hLp : 0 < sideTilt k (Profile.singleProtectedWord p k).left d := hL.2
  have hRp : 0 < sideTilt k (Profile.singleProtectedWord p k).right d := hR.2
  have hLe : singleTiltMeas p k .left d = sideTilt k (Profile.singleProtectedWord p k).left d := hL.1
  have hRe : singleTiltMeas p k .right d = sideTilt k (Profile.singleProtectedWord p k).right d := hR.1
  unfold singlePowersMeas powers
  exact ⟨by rw [hRe, hLe], mul_pos hRp hLp⟩

/-! ### Main theorem `n7_2_of_reversal` -/

/-- **Node 7.2 (conditional on `ReversalByPowers k` for `legal` + `atMostOne` words).**
100% strict (`[propext, Classical.choice, Quot.sound]` only). -/
theorem n7_2_of_reversal (k : ℝ) (p : Profile) (hk : ordinary k) (hp : p.valid)
    (hrev : ∀ w : Word, w.legal → w.atMostOne → ReversalByPowers k w) :
    IsProbabilityMeasure (p.reference k) ∧
    (∀ᵐ c ∂p.reference k, p.isMiddle c ∧ 0 < p.density k c) ∧
    0 < p.weighted k univ ∧
    proportional (reverseLaw (p.weighted k)) (p.turned.weighted k) ∧
    (p.endsOK → p.weighted k univ < ⊤ ∧ 0 < p.mass k ∧
      proportional (p.weighted k) (p.restricted k)) := by
  have hprob : IsProbabilityMeasure (p.reference k) := isProbabilityMeasure_reference hk hp
  have hmid_pos : ∀ᵐ c ∂p.reference k, p.isMiddle c ∧ 0 < p.density k c :=
    ae_isMiddle_and_density_pos hk hp
  have hw_pos : 0 < p.weighted k univ := weighted_univ_pos hk hp
  -- Clause 4: `proportional (reverseLaw (p.weighted k)) (p.turned.weighted k)`
  have hprop_rev : proportional (reverseLaw (p.weighted k)) (p.turned.weighted k) := by
    have hpt : p.turned.valid := Profile.turned_valid hp
    set μp := p.reference k
    set μs := chordal k (Profile.singleProtectedWord p k)
    set μp' := p.turned.reference k
    set μs' := chordal k (Profile.singleProtectedWord p.turned k)
    set Fp := profileF p k (protWalls p k)
    set Fa := profileF p k (actWalls p k)
    set Fs := profileF p k (singWalls p k)
    set Fp' := profileF p.turned k (protWalls p.turned k)
    set Fa' := profileF p.turned k (actWalls p.turned k)
    set Fs' := profileF p.turned k (singWalls p.turned k)
    -- Step 1: Girsanov comparing `protWalls` ↔ `singWalls` on `p`
    obtain ⟨C₁, hC₁, hG₁⟩ := restricted_eq_weight_of_same_ends hk hp
      (protWalls p k) (singWalls p k) (protWalls_props hp) singWalls_props
      (word_ready_of_legal (wallWord_singWalls p k ▸ Profile.singleProtectedWord_legal hp hk.1))
      (fun s _ => protWalls_bottom_eq_singWalls p k s)
      (fun s _ => protWalls_top_eq_singWalls hp s)
    rw [restrict_avoids_eq_self_sing hk hp, wallWord_singWalls, wallWord_protWalls] at hG₁
    -- Step 2: Girsanov comparing `protWalls` ↔ `singWalls` on `p.turned`
    obtain ⟨C₂, hC₂, hG₂⟩ := restricted_eq_weight_of_same_ends hk hpt
      (protWalls p.turned k) (singWalls p.turned k) (protWalls_props hpt) singWalls_props
      (word_ready_of_legal (wallWord_singWalls p.turned k ▸ Profile.singleProtectedWord_legal hpt hk.1))
      (fun s _ => protWalls_bottom_eq_singWalls p.turned k s)
      (fun s _ => protWalls_top_eq_singWalls hpt s)
    rw [restrict_avoids_eq_self_sing hk hpt, wallWord_singWalls, wallWord_protWalls] at hG₂
    -- Step 3: Reversal on `Profile.singleProtectedWord p k`
    have hR := hrev (Profile.singleProtectedWord p k) (Profile.singleProtectedWord_legal hp hk.1)
      (Profile.singleProtectedWord_atMostOne p k)
    unfold ReversalByPowers at hR
    rw [← Profile.turned_singleProtectedWord_eq_check hp k] at hR
    obtain ⟨hR_int, hR_nn, hR_pos, hR_eq⟩ := hR
    set W_rev : ℝ := ∫ c, powers k (Profile.singleProtectedWord p k) c ∂μs'
    have hW_pos : 0 < W_rev := hR_pos
    have hW_eq : (weight μs' (powers k (Profile.singleProtectedWord p k))) univ = ENNReal.ofReal W_rev := by
      unfold weight
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hR_int hR_nn]
    have hrev_smul : reverseLaw μs =
        ENNReal.ofReal W_rev⁻¹ • weight μs' (powers k (Profile.singleProtectedWord p k)) := by
      rw [hR_eq, normalize, hW_eq, ENNReal.ofReal_inv_of_pos hW_pos]
    -- Step 4: Invert `hG₁` to express `μp` in terms of `μs`
    have hFp_pos : ∀ᵐ c ∂μp, 0 < Fp c :=
      (ae_isMiddle_reference hk hp).mono fun c hc =>
        profileF_pos_of_isMiddle (fun s hs => (protWalls_props hp s hs).1) hc
    have hFs_pos : ∀ᵐ c ∂μp, 0 < Fs c :=
      (ae_isMiddle_reference hk hp).mono fun c hc =>
        profileF_pos_of_isMiddle (fun s hs => singWalls_props s hs) hc
    have hFs_div_Fp_am : AEMeasurable (fun c => Fs c / Fp c) μp := by
      have h1 : AEMeasurable (profileFMeas p k (singWalls p k)) μp :=
        (measurable_profileFMeas p k (singWalls p k)).aemeasurable
      have h2 : AEMeasurable (profileFMeas p k (protWalls p k)) μp :=
        (measurable_profileFMeas p k (protWalls p k)).aemeasurable
      refine (h1.div h2).congr ?_
      filter_upwards [ae_isMiddle_reference hk hp] with c hc
      change profileFMeas p k (singWalls p k) c / profileFMeas p k (protWalls p k) c = Fs c / Fp c
      rw [profileFMeas_eq_of_isMiddle (fun s hs => singWalls_props s hs) hc,
        profileFMeas_eq_of_isMiddle (fun s hs => (protWalls_props hp s hs).1) hc]
    have hμp_eq : μp = ENNReal.ofReal C₁⁻¹ • weight μs (fun c => (Fs c / Fp c)⁻¹) :=
      smul_weight_inv_cancel hC₁ hFs_div_Fp_am
        (hFs_pos.and hFp_pos |>.mono fun _ ⟨h1, h2⟩ => div_pos h1 h2) hG₁
    -- Step 5: Express `p.weighted k` as a multiple of `weight μs (Fa / Fs)`
    have hμs_mid : ∀ᵐ c ∂μs, p.isMiddle c := ae_isMiddle_sing hk hp
    have hμs_Fs_pos : ∀ᵐ c ∂μs, 0 < Fs c :=
      hμs_mid.mono fun _ hc => profileF_pos_of_isMiddle (fun s hs => singWalls_props s hs) hc
    have hμs_Fp_pos : ∀ᵐ c ∂μs, 0 < Fp c :=
      hμs_mid.mono fun _ hc => profileF_pos_of_isMiddle (fun s hs => (protWalls_props hp s hs).1) hc
    have hμs_Fa_pos : ∀ᵐ c ∂μs, 0 < Fa c :=
      hμs_mid.mono fun _ hc => profileF_pos_of_isMiddle (fun s _ => Wall.valid_change (hp.1 s) _) hc
    have hFp_div_Fs_am : AEMeasurable (fun c => (Fs c / Fp c)⁻¹) μs := by
      have h1 := (measurable_profileFMeas p k (singWalls p k)).aemeasurable (μ := μs)
      have h2 := (measurable_profileFMeas p k (protWalls p k)).aemeasurable (μ := μs)
      refine (h1.div h2).inv.congr ?_
      filter_upwards [hμs_mid] with c hc
      change (profileFMeas p k (singWalls p k) c / profileFMeas p k (protWalls p k) c)⁻¹ = (Fs c / Fp c)⁻¹
      rw [profileFMeas_eq_of_isMiddle (fun s hs => singWalls_props s hs) hc,
        profileFMeas_eq_of_isMiddle (fun s hs => (protWalls_props hp s hs).1) hc]
    have hpw_eq : p.weighted k = ENNReal.ofReal C₁⁻¹ • weight μs (fun c => Fa c / Fs c) := by
      unfold Profile.weighted
      rw [show p.reference k = μp from rfl, hμp_eq, weight_smul,
        weight_weight hFp_div_Fs_am
          (hμs_Fs_pos.and hμs_Fp_pos |>.mono fun _ ⟨h1, h2⟩ => (inv_pos.2 (div_pos h1 h2)).le)
          (hμs_mid.mono fun _ hc => (density_pos_of_isMiddle hp hc).le)]
      congr 1
      refine weight_congr_ae ?_
      filter_upwards [hμs_mid, hμs_Fp_pos, hμs_Fs_pos] with c hc hfp hfs
      rw [← profileF_act_div_prot_eq_density hp hc]
      dsimp only [Fs, Fp, Fa] at hfp hfs ⊢
      field_simp [hfp.ne', hfs.ne']
    -- Step 6: Push forward by `changeEnds` using measurable surrogate `h_surr`
    let h_surr : Curve → ℝ := fun d =>
      profileFMeas p.turned k (actWalls p.turned k) d /
        (profileFMeas p.turned k (singWalls p.turned k) d * singlePowersMeas p k d)
    have hh_surr_m : Measurable h_surr :=
      (measurable_profileFMeas p.turned k (actWalls p.turned k)).div
        ((measurable_profileFMeas p.turned k (singWalls p.turned k)).mul
          (measurable_singlePowersMeas p k))
    have hcomp_ae : ∀ᵐ c ∂μs, Fa c / Fs c = h_surr (changeEnds c) := by
      filter_upwards [hμs_mid] with c hc
      have hce_mid : p.turned.isMiddle (changeEnds c) := by
        refine ⟨?_, N6_6Pocket.simple_changeEnds hc.2.1, ?_, fun s hs => ?_⟩
        · refine ⟨?_, ?_, ?_⟩
          · rw [N17_2Ends.start_changeEnds, hc.1.2.1]; exact N6_3.exchange_pole
          · rw [N17_2Ends.finish_changeEnds, hc.1.1]; exact N6_3.exchange_zero
          · rw [N6_6Pocket.trace_changeEnds]
            exact (image_mono hc.1.2.2).trans (by
              rintro _ ⟨z, hz, rfl⟩; exact exchange_mem_closure_half hz)
        · rw [N17_2Ends.finish_changeEnds, hc.1.1]; exact N6_3.exchange_zero
        · rw [Profile.required_turned] at hs
          rw [N6_6Pocket.trace_changeEnds, show s.physicalRay = exchange '' s.opp.physicalRay by
            rw [exchange_physicalRay_eq_opp, Side.opp_opp]]
          exact Set.disjoint_left.2 (by
            rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
            exact Set.disjoint_left.1 (hc.2.2.2 s.opp hs) ha (N7_1C.exchange_injective hab ▸ hb))
      have h1 : profileFMeas p.turned k (actWalls p.turned k) (changeEnds c) = Fa' (changeEnds c) :=
        profileFMeas_eq_of_isMiddle (fun s _ => Wall.valid_change (hpt.1 s) _) hce_mid
      have h2 : profileFMeas p.turned k (singWalls p.turned k) (changeEnds c) = Fs' (changeEnds c) :=
        profileFMeas_eq_of_isMiddle (fun s hs => singWalls_props s hs) hce_mid
      have h3 : singlePowersMeas p k (changeEnds c) =
          powers k (Profile.singleProtectedWord p k) (changeEnds c) :=
        (singlePowersMeas_eq_and_pos hce_mid).1
      have h4 : Fa' (changeEnds c) = Fa c := profileF_act_turned_eq hp hc
      have h5 : Fs c / Fs' (changeEnds c) = powers k (Profile.singleProtectedWord p k) (changeEnds c) :=
        profileF_sing_div_turned_eq_powers hp hc
      have hFs'_pos : 0 < Fs' (changeEnds c) :=
        profileF_pos_of_isMiddle (fun s hs => singWalls_props s hs) hce_mid
      have hFs_pos_c : 0 < Fs c :=
        profileF_pos_of_isMiddle (fun s hs => singWalls_props s hs) hc
      simp only [h_surr, h1, h2, h3, h4, ← h5]
      field_simp [hFs'_pos.ne', hFs_pos_c.ne']
    have hrev_pw : reverseLaw (p.weighted k) =
        ENNReal.ofReal (C₁⁻¹ * W_rev⁻¹ * C₂) • p.turned.weighted k := by
      unfold reverseLaw
      rw [hpw_eq, Measure.map_smul _ N17_2Rev.measurable_changeEnds.aemeasurable,
        map_weight_comp N17_2Rev.measurable_changeEnds hh_surr_m hcomp_ae]
      show ENNReal.ofReal C₁⁻¹ • weight (reverseLaw μs) h_surr = _
      rw [hrev_smul, weight_smul, show μs' = chordal k (Profile.singleProtectedWord p.turned k) from rfl, hG₂,
        weight_smul, weight_smul, smul_smul, smul_smul]
      have hμp'_mid : ∀ᵐ d ∂μp', p.turned.isMiddle d := ae_isMiddle_reference hk hpt
      have hFs'_div_Fp'_am : AEMeasurable (fun d => Fs' d / Fp' d) μp' := by
        have h1 := (measurable_profileFMeas p.turned k (singWalls p.turned k)).aemeasurable (μ := μp')
        have h2 := (measurable_profileFMeas p.turned k (protWalls p.turned k)).aemeasurable (μ := μp')
        refine (h1.div h2).congr ?_
        filter_upwards [hμp'_mid] with d hd
        change profileFMeas p.turned k (singWalls p.turned k) d / profileFMeas p.turned k (protWalls p.turned k) d = Fs' d / Fp' d
        rw [profileFMeas_eq_of_isMiddle (fun s hs => singWalls_props s hs) hd,
          profileFMeas_eq_of_isMiddle (fun s hs => (protWalls_props hpt s hs).1) hd]
      have hh_surr_nn : ∀ᵐ d ∂μp', 0 ≤ h_surr d := by
        filter_upwards [hμp'_mid] with d hd
        have h1 : profileFMeas p.turned k (actWalls p.turned k) d = Fa' d :=
          profileFMeas_eq_of_isMiddle (fun s _ => Wall.valid_change (hpt.1 s) _) hd
        have h2 : profileFMeas p.turned k (singWalls p.turned k) d = Fs' d :=
          profileFMeas_eq_of_isMiddle (fun s hs => singWalls_props s hs) hd
        have hFa'_pos : 0 < Fa' d := profileF_pos_of_isMiddle (fun s _ => Wall.valid_change (hpt.1 s) _) hd
        have hFs'_pos : 0 < Fs' d := profileF_pos_of_isMiddle (fun s hs => singWalls_props s hs) hd
        have ⟨hgeq, hpowp⟩ := singlePowersMeas_eq_and_pos (k := k) hd
        simp only [h_surr, h1, h2, hgeq]
        exact div_nonneg hFa'_pos.le (mul_pos hFs'_pos hpowp).le
      have hFs'_div_Fp'_pos : ∀ᵐ d ∂μp', 0 < Fs' d / Fp' d := by
        filter_upwards [hμp'_mid] with d hd
        exact div_pos (profileF_pos_of_isMiddle (fun s hs => singWalls_props s hs) hd)
          (profileF_pos_of_isMiddle (fun s hs => (protWalls_props hpt s hs).1) hd)
      have hpow_pos_μp' : ∀ᵐ d ∂μp', 0 < powers k (Profile.singleProtectedWord p k) d :=
        hμp'_mid.mono fun d hd => (singlePowersMeas_eq_and_pos (k := k) hd).2
      have hpow_am_μp' : AEMeasurable (powers k (Profile.singleProtectedWord p k)) μp' :=
        (measurable_singlePowersMeas p k).aemeasurable.congr
          (hμp'_mid.mono fun d hd => (singlePowersMeas_eq_and_pos (k := k) hd).1)
      have hpow_nn_μp' : ∀ᵐ d ∂μp', 0 ≤ powers k (Profile.singleProtectedWord p k) d :=
        hpow_pos_μp'.mono fun _ h => h.le
      change (ENNReal.ofReal C₁⁻¹ * ENNReal.ofReal W_rev⁻¹ * ENNReal.ofReal C₂) •
        weight (weight (weight μp' fun d => Fs' d / Fp' d) (powers k (Profile.singleProtectedWord p k))) h_surr = _
      rw [weight_weight hFs'_div_Fp'_am (hFs'_div_Fp'_pos.mono fun _ h => h.le) hpow_nn_μp']
      rw [weight_weight (f := fun x => Fs' x / Fp' x * powers k (Profile.singleProtectedWord p k) x)
        (hFs'_div_Fp'_am.mul hpow_am_μp')
        (hFs'_div_Fp'_pos.and hpow_pos_μp' |>.mono fun _ ⟨h1, h2⟩ => (mul_pos h1 h2).le)
        hh_surr_nn]
      have hsmul_eq : ENNReal.ofReal C₁⁻¹ * ENNReal.ofReal W_rev⁻¹ * ENNReal.ofReal C₂ =
          ENNReal.ofReal (C₁⁻¹ * W_rev⁻¹ * C₂) := by
        rw [← ENNReal.ofReal_mul (inv_pos.2 hC₁).le,
          ← ENNReal.ofReal_mul (mul_pos (inv_pos.2 hC₁) (inv_pos.2 hW_pos)).le]
      rw [hsmul_eq]
      congr 1
      unfold Profile.weighted
      refine weight_congr_ae ?_
      filter_upwards [hμp'_mid] with d hd
      have h1 : profileFMeas p.turned k (actWalls p.turned k) d = Fa' d :=
        profileFMeas_eq_of_isMiddle (fun s _ => Wall.valid_change (hpt.1 s) _) hd
      have h2 : profileFMeas p.turned k (singWalls p.turned k) d = Fs' d :=
        profileFMeas_eq_of_isMiddle (fun s hs => singWalls_props s hs) hd
      have ⟨hgeq, hpowp⟩ := singlePowersMeas_eq_and_pos (k := k) hd
      have hFs'_pos : 0 < Fs' d := profileF_pos_of_isMiddle (fun s hs => singWalls_props s hs) hd
      have hFp'_pos : 0 < Fp' d := profileF_pos_of_isMiddle (fun s hs => (protWalls_props hpt s hs).1) hd
      simp only [h_surr, h1, h2, hgeq]
      rw [← profileF_act_div_prot_eq_density hpt hd]
      dsimp only [Fa', Fp'] at hFp'_pos ⊢
      field_simp [hFs'_pos.ne', hFp'_pos.ne', hpowp.ne']
    -- Package `proportional`
    let a : ℝ≥0 := ⟨C₁⁻¹ * W_rev⁻¹ * C₂, by positivity⟩
    have ha_pos : 0 < C₁⁻¹ * W_rev⁻¹ * C₂ := by positivity
    refine ⟨a, NNReal.coe_pos.1 ha_pos, ?_⟩
    ext s _
    rw [hrev_pw, Measure.smul_apply, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, smul_eq_mul,
      show (a : ℝ≥0∞) = ENNReal.ofReal (C₁⁻¹ * W_rev⁻¹ * C₂) from ENNReal.ofReal_coe_nnreal.symm]
  -- Clause 5: `p.endsOK → ...`
  have hends : p.endsOK → p.weighted k univ < ⊤ ∧ 0 < p.mass k ∧
      proportional (p.weighted k) (p.restricted k) := by
    intro he
    obtain ⟨C, hC, hG⟩ := restricted_eq_weight_of_same_ends hk hp
      (protWalls p k) (actWalls p k) (protWalls_props hp)
      (fun s _ => Wall.valid_change (hp.1 s) _)
      (Profile.actual_ready_of_endsOK hp he hk.1)
      (fun s hs => by
        simp only [protWalls, actWalls, Wall.change, abs_of_nonneg (he s hs).1])
      (fun s hs => by
        simp only [protWalls, actWalls]
        rw [Wall.top_change_eq (hp.1 s), Wall.top_change_eq (hp.1 s),
          abs_of_nonneg (he s hs).2])
    rw [wallWord_actWalls, wallWord_protWalls] at hG
    have hrest_eq : p.restricted k = ENNReal.ofReal C • p.weighted k := by
      unfold Profile.restricted Profile.weighted
      rw [hG]
      congr 1
      refine weight_congr_ae ?_
      filter_upwards [ae_isMiddle_reference hk hp] with c hc
      exact profileF_act_div_prot_eq_density hp hc
    haveI : IsProbabilityMeasure (chordal k (p.actual k)) :=
      StageLaw.isProbabilityMeasure_chordal hk.1 (Profile.actual_ordered hp k)
    have hrest_lt_top : p.restricted k univ < ⊤ := by
      calc p.restricted k univ
          ≤ chordal k (p.actual k) univ := Measure.restrict_apply_le _ _
        _ = 1 := measure_univ
        _ < ⊤ := ENNReal.one_lt_top
    have hC_ne : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.2 hC).ne'
    have hC_top : ENNReal.ofReal C ≠ ⊤ := ENNReal.ofReal_ne_top
    have hw_lt_top : p.weighted k univ < ⊤ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      have h1 : p.restricted k univ = ⊤ := by
        rw [hrest_eq, Measure.smul_apply, smul_eq_mul, htop, ENNReal.mul_top hC_ne]
      exact hrest_lt_top.ne h1
    have hmass_pos : 0 < p.mass k := by
      unfold Profile.mass
      rw [hrest_eq, Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_pos hC_ne hw_pos.ne'
    have hprop : proportional (p.weighted k) (p.restricted k) := by
      let a : ℝ≥0 := ⟨C⁻¹, (inv_pos.2 hC).le⟩
      refine ⟨a, NNReal.coe_pos.1 (inv_pos.2 hC), ?_⟩
      ext s _
      rw [hrest_eq, Measure.smul_apply, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, show (a : ℝ≥0∞) = ENNReal.ofReal C⁻¹ from ENNReal.ofReal_coe_nnreal.symm,
        ← ENNReal.ofReal_mul (inv_pos.2 hC).le, inv_mul_cancel₀ hC.ne', ENNReal.ofReal_one, one_mul]
    exact ⟨hw_lt_top, hmass_pos, hprop⟩
  exact ⟨hprob, hmid_pos, hw_pos, hprop_rev, hends⟩

end IGBlueprint.Lib.N7_2
