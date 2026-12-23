import IGBlueprint.Lib.N36_3CutMarkov
import IGBlueprint.Lib.N36_3CutBare
import IGBlueprint.Lib.N36_3Disk
import IGBlueprint.Lib.N35_3InteriorGraph

/-!
# Node 36.3: the bare field after the cut

At the first time the gap of the force mark of the branch to `u₀` is `b`, there is a bare field,
independent of the record at that time, whose branch to `exp(ib/2)` is the rest of the branch to
`u₀` turned.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N36_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N35_3 IGBlueprint.Lib.N21_1Pair

theorem circular_cle_cut (K : ℝ) (u : ℂ) : (cleWord K).circular K u =
    ⟨2 * (u - ((0 : ℝ) : ℂ)).arg,
      [(2 * (u - ((0 : ℝ) : ℂ)).arg, 0, 0), (fullTurn, (cleWord K).balance K, 0),
        (2 * (u - ((0 : ℝ) : ℂ)).arg + fullTurn, K - 6, 0),
        (2 * (u - ((0 : ℝ) : ℂ)).arg + fullTurn, 0, 0)]⟩ := rfl

theorem balance_cle (K : ℝ) : (cleWord K).balance K = 0 := by
  change K - 6 - (K - 6 + 0) - 0 = 0
  ring

theorem balance_bare (K : ℝ) : Word.bare.balance K = K - 6 := by
  change K - 6 - 0 - 0 = K - 6
  ring

/-- The force label of the circular word of the cle word. -/
def jcle (K : ℝ) (u : ℂ) : ((cleWord K).circular K u).Idx :=
  ⟨2, show 2 < 4 by norm_num⟩

theorem cle_marks (K : ℝ) (u : ℂ) :
    ((cleWord K).circular K u).gap (jcle K u) = 2 * π ∧
      ((cleWord K).circular K u).turns (jcle K u) = 0 ∧
        ∀ i, ((cleWord K).circular K u).ρ i = if i = jcle K u then K - 6 else 0 := by
  refine ⟨?_, rfl, fun i => ?_⟩
  · show 2 * (u - ((0 : ℝ) : ℂ)).arg + fullTurn + 2 * π * (((0 : ℤ)) : ℝ) -
      2 * (u - ((0 : ℝ) : ℂ)).arg = 2 * π
    unfold fullTurn
    push_cast
    ring
  · obtain ⟨i, hi⟩ := i
    have hi4 : i < 4 := hi
    match i, hi, hi4 with
    | 0, _, _ => rw [if_neg (by simp [jcle, Fin.ext_iff])]; rfl
    | 1, _, _ =>
      rw [if_neg (by simp [jcle, Fin.ext_iff])]
      exact balance_cle K
    | 2, _, _ => rw [if_pos (by simp [jcle, Fin.ext_iff])]; rfl
    | 3, _, _ => rw [if_neg (by simp [jcle, Fin.ext_iff])]; rfl

/-- The force label of the circular word of the bare word. -/
def jbare (K : ℝ) (u : ℂ) : (Word.bare.circular K u).Idx :=
  ⟨1, show 1 < 3 by norm_num⟩

theorem bare_marks (K : ℝ) (u : ℂ) :
    (Word.bare.circular K u).turns (jbare K u) = 0 ∧
      ∀ i, (Word.bare.circular K u).ρ i = if i = jbare K u then K - 6 else 0 := by
  refine ⟨rfl, fun i => ?_⟩
  obtain ⟨i, hi⟩ := i
  have hi3 : i < 3 := hi
  match i, hi, hi3 with
  | 0, _, _ => rw [if_neg (by simp [jbare, Fin.ext_iff])]; rfl
  | 1, _, _ =>
    rw [if_pos (by simp [jbare, Fin.ext_iff])]
    exact balance_bare K
  | 2, _, _ => rw [if_neg (by simp [jbare, Fin.ext_iff])]; rfl

theorem cis_half_mem {b : ℝ} (hb0 : 0 < b) (hbπ : b < 2 * π) : cis (b / 2) ∈ H := by
  show 0 < (cis (b / 2)).im
  have h : (cis (b / 2)).im = Real.sin (b / 2) := by
    unfold cis
    rw [Complex.exp_ofReal_mul_I_im]
  rw [h]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])

theorem bare_start {b : ℝ} (K : ℝ) (hb0 : 0 < b) (hbπ : b < 2 * π) :
    (Word.bare.circular K (cis (b / 2))).w = b := by
  show 2 * (cis (b / 2) - ((0 : ℝ) : ℂ)).arg = b
  have h : (cis (b / 2)).arg = b / 2 := by
    unfold cis
    rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [Complex.ofReal_zero, sub_zero, h]
  ring

/-- Almost every disk pair of the cle word is continuous and reaches the level. -/
theorem ae_disk_cut {K b C0 : ℝ} (hK : 4 < K) (hb0 : 0 < b) (hbπ : b < π) {a : CircleWord}
    (ha : a.legal) (j : a.Idx) (hgap : a.gap j = 2 * π) (ht : a.turns j = 0)
    (hρ : ∀ i, a.ρ i = if i = j then K - 6 else 0)
    (hlife : ∀ᵐ x ∂diskK K 0 C0 a, x.1.life = ⊤) :
    ∀ᵐ x ∂diskK K 0 C0 a, x.1 ∈ RadTransfer.Cont ∧ gapAt x.1 j.val (hitTime j.val b x.1) = b := by
  have hK0 : 0 < K := by linarith
  have hL : DiskKernels K 0 C0 (diskK K 0 C0) :=
    Classical.epsilon_spec (exists_diskKernels_all K 0 C0 hK0)
  obtain ⟨hcoup, -⟩ := hL.2 a ha.1
  rw [zero_div] at hcoup
  have h : ∀ᵐ r ∂radial K 0 a, Continuous r.W ∧ (∀ i, Continuous (r.V i)) ∧ Continuous r.W ∧
      Continuous (r.V j.val) ∧ (r.life = ⊤ → ∃ s, gapAt r j.val s = b) := by
    filter_upwards [ae_hit_level hK hb0 hbπ ha j hgap ht hρ,
      N24_1.ae_radial_solves_all (μ := 0) hK0 ha] with r h1 h2
    exact ⟨h2.2.1, h2.2.2.1, h1⟩
  rw [← hcoup.1] at h
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h, hlife] with x hx hl
  exact ⟨⟨hx.1, hx.2.1⟩, gapAt_hitTime hx.2.2.1 hx.2.2.2.1 (hx.2.2.2.2 hl)⟩

theorem forceShift_eq (K d C C' w : ℝ) :
    forceShift K K d C C' w = C - C' + w * (K - 4) / (2 * Real.sqrt K) := by
  unfold forceShift
  ring

theorem cut_read {K b : ℝ} (hK : 4 < K) (hb0 : 0 < b) (hbπ : b < π) {u0 : ℂ} (hu0 : u0 ∈ H) :
    ∃ T : HField → HField,
      let E := fun h => cutRecord ((cleWord K).circular K u0) 2 b
        (radialTarget K (cleWord K) u0 h, diskTargetField K u0 h)
      AEMeasurable E ((cleWord K).field K) ∧ AEMeasurable T ((cleWord K).field K) ∧
      ((cleWord K).field K).map (fun h => (E h, T h)) =
        (((cleWord K).field K).map E).prod (Word.bare.field K) ∧
      ∀ᵐ h ∂(cleWord K).field K,
        let r := radialTarget K (cleWord K) u0 h
        let τ := hitTime 2 b r
        let rb := radialTarget K .bare (cis (b / 2)) (T h)
        gapAt r 2 τ = b ∧ r.life = ⊤ ∧ rb.life = ⊤ ∧
          (∀ t, rb.W t = r.W (τ + t) - r.W τ + b) ∧
          (∀ t, rb.V 1 t = r.V 2 (τ + t) - r.W τ + b) ∧
          diskTargetField K (cis (b / 2)) (T h) = rotField b (-(b * (K - 4) / (2 * Real.sqrt K)))
            (rotField (-(r.W τ)) (Word.bare.diskConstant K (cis (b / 2))
                - (cleWord K).diskConstant K u0 + r.W τ * (K - 4) / (2 * Real.sqrt K))
              (r.rechart (((cleWord K).circular K u0).strength K) (chi K) 0 τ
                (diskTargetField K u0 h))) := by
  have hK0 : 0 < K := by linarith
  set u' := cis (b / 2) with hu'def
  have hu' : u' ∈ H := cis_half_mem hb0 (by linarith [Real.pi_pos])
  set a0 := (cleWord K).circular K u0 with ha0def
  set ab := Word.bare.circular K u' with habdef
  set C0 := (cleWord K).diskConstant K u0 with hC0
  set C := Word.bare.diskConstant K u' with hC
  set μc := (cleWord K).field K with hμc
  set μb := Word.bare.field K with hμb
  obtain ⟨ha0, -, -, -, hlaw0, hae0⟩ :=
    N35_3.interiorGraph_of_branching hK (cle_branching K hK) hu0
  obtain ⟨hab, -, -, -, hlawb, haeb⟩ :=
    N35_3.interiorGraph_of_branching hK (bare_branching K hK) hu'
  set X := fun h => (radialTarget K (cleWord K) u0 h, diskTargetField K u0 h) with hXdef
  set Xb := fun h => (radialTarget K .bare u' h, diskTargetField K u' h) with hXbdef
  have hXm : AEMeasurable X μc := hlaw0.1
  have hP : μc.map X = diskK K 0 C0 a0 := hlaw0.2
  have hXbm : AEMeasurable Xb μb := hlawb.1
  have hPb : μb.map Xb = diskK K 0 C ab := hlawb.2
  have hLm : MeasurableSet {x : DiskPair | x.1.life = ⊤} :=
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
      RadTransfer.measurable_obs))).comp measurable_fst (measurableSet_singleton ⊤)
  have hlife : ∀ᵐ x ∂diskK K 0 C0 a0, x.1.life = ⊤ := by
    rw [← hP, ae_map_iff hXm hLm]
    exact hae0.mono fun h hh => hh.1
  obtain ⟨hgap, ht, hρ⟩ := cle_marks K u0
  have hd : 2 * π - b ∈ Icc (0 : ℝ) (2 * π) := ⟨by linarith [Real.pi_pos], by linarith⟩
  have habw : ab.w = b := bare_start K hb0 (by linarith [Real.pi_pos])
  have habgap : ab.gap (jbare K u') = 2 * π - b := by
    have h1 : ab.gap (jbare K u') = fullTurn + 2 * π * (((0 : ℤ)) : ℝ) - ab.w := rfl
    rw [h1, habw]
    unfold fullTurn
    push_cast
    ring
  obtain ⟨hbt, hbρ⟩ := bare_marks K u'
  have hk := kernel_force (C := C) (C' := C) hK hd hab (jbare K u') habgap hbt hbρ
  obtain ⟨hm, hmk⟩ := cut_markov (C := C) hK hb0 hbπ ha0 (jcle K u0) hgap ht hρ hlife
  set R := cutRecord a0 2 b with hRdef
  set G := cutRest K b C0 C a0 2 with hGdef
  change AEMeasurable (fun x => (R x, G x)) (diskK K 0 C0 a0) at hm
  change (diskK K 0 C0 a0).map (fun x => (R x, G x)) =
    ((diskK K 0 C0 a0).map R).prod (diskK K 0 C (forceWord K (2 * π - b))) at hmk
  set Q := diskK K 0 C (forceWord K (2 * π - b)) with hQdef
  set s := forceShift K K (2 * π - b) C C ab.w with hsdef
  set Θ : DiskPair → HField := fun y => fromDisk K u' (rotField ab.w (-s) y.2) with hΘ
  have hΘm : Measurable Θ := (measurable_fromDisk K hu').comp
    ((measurable_rotField _ _).comp measurable_snd)
  set Ψ : DiskPair → DiskPair := fun x =>
    (turnRadial (forceWord K (2 * π - b)) ab (-ab.w) (fun _ => jbare K u') x.1,
      rotField (-ab.w) s x.2) with hΨdef
  have hΨm : Measurable Ψ := ((measurable_turnRadial _ _ _ _).comp measurable_fst).prodMk
    ((measurable_rotField _ _).comp measurable_snd)
  have hQ : Q = μb.map (fun h => Ψ (Xb h)) := by
    rw [hk, ← hPb, AEMeasurable.map_map_of_aemeasurable hΨm.aemeasurable hXbm]
    rfl
  have hΘΨ (h : HField) : Θ (Ψ (Xb h)) = h := by
    show fromDisk K u' (rotField ab.w (-s) (rotField (-ab.w) s (diskTargetField K u' h))) = h
    have e := rotField_back (-ab.w) s (diskTargetField K u' h)
    rw [neg_neg] at e
    rw [e]
    exact fromDisk_diskTargetField K hu' h
  have hfin : IsProbabilityMeasure (diskK K 0 C0 a0) := by
    have hL : DiskKernels K 0 C0 (diskK K 0 C0) :=
      Classical.epsilon_spec (exists_diskKernels_all K 0 C0 hK0)
    exact hL.1.2 a0 ha0.1
  have hfinQ : IsProbabilityMeasure Q :=
    (Classical.epsilon_spec (exists_diskKernels_all K 0 C hK0)).1.2 _
      (forceWord_legal hK hd).1
  have hfinc : IsProbabilityMeasure μc := by
    have h1 : IsProbabilityMeasure (μc.map X) := hP ▸ hfin
    exact Measure.isProbabilityMeasure_of_map hXm
  have hRG : AEMeasurable (fun h => (R (X h), G (X h))) μc := by
    have h1 : AEMeasurable (fun x => (R x, G x)) (μc.map X) := hP.symm ▸ hm
    exact h1.comp_aemeasurable hXm
  have hRGmap : μc.map (fun h => (R (X h), G (X h))) = ((diskK K 0 C0 a0).map R).prod Q := by
    have h1 : AEMeasurable (fun x => (R x, G x)) (μc.map X) := hP.symm ▸ hm
    have h2 := AEMeasurable.map_map_of_aemeasurable h1 hXm
    rw [hP] at h2
    rw [← hmk, h2]
    rfl
  have hRm : AEMeasurable R (diskK K 0 C0 a0) := measurable_fst.comp_aemeasurable hm
  have hfinR : IsProbabilityMeasure ((diskK K 0 C0 a0).map R) := (Measure.isProbabilityMeasure_map_iff hRm).2 hfin
  have hE : μc.map (fun h => R (X h)) = (diskK K 0 C0 a0).map R := by
    have h1 : AEMeasurable R (μc.map X) := hP.symm ▸ hRm
    have h2 := AEMeasurable.map_map_of_aemeasurable h1 hXm
    rw [hP] at h2
    exact h2.symm
  refine ⟨fun h => Θ (G (X h)), measurable_fst.comp_aemeasurable hRG,
    hΘm.comp_aemeasurable (measurable_snd.comp_aemeasurable hRG), ?_, ?_⟩
  · have hQΘ : Q.map Θ = μb := by
      rw [hQ, AEMeasurable.map_map_of_aemeasurable hΘm.aemeasurable
        (show AEMeasurable (fun h => Ψ (Xb h)) μb from hΨm.comp_aemeasurable hXbm)]
      have e : (Θ ∘ fun h => Ψ (Xb h)) = id := funext hΘΨ
      rw [e, Measure.map_id]
    have hpm : Measurable (Prod.map (id : _ → _) Θ :
        (ℝ≥0 × ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞) × CircleWord) × DiskPair →
          (ℝ≥0 × ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞) × CircleWord) × HField) :=
      measurable_id.prodMap hΘm
    have e1 : μc.map (fun h => (R (X h), Θ (G (X h)))) =
        (μc.map (fun h => (R (X h), G (X h)))).map (Prod.map id Θ) := by
      rw [AEMeasurable.map_map_of_aemeasurable hpm.aemeasurable hRG]
      rfl
    change μc.map (fun h => (R (X h), Θ (G (X h)))) = (μc.map (fun h => R (X h))).prod μb
    rw [e1, hRGmap, hE, ← Measure.map_prod_map _ _ measurable_id hΘm, Measure.map_id, hQΘ]
  · -- the law of the turned rest
    have hGQ : μc.map (fun h => G (X h)) = Q := by
      have h1 := AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hRG
      have e : μc.map (fun h => G (X h)) = (μc.map (fun h => (R (X h), G (X h)))).map Prod.snd :=
        h1.symm
      rw [e, hRGmap, Measure.map_snd_prod, measure_univ, one_smul]
    have hGm : AEMeasurable (fun h => G (X h)) μc := measurable_snd.comp_aemeasurable hRG
    have hbr : Measurable fun h => radialTarget K .bare u' h :=
      (measurable_branch_bare K hK0).comp
        ((measurable_const : Measurable fun _ : HField => (⟨u', hu'⟩ : H)).prodMk measurable_id)
    set Z : DiskPair → Radial := fun y =>
      turnRadial (forceWord K (2 * π - b)) ab (-ab.w) (fun _ => jbare K u')
        (radialTarget K .bare u' (Θ y)) with hZ
    have hZm : Measurable Z := (measurable_turnRadial _ _ _ _).comp (hbr.comp hΘm)
    set S : Set DiskPair := {y | (∀ q : ℚ, y.1.W (q : ℝ).toNNReal = (Z y).W (q : ℝ).toNNReal) ∧
      (∀ q : ℚ, y.1.V 0 (q : ℝ).toNNReal = (Z y).V 0 (q : ℝ).toNNReal) ∧
      y.1.life = (Z y).life ∧ y.1 ∈ RadTransfer.Cont ∧
      radialTarget K .bare u' (Θ y) ∈ RadTransfer.Cont ∧
      (radialTarget K .bare u' (Θ y)).life = ⊤} with hSdef
    have hlm : Measurable fun r : Radial => r.life :=
      measurable_fst.comp (measurable_snd.comp (measurable_snd.comp RadTransfer.measurable_obs))
    have hSm : MeasurableSet S := by
      simp only [hSdef, setOf_and, setOf_forall]
      refine (MeasurableSet.iInter fun q => ?_).inter ((MeasurableSet.iInter fun q => ?_).inter
        ((measurableSet_eq_fun (hlm.comp measurable_fst) (hlm.comp hZm)).inter
        ((measurable_fst RadTransfer.measurableSet_cont).inter
        (((hbr.comp hΘm) RadTransfer.measurableSet_cont).inter
        ((hlm.comp (hbr.comp hΘm)) (measurableSet_singleton ⊤))))))
      · exact measurableSet_eq_fun ((RadTransfer.measurable_W _).comp measurable_fst)
          ((RadTransfer.measurable_W _).comp hZm)
      · exact measurableSet_eq_fun ((RadTransfer.measurable_V _ _).comp measurable_fst)
          ((RadTransfer.measurable_V _ _).comp hZm)
    have hQS : ∀ᵐ y ∂Q, y ∈ S := by
      rw [hQ]
      refine (ae_map_iff (p := fun y => y ∈ S) (show AEMeasurable (fun h => Ψ (Xb h)) μb from
        hΨm.comp_aemeasurable hXbm) hSm).2 ?_
      have hcont : ∀ᵐ h ∂μb, radialTarget K .bare u' h ∈ RadTransfer.Cont := by
        have h1 : ∀ᵐ x ∂diskK K 0 C ab, x.1 ∈ RadTransfer.Cont := by
          have hL : DiskKernels K 0 C (diskK K 0 C) :=
            Classical.epsilon_spec (exists_diskKernels_all K 0 C hK0)
          obtain ⟨hcoup, -⟩ := hL.2 ab hab.1
          rw [zero_div] at hcoup
          have h2 : ∀ᵐ r ∂radial K 0 ab, r ∈ RadTransfer.Cont := by
            filter_upwards [N24_1.ae_radial_solves_all (μ := 0) hK0 hab] with r hr
            exact ⟨hr.2.1, hr.2.2.1⟩
          rw [← hcoup.1] at h2
          exact ae_of_ae_map measurable_fst.aemeasurable h2
        rw [← hPb] at h1
        exact ae_of_ae_map hXbm h1
      filter_upwards [hcont, haeb] with h hc hl
      have hZe : Z (Ψ (Xb h)) = (Ψ (Xb h)).1 := by
        show turnRadial _ _ _ _ (radialTarget K .bare u' (Θ (Ψ (Xb h)))) = _
        rw [hΘΨ]
      have hyc : (Ψ (Xb h)).1 ∈ RadTransfer.Cont := by
        show turnRadial _ _ _ _ (radialTarget K .bare u' h) ∈ _
        rw [turnRadial_eq _ _ _ _ hc]
        exact turnCore_cont _ _ _ _ hc
      refine ⟨fun q => by rw [hZe], fun q => by rw [hZe], by rw [hZe], hyc, ?_, ?_⟩
      · rw [hΘΨ]; exact hc
      · rw [hΘΨ]; exact hl.1
    rw [← hGQ] at hQS
    have hcut : ∀ᵐ h ∂μc, (X h).1 ∈ RadTransfer.Cont ∧ gapAt (X h).1 2 (hitTime 2 b (X h).1) = b := by
      have h1 := ae_disk_cut hK hb0 hbπ ha0 (jcle K u0) hgap ht hρ hlife
      rw [← hP] at h1
      exact ae_of_ae_map hXm h1
    filter_upwards [ae_of_ae_map hGm hQS, hcut, hae0] with h hS hc hl
    obtain ⟨hW, hV, hlife', hyc, hbc, hbl⟩ := hS
    set y := G (X h) with hy
    set r := radialTarget K (cleWord K) u0 h with hr
    set τ := hitTime 2 b r with hτ
    set rb := radialTarget K .bare u' (Θ y) with hrb
    have hrc : r ∈ RadTransfer.Cont := hc.1
    have hrest : r.rest τ ∈ RadTransfer.Cont :=
      ⟨hrc.1.comp (continuous_const.add continuous_id),
        fun i => (hrc.2 i).comp (continuous_const.add continuous_id)⟩
    have hy1 : y.1 = turnForce 2 (r.W τ) (r.rest τ) := rfl
    have hyW (t : ℝ≥0) : y.1.W t = r.W (τ + t) + -(r.W τ) := by
      rw [hy1, turnForce, if_pos hrest]
      rfl
    have hyV (t : ℝ≥0) : y.1.V 0 t = r.V 2 (τ + t) + -(r.W τ) := by
      rw [hy1, turnForce, if_pos hrest]
      rfl
    have hZc : Z y = turnCore (forceWord K (2 * π - b)) ab (-ab.w) (fun _ => jbare K u') rb :=
      turnRadial_eq _ _ _ _ hbc
    have hZW (t : ℝ≥0) : (Z y).W t = rb.W t + -ab.w := by
      rw [hZc]
      rfl
    have hZV (t : ℝ≥0) : (Z y).V 0 t = rb.V 1 t + -ab.w := by
      rw [hZc]
      simp only [turnCore]
      rw [dif_pos (show 0 < (forceWord K (2 * π - b)).data.length from Nat.one_pos)]
      have h1 : ab.offset (jbare K u') = 0 := by
        show 2 * π * (((0 : ℤ)) : ℝ) = 0
        simp
      have h2 : (forceWord K (2 * π - b)).offset ⟨0, Nat.one_pos⟩ = 0 := by
        show 2 * π * (((0 : ℤ)) : ℝ) = 0
        simp
      rw [h1, h2]
      show rb.V 1 t + (-ab.w + 0 - 0) = rb.V 1 t + -ab.w
      ring
    have hZcont : Z y ∈ RadTransfer.Cont := by
      rw [hZc]
      exact turnCore_cont _ _ _ _ hbc
    have hdense : DenseRange fun q : ℚ => (q : ℝ).toNNReal :=
      (Function.Surjective.denseRange fun x : ℝ≥0 => ⟨(x : ℝ), Real.toNNReal_coe⟩).comp
        Rat.denseRange_cast continuous_real_toNNReal
    have eW : y.1.W = (Z y).W :=
      hdense.equalizer hyc.1 hZcont.1 (funext hW)
    have eV : y.1.V 0 = (Z y).V 0 :=
      hdense.equalizer (hyc.2 0) (hZcont.2 0) (funext hV)
    have hrl : r.life = ⊤ := hl.1
    have hfield : diskTargetField K u' (Θ y) = rotField b (-(b * (K - 4) / (2 * Real.sqrt K)))
        (rotField (-(r.W τ)) (C - C0 + r.W τ * (K - 4) / (2 * Real.sqrt K))
          (r.rechart (a0.strength K) (chi K) 0 τ (diskTargetField K u0 h))) := by
      have hy2 : y.2 = rotField (-(r.W τ)) (forceShift K K (2 * π - b) C C0 (r.W τ))
          (r.rechart (a0.strength K) (chi K) 0 τ (diskTargetField K u0 h)) := rfl
      have e1 : forceShift K K (2 * π - b) C C0 (r.W τ) =
          C - C0 + r.W τ * (K - 4) / (2 * Real.sqrt K) := forceShift_eq K _ _ _ _
      have e2 : s = b * (K - 4) / (2 * Real.sqrt K) := by
        rw [hsdef, forceShift_eq, habw]
        ring
      show diskTargetField K u' (fromDisk K u' (rotField ab.w (-s) y.2)) = _
      rw [diskTargetField_fromDisk K hu', habw, e2, hy2, e1]
    refine ⟨hc.2, hrl, hbl, fun t => ?_, fun t => ?_, hfield⟩
    · have h1 := congrFun eW t
      rw [hyW, hZW, habw] at h1
      show rb.W t = r.W (τ + t) - r.W τ + b
      linarith
    · have h1 := congrFun eV t
      rw [hyV, hZV, habw] at h1
      show rb.V 1 t = r.V 2 (τ + t) - r.W τ + b
      linarith

end IGBlueprint.Lib.N36_3
