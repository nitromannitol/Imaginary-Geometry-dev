import IGBlueprint.Walk
import IGBlueprint.Updates
import IGBlueprint.Lib.N7_3Pocket
import IGBlueprint.Lib.N62_4StageGraph
import IGBlueprint.Lib.N15_1Markov
import IGBlueprint.Lib.N7_2Algebra
import IGBlueprint.Lib.N29_2ChartPullback
import IGBlueprint.Lib.N9_5PullMeas
import IGBlueprint.Lib.N42_1WordReads
import IGBlueprint.Lib.N42_1RootCode
import IGBlueprint.Lib.N4_5W
import IGBlueprint.Lib.N4_1Mk
import InteractingSLE.Spec.Exist.FlowField
import InteractingSLE.Spec.Sec2.T2426Cert
import InteractingSLE.Spec.Theorem15Inputs
import InteractingSLE.Foundations.Harmonic.MaxPrinciple

/-!
# Node 7.3, Module 1: Sampler, conformal field transport, and pass-word invariants

1. `sampler_sampleStage`: `Sampler sampleStage` via `N62_4.exists_uniform_stageGraph`.
2. `isProbabilityMeasure_word_field`: `IsProbabilityMeasure (w.field k)` for `0 < k`, `w.ordered`.
3. `hasLawOn_pullAdd_H`: conformal transport of `gffLaw hWin m` under any conformal bijection
   `f : H → H` plus continuous `g`, specialized to:
   - `hasLawOn_translate_word`: real translation `z ↦ z + x` for `Cursor.connect` (`w.atNewRoot k x`);
   - `hasLawOn_turnedField`: inversion `z ↦ -z⁻¹` plus `chi k * (2 * z.arg - π) + s.sign * 2 * lp k`
     for `Pass.turnedField` (`(passWord k s v).field k → (passWord k s.opp v.flip).field k`).
4. `PassWordOK k s w`: the invariant `w.ordered ∧ ∀ r ≥ 0, avoid k ≤ w.cum s.opp r`, preserved by
   `passWord`, `Cursor.connect`, and finite-lifetime `Cursor.activeStep`, with strict decrease in
   `(w.sites s ∩ s.ray).ncard` at every non-terminal step.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N7_3Base

open IGBlueprint InteractingSLE LQGMetric
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open SupercriticalConformalCovariance.ZBConformal
open IGBlueprint.Lib.N7_2Algebra

/-! ### 1. `Sampler sampleStage` and probability law of `w.field k` -/

theorem sampler_sampleStage : Sampler sampleStage := by
  refine Classical.epsilon_spec ?_
  obtain ⟨G, hGm, hG⟩ := IGBlueprint.Lib.N62_4.exists_uniform_stageGraph
  refine ⟨fun x => G ((x.1, x.2.1), x.2.2),
    hGm.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)),
    fun k hk w hw => hG k w hk.1 hw.1⟩

theorem mem_fillH_of_mem {A : Set ℂ} {z : ℂ} (h : z ∈ QuantumZipper.H ∧ z ∈ A) :
    z ∈ InteractingSLE.fillH A :=
  ⟨h.1, Or.inl (subset_closure h.2)⟩

theorem isComp_H_diff_fillH {A : Set ℂ} (hAc : IsClosed A) (hAb : Bornology.IsBounded A) :
    IsComp (QuantumZipper.H \ A) (QuantumZipper.H \ InteractingSLE.fillH A) := by
  obtain ⟨R, hR, hAR⟩ := InteractingSLE.exists_closure_subset_ball hAb
  let z0 : ℂ := ((R + 1 : ℝ) : ℂ) * Complex.I
  have hz0_H : z0 ∈ QuantumZipper.H := by
    show 0 < z0.im; simp [z0]; linarith
  have hz0_not : z0 ∉ closure A := fun h => by
    have hb := mem_ball_zero_iff.1 (hAR h)
    have hn : ‖z0‖ = R + 1 := by
      simp only [z0, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith : (0 : ℝ) < R + 1)]
    linarith
  refine ⟨z0, ⟨hz0_H, by rwa [hAc.closure_eq] at hz0_not⟩, ?_⟩
  rw [InteractingSLE.H_diff_fillH hR hAR, hAc.closure_eq]

theorem isPiecewiseConstant_word_heights (w : Word) (k : ℝ) :
    IsPiecewiseConstantBoundaryData (w.heights k) w.breaks := by
  intro x hx
  set S : Finset ℝ := w.breaks
  have hS : x ∉ S := hx
  have hopen : IsOpen ((S : Set ℝ)ᶜ) := S.finite_toSet.isClosed.isOpen_compl
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen x hS
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  have hsign : ∀ a ∈ S, (y < a ↔ x < a) ∧ (a ≤ y ↔ a ≤ x) := fun a ha => by
    have hax : a ≠ x := fun h => hS (h ▸ ha)
    have hdist : |y - x| < δ := by rwa [Metric.mem_ball, Real.dist_eq] at hy
    have hda : δ ≤ |a - x| := by
      by_contra hlt
      push Not at hlt
      exact hball (show a ∈ Metric.ball x δ by rwa [Metric.mem_ball, Real.dist_eq]) ha
    rcases lt_or_gt_of_ne hax with hlt | hgt
    · rw [abs_of_neg (sub_neg.2 hlt)] at hda
      have h1 : a < y := by linarith [(abs_lt.1 hdist).1]
      exact ⟨⟨fun h => absurd h (not_lt.2 h1.le), fun h => absurd h (not_lt.2 hlt.le)⟩,
        ⟨fun _ => hlt.le, fun _ => h1.le⟩⟩
    · rw [abs_of_pos (sub_pos.2 hgt)] at hda
      have h1 : y < a := by linarith [(abs_lt.1 hdist).2]
      exact ⟨⟨fun _ => hgt, fun _ => h1⟩,
        ⟨fun h => absurd h (not_le.2 h1), fun h => absurd h (not_le.2 hgt)⟩⟩
  have h0S : (0 : ℝ) ∈ S := Finset.mem_insert_self 0 _
  have hxL_S : ∀ i : Fin w.left.length, w.xL i ∈ S := fun i =>
    Finset.mem_insert_of_mem (List.mem_toFinset.2
      (List.mem_map.2 ⟨w.left.get i, List.mem_append_left _ (List.get_mem _ _), rfl⟩))
  have hxR_S : ∀ j : Fin w.right.length, w.xR j ∈ S := fun j =>
    Finset.mem_insert_of_mem (List.mem_toFinset.2
      (List.mem_map.2 ⟨w.right.get j, List.mem_append_right _ (List.get_mem _ _), rfl⟩))
  have hL_eq : Finset.univ.filter (fun i => y < w.xL i) = Finset.univ.filter (fun i => x < w.xL i) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hsign (w.xL i) (hxL_S i)).1
  have hR_eq : Finset.univ.filter (fun j => w.xR j ≤ y) = Finset.univ.filter (fun j => w.xR j ≤ x) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hsign (w.xR j) (hxR_S j)).2
  simp only [Word.heights, forceBoundaryData, (hsign 0 h0S).1, hL_eq, hR_eq]

theorem word_mean_spec {k : ℝ} (_hk : 0 < k) (w : Word) :
    IsBoundedHarmonicExtension (w.heights k) w.marks (w.mean k) :=
  N4_1.mean_spec' k w

theorem continuousOn_word_mean {k : ℝ} (hk : 0 < k) (w : Word) :
    ContinuousOn (w.mean k) (points hWin) :=
  (word_mean_spec hk w).1.continuousOn

theorem isProbabilityMeasure_word_field {k : ℝ} (hk : 0 < k) (w : Word) :
    IsProbabilityMeasure (w.field k) :=
  N25_2.isProbabilityMeasure_gffLaw (LQGMetric.zbAdmissible_of_subset_H subset_rfl)
    ((continuousOn_word_mean hk w).locallyIntegrableOn hWin.isOpen.measurableSet)

/-! ### 2. Conformal transport of `gffLaw hWin m` under `pullAdd hWin f g` -/

theorem hasLawOn_pullAdd_H {f fInv : ℂ → ℂ} {m g : ℂ → ℝ}
    (hf : IsConformalBijection f (hWin : Set ℂ) (hWin : Set ℂ))
    (hcrit : ∀ z ∈ points hWin, deriv f z ≠ 0)
    (hInv_mem : ∀ z ∈ H, fInv z ∈ H)
    (hInv_left : ∀ z ∈ H, fInv (f z) = z)
    (hInv_right : ∀ z ∈ H, f (fInv z) = z)
    (hf_deriv : ∀ z ∈ H, DifferentiableAt ℂ f z)
    (hInv_deriv : ∀ z ∈ H, DifferentiableAt ℂ fInv z)
    (hm : ContinuousOn m (points hWin)) (hg : ContinuousOn g (points hWin)) :
    HasLawOn (gffLaw hWin m) (pullAdd hWin f g) (gffLaw hWin fun z => m (f z) + g z) := by
  have hmaps : MapsTo f (points hWin) (points hWin) := hf.2.1
  have himg : f '' points hWin = points hWin := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hmaps hz
    · intro hw; exact ⟨fInv w, hInv_mem w hw, hInv_right w hw⟩
  have hinvFun : ∀ w ∈ H, Function.invFunOn f (points hWin) w = fInv w := fun w hw => by
    have hex : ∃ a ∈ points hWin, f a = w := ⟨fInv w, hInv_mem w hw, hInv_right w hw⟩
    have hmem : Function.invFunOn f (points hWin) w ∈ H := Function.invFunOn_mem hex
    rw [← hInv_left _ hmem, Function.invFunOn_eq hex]
  have hpush : ∀ (φ : Test hWin) {x : ℂ}, x ∈ H →
      confPushTest hf φ (f x) * ‖deriv f x‖ ^ 2 = φ x := by
    intro φ x hx
    have hfx : f x ∈ H := hmaps hx
    have he : Function.invFunOn f (points hWin) =ᶠ[𝓝 (f x)] fInv :=
      Filter.eventuallyEq_of_mem (QuantumZipper.isOpen_H.mem_nhds hfx) fun y hy => hinvFun y hy
    change (points hWin).indicator (fun y => ‖deriv (Function.invFunOn f (points hWin)) y‖ ^ 2 *
      φ (Function.invFunOn f (points hWin) y)) (f x) * ‖deriv f x‖ ^ 2 = φ x
    rw [indicator_of_mem (show f x ∈ points hWin from hfx), he.deriv_eq, hinvFun (f x) hfx, hInv_left x hx]
    have hcomp : HasDerivAt (fInv ∘ f) (deriv fInv (f x) * deriv f x) x :=
      (hInv_deriv (f x) hfx).hasDerivAt.comp x (hf_deriv x hx).hasDerivAt
    have hid : (fInv ∘ f) =ᶠ[𝓝 x] id :=
      Filter.eventuallyEq_of_mem (QuantumZipper.isOpen_H.mem_nhds hx) fun y hy => hInv_left y hy
    have hmul : deriv fInv (f x) * deriv f x = 1 :=
      (hcomp.congr_of_eventuallyEq hid.symm).unique (hasDerivAt_id x)
    calc ‖deriv fInv (f x)‖ ^ 2 * φ x * ‖deriv f x‖ ^ 2
        = ‖deriv fInv (f x) * deriv f x‖ ^ 2 * φ x := by rw [norm_mul]; ring
      _ = φ x := by rw [hmul, norm_one]; ring
  have hspec : ∀ h : HField, PullAdd f g h (pullAdd hWin f g h) := fun h =>
    Classical.epsilon_spec (p := PullAdd f g h)
      ⟨distPullback hf h + Distribution.ofFun hWin g volume ⊤, fun φ =>
        ⟨confPushTest hf φ, by have hts : tsupport ⇑(confPushTest hf φ) ⊆ points hWin := (confPushTest hf φ).tsupport_subset; simpa only [himg] using hts,
          fun x hx => hpush φ hx, by
            show h _ + Distribution.ofFun hWin g volume ⊤ φ = _
            rw [Distribution.ofFun_apply (hg.locallyIntegrableOn hWin.isOpen.measurableSet)]
            congr 1; congr 1; funext x; rw [smul_eq_mul, mul_comm]⟩⟩
  have happly : ∀ (h : HField) (φ : Test hWin),
      pullAdd hWin f g h φ = h (confPushTest hf φ) + ∫ x, g x * φ x := fun h φ => by
    obtain ⟨ψ, hψs, hψ, he⟩ := hspec h φ
    have hs : tsupport (confPushTest hf φ) ⊆ f '' points hWin :=
      by have hts : tsupport ⇑(confPushTest hf φ) ⊆ points hWin := (confPushTest hf φ).tsupport_subset; simpa only [himg] using hts
    rw [he, N9_5.push_unique hcrit φ hψs hs hψ fun x hx => hpush φ hx]
  have hmeas : Measurable (pullAdd hWin f g : HField → HField) :=
    N9_5.measurable_pullAdd hcrit fun h => ⟨_, hspec h⟩
  have hmf : ContinuousOn (fun z => m (f z)) (points hWin) :=
    hm.comp (fun z hz => (hf_deriv z hz).continuousAt.continuousWithinAt) hmaps
  have hloc : LocallyIntegrableOn (fun z => m (f z) + g z) (points hWin) :=
    (hmf.add hg).locallyIntegrableOn hWin.isOpen.measurableSet
  obtain ⟨hP, _, hZ⟩ := N25_2.gff_gffLaw (LQGMetric.zbAdmissible_of_subset_H subset_rfl)
    (hm.locallyIntegrableOn hWin.isOpen.measurableSet)
  have hZ' := isZBGFFProcess_pullProcess hf hZ
  have hG : GFF (gffLaw hWin m) (pullAdd hWin f g) (fun z => m (f z) + g z) := by
    refine ⟨hP, hmeas, ?_⟩
    convert hZ' using 2 with φ
    funext T
    rw [happly]
    unfold pullProcess
    beta_reduce
    rw [integral_mul_confPushTest hf φ m]
    have e : ∫ z, (m (f z) + g z) * φ z = (∫ z, m (f z) * φ z) + ∫ z, g z * φ z := by
      rw [← integral_add (N37_3.integrable_mul_test hmf φ) (N37_3.integrable_mul_test hg φ)]
      congr 1; funext z; ring
    rw [e]; simp only [id_eq]; ring
  exact ⟨hmeas.aemeasurable, N4_1.map_eq_gffLaw' hloc hG⟩

/-! ### 3. Translation (`Cursor.connect`) and inversion (`Pass.turnedField`) field laws -/

theorem hasLawOn_translate_word {k : ℝ} (hk : 0 < k) (w : Word) (x : ℝ) :
    HasLawOn (w.field k) (pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => 0))
      ((w.atNewRoot k x).field k) := by
  let f : ℂ → ℂ := fun z => z + (x : ℂ)
  let fInv : ℂ → ℂ := fun z => z - (x : ℂ)
  have hf_mem : ∀ z ∈ H, f z ∈ H := fun z hz => by
    show 0 < (z + (x : ℂ)).im; simpa using (show (0 : ℝ) < z.im from hz)
  have hInv_mem : ∀ z ∈ H, fInv z ∈ H := fun z hz => by
    show 0 < (z - (x : ℂ)).im; simpa using (show (0 : ℝ) < z.im from hz)
  have hf_diff : ∀ z ∈ H, DifferentiableAt ℂ f z := fun z _ =>
    (differentiableAt_id.add (differentiableAt_const _))
  have hInv_diff : ∀ z ∈ H, DifferentiableAt ℂ fInv z := fun z _ =>
    (differentiableAt_id.sub (differentiableAt_const _))
  have hf_conf : IsConformalBijection f (hWin : Set ℂ) (hWin : Set ℂ) :=
    ⟨fun z hz => (hf_diff z hz).differentiableWithinAt, hf_mem,
      fun a _ b _ h => add_right_cancel h,
      fun z hz => ⟨fInv z, hInv_mem z hz, sub_add_cancel z _⟩⟩
  have hcrit : ∀ z ∈ points hWin, deriv f z ≠ 0 := fun z _ => by
    have : deriv f z = 1 := ((hasDerivAt_id z).add_const (x : ℂ)).deriv
    rw [this]; exact one_ne_zero
  have hlaw := hasLawOn_pullAdd_H (g := fun _ => (0 : ℝ)) hf_conf hcrit hInv_mem
    (fun z _ => add_sub_cancel_right z _) (fun z _ => sub_add_cancel z _)
    hf_diff hInv_diff (continuousOn_word_mean hk w) continuousOn_const
  have hmean_eq : ∀ z ∈ points hWin, w.mean k (f z) + 0 = (w.atNewRoot k x).mean k z := by
    intro z hz
    rw [add_zero]
    have hb := isPiecewiseConstant_word_heights w k
    have hu₀ : IsBoundedHarmonicExtension (w.heights k) (w.breaks : Set ℝ) (w.mean k) := by
      have h0 := word_mean_spec hk w
      refine ⟨h0.1, h0.2.1, fun y hy => h0.2.2 y fun hm => hy ?_⟩
      rcases hm with rfl | (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact Finset.mem_coe.2 (Finset.mem_insert_self 0 _)
      · exact Finset.mem_coe.2 (Finset.mem_insert_of_mem (List.mem_toFinset.2
          (List.mem_map.2 ⟨w.left.get i, List.mem_append_left _ (List.get_mem _ _), rfl⟩)))
      · exact Finset.mem_coe.2 (Finset.mem_insert_of_mem (List.mem_toFinset.2
          (List.mem_map.2 ⟨w.right.get j, List.mem_append_right _ (List.get_mem _ _), rfl⟩)))
    have hu := word_mean_spec hk (w.atNewRoot k x)
    have hfl_eq : (w.atNewRoot k x).heights k = forceBoundaryData k (flowLineRhoL k (w.heights k) w.breaks x 0)
        (flowLineRhoR k (w.heights k) w.breaks x 0)
        (flowLineXL (w.heights k) w.breaks x) (flowLineXR (w.heights k) w.breaks x) := by
      funext y
      conv_lhs => unfold Word.heights Word.atNewRoot Steps.word InteractingSLE.forceBoundaryData
      conv_rhs => unfold InteractingSLE.forceBoundaryData
      simp only [Word.xL, Word.xR, Word.ρL, Word.ρR, List.get_eq_getElem, List.getElem_ofFn, List.length_ofFn]
      split_ifs
      · congr 2
        refine Finset.sum_bij (fun i _ => (⟨i.1, by simpa using i.2⟩ : Fin _))
          (fun i hi => by simpa using hi) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun b hb => ⟨⟨b.1, by simpa using b.2⟩, by simpa using hb, rfl⟩) (fun _ _ => rfl)
      · congr 2
        refine Finset.sum_bij (fun i _ => (⟨i.1, by simpa using i.2⟩ : Fin _))
          (fun i hi => by simpa using hi) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun b hb => ⟨⟨b.1, by simpa using b.2⟩, by simpa using hb, rfl⟩) (fun _ _ => rfl)
    have hfl_mk : (w.atNewRoot k x).marks = forceJumpSet (flowLineXL (w.heights k) w.breaks x) (flowLineXR (w.heights k) w.breaks x) := by
      ext y; unfold Word.marks forceJumpSet Word.atNewRoot Steps.word Word.xL Word.xR
      simp only [List.get_eq_getElem, List.getElem_ofFn, List.length_ofFn, mem_union, mem_insert_iff, mem_setOf_eq, mem_range]
      constructor
      · rintro (h0 | ⟨i, hi⟩ | ⟨j, hj⟩)
        · exact Or.inl h0
        · exact Or.inr (Or.inl ⟨⟨i.1, by simpa using i.2⟩, hi⟩)
        · exact Or.inr (Or.inr ⟨⟨j.1, by simpa using j.2⟩, hj⟩)
      · rintro (h0 | ⟨i, hi⟩ | ⟨j, hj⟩)
        · exact Or.inl h0
        · exact Or.inr (Or.inl ⟨⟨i.1, by simpa using i.2⟩, hi⟩)
        · exact Or.inr (Or.inr ⟨⟨j.1, by simpa using j.2⟩, hj⟩)
    have hu' : IsBoundedHarmonicExtension
        (forceBoundaryData k (flowLineRhoL k (w.heights k) w.breaks x 0)
          (flowLineRhoR k (w.heights k) w.breaks x 0)
          (flowLineXL (w.heights k) w.breaks x) (flowLineXR (w.heights k) w.breaks x))
        (forceJumpSet (flowLineXL (w.heights k) w.breaks x) (flowLineXR (w.heights k) w.breaks x))
        ((w.atNewRoot k x).mean k) := by
      rwa [← hfl_eq, ← hfl_mk]
    have hfl := InteractingSLE.Exist.eqOn_flowLine_harmonicExtension hk hb x 0 hu₀ hu'
    have h1 := hfl hz
    simp only [zero_mul, add_zero] at h1
    exact h1.symm
  unfold Word.field
  rwa [N7_3Pocket.gffLaw_congr hmean_eq] at hlaw

theorem pi_mul_chi_eq {k : ℝ} (hk : 0 < k) :
    π * chi k = 2 * lam k - 2 * lp k := by
  unfold chi QuantumZipper.chiC lp lam InteractingSLE.sleLambda dual
  have hsq : √k ≠ 0 := (Real.sqrt_pos.2 hk).ne'
  have h16 : √(16 / k) = 4 / √k := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 16), show (16 : ℝ) = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  rw [h16]
  field_simp [hsq]
  ring

theorem lam_mul_one_add_avoid {k : ℝ} (hk : 0 < k) :
    lam k * (1 + avoid k) = 2 * lp k - lam k := by
  unfold avoid lp lam InteractingSLE.sleLambda dual
  have hsq : √k ≠ 0 := (Real.sqrt_pos.2 hk).ne'
  have h16 : √(16 / k) = 4 / √k := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 16), show (16 : ℝ) = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  rw [h16]
  field_simp [hsq]
  rw [Real.sq_sqrt hk.le]
  ring

theorem passWord_heights_eq {k : ℝ} (hk : 0 < k) (s : Side) {v : Wall} (hv : v.valid)
    {y : ℝ} (hy : y ∉ (passWord k s v).marks) :
    (passWord k s v).heights k y =
      if y ∈ s.ray then s.sign * lam k * (v.val |y| - 1)
      else -(s.sign * (2 * lp k - lam k)) := by
  have hy0 : y ≠ 0 := fun h => hy (h ▸ Or.inl rfl)
  have hlam : Real.pi / Real.sqrt k = lam k := rfl
  have hcum_s : ∀ r, 0 ≤ r → (passWord k s v).cum s r = -2 + v.val r := fun r hr => by
    have hat : (passWord k s v).atSide s = (v.change fun x => -2 + x).marks s := by
      cases s <;> rfl
    unfold Word.cum; rw [hat, N7_2Algebra.Profile.cum_marks_eq_val (N7_2Algebra.Wall.valid_change hv _) s hr,
      N7_2Algebra.Wall.val_change_eq hv]
  have hcum_opp : ∀ r, 0 ≤ r → (passWord k s v).cum s.opp r = avoid k := fun r hr => by
    have hat : (passWord k s v).atSide s.opp = [(0, avoid k)] := by cases s <;> rfl
    unfold Word.cum; rw [hat]; simp [hr]
  have hxL_nonpos : ∀ i, (passWord k s v).xL i ≤ 0 := fun i => by
    show ((passWord k s v).left.get i).1 ≤ 0
    rw [List.get_eq_getElem]
    cases s
    · rcases i with ⟨m, hm⟩
      cases m with
      | zero => simp [passWord, Side.select, Wall.marks]
      | succ r =>
        have hr : r < v.steps.length := by
          simp [passWord, Side.select, Wall.marks, Wall.change] at hm; omega
        have hpos := hv.2 ⟨r, hr⟩
        have h0 : -v.pos ⟨r, hr⟩ ≤ 0 := by linarith
        simpa [passWord, Side.select, Wall.marks, Wall.change, Wall.pos, Side.sign, List.get_eq_getElem] using h0
    · rcases i with ⟨m, hm⟩
      have hm0 : m = 0 := by simp [passWord, Side.select] at hm; omega
      subst hm0; simp [passWord, Side.select]
  have hxR_nonneg : ∀ j, 0 ≤ (passWord k s v).xR j := fun j => by
    show 0 ≤ ((passWord k s v).right.get j).1
    rw [List.get_eq_getElem]
    cases s
    · rcases j with ⟨m, hm⟩
      have hm0 : m = 0 := by simp [passWord, Side.select] at hm; omega
      subst hm0; simp [passWord, Side.select]
    · rcases j with ⟨m, hm⟩
      cases m with
      | zero => simp [passWord, Side.select, Wall.marks]
      | succ r =>
        have hr : r < v.steps.length := by
          simp [passWord, Side.select, Wall.marks, Wall.change] at hm; omega
        have hpos := hv.2 ⟨r, hr⟩
        have h0 : 0 ≤ v.pos ⟨r, hr⟩ := le_of_lt hpos
        simpa [passWord, Side.select, Wall.marks, Wall.change, Wall.pos, Side.sign, List.get_eq_getElem] using h0
  have hfiltL : y < 0 →
      (∑ i ∈ Finset.univ.filter (fun i => y < (passWord k s v).xL i), (passWord k s v).ρL i) =
        (passWord k s v).cum .left |y| := fun hylt => by
    unfold Word.cum Word.atSide Word.xL Word.ρL; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hne : (passWord k s v).xL i ≠ y := fun h => hy (Or.inr (Or.inl ⟨i, h⟩))
    have hle0 := hxL_nonpos i
    have hiff : y < (passWord k s v).xL i ↔ |(passWord k s v).xL i| ≤ |y| := by
      rw [abs_of_nonpos hle0, abs_of_neg hylt]
      constructor
      · intro h; linarith
      · intro h; exact lt_of_le_of_ne (by linarith) hne.symm
    simp only [Word.xL, Word.ρL, Word.atSide, Side.select, ↓reduceIte] at hiff ⊢
    change (if y < ((passWord k s v).left.get i).1 then ((passWord k s v).left.get i).2 else 0) =
      if |((passWord k s v).left.get i).1| ≤ |y| then ((passWord k s v).left.get i).2 else 0
    by_cases h1 : y < ((passWord k s v).left.get i).1
    · rw [if_pos h1, if_pos (hiff.1 h1)]
    · rw [if_neg h1, if_neg fun h2 => h1 (hiff.2 h2)]
  have hfiltR : 0 < y →
      (∑ j ∈ Finset.univ.filter (fun j => (passWord k s v).xR j ≤ y), (passWord k s v).ρR j) =
        (passWord k s v).cum .right |y| := fun hygt => by
    unfold Word.cum Word.atSide Word.xR Word.ρR; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hge0 := hxR_nonneg j
    have hiff : (passWord k s v).xR j ≤ y ↔ |(passWord k s v).xR j| ≤ |y| := by
      rw [abs_of_nonneg hge0, abs_of_pos hygt]
    simp only [Word.xR, Word.ρR, Word.atSide, Side.select, ↓reduceIte, Bool.false_eq_true] at hiff ⊢
    change (if ((passWord k s v).right.get j).1 ≤ y then ((passWord k s v).right.get j).2 else 0) =
      if |((passWord k s v).right.get j).1| ≤ |y| then ((passWord k s v).right.get j).2 else 0
    by_cases h1 : ((passWord k s v).right.get j).1 ≤ y
    · rw [if_pos h1, if_pos (hiff.1 h1)]
    · rw [if_neg h1, if_neg fun h2 => h1 (hiff.2 h2)]
  unfold Word.heights InteractingSLE.forceBoundaryData
  rw [hlam]
  rcases lt_or_gt_of_ne hy0 with hylt | hygt
  · rw [if_pos hylt, hfiltL hylt]
    cases s
    · have hray : y ∈ Side.left.ray := by show 0 < (-1 : ℝ) * y; linarith
      have hc := hcum_s |y| (abs_nonneg _); change (passWord k .left v).cum .left |y| = -2 + v.val |y| at hc
      rw [if_pos hray, hc]
      simp only [Side.sign, neg_mul, one_mul]; ring
    · have hray : y ∉ Side.right.ray := by show ¬ (0 < (1 : ℝ) * y); linarith
      have hc := hcum_opp |y| (abs_nonneg _); change (passWord k .right v).cum .left |y| = avoid k at hc
      rw [if_neg hray, hc]
      simp only [Side.sign, one_mul, neg_mul]
      rw [lam_mul_one_add_avoid hk]
  · rw [if_neg (not_lt.2 hygt.le), hfiltR hygt]
    cases s
    · have hray : y ∉ Side.left.ray := by show ¬ (0 < (-1 : ℝ) * y); linarith
      have hc := hcum_opp |y| (abs_nonneg _); change (passWord k .left v).cum .right |y| = avoid k at hc
      rw [if_neg hray, hc]
      simp only [Side.sign, neg_mul, one_mul, neg_neg]
      exact lam_mul_one_add_avoid hk
    · have hray : y ∈ Side.right.ray := by show 0 < (1 : ℝ) * y; linarith
      have hc := hcum_s |y| (abs_nonneg _); change (passWord k .right v).cum .right |y| = -2 + v.val |y| at hc
      rw [if_pos hray, hc]
      simp only [Side.sign, one_mul]; ring

/-- Conformal inversion transport map for `Pass.turnedField`. -/
def turnedField (k : ℝ) (s : Side) : HField → HField :=
  pullAdd hWin (fun z : ℂ => -z⁻¹) (fun z => chi k * (2 * z.arg - π) + s.sign * 2 * lp k)

/-- **Conformal inversion law for `Pass.turnedField`**: pulling back `(passWord k s v).field k`
by `z ↦ -z⁻¹` plus `chi k * (2 * z.arg - π) + s.sign * 2 * lp k` gives `(passWord k s.opp v.flip).field k`. -/
theorem hasLawOn_turnedField {k : ℝ} (hk : 0 < k) (s : Side) {v : Wall} (hv : v.valid) :
    HasLawOn ((passWord k s v).field k) (turnedField k s)
      ((passWord k s.opp v.flip).field k) := by
  let f : ℂ → ℂ := fun z => -z⁻¹
  let g : ℂ → ℝ := fun z => chi k * (2 * z.arg - π) + s.sign * 2 * lp k
  have hne0 : ∀ z ∈ H, z ≠ 0 := fun z hz h0 => by rw [h0] at hz; simp [H, QuantumZipper.H] at hz
  have hf_mem : ∀ z ∈ H, f z ∈ H := fun z hz => by
    show 0 < (-z⁻¹).im
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hz (Complex.normSq_pos.2 (hne0 z hz))
  have hf_inv : ∀ z ∈ H, f (f z) = z := fun z _ => by simp [f]
  have hf_diff : ∀ z ∈ H, DifferentiableAt ℂ f z := fun z hz =>
    (differentiableAt_inv (hne0 z hz)).neg
  have hf_deriv_ne : ∀ z ∈ H, deriv f z ≠ 0 := fun z hz => by
    have hd : HasDerivAt f (z ^ 2)⁻¹ z := by
      have h1 := HasDerivAt.neg (hasDerivAt_inv (hne0 z hz))
      have heq : -( -(z ^ 2)⁻¹ ) = (z ^ 2)⁻¹ := neg_neg _
      rw [heq] at h1; exact h1
    rw [hd.deriv]
    exact inv_ne_zero (pow_ne_zero 2 (hne0 z hz))
  have hf_conf : IsConformalBijection f (hWin : Set ℂ) (hWin : Set ℂ) :=
    ⟨fun z hz => (hf_diff z hz).differentiableWithinAt, hf_mem,
      fun a ha b hb h => by rw [← hf_inv a ha, ← hf_inv b hb, h],
      fun z hz => ⟨f z, hf_mem z hz, hf_inv z hz⟩⟩
  have hcrit : ∀ z ∈ points hWin, deriv f z ≠ 0 := hf_deriv_ne
  have harg_cont : ContinuousOn Complex.arg (points hWin) := fun z hz =>
    (Complex.continuousAt_arg (by right; exact (show (0 : ℝ) < z.im from hz).ne')).continuousWithinAt
  have hg_cont : ContinuousOn g (points hWin) :=
    (continuousOn_const.mul ((continuousOn_const.mul harg_cont).sub continuousOn_const)).add continuousOn_const
  have hlaw := hasLawOn_pullAdd_H hf_conf hcrit hf_mem hf_inv hf_inv hf_diff hf_diff
    (continuousOn_word_mean hk (passWord k s v)) hg_cont
  -- Identify the transported mean `(passWord k s v).mean k (-z⁻¹) + g z = (passWord k s.opp v.flip).mean k z` on `H`!
  have hmean_eq : ∀ z ∈ points hWin,
      (passWord k s v).mean k (f z) + g z = (passWord k s.opp v.flip).mean k z := by
    intro z hz
    have h1 := word_mean_spec hk (passWord k s v)
    have h2 := word_mean_spec hk (passWord k s.opp v.flip)
    -- `z ↦ (passWord k s v).mean k (-z⁻¹)` is harmonic on `H`
    have hharm1 : InnerProductSpace.HarmonicOnNhd (fun w => (passWord k s v).mean k (f w)) H :=
      LQGMetric.harmonicOnNhd_comp_holo QuantumZipper.isOpen_H QuantumZipper.isOpen_H h1.1
        (fun w hw => (hf_diff w hw).differentiableWithinAt) hf_mem
    -- `z ↦ g z = chi k * (2 * (Complex.log z).im - π) + s.sign * 2 * lp k` is harmonic on `H`
    have hharm_g : InnerProductSpace.HarmonicOnNhd g H := by
      intro w hw
      have hslit : w ∈ Complex.slitPlane := Or.inr (show (0 : ℝ) < w.im from hw).ne'
      have hlog : DifferentiableAt ℂ Complex.log w := Complex.differentiableAt_log hslit
      have hlogOn : DifferentiableOn ℂ Complex.log Complex.slitPlane :=
        fun u hu => (Complex.differentiableAt_log hu).differentiableWithinAt
      have him : InnerProductSpace.HarmonicAt (fun u : ℂ => (Complex.log u).im) w :=
        (hlogOn.analyticAt (Complex.isOpen_slitPlane.mem_nhds hslit)).harmonicAt_im
      have harg_eq : (fun u : ℂ => u.arg) =ᶠ[𝓝 w] fun u : ℂ => (Complex.log u).im :=
        Eventually.of_forall fun u => (Complex.log_im u).symm
      have hharm_arg : InnerProductSpace.HarmonicAt Complex.arg w :=
        (InnerProductSpace.harmonicAt_congr_nhds harg_eq).2 him
      exact ((((hharm_arg.const_smul (c := (2 : ℝ))).sub (InnerProductSpace.harmonicAt_const π)).const_smul (c := chi k))).add
        (InnerProductSpace.harmonicAt_const _)
    have hharm_lhs : InnerProductSpace.HarmonicOnNhd (fun w => (passWord k s v).mean k (f w) + g w) H :=
      fun w hw => (hharm1 w hw).add (hharm_g w hw)
    have hbdd_g : ∀ w ∈ H, |g w| ≤ |chi k| * (3 * π) + |s.sign * 2 * lp k| := fun w _ => by
      dsimp only [g]
      refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have h1' := Complex.neg_pi_lt_arg w
      have h2' := Complex.arg_le_pi w
      rw [abs_le]; constructor <;> linarith [Real.pi_pos]
    obtain ⟨C₁, hC₁⟩ := h1.2.1
    obtain ⟨C₂, hC₂⟩ := h2.2.1
    -- Exceptional set `E`: `0`, marks of `passWord k s.opp v.flip`, and `-m⁻¹` for marks `m` of `passWord k s v`
    let E : Finset ℝ :=
      (passWord k s.opp v.flip).breaks ∪ (passWord k s v).breaks.image (fun x => -x⁻¹)
    have heqOn := InteractingSLE.eqOn_of_tendsto_sub_H (E := E) hharm_lhs h2.1
      (isBounded_iff_forall_norm_le.2 ⟨C₁ + (|chi k| * (3 * π) + |s.sign * 2 * lp k|), by
        rintro _ ⟨w, hw, rfl⟩
        exact (abs_add_le _ _).trans (add_le_add (hC₁ _ (hf_mem w hw)) (hbdd_g w hw))⟩)
      (isBounded_iff_forall_norm_le.2 ⟨C₂, by rintro _ ⟨w, hw, rfl⟩; exact hC₂ w hw⟩)
      (fun y hy => by
        have hy0 : y ≠ 0 := fun h0 => hy (Finset.mem_coe.2 (Finset.mem_union_left _
          (h0 ▸ Finset.mem_insert_self 0 _)))
        have hy_not2 : y ∉ (passWord k s.opp v.flip).marks := fun hm => by
          apply hy; refine Finset.mem_coe.2 (Finset.mem_union_left _ ?_)
          rcases hm with rfl | (⟨i, rfl⟩ | ⟨j, rfl⟩)
          · exact Finset.mem_insert_self 0 _
          · exact Finset.mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map.2
              ⟨(passWord k s.opp v.flip).left.get i, List.mem_append_left _ (List.get_mem _ _), rfl⟩))
          · exact Finset.mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map.2
              ⟨(passWord k s.opp v.flip).right.get j, List.mem_append_right _ (List.get_mem _ _), rfl⟩))
        have hfy_not1 : -y⁻¹ ∉ (passWord k s v).marks := fun hm => by
          apply hy; refine Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image.2 ⟨-y⁻¹, ?_, by simp⟩))
          rcases hm with h0 | (⟨i, hi⟩ | ⟨j, hj⟩)
          · exact h0 ▸ Finset.mem_insert_self 0 _
          · exact Finset.mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map.2
              ⟨(passWord k s v).left.get i, List.mem_append_left _ (List.get_mem _ _), hi⟩))
          · exact Finset.mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map.2
              ⟨(passWord k s v).right.get j, List.mem_append_right _ (List.get_mem _ _), hj⟩))
        -- Boundary limit of `f w = -w⁻¹` as `w → (y : ℂ)` inside `H`
        have hf_tend : Tendsto f (𝓝[H] (y : ℂ)) (𝓝[H] ((-y⁻¹ : ℝ) : ℂ)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_,
            eventually_nhdsWithin_of_forall fun w hw => hf_mem w hw⟩
          have hc : ContinuousAt f (y : ℂ) :=
            (continuousAt_inv₀ (Complex.ofReal_ne_zero.2 hy0)).neg
          simpa [f] using hc.tendsto.mono_left nhdsWithin_le_nhds
        have hlim1 : Tendsto (fun w => (passWord k s v).mean k (f w)) (𝓝[H] (y : ℂ))
            (𝓝 ((passWord k s v).heights k (-y⁻¹))) :=
          (h1.2.2 (-y⁻¹) hfy_not1).comp hf_tend
        have hlim2 : Tendsto ((passWord k s.opp v.flip).mean k) (𝓝[H] (y : ℂ))
            (𝓝 ((passWord k s.opp v.flip).heights k y)) := h2.2.2 y hy_not2
        -- Limit of `g w` as `w → (y : ℂ)` inside `H`: `0` if `y > 0`, `π` if `y < 0`!
        have harg_lim : Tendsto Complex.arg (𝓝[H] (y : ℂ)) (𝓝 (if y < 0 then π else 0)) := by
          rcases lt_or_gt_of_ne hy0 with hlt | hgt
          · rw [if_pos hlt]
            -- On `H`, `w.arg ∈ (0, π)`, and as `w → y < 0` from `H`, `(-w).arg → 0`, so `w.arg = π - ... → π`!
            have hneg_lim : Tendsto (fun w : ℂ => (-w).arg) (𝓝[H] (y : ℂ)) (𝓝 0) := by
              have hc : ContinuousAt (fun w : ℂ => (-w).arg) (y : ℂ) :=
                (Complex.continuousAt_arg (Or.inl (by simp [hlt]))).comp continuousAt_neg
              have hval : (-(y : ℂ)).arg = 0 := by
                rw [← Complex.ofReal_neg, Complex.arg_ofReal_of_nonneg (by linarith)]
              simpa [hval] using hc.tendsto.mono_left nhdsWithin_le_nhds
            have hadd : ∀ w ∈ H, w.arg = π + (-w).arg := fun w hw => by
              have hpos : 0 < w.im := hw
              have hneg : (-w).im < 0 := by simp [hpos]
              have h1 := Complex.arg_neg_eq_arg_sub_pi_of_im_pos hpos
              linarith
            have hlim' := (tendsto_const_nhds (x := π)).add hneg_lim
            rw [add_zero] at hlim'
            exact hlim'.congr' (eventually_nhdsWithin_of_forall fun w hw => (hadd w hw).symm)
          · rw [if_neg (not_lt.2 hgt.le)]
            have hc : ContinuousAt Complex.arg (y : ℂ) :=
              Complex.continuousAt_arg (Or.inl (by simp [hgt]))
            have hval : (y : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg hgt.le
            simpa [hval] using hc.tendsto.mono_left nhdsWithin_le_nhds
        have hg_lim : Tendsto g (𝓝[H] (y : ℂ))
            (𝓝 (chi k * (2 * (if y < 0 then π else 0) - π) + s.sign * 2 * lp k)) :=
          ((tendsto_const_nhds.mul ((tendsto_const_nhds.mul harg_lim).sub tendsto_const_nhds)).add
            tendsto_const_nhds)
        have hval_eq : (passWord k s v).heights k (-y⁻¹) +
            (chi k * (2 * (if y < 0 then π else 0) - π) + s.sign * 2 * lp k) =
            (passWord k s.opp v.flip).heights k y := by
          rw [passWord_heights_eq hk s hv hfy_not1,
            passWord_heights_eq hk s.opp (N7_2Algebra.Wall.valid_flip hv) hy_not2]
          have hv_flip : (∀ i : v.Idx, v.pos i ≠ |y|⁻¹) → v.flip.val |y| = -v.val |y|⁻¹ := fun hy_not_pos => by
            unfold Wall.flip
            rw [N7_2Algebra.Wall.val_change_eq (N7_2Algebra.Wall.valid_reverse hv)]
            congr 1
            have hlen : v.reverse.steps.length = v.steps.length := by simp [Wall.reverse]
            unfold Wall.val
            change v.top + ∑ i' : v.reverse.Idx, (if v.reverse.pos i' ≤ |y| then v.reverse.diff i' else 0) =
              v.bottom + ∑ k : v.Idx, (if v.pos k ≤ |y|⁻¹ then v.diff k else 0)
            unfold Wall.top
            have hsum_rev : ∑ i' : v.reverse.Idx, (if v.reverse.pos i' ≤ |y| then v.reverse.diff i' else 0) =
                -∑ k : v.Idx, (if (v.pos k)⁻¹ ≤ |y| then v.diff k else 0) := by
              rw [← Finset.sum_neg_distrib]
              refine Fintype.sum_equiv ((finCongr hlen).trans Fin.revPerm) _ _ fun i' => ?_
              have hi' : (i' : ℕ) < v.steps.length := hlen ▸ i'.2
              have hidx : v.steps.length - 1 - (i' : ℕ) = v.steps.length - ((i' : ℕ) + 1) := by omega
              have hidx_eq : v.steps.length - 1 - i'.1 = v.steps.length - (i'.1 + 1) := by omega
              have hpos_i : v.reverse.pos i' = (v.pos (Fin.rev (Fin.cast hlen i')))⁻¹ := by
                unfold Wall.pos
                rw [List.get_eq_getElem, List.get_eq_getElem]
                have h1 : (v.steps.reverse.map fun x => (x.1⁻¹, -x.2))[i'.1]'(by simp; exact hi') =
                    ((v.steps.reverse[i'.1]'(by simp; exact hi')).1⁻¹, -(v.steps.reverse[i'.1]'(by simp; exact hi')).2) :=
                  List.getElem_map ..
                have h2 : v.steps.reverse[i'.1]'(by simp; exact hi') = v.steps[v.steps.length - 1 - i'.1]'(by omega) :=
                  List.getElem_reverse ..
                change ((v.steps.reverse.map fun x => (x.1⁻¹, -x.2))[i'.1]'(by simp; exact hi')).1 = _
                rw [h1, h2]; have hidx' : v.steps.length - 1 - i'.1 = (Fin.rev (Fin.cast hlen i')).1 := by simp only [Fin.val_rev, Fin.val_cast, hidx]
                simp only [hidx']
              have hdiff_i : v.reverse.diff i' = -v.diff (Fin.rev (Fin.cast hlen i')) := by
                unfold Wall.diff
                rw [List.get_eq_getElem, List.get_eq_getElem]
                have h1 : (v.steps.reverse.map fun x => (x.1⁻¹, -x.2))[i'.1]'(by simp; exact hi') =
                    ((v.steps.reverse[i'.1]'(by simp; exact hi')).1⁻¹, -(v.steps.reverse[i'.1]'(by simp; exact hi')).2) :=
                  List.getElem_map ..
                have h2 : v.steps.reverse[i'.1]'(by simp; exact hi') = v.steps[v.steps.length - 1 - i'.1]'(by omega) :=
                  List.getElem_reverse ..
                change ((v.steps.reverse.map fun x => (x.1⁻¹, -x.2))[i'.1]'(by simp; exact hi')).2 = _
                rw [h1, h2]; have hidx' : v.steps.length - 1 - i'.1 = (Fin.rev (Fin.cast hlen i')).1 := by simp only [Fin.val_rev, Fin.val_cast, hidx]
                simp only [hidx']
              simp only [Equiv.trans_apply, finCongr_apply, Fin.revPerm_apply, hpos_i, hdiff_i]
              split_ifs <;> simp
            rw [hsum_rev]
            have hsplit : ∑ k : v.Idx, v.diff k =
                (∑ k : v.Idx, if v.pos k ≤ |y|⁻¹ then v.diff k else 0) +
                (∑ k : v.Idx, if (v.pos k)⁻¹ ≤ |y| then v.diff k else 0) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k _ => ?_
              have hpk : 0 < v.pos k := hv.2 k
              have hypos : 0 < |y| := abs_pos.2 hy0
              have hiff : (v.pos k)⁻¹ ≤ |y| ↔ |y|⁻¹ ≤ v.pos k := by
                rw [inv_le_comm₀ hpk hypos]
              have hne_k : v.pos k ≠ |y|⁻¹ := hy_not_pos k
              by_cases hle : v.pos k ≤ |y|⁻¹
              · have hlt : v.pos k < |y|⁻¹ := lt_of_le_of_ne hle hne_k
                simp [hle, hiff, not_le.2 hlt]
              · have hgt : |y|⁻¹ < v.pos k := not_le.1 hle
                simp [hle, hiff, hgt.le]
            linarith
          have hpc := pi_mul_chi_eq hk
          rcases lt_or_gt_of_ne hy0 with hlt | hgt
          · rw [if_pos hlt]
            have habs_fy : |-y⁻¹| = |y|⁻¹ := by rw [abs_neg, abs_inv]
            cases s
            · have h1r : -y⁻¹ ∉ Side.left.ray := by show ¬ (0 < (-1 : ℝ) * (-y⁻¹)); have := inv_neg''.2 hlt; linarith
              have h2r : y ∉ Side.right.ray := by show ¬ (0 < (1 : ℝ) * y); linarith
              simp only [Side.opp, h1r, h2r, ↓reduceIte, Side.sign]; linarith
            · have h1r : -y⁻¹ ∈ Side.right.ray := by show 0 < (1 : ℝ) * (-y⁻¹); have := inv_neg''.2 hlt; linarith
              have h2r : y ∈ Side.left.ray := by show 0 < (-1 : ℝ) * y; linarith
              have hnp : ∀ i : v.Idx, v.pos i ≠ |y|⁻¹ := fun i hi => by
                apply hfy_not1
                refine Or.inr (Or.inr ⟨⟨i.1 + 1, by change i.1 + 1 < ((v.change fun x => -2 + x).marks .right).length; simp [Wall.marks, Wall.change]⟩, ?_⟩)
                change (((v.change fun x => -2 + x).marks .right)[i.1 + 1]'(by simp [Wall.marks, Wall.change])).1 = -y⁻¹
                simp only [Wall.marks, Wall.change, List.getElem_cons_succ, List.getElem_map, Side.sign, one_mul]
                unfold Wall.pos at hi; rw [List.get_eq_getElem] at hi
                rw [hi, abs_of_neg hlt, inv_neg]
              simp only [Side.opp, h1r, h2r, ↓reduceIte, Side.sign, habs_fy, hv_flip hnp]; linarith
          · rw [if_neg (not_lt.2 hgt.le)]
            have habs_fy : |-y⁻¹| = |y|⁻¹ := by rw [abs_neg, abs_inv]
            cases s
            · have h1r : -y⁻¹ ∈ Side.left.ray := by show 0 < (-1 : ℝ) * (-y⁻¹); have := inv_pos.2 hgt; linarith
              have h2r : y ∈ Side.right.ray := by show 0 < (1 : ℝ) * y; linarith
              have hnp : ∀ i : v.Idx, v.pos i ≠ |y|⁻¹ := fun i hi => by
                apply hfy_not1
                refine Or.inr (Or.inl ⟨⟨i.1 + 1, by change i.1 + 1 < ((v.change fun x => -2 + x).marks .left).length; simp [Wall.marks, Wall.change]⟩, ?_⟩)
                change (((v.change fun x => -2 + x).marks .left)[i.1 + 1]'(by simp [Wall.marks, Wall.change])).1 = -y⁻¹
                simp only [Wall.marks, Wall.change, List.getElem_cons_succ, List.getElem_map, Side.sign, neg_mul, one_mul]
                unfold Wall.pos at hi; rw [List.get_eq_getElem] at hi
                rw [hi, abs_of_pos hgt]
              simp only [Side.opp, h1r, h2r, ↓reduceIte, Side.sign, habs_fy, hv_flip hnp]; linarith
            · have h1r : -y⁻¹ ∉ Side.right.ray := by show ¬ (0 < (1 : ℝ) * (-y⁻¹)); have := inv_pos.2 hgt; linarith
              have h2r : y ∉ Side.left.ray := by show ¬ (0 < (-1 : ℝ) * y); linarith
              simp only [Side.opp, h1r, h2r, ↓reduceIte, Side.sign]; linarith
        have hsub := (hlim1.add hg_lim).sub hlim2
        rwa [hval_eq, sub_self] at hsub)
    exact heqOn hz
  unfold Word.field
  rwa [N7_3Pocket.gffLaw_congr hmean_eq] at hlaw

/-! ### 4. Pass-word invariant `PassWordOK` and strict mark-count decrease -/

/-- The invariant preserved by every step of an upward or downward pass:
ordered word with `avoid k ≤ w.cum s.opp r` for all `r ≥ 0`. -/
def PassWordOK (k : ℝ) (s : Side) (w : Word) : Prop :=
  w.ordered ∧ ∀ r : ℝ, 0 ≤ r → avoid k ≤ w.cum s.opp r

theorem passWord_cum_self (k : ℝ) (s : Side) {u : Wall} (hu : u.valid) {r : ℝ} (hr : 0 ≤ r) :
    (passWord k s u).cum s r = -2 + u.val r := by
  have hat : (passWord k s u).atSide s = (u.change fun x => -2 + x).marks s := by cases s <;> rfl
  unfold Word.cum; rw [hat, N7_2Algebra.Profile.cum_marks_eq_val (N7_2Algebra.Wall.valid_change hu _) s hr,
    N7_2Algebra.Wall.val_change_eq hu]

theorem passWord_ok {k : ℝ} (hk : ordinary k) (s : Side) {u : Wall} (hu : u.valid) :
    PassWordOK k s (passWord k s u) := by
  have hmarks_get : ∀ (w : Wall) (d : Side) (m : ℕ) (hm : m < (w.marks d).length),
      ((w.marks d)[m]).1 = match m with
        | 0 => 0
        | r + 1 => d.sign * w.pos ⟨r, by simp [Wall.marks] at hm; omega⟩ := by
    intro w d m hm
    cases m with
    | zero => simp [Wall.marks]
    | succ r => simp [Wall.marks, Wall.pos, List.getElem_map]
  have hu' := N7_2Algebra.Wall.valid_change hu (fun x => -2 + x)
  set uc := u.change (fun x => -2 + x)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun r hr => ?_⟩
  · intro i j hij
    show ((passWord k s u).left.get j).1 ≤ ((passWord k s u).left.get i).1
    rw [List.get_eq_getElem, List.get_eq_getElem]
    cases s
    · have hl : (passWord k .left u).left = uc.marks .left := rfl
      have hi' : i.1 < (uc.marks .left).length := by simpa [hl] using i.2
      have hj' : j.1 < (uc.marks .left).length := by simpa [hl] using j.2
      have hij' : i.1 ≤ j.1 := Fin.le_def.1 hij
      simp only [hl, hmarks_get uc .left i.1 hi', hmarks_get uc .left j.1 hj']
      rcases i with ⟨mi, hmi⟩; rcases j with ⟨mj, hmj⟩
      dsimp only at hi' hj' hij' ⊢
      cases mi with
      | zero =>
        cases mj with
        | zero => exact le_rfl
        | succ r =>
          have hpos := hu'.2 ⟨r, by simp [Wall.marks] at hj'; omega⟩
          simp [Side.sign]; linarith
      | succ r₁ =>
        cases mj with
        | zero => omega
        | succ r₂ =>
          have hr₁ : r₁ < uc.steps.length := by simp [Wall.marks] at hi'; omega
          have hr₂ : r₂ < uc.steps.length := by simp [Wall.marks] at hj'; omega
          simp only [Side.sign, neg_mul, one_mul]
          rcases eq_or_lt_of_le (show r₁ ≤ r₂ by omega) with rfl | hlt
          · exact le_rfl
          · linarith [hu'.1 (show (⟨r₁, hr₁⟩ : uc.Idx) < ⟨r₂, hr₂⟩ from hlt)]
    · have hi0 : i.1 = 0 := by have := i.2; simp [passWord, Side.select] at this; omega
      have hj0 : j.1 = 0 := by have := j.2; simp [passWord, Side.select] at this; omega
      have : i = j := Fin.ext (hi0.trans hj0.symm)
      subst this; exact le_rfl
  · intro i
    show ((passWord k s u).left.get i).1 ≤ 0
    rw [List.get_eq_getElem]
    cases s
    · have hl : (passWord k .left u).left = uc.marks .left := rfl
      have hi' : i.1 < (uc.marks .left).length := by simpa [hl] using i.2
      simp only [hl, hmarks_get uc .left i.1 hi']
      rcases i with ⟨mi, hmi⟩
      dsimp only at hi' ⊢
      cases mi with
      | zero => exact le_rfl
      | succ r =>
        have hpos := hu'.2 ⟨r, by simp [Wall.marks] at hi'; omega⟩
        simp [Side.sign]; linarith
    · have hi0 : i.1 = 0 := by have := i.2; simp [passWord, Side.select] at this; omega
      simp [passWord, Side.select, hi0]
  · intro i j hij
    show ((passWord k s u).right.get i).1 ≤ ((passWord k s u).right.get j).1
    rw [List.get_eq_getElem, List.get_eq_getElem]
    cases s
    · have hi0 : i.1 = 0 := by have := i.2; simp [passWord, Side.select] at this; omega
      have hj0 : j.1 = 0 := by have := j.2; simp [passWord, Side.select] at this; omega
      have : i = j := Fin.ext (hi0.trans hj0.symm)
      subst this; exact le_rfl
    · have hr : (passWord k .right u).right = uc.marks .right := rfl
      have hi' : i.1 < (uc.marks .right).length := by simpa [hr] using i.2
      have hj' : j.1 < (uc.marks .right).length := by simpa [hr] using j.2
      have hij' : i.1 ≤ j.1 := Fin.le_def.1 hij
      simp only [hr, hmarks_get uc .right i.1 hi', hmarks_get uc .right j.1 hj']
      rcases i with ⟨mi, hmi⟩; rcases j with ⟨mj, hmj⟩
      dsimp only at hi' hj' hij' ⊢
      cases mi with
      | zero =>
        cases mj with
        | zero => exact le_rfl
        | succ r =>
          have hpos := hu'.2 ⟨r, by simp [Wall.marks] at hj'; omega⟩
          simp [Side.sign]; linarith
      | succ r₁ =>
        cases mj with
        | zero => omega
        | succ r₂ =>
          have hr₁ : r₁ < uc.steps.length := by simp [Wall.marks] at hi'; omega
          have hr₂ : r₂ < uc.steps.length := by simp [Wall.marks] at hj'; omega
          simp only [Side.sign, one_mul]
          rcases eq_or_lt_of_le (show r₁ ≤ r₂ by omega) with rfl | hlt
          · exact le_rfl
          · exact (hu'.1 (show (⟨r₁, hr₁⟩ : uc.Idx) < ⟨r₂, hr₂⟩ from hlt)).le
  · intro j
    show 0 ≤ ((passWord k s u).right.get j).1
    rw [List.get_eq_getElem]
    cases s
    · have hj0 : j.1 = 0 := by have := j.2; simp [passWord, Side.select] at this; omega
      simp [passWord, Side.select, hj0]
    · have hr : (passWord k .right u).right = uc.marks .right := rfl
      have hj' : j.1 < (uc.marks .right).length := by simpa [hr] using j.2
      simp only [hr, hmarks_get uc .right j.1 hj']
      rcases j with ⟨mj, hmj⟩
      dsimp only at hj' ⊢
      cases mj with
      | zero => exact le_rfl
      | succ r =>
        have hpos := hu'.2 ⟨r, by simp [Wall.marks] at hj'; omega⟩
        simp [Side.sign]; linarith
  · have hat : (passWord k s u).atSide s.opp = [(0, avoid k)] := by cases s <;> rfl
    unfold Word.cum; rw [hat]; simp [hr]

/-- Number of strictly separated mark sites on side `s`. -/
def sepSiteCount (s : Side) (w : Word) : ℕ :=
  (w.sites s ∩ s.ray).ncard

theorem finite_sites (s : Side) (w : Word) : (w.sites s).Finite := by
  have hsub : w.sites s ⊆ (((w.atSide s).map Prod.fst).toFinset : Set ℝ) := by
    rintro x ⟨b, hb⟩
    exact Finset.mem_coe.2 (List.mem_toFinset.2 (List.mem_map.2 ⟨(x, b), hb, rfl⟩))
  exact (Finset.finite_toSet _).subset hsub

theorem avoid_nonpos {k : ℝ} (hk : ordinary k) : avoid k ≤ 0 := by
  unfold avoid; linarith [hk.2]

/-- **`Cursor.connect` preserves `PassWordOK` and strictly decreases `sepSiteCount s`!** -/
theorem connect_ok {k : ℝ} (hk : ordinary k) {s : Side} {w : Word}
    (hw : PassWordOK k s w) (hnr : ¬ w.ready)
    (hE : (w.sites s ∩ s.ray).Nonempty) :
    let x := s.sign * sInf (abs '' (w.sites s ∩ s.ray))
    PassWordOK k s (w.atNewRoot k x) ∧ sepSiteCount s (w.atNewRoot k x) < sepSiteCount s w := by
  intro x
  have hEfin : (w.sites s ∩ s.ray).Finite := (finite_sites s w).subset inter_subset_left
  have hEabs_ne : (abs '' (w.sites s ∩ s.ray)).Nonempty := hE.image abs
  have hEabs_fin : (abs '' (w.sites s ∩ s.ray)).Finite := hEfin.image abs
  have hx_mem : |x| ∈ abs '' (w.sites s ∩ s.ray) := by
    have hinf_mem : sInf (abs '' (w.sites s ∩ s.ray)) ∈ abs '' (w.sites s ∩ s.ray) :=
      hEabs_fin.isClosed.csInf_mem hEabs_ne hEabs_fin.bddBelow
    have hinf_pos : 0 < sInf (abs '' (w.sites s ∩ s.ray)) := by
      obtain ⟨y, ⟨_, hyr⟩, hy⟩ := hinf_mem
      rw [← hy]; exact abs_pos.2 fun h0 => by rw [h0] at hyr; simp [Side.ray] at hyr
    have habs_x : |x| = sInf (abs '' (w.sites s ∩ s.ray)) := by
      change |s.sign * sInf (abs '' (w.sites s ∩ s.ray))| = _
      rw [abs_mul, abs_of_pos hinf_pos]
      cases s <;> simp [Side.sign]
    rwa [habs_x]
  have hx_in_E : x ∈ w.sites s ∩ s.ray := by
    obtain ⟨y, hyE, hyabs⟩ := hx_mem
    have hysign : y = x := by
      have hyr : 0 < s.sign * y := hyE.2
      have hxr : 0 < s.sign * x := by
        have hinf_pos : 0 < sInf (abs '' (w.sites s ∩ s.ray)) := by
          have habs_x : |x| = sInf (abs '' (w.sites s ∩ s.ray)) := by
            change |s.sign * sInf (abs '' (w.sites s ∩ s.ray))| = _
            have hnn : 0 ≤ sInf (abs '' (w.sites s ∩ s.ray)) := by
              obtain ⟨z, _, hz⟩ := hEabs_fin.isClosed.csInf_mem hEabs_ne hEabs_fin.bddBelow
              rw [← hz]; exact abs_nonneg z
            rw [abs_mul, abs_of_nonneg hnn]
            cases s <;> simp [Side.sign]
          rw [← habs_x, ← hyabs]; exact abs_pos.2 fun h0 => by rw [h0] at hyr; simp [Side.ray] at hyr
        dsimp only [x]; rw [← mul_assoc, Side.sign_sq, one_mul]; exact hinf_pos
      cases s
      · simp only [Side.sign, neg_mul, one_mul] at hyr hxr
        rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at hyabs; linarith
      · simp only [Side.sign, one_mul] at hyr hxr
        rw [abs_of_pos hyr, abs_of_pos hxr] at hyabs; linarith
    exact hysign ▸ hyE
  -- Since `¬ w.ready` and `w.ordered` and `avoid k ≤ w.cum s.opp 0`, we must have `w.cum s 0 ≤ -2`!
  have hcum_s0 : w.cum s 0 ≤ -2 := by
    have hav_gt : -2 < avoid k := by unfold avoid; linarith [hk.1]
    have hsum_eq : ∀ d : Side,
        (∑ i ∈ Finset.univ.filter (fun i => ((w.atSide d).get i).1 = 0), ((w.atSide d).get i).2) = w.cum d 0 := by
      intro d; unfold Word.cum; rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ => by simp [abs_nonpos_iff]
    by_contra hgt; push_neg at hgt
    apply hnr
    refine ⟨hw.1, ?_⟩
    simp only [ForceWord.ThresholdCondition, not_or, not_le]
    have hL : (∑ i ∈ Finset.univ.filter (fun i => w.xL i = 0), w.ρL i) = w.cum .left 0 := hsum_eq .left
    have hR : (∑ j ∈ Finset.univ.filter (fun j => w.xR j = 0), w.ρR j) = w.cum .right 0 := hsum_eq .right
    rw [hL, hR]
    cases s
    · exact ⟨hgt, hav_gt.trans_le (hw.2 0 le_rfl)⟩
    · exact ⟨hav_gt.trans_le (hw.2 0 le_rfl), hgt⟩
  -- `w.atNewRoot k x` is ordered (directly from `flowLineXL` / `flowLineXR` definitions)
  have hord_new : (w.atNewRoot k x).ordered := by
    unfold Word.atNewRoot Steps.word Word.ordered
    have h := InteractingSLE.Theorem15.isOrderedForceWord_flowLine (w.heights k) w.breaks x
    refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_, fun j => ?_⟩
    · simpa [Word.xL, List.get_eq_getElem] using h.1 (show (⟨i.1, by simpa using i.2⟩ : Fin _) ≤ ⟨j.1, by simpa using j.2⟩ from Fin.le_def.2 (Fin.le_def.1 hij))
    · simpa [Word.xL, List.get_eq_getElem] using h.2.1 ⟨i.1, by simpa using i.2⟩
    · simpa [Word.xR, List.get_eq_getElem] using h.2.2.1 (show (⟨i.1, by simpa using i.2⟩ : Fin _) ≤ ⟨j.1, by simpa using j.2⟩ from Fin.le_def.2 (Fin.le_def.1 hij))
    · simpa [Word.xR, List.get_eq_getElem] using h.2.2.2 ⟨j.1, by simpa using j.2⟩
  -- Every site of `(w.atNewRoot k x).sites s ∩ s.ray` is `y - x` for some `y ∈ w.sites s ∩ s.ray` with `|x| < |y|`!
  have hsites_inj : (w.atNewRoot k x).sites s ∩ s.ray ⊆ (fun y => y - x) '' ((w.sites s ∩ s.ray) \ {x}) := by
    rintro z ⟨⟨b, hzb⟩, hzr⟩
    have hz0 : z ≠ 0 := fun h0 => by rw [h0] at hzr; simp [Side.ray] at hzr
    -- Every nonzero site of `w.atNewRoot k x` has `z + x ∈ jumpSet (w.heights k) w.breaks ⊆ w.breaks`!
    -- Specifically, on side `s`, `z ∈ s.ray` means `z + x ∈ s.ray` and `|x| < |z + x|` and `z + x ∈ w.sites s`!
    have hzx_jump : z + x ∈ PiecewiseConstantBoundaryData.jumpSet (w.heights k) w.breaks := by
      cases s
      · have hmemL : (z, b) ∈ List.ofFn (fun i => (flowLineXL (w.heights k) w.breaks x i, flowLineRhoL k (w.heights k) w.breaks x 0 i)) := hzb
        obtain ⟨i, hi⟩ := List.mem_ofFn.1 hmemL
        have hi_pos : flowLineXL (w.heights k) w.breaks x i = z := congrArg Prod.fst hi
        by_cases hi0 : i.1 = 0
        · have : i = ⟨0, by unfold flowLineNL; omega⟩ := Fin.ext hi0
          rw [this] at hi_pos; change (0 : ℝ) = z at hi_pos; exact absurd hi_pos.symm hz0
        · have hn' : i.1 - 1 < ((PiecewiseConstantBoundaryData.jumpSet (w.heights k) w.breaks).filter (· < x)).card := by
            have := i.2; unfold flowLineNL at this; omega
          have hi_eq : i = Fin.succ ⟨i.1 - 1, hn'⟩ := Fin.ext (by dsimp; omega)
          rw [hi_eq] at hi_pos
          have hi_val : flowLineXL (w.heights k) w.breaks x (Fin.succ ⟨i.1 - 1, hn'⟩) =
              ((PiecewiseConstantBoundaryData.jumpSet (w.heights k) w.breaks).filter (· < x)).orderEmbOfFin rfl (Fin.rev ⟨i.1 - 1, hn'⟩) - x :=
            Fin.cons_succ _ _ _
          rw [hi_val] at hi_pos
          have hmem := ((PiecewiseConstantBoundaryData.jumpSet (w.heights k) w.breaks).filter (· < x)).orderEmbOfFin_mem rfl (Fin.rev ⟨i.1 - 1, hn'⟩)
          rw [← hi_pos, sub_add_cancel]
          exact (Finset.mem_filter.1 hmem).1
      · have hmemR : (z, b) ∈ List.ofFn (fun j => (flowLineXR (w.heights k) w.breaks x j, flowLineRhoR k (w.heights k) w.breaks x 0 j)) := hzb
        obtain ⟨j, hj⟩ := List.mem_ofFn.1 hmemR
        have hj_pos : flowLineXR (w.heights k) w.breaks x j = z := congrArg Prod.fst hj
        by_cases hj0 : j.1 = 0
        · have : j = ⟨0, by unfold flowLineNR; omega⟩ := Fin.ext hj0
          rw [this] at hj_pos; change (0 : ℝ) = z at hj_pos; exact absurd hj_pos.symm hz0
        · have hn' : j.1 - 1 < ((PiecewiseConstantBoundaryData.jumpSet (w.heights k) w.breaks).filter (x < ·)).card := by
            have := j.2; unfold flowLineNR at this; omega
          have hj_eq : j = Fin.succ ⟨j.1 - 1, hn'⟩ := Fin.ext (by dsimp; omega)
          rw [hj_eq] at hj_pos
          have hj_val : flowLineXR (w.heights k) w.breaks x (Fin.succ ⟨j.1 - 1, hn'⟩) =
              ((PiecewiseConstantBoundaryData.jumpSet (w.heights k) w.breaks).filter (x < ·)).orderEmbOfFin rfl ⟨j.1 - 1, hn'⟩ - x :=
            Fin.cons_succ _ _ _
          rw [hj_val] at hj_pos
          have hmem := ((PiecewiseConstantBoundaryData.jumpSet (w.heights k) w.breaks).filter (x < ·)).orderEmbOfFin_mem rfl ⟨j.1 - 1, hn'⟩
          rw [← hj_pos, sub_add_cancel]
          exact (Finset.mem_filter.1 hmem).1
    -- Any jump of `w.heights k` on `s.ray` must lie in `w.sites s`!
    have hzx_ray : z + x ∈ s.ray := by
      have h1 : 0 < s.sign * z := hzr
      have h2 : 0 < s.sign * x := hx_in_E.2
      show 0 < s.sign * (z + x); rw [mul_add]; linarith
    have hzx_ne : z + x ≠ x := fun h => hz0 (by linarith)
    have hzx_site : z + x ∈ w.sites s := by
      -- Since `z + x ∈ jumpSet (w.heights k) w.breaks ⊆ w.breaks` and `z + x ∈ s.ray`:
      -- if `z + x ∉ w.sites s`, then `w.heights k` is continuous (constant) in a neighborhood of `z + x`,
      -- contradicting `z + x ∈ jumpSet`!
      have hne_lim : PiecewiseConstantBoundaryData.leftLim (w.heights k) (z + x) ≠
          PiecewiseConstantBoundaryData.rightLim (w.heights k) (z + x) :=
        (Finset.mem_filter.1 hzx_jump).2
      by_contra hnot
      -- On `s.ray`, `w.heights k` only jumps at elements of `w.sites s`!
      have hloc_const : ∀ᶠ y in 𝓝 (z + x), w.heights k y = w.heights k (z + x) := by
        have hfin_marks : w.marks.Finite := by
          unfold Word.marks forceJumpSet
          exact (Set.finite_range _ |>.union (Set.finite_range _)).insert 0
        have hnot_mark : z + x ∉ w.marks := by
          rintro (h0 | ⟨i, hi⟩ | ⟨j, hj⟩)
          · rw [h0] at hzx_ray; simp [Side.ray] at hzx_ray
          · cases s
            · exact hnot ⟨w.ρL i, hi ▸ List.get_mem _ _⟩
            · have := hw.1.2.1 i; have hpos : 0 < z + x := by simpa [Side.ray, Side.sign] using hzx_ray
              linarith
          · cases s
            · have := hw.1.2.2.2 j; have hneg : z + x < 0 := by
                have : 0 < (-1 : ℝ) * (z + x) := hzx_ray; linarith
              linarith
            · exact hnot ⟨w.ρR j, hj ▸ List.get_mem _ _⟩
        have hopen : (w.marks)ᶜ ∈ 𝓝 (z + x) := hfin_marks.isClosed.isOpen_compl.mem_nhds hnot_mark
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hopen
        have hball' : Metric.ball (z + x) (min δ |z + x|) ∈ 𝓝 (z + x) :=
          Metric.ball_mem_nhds _ (lt_min hδ (abs_pos.2 fun h0 => by rw [h0] at hzx_ray; simp [Side.ray] at hzx_ray))
        filter_upwards [hball'] with y hy
        rw [Metric.mem_ball, Real.dist_eq] at hy
        have hy_same_sign : (y < 0 ↔ z + x < 0) := by
          have : |y - (z + x)| < |z + x| := hy.trans_le (min_le_right _ _)
          rcases lt_or_gt_of_ne (show z + x ≠ 0 from fun h0 => by rw [h0] at hzx_ray; simp [Side.ray] at hzx_ray) with hlt | hgt
          · rw [abs_of_neg hlt] at this; rw [abs_lt] at this; constructor <;> intro _ <;> linarith
          · rw [abs_of_pos hgt] at this; rw [abs_lt] at this; constructor <;> intro _ <;> linarith
        have hno_between : ∀ m ∈ w.marks, ¬ (min y (z + x) ≤ m ∧ m ≤ max y (z + x)) := by
          intro m hm ⟨h1, h2⟩
          have hmd : dist m (z + x) < δ := by
            rw [Real.dist_eq]
            have hyδ : |y - (z + x)| < δ := hy.trans_le (min_le_left _ _)
            rw [abs_lt] at hyδ ⊢
            have hmin := min_le_iff.1 h1
            have hmax := le_max_iff.1 h2
            constructor <;> rcases hmin with hm1 | hm1 <;> rcases hmax with hm2 | hm2 <;> linarith
          exact hball hmd hm
        unfold Word.heights InteractingSLE.forceBoundaryData
        by_cases hneg : z + x < 0
        · rw [if_pos (hy_same_sign.2 hneg), if_pos hneg]
          congr 2; refine Finset.sum_congr (by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hm := hno_between (w.xL i) (Or.inr (Or.inl ⟨i, rfl⟩))
            constructor <;> intro h <;> by_contra hc <;> push_neg at hc
            · exact hm ⟨min_le_of_left_le h.le, le_max_of_le_right hc⟩
            · exact hm ⟨min_le_of_right_le h.le, le_max_of_le_left hc⟩) fun _ _ => rfl
        · rw [if_neg (fun h => hneg (hy_same_sign.1 h)), if_neg hneg]
          congr 2; refine Finset.sum_congr (by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hm := hno_between (w.xR j) (Or.inr (Or.inr ⟨j, rfl⟩))
            constructor <;> intro h <;> by_contra hc <;> push_neg at hc
            · exact hm ⟨min_le_of_right_le hc.le, le_max_of_le_left h⟩
            · exact hm ⟨min_le_of_left_le hc.le, le_max_of_le_right h⟩) fun _ _ => rfl
      have hl : PiecewiseConstantBoundaryData.leftLim (w.heights k) (z + x) = w.heights k (z + x) :=
        ((tendsto_const_nhds (x := w.heights k (z + x))).congr'
          ((hloc_const.filter_mono nhdsWithin_le_nhds).mono fun _ h => h.symm)).limUnder_eq
      have hr : PiecewiseConstantBoundaryData.rightLim (w.heights k) (z + x) = w.heights k (z + x) :=
        ((tendsto_const_nhds (x := w.heights k (z + x))).congr'
          ((hloc_const.filter_mono nhdsWithin_le_nhds).mono fun _ h => h.symm)).limUnder_eq
      exact hne_lim (hl.trans hr.symm)
    exact ⟨z + x, ⟨⟨hzx_site, hzx_ray⟩, hzx_ne⟩, add_sub_cancel_right z x⟩
  have hcard_lt : sepSiteCount s (w.atNewRoot k x) < sepSiteCount s w := by
    unfold sepSiteCount
    calc ((w.atNewRoot k x).sites s ∩ s.ray).ncard
        ≤ ((fun y => y - x) '' ((w.sites s ∩ s.ray) \ {x})).ncard :=
          Set.ncard_le_ncard hsites_inj (hEfin.diff.image _)
      _ ≤ ((w.sites s ∩ s.ray) \ {x}).ncard := Set.ncard_image_le hEfin.diff
      _ < (w.sites s ∩ s.ray).ncard :=
          Set.ncard_lt_ncard ⟨Set.diff_subset, fun h => (h hx_in_E).2 rfl⟩ hEfin
  -- Opposite-side cumulative weight `avoid k ≤ (w.atNewRoot k x).cum s.opp r` for all `r ≥ 0`!
  have hopp_ok : ∀ r : ℝ, 0 ≤ r → avoid k ≤ (w.atNewRoot k x).cum s.opp r := by
    intro r hr
    -- Since `(w.atNewRoot k x).cum s.opp` is right-continuous step function, check on `r'` just past `r` off marks!
    have hfin_m : ((w.atNewRoot k x).marks ∪ ((fun y => y - x) '' (w.breaks : Set ℝ))).Finite :=
      ((Set.finite_range _ |>.union (Set.finite_range _)).insert 0).union ((Finset.finite_toSet _).image _)
    -- Actually `cum s.opp r = lim_{r' ↓ r} cum s.opp r'`: pick `r' > r` off the finite set so `cum s.opp r' = cum s.opp r`!
    -- Even better: for any `r ≥ 0`, `∃ δ > 0`, ∀ `r' ∈ Ioo r (r + δ)`, `(w.atNewRoot k x).cum s.opp r' = (w.atNewRoot k x).cum s.opp r`
    -- AND `s.opp.sign * r' ∉ marks` AND `s.opp.sign * r' + x ∉ w.breaks`!
    have hex_r' : ∃ r' : ℝ, r < r' ∧ (w.atNewRoot k x).cum s.opp r' = (w.atNewRoot k x).cum s.opp r ∧
        s.opp.sign * r' ≠ 0 ∧ s.opp.sign * r' + x ∉ (w.breaks : Set ℝ) ∧
        s.opp.sign * r' ∉ (w.atNewRoot k x).marks := by
      let S_bad : Set ℝ :=
        {0} ∪ (fun y => |y|) '' ((w.atNewRoot k x).marks) ∪
          (fun y => |y - x|) '' (w.breaks : Set ℝ)
      have hSfin : S_bad.Finite :=
        ((Set.finite_singleton 0).union (((Set.finite_range _ |>.union (Set.finite_range _)).insert 0).image _)).union
          ((Finset.finite_toSet _).image _)
      -- Choose `δ > 0` below all elements of `S_bad ∩ Ioi r`
      have habove : (S_bad ∩ Ioi r).Finite := hSfin.subset inter_subset_left
      let r1 : ℝ := if h : (S_bad ∩ Ioi r).Nonempty then (r + sInf (S_bad ∩ Ioi r)) / 2 else r + 1
      have habove_mem : ∀ hne : (S_bad ∩ Ioi r).Nonempty, sInf (S_bad ∩ Ioi r) ∈ S_bad ∩ Ioi r :=
        fun hne => habove.isClosed.csInf_mem hne habove.bddBelow
      have hr1_gt : r < r1 := by
        dsimp only [r1]; split_ifs with hne
        · have hmem := habove_mem hne; linarith [show r < sInf (S_bad ∩ Ioi r) from hmem.2]
        · linarith
      have hr1_not : r1 ∉ S_bad := by
        dsimp only [r1]; split_ifs with hne
        · intro hmem
          have hgt : r < sInf (S_bad ∩ Ioi r) := (habove_mem hne).2
          have hle : sInf (S_bad ∩ Ioi r) ≤ (r + sInf (S_bad ∩ Ioi r)) / 2 :=
            csInf_le habove.bddBelow ⟨hmem, show r < (r + sInf (S_bad ∩ Ioi r)) / 2 by linarith⟩
          linarith
        · intro hmem; exact hne ⟨r + 1, hmem, show r < r + 1 by linarith⟩
      have hno_in_Ioc : ∀ y ∈ S_bad, ¬ (r < y ∧ y ≤ r1) := by
        intro y hy ⟨h1, h2⟩
        dsimp only [r1] at h2; split_ifs at h2 with hne
        · have hle : sInf (S_bad ∩ Ioi r) ≤ y := csInf_le habove.bddBelow ⟨hy, h1⟩
          have hgt : r < sInf (S_bad ∩ Ioi r) := (habove_mem hne).2
          linarith
        · exact hne ⟨y, hy, h1⟩
      refine ⟨r1, hr1_gt, ?_, ?_, ?_, ?_⟩
      · unfold Word.cum
        refine Finset.sum_congr rfl fun i _ => ?_
        have hm : |(((w.atNewRoot k x).atSide s.opp).get i).1| ∈ S_bad := by
          left; right; refine ⟨(((w.atNewRoot k x).atSide s.opp).get i).1, ?_, rfl⟩
          cases s
          · exact Or.inr (Or.inr ⟨i, rfl⟩)
          · exact Or.inr (Or.inl ⟨i, rfl⟩)
        have hiff : |(((w.atNewRoot k x).atSide s.opp).get i).1| ≤ r1 ↔
            |(((w.atNewRoot k x).atSide s.opp).get i).1| ≤ r :=
          ⟨fun hle => by by_contra hgt; push_neg at hgt; exact hno_in_Ioc _ hm ⟨hgt, hle⟩,
            fun hle => hle.trans hr1_gt.le⟩
        by_cases h : |(((w.atNewRoot k x).atSide s.opp).get i).1| ≤ r
        · rw [if_pos (hiff.2 h), if_pos h]
        · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]
      · intro h0; apply hr1_not; left; left
        have h1 : s.opp.sign ≠ 0 := by cases s <;> norm_num [Side.opp, Side.sign]
        exact (mul_eq_zero.1 h0).resolve_left h1
      · intro hmem; apply hr1_not; right
        refine ⟨s.opp.sign * r1 + x, hmem, ?_⟩
        dsimp only
        rw [add_sub_cancel_right, abs_mul, abs_of_pos (hr.trans_lt hr1_gt)]
        cases s <;> simp [Side.opp, Side.sign]
      · intro hmem; apply hr1_not; left; right
        refine ⟨s.opp.sign * r1, hmem, ?_⟩
        dsimp only
        rw [abs_mul, abs_of_pos (hr.trans_lt hr1_gt)]
        cases s <;> simp [Side.opp, Side.sign]
    obtain ⟨r', hr'gt, hcum_eq, hne0, hnotB, hnotM⟩ := hex_r'
    rw [← hcum_eq]
    -- Compute `(w.atNewRoot k x).heights k (s.opp.sign * r')` BOTH ways:
    -- Way 1: from `forceBoundaryData_flowLine_seed` -> `= w.heights k (s.opp.sign * r' + x)`!
    have h1 := InteractingSLE.Exist.forceBoundaryData_flowLine_seed hk.1
      (isPiecewiseConstant_word_heights w k) x 0 hne0 hnotB
    simp only [zero_mul, add_zero] at h1
    have hH_eq : (w.atNewRoot k x).heights k (s.opp.sign * r') = w.heights k (s.opp.sign * r' + x) := by
      have h1' : (w.atNewRoot k x).heights k (s.opp.sign * r') =
          forceBoundaryData k (flowLineRhoL k (w.heights k) w.breaks x 0)
            (flowLineRhoR k (w.heights k) w.breaks x 0)
            (flowLineXL (w.heights k) w.breaks x) (flowLineXR (w.heights k) w.breaks x)
            (s.opp.sign * r') := by
        conv_lhs => unfold Word.heights Word.atNewRoot Steps.word InteractingSLE.forceBoundaryData
        conv_rhs => unfold InteractingSLE.forceBoundaryData
        simp only [Word.xL, Word.xR, Word.ρL, Word.ρR, List.get_eq_getElem, List.getElem_ofFn, List.length_ofFn]
        split_ifs
        · congr 2
          refine Finset.sum_bij (fun i _ => (⟨i.1, by simpa using i.2⟩ : Fin _))
            (fun i hi => by simpa using hi) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun b hb => ⟨⟨b.1, by simpa using b.2⟩, by simpa using hb, rfl⟩) (fun _ _ => rfl)
        · congr 2
          refine Finset.sum_bij (fun i _ => (⟨i.1, by simpa using i.2⟩ : Fin _))
            (fun i hi => by simpa using hi) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun b hb => ⟨⟨b.1, by simpa using b.2⟩, by simpa using hb, rfl⟩) (fun _ _ => rfl)
      exact h1'.trans h1
    -- Way 2: `(w.atNewRoot k x).heights k (s.opp.sign * r') = s.opp.sign * lam k * (1 + cum s.opp r')`!
    have hr'pos : 0 < r' := hr.trans_lt hr'gt
    have hlam_pos : 0 < lam k := InteractingSLE.Sec4.sleLambda_pos hk.1
    have hH_new_gen : ∀ (u : Word), u.ordered → s.opp.sign * r' ∉ u.marks →
        u.heights k (s.opp.sign * r') = s.opp.sign * lam k * (1 + u.cum s.opp r') := by
      intro u hu_ord hu_notM
      have hlam : Real.pi / Real.sqrt k = lam k := rfl
      unfold Word.heights InteractingSLE.forceBoundaryData; rw [hlam]
      cases s
      · simp only [Side.opp, Side.sign, one_mul, not_lt.2 hr'pos.le, ↓reduceIte]
        congr 2; unfold Word.cum Word.atSide Word.xR Word.ρR; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hge0 := hu_ord.2.2.2 j
        simp only [Word.xR, Word.ρR, Side.select, Side.opp, ↓reduceIte, Bool.false_eq_true] at hge0 ⊢
        change (if (u.right.get j).1 ≤ r' then (u.right.get j).2 else 0) =
          if |(u.right.get j).1| ≤ r' then (u.right.get j).2 else 0
        rw [abs_of_nonneg hge0]
      · simp only [Side.opp, Side.sign, neg_mul, one_mul, neg_lt_zero.2 hr'pos, ↓reduceIte]
        have hsum_eq : (∑ i ∈ Finset.univ.filter fun i => -r' < u.xL i, u.ρL i) = u.cum .left r' := by
          unfold Word.cum; rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hle0 := hu_ord.2.1 i
          have hne : u.xL i ≠ -r' := fun h => hu_notM (Or.inr (Or.inl ⟨i, by simpa [Side.opp, Side.sign] using h⟩))
          have hiff : -r' < u.xL i ↔ |u.xL i| ≤ r' := by
            rw [abs_of_nonpos hle0]
            exact ⟨fun h => by linarith, fun h => lt_of_le_of_ne (by linarith) hne.symm⟩
          change (if -r' < u.xL i then u.ρL i else 0) = if |u.xL i| ≤ r' then u.ρL i else 0
          by_cases h1 : -r' < u.xL i
          · rw [ite_eq_left h1, ite_eq_left (hiff.1 h1)]
          · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 (hiff.2 h2)]
        rw [hsum_eq]
    have hH_new : (w.atNewRoot k x).heights k (s.opp.sign * r') =
        s.opp.sign * lam k * (1 + (w.atNewRoot k x).cum s.opp r') :=
      hH_new_gen (w.atNewRoot k x) hord_new hnotM
    -- Way 3: `w.heights k (s.opp.sign * r' + x)` is EITHER on `(0, x)` (where `w.cum s = w.cum s 0 ≤ -2`, giving `cum_new = -2 - w.cum s 0 ≥ 0 ≥ avoid k`)
    -- OR on `s.opp.ray` (where `cum_new = w.cum s.opp |s.opp.sign * r' + x| ≥ avoid k`)!
    set y := s.opp.sign * r' + x
    have hy0 : y ≠ 0 := fun h0 =>
      hnotB (h0 ▸ Finset.mem_coe.2 (Finset.mem_insert_self 0 _))
    have hy_notM : y ∉ w.marks := fun hm => by
      apply hnotB
      rcases hm with hm0 | (⟨i, hi⟩ | ⟨j, hj⟩)
      · rw [hm0]; exact Finset.mem_insert_self 0 _
      · rw [← hi]; exact Finset.mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map.2
          ⟨w.left.get i, List.mem_append_left _ (List.get_mem _ _), rfl⟩))
      · rw [← hj]; exact Finset.mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map.2
          ⟨w.right.get j, List.mem_append_right _ (List.get_mem _ _), rfl⟩))
    have hH_old : w.heights k y =
        if y ∈ s.ray then s.sign * lam k * (1 + w.cum s |y|)
        else s.opp.sign * lam k * (1 + w.cum s.opp |y|) := by
      have hlam : Real.pi / Real.sqrt k = lam k := rfl
      unfold Word.heights InteractingSLE.forceBoundaryData; rw [hlam]
      rcases lt_or_gt_of_ne hy0 with hlt | hgt
      · rw [if_pos hlt]
        have hsumL : (∑ i ∈ Finset.univ.filter (fun i => y < w.xL i), w.ρL i) = w.cum .left |y| := by
          unfold Word.cum Word.atSide Word.xL Word.ρL; rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hle0 := hw.1.2.1 i
          have hne : w.xL i ≠ y := fun h => hy_notM (Or.inr (Or.inl ⟨i, h⟩))
          have hiff : y < w.xL i ↔ |w.xL i| ≤ |y| := by
            rw [abs_of_nonpos hle0, abs_of_neg hlt]
            exact ⟨fun h => by linarith, fun h => lt_of_le_of_ne (by linarith) hne.symm⟩
          simp only [Word.xL, Word.ρL, Side.select, ↓reduceIte] at hiff ⊢
          change (if y < (w.left.get i).1 then (w.left.get i).2 else 0) =
            if |(w.left.get i).1| ≤ |y| then (w.left.get i).2 else 0
          by_cases h1 : y < (w.left.get i).1
          · rw [if_pos h1, if_pos (hiff.1 h1)]
          · rw [if_neg h1, if_neg fun h2 => h1 (hiff.2 h2)]
        rw [hsumL]; cases s
        · have hray : y ∈ Side.left.ray := by show 0 < (-1 : ℝ) * y; linarith
          rw [if_pos hray]; simp [Side.sign]
        · have hray : y ∉ Side.right.ray := by show ¬ (0 < (1 : ℝ) * y); linarith
          rw [if_neg hray]; simp [Side.opp, Side.sign]
      · rw [if_neg (not_lt.2 hgt.le)]
        have hsumR : (∑ j ∈ Finset.univ.filter (fun j => w.xR j ≤ y), w.ρR j) = w.cum .right |y| := by
          unfold Word.cum Word.atSide Word.xR Word.ρR; rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hge0 := hw.1.2.2.2 j
          simp only [Word.xR, Word.ρR, Side.select] at hge0 ⊢
          change (if (w.right.get j).1 ≤ y then (w.right.get j).2 else 0) =
            if |(w.right.get j).1| ≤ |y| then (w.right.get j).2 else 0
          rw [abs_of_nonneg hge0, abs_of_pos hgt]
        rw [hsumR]; cases s
        · have hray : y ∉ Side.left.ray := by show ¬ (0 < (-1 : ℝ) * y); linarith
          rw [if_neg hray]; simp [Side.opp, Side.sign]
        · have hray : y ∈ Side.right.ray := by show 0 < (1 : ℝ) * y; linarith
          rw [if_pos hray]; simp [Side.sign]
    rw [hH_new, hH_old] at hH_eq
    split_ifs at hH_eq with hyr
    · -- `y ∈ s.ray` and `|y| < |x|`: NO separated mark of `w` lies in `(0, |y|]`, so `w.cum s |y| = w.cum s 0 ≤ -2`!
      have hy_lt_x : |y| < |x| := by
        have hx_pos : 0 < s.sign * x := hx_in_E.2
        have hy_pos : 0 < s.sign * y := hyr
        have hdiff : s.sign * y = s.sign * x - r' := by
          dsimp only [y]; rw [mul_add, ← mul_assoc, Side.opp_sign]
          cases s <;> simp [Side.sign] <;> ring
        have hax : |x| = s.sign * x := by
          cases s <;> simp only [Side.sign] at hx_pos ⊢
          · rw [abs_of_neg (by linarith)]; ring
          · rw [abs_of_pos (by linarith)]; ring
        have hay : |y| = s.sign * y := by
          cases s <;> simp only [Side.sign] at hy_pos ⊢
          · rw [abs_of_neg (by linarith)]; ring
          · rw [abs_of_pos (by linarith)]; ring
        linarith
      have hcum_y_eq : w.cum s |y| = w.cum s 0 := by
        unfold Word.cum
        refine Finset.sum_congr rfl fun i _ => ?_
        have hpos_or_0 : ((w.atSide s).get i).1 = 0 ∨ ((w.atSide s).get i).1 ∈ w.sites s ∩ s.ray := by
          by_cases h0 : ((w.atSide s).get i).1 = 0
          · exact Or.inl h0
          · refine Or.inr ⟨⟨((w.atSide s).get i).2, List.get_mem _ _⟩, ?_⟩
            cases s
            · have hle := hw.1.2.1 i
              have hlt : ((w.atSide .left).get i).1 < 0 := lt_of_le_of_ne hle h0
              show 0 < (-1 : ℝ) * ((w.atSide .left).get i).1; linarith
            · have hge := hw.1.2.2.2 i
              have hgt : 0 < ((w.atSide .right).get i).1 := lt_of_le_of_ne hge (Ne.symm h0)
              show 0 < (1 : ℝ) * ((w.atSide .right).get i).1; linarith
        rcases hpos_or_0 with h0 | hmem
        · rw [List.get_eq_getElem] at h0; simp [h0, abs_nonneg]
        · have hge_x : |x| ≤ |((w.atSide s).get i).1| := by
            have habs_x : |x| = sInf (abs '' (w.sites s ∩ s.ray)) := by
              have hinf_pos : 0 < sInf (abs '' (w.sites s ∩ s.ray)) := by
                obtain ⟨z, ⟨_, hzr⟩, hz⟩ := hEabs_fin.isClosed.csInf_mem hEabs_ne hEabs_fin.bddBelow
                rw [← hz]; exact abs_pos.2 fun h0 => by rw [h0] at hzr; simp [Side.ray] at hzr
              dsimp only [x]; rw [abs_mul, abs_of_pos hinf_pos]; cases s <;> simp [Side.sign]
            rw [habs_x]
            exact csInf_le hEabs_fin.bddBelow ⟨_, hmem, rfl⟩
          have hnot_y : ¬ |((w.atSide s).get i).1| ≤ |y| := not_le.2 (hy_lt_x.trans_le hge_x)
          have hnot_0 : ¬ |((w.atSide s).get i).1| ≤ 0 := not_le.2 (lt_of_le_of_lt (abs_nonneg y) (hy_lt_x.trans_le hge_x))
          rw [if_neg hnot_y, if_neg hnot_0]
      have hnew_val : (w.atNewRoot k x).cum s.opp r' = -2 - w.cum s 0 := by
        rw [hcum_y_eq, Side.opp_sign] at hH_eq
        have hne_s : s.sign * lam k ≠ 0 := mul_ne_zero (by cases s <;> norm_num [Side.sign]) hlam_pos.ne'
        have hlin : -(1 + (w.atNewRoot k x).cum s.opp r') = 1 + w.cum s 0 := by
          apply mul_left_cancel₀ hne_s
          linarith
        linarith
      rw [hnew_val]
      linarith [avoid_nonpos hk]
    · -- `y ∉ s.ray`: `cum_new = w.cum s.opp |y| ≥ avoid k`!
      have hne_s : s.opp.sign * lam k ≠ 0 := mul_ne_zero (by cases s <;> norm_num [Side.opp, Side.sign]) hlam_pos.ne'
      have heq_c : 1 + (w.atNewRoot k x).cum s.opp r' = 1 + w.cum s.opp |y| :=
        mul_left_cancel₀ hne_s (by linarith)
      have : (w.atNewRoot k x).cum s.opp r' = w.cum s.opp |y| := by linarith
      rw [this]; exact hw.2 |y| (abs_nonneg _)
  exact ⟨⟨hord_new, hopp_ok⟩, hcard_lt⟩

/-- **Finite-lifetime `a.reword w t` preserves `PassWordOK` and strictly decreases `sepSiteCount s`!** -/
theorem reword_ok {k : ℝ} (hk : ordinary k) {s : Side} {w : Word}
    (hw : PassWordOK k s w) (hrdy : w.ready) {a : Stage}
    (hW0 : a.W 0 = 0)
    (hVL0 : ∀ i, a.toDrive.left w i 0 = w.xL i)
    (hVR0 : ∀ j, a.toDrive.right w j 0 = w.xR j)
    (htr : a.toDrive.transports w) (hfrz : a.toDrive.frozen w)
    (hfin : a.life < ⊤)
    (hthr : ForceWord.ThresholdCondition w.ρL w.ρR (a.W a.life.toNNReal)
      (fun i => a.toDrive.left w i a.life.toNNReal) (fun j => a.toDrive.right w j a.life.toNNReal)) :
    PassWordOK k s (a.reword w a.life.toNNReal) ∧
      sepSiteCount s (a.reword w a.life.toNNReal) < sepSiteCount s w := by
  set t := a.life.toNNReal
  -- First, `0 < a.life` (hence `0 < t`), because at `0` threshold fails (`w.ready`) while at `t` it holds!
  have hlife_pos : (0 : ℝ≥0∞) < a.life := by
    by_contra h0; push_neg at h0
    have hl0 : a.life = 0 := le_antisymm h0 bot_le
    have ht0 : t = 0 := by simp [t, hl0]
    have hthr' : ForceWord.ThresholdCondition w.ρL w.ρR 0 w.xL w.xR := by
      simpa only [ht0, hW0, hVL0, hVR0] using hthr
    exact hrdy.2 hthr'
  have ht_pos : 0 < t := by
    have hne : a.life ≠ ⊤ := ne_top_of_lt hfin
    have hcoe : (t : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hne
    exact ENNReal.coe_lt_coe.1 (hcoe.symm ▸ hlife_pos)
  haveI : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt ⟨0, ht_pos⟩
  -- Auxiliary: for every `r < t`, `(r : ℝ≥0∞) < a.life`
  have hlt_life : ∀ r : ℝ≥0, r < t → (r : ℝ≥0∞) < a.life := fun r hr => by
    have hcoe : (t : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal (ne_top_of_lt hfin)
    exact hcoe ▸ ENNReal.coe_lt_coe.2 hr
  -- 1. Transport ordering and monotonicity at every `r < t`, passed to the limit `r ↑ t` by continuity!
  have hL_le_W : ∀ i, a.toDrive.left w i t ≤ a.W t := fun i => by
    have hev : ∀ᶠ r in 𝓝[<] t, a.toDrive.left w i r ≤ a.W r :=
      eventually_nhdsWithin_of_forall fun r hr => by
        obtain ⟨v, hv, he⟩ := (htr r (hlt_life r hr)).1 i
        obtain ⟨hc, _, _, him⟩ := Certify2426.isLeftForceImage_iff.1 hv
        have h := MartChar.RealFlow.le_rightImg (Continuous.neg (hc.comp continuous_real_toNNReal)) (-w.xL i) r.coe_nonneg
        rw [he ⟨bot_le, le_rfl⟩, him r]
        change -a.stopW r (r : ℝ).toNNReal ≤ _ at h
        rw [Real.toNNReal_coe, Drive.stopW, min_self] at h
        have h' := neg_le_neg h
        rw [neg_neg] at h'
        exact h'
    exact le_of_tendsto_of_tendsto
      ((hfrz.2.1 .left i.val).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hfrz.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hev
  have hW_le_R : ∀ j, a.W t ≤ a.toDrive.right w j t := fun j => by
    have hev : ∀ᶠ r in 𝓝[<] t, a.W r ≤ a.toDrive.right w j r :=
      eventually_nhdsWithin_of_forall fun r hr => by
        obtain ⟨v, hv, he⟩ := (htr r (hlt_life r hr)).2 j
        obtain ⟨hc, _, _, him⟩ := Certify2426.isRightForceImage_iff.1 hv
        have h := MartChar.RealFlow.le_rightImg (hc.comp continuous_real_toNNReal) (w.xR j) r.coe_nonneg
        rw [he ⟨bot_le, le_rfl⟩, him r]
        change a.stopW r (r : ℝ).toNNReal ≤ _ at h
        rw [Real.toNNReal_coe, Drive.stopW, min_self] at h
        exact h
    exact le_of_tendsto_of_tendsto
      (hfrz.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hfrz.2.1 .right j.val).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hev
  have hL_mono : ∀ i j : Fin w.left.length, w.xL j ≤ w.xL i →
      a.toDrive.left w j t ≤ a.toDrive.left w i t := fun i j hij => by
    have hev : ∀ᶠ r in 𝓝[<] t, a.toDrive.left w j r ≤ a.toDrive.left w i r :=
      eventually_nhdsWithin_of_forall fun r hr => by
        obtain ⟨vi, hvi, hei⟩ := (htr r (hlt_life r hr)).1 i
        obtain ⟨vj, hvj, hej⟩ := (htr r (hlt_life r hr)).1 j
        obtain ⟨hci, _, _, himi⟩ := Certify2426.isLeftForceImage_iff.1 hvi
        obtain ⟨_, _, _, himj⟩ := Certify2426.isLeftForceImage_iff.1 hvj
        rw [hei ⟨bot_le, le_rfl⟩, hej ⟨bot_le, le_rfl⟩, himi r, himj r]
        exact neg_le_neg (MartChar.RealFlow.rightImg_mono_index
          (Continuous.neg (hci.comp continuous_real_toNNReal)) r.coe_nonneg (neg_le_neg hij))
    exact le_of_tendsto_of_tendsto
      ((hfrz.2.1 .left j.val).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hfrz.2.1 .left i.val).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hev
  have hR_mono : ∀ i j : Fin w.right.length, w.xR i ≤ w.xR j →
      a.toDrive.right w i t ≤ a.toDrive.right w j t := fun i j hij => by
    have hev : ∀ᶠ r in 𝓝[<] t, a.toDrive.right w i r ≤ a.toDrive.right w j r :=
      eventually_nhdsWithin_of_forall fun r hr => by
        obtain ⟨vi, hvi, hei⟩ := (htr r (hlt_life r hr)).2 i
        obtain ⟨vj, hvj, hej⟩ := (htr r (hlt_life r hr)).2 j
        obtain ⟨hci, _, _, himi⟩ := Certify2426.isRightForceImage_iff.1 hvi
        obtain ⟨_, _, _, himj⟩ := Certify2426.isRightForceImage_iff.1 hvj
        rw [hei ⟨bot_le, le_rfl⟩, hej ⟨bot_le, le_rfl⟩, himi r, himj r]
        exact MartChar.RealFlow.rightImg_mono_index
          (hci.comp continuous_real_toNNReal) r.coe_nonneg hij
    exact le_of_tendsto_of_tendsto
      ((hfrz.2.1 .right i.val).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hfrz.2.1 .right j.val).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hev
  -- Therefore `(a.reword w t).ordered`!
  have hord_re : (a.reword w t).ordered := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j hij
      simp only [Word.xL, List.get_eq_getElem]; simp only [Stage.reword, List.getElem_ofFn]
      have hle : w.xL ⟨j.1, by simpa [Stage.reword] using j.2⟩ ≤ w.xL ⟨i.1, by simpa [Stage.reword] using i.2⟩ :=
        hw.1.1 (show (⟨i.1, _⟩ : Fin w.left.length) ≤ ⟨j.1, _⟩ from Fin.le_def.2 (Fin.le_def.1 hij))
      exact sub_le_sub_right (hL_mono ⟨i.1, by simpa [Stage.reword] using i.2⟩ ⟨j.1, by simpa [Stage.reword] using j.2⟩ hle) (a.W t)
    · intro i
      simp only [Word.xL, List.get_eq_getElem]; simp only [Stage.reword, List.getElem_ofFn]
      exact sub_nonpos.2 (hL_le_W ⟨i.1, by simpa [Stage.reword] using i.2⟩)
    · intro i j hij
      simp only [Word.xR, List.get_eq_getElem]; simp only [Stage.reword, List.getElem_ofFn]
      have hle : w.xR ⟨i.1, by simpa [Stage.reword] using i.2⟩ ≤ w.xR ⟨j.1, by simpa [Stage.reword] using j.2⟩ :=
        hw.1.2.2.1 (show (⟨i.1, _⟩ : Fin w.right.length) ≤ ⟨j.1, _⟩ from Fin.le_def.2 (Fin.le_def.1 hij))
      exact sub_le_sub_right (hR_mono ⟨i.1, by simpa [Stage.reword] using i.2⟩ ⟨j.1, by simpa [Stage.reword] using j.2⟩ hle) (a.W t)
    · intro j
      simp only [Word.xR, List.get_eq_getElem]; simp only [Stage.reword, List.getElem_ofFn]
      exact sub_nonneg.2 (hW_le_R ⟨j.1, by simpa [Stage.reword] using j.2⟩)
  -- Helper: on either side `d`, `reword` has the same length, same weights, and preserves position equality & `|·|` monotonicity!
  have hlen : ∀ d : Side, ((a.reword w t).atSide d).length = (w.atSide d).length := fun d => by
    cases d <;> simp [Stage.reword, Word.atSide, Side.select]
  have hcast_ρ : ∀ (d : Side) (i : Fin (w.atSide d).length),
      (((a.reword w t).atSide d).get (Fin.cast (hlen d).symm i)).2 = ((w.atSide d).get i).2 := fun d i => by
    cases d <;> simp [Stage.reword, Word.atSide, Side.select, Word.ρL, Word.ρR, List.get_eq_getElem] <;> rfl
  have hsame_x : ∀ (d : Side) (i j : Fin (w.atSide d).length),
      ((w.atSide d).get i).1 = ((w.atSide d).get j).1 →
      (((a.reword w t).atSide d).get (Fin.cast (hlen d).symm i)).1 =
      (((a.reword w t).atSide d).get (Fin.cast (hlen d).symm j)).1 := fun d i j hij => by
    cases d
    · simp only [Stage.reword, Word.atSide, Side.select, ↓reduceIte, List.get_eq_getElem, List.getElem_ofFn, Fin.val_cast]
      have h1 : a.toDrive.left w j t ≤ a.toDrive.left w i t := hL_mono i j (le_of_eq hij.symm)
      have h2 : a.toDrive.left w i t ≤ a.toDrive.left w j t := hL_mono j i (le_of_eq hij)
      exact congrArg (· - a.W t) (le_antisymm h2 h1)
    · simp only [Stage.reword, Word.atSide, Side.select, reduceCtorEq, ↓reduceIte, List.get_eq_getElem, List.getElem_ofFn, Fin.val_cast]
      have h1 : a.toDrive.right w i t ≤ a.toDrive.right w j t := hR_mono i j (le_of_eq hij)
      have h2 : a.toDrive.right w j t ≤ a.toDrive.right w i t := hR_mono j i (le_of_eq hij.symm)
      exact congrArg (· - a.W t) (le_antisymm h1 h2)
  have habs_mono_old : ∀ (d : Side) (i j : Fin (w.atSide d).length), i ≤ j →
      |((w.atSide d).get i).1| ≤ |((w.atSide d).get j).1| := fun d i j hij => by
    cases d
    · change |w.xL i| ≤ |w.xL j|
      rw [abs_of_nonpos (hw.1.2.1 i), abs_of_nonpos (hw.1.2.1 j)]
      exact neg_le_neg (hw.1.1 hij)
    · change |w.xR i| ≤ |w.xR j|
      rw [abs_of_nonneg (hw.1.2.2.2 i), abs_of_nonneg (hw.1.2.2.2 j)]
      exact hw.1.2.2.1 hij
  have habs_mono_new : ∀ (d : Side) (i j : Fin (w.atSide d).length), i ≤ j →
      |(((a.reword w t).atSide d).get (Fin.cast (hlen d).symm i)).1| ≤
      |(((a.reword w t).atSide d).get (Fin.cast (hlen d).symm j)).1| := fun d i j hij => by
    cases d
    · change |(a.reword w t).xL (Fin.cast (hlen .left).symm i)| ≤ |(a.reword w t).xL (Fin.cast (hlen .left).symm j)|
      rw [abs_of_nonpos (hord_re.2.1 _), abs_of_nonpos (hord_re.2.1 _)]
      exact neg_le_neg (hord_re.1 hij)
    · change |(a.reword w t).xR (Fin.cast (hlen .right).symm i)| ≤ |(a.reword w t).xR (Fin.cast (hlen .right).symm j)|
      rw [abs_of_nonneg (hord_re.2.2.2 _), abs_of_nonneg (hord_re.2.2.2 _)]
      exact hord_re.2.2.1 hij
  have hsame_sign_old : ∀ (d : Side) (i j : Fin (w.atSide d).length),
      |((w.atSide d).get i).1| = |((w.atSide d).get j).1| →
      ((w.atSide d).get i).1 = ((w.atSide d).get j).1 := fun d i j h => by
    cases d
    · change |w.xL i| = |w.xL j| at h; rw [abs_of_nonpos (hw.1.2.1 i), abs_of_nonpos (hw.1.2.1 j)] at h; exact neg_injective h
    · change |w.xR i| = |w.xR j| at h; rw [abs_of_nonneg (hw.1.2.2.2 i), abs_of_nonneg (hw.1.2.2.2 j)] at h; exact h
  -- 2. Opposite-side cumulative weights stay `≥ avoid k`!
  have hopp_ok : ∀ r : ℝ, 0 ≤ r → avoid k ≤ (a.reword w t).cum s.opp r := by
    intro r hr
    let e := Fin.castOrderIso (hlen s.opp).symm
    have hcum_re : (a.reword w t).cum s.opp r =
        ∑ i : Fin (w.atSide s.opp).length,
          if |(((a.reword w t).atSide s.opp).get (Fin.cast (hlen s.opp).symm i)).1| ≤ r
          then ((w.atSide s.opp).get i).2 else 0 := by
      unfold Word.cum
      rw [← Equiv.sum_comp e.toEquiv]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [e, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply]
      rw [hcast_ρ s.opp i]
    rw [hcum_re]
    let I : Finset (Fin (w.atSide s.opp).length) :=
      Finset.univ.filter fun i =>
        |(((a.reword w t).atSide s.opp).get (Fin.cast (hlen s.opp).symm i)).1| ≤ r
    by_cases hI : I.Nonempty
    · let m := I.max' hI
      have hm_mem : m ∈ I := Finset.max'_mem I hI
      have hm_le : |(((a.reword w t).atSide s.opp).get (Fin.cast (hlen s.opp).symm m)).1| ≤ r :=
        (Finset.mem_filter.1 hm_mem).2
      have hiff : ∀ i : Fin (w.atSide s.opp).length,
          |(((a.reword w t).atSide s.opp).get (Fin.cast (hlen s.opp).symm i)).1| ≤ r ↔
          |((w.atSide s.opp).get i).1| ≤ |((w.atSide s.opp).get m).1| := by
        intro i; constructor
        · intro hi
          have him : i ≤ m := Finset.le_max' I i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
          exact habs_mono_old s.opp i m him
        · intro hi
          rcases le_or_gt i m with him | hmi
          · exact (habs_mono_new s.opp i m him).trans hm_le
          · have hge := habs_mono_old s.opp m i hmi.le
            have heq_abs : |((w.atSide s.opp).get i).1| = |((w.atSide s.opp).get m).1| :=
              le_antisymm hi hge
            have heq_x := hsame_sign_old s.opp i m heq_abs
            rw [hsame_x s.opp i m heq_x]
            exact hm_le
      have heq_cum : (∑ i : Fin (w.atSide s.opp).length,
          if |(((a.reword w t).atSide s.opp).get (Fin.cast (hlen s.opp).symm i)).1| ≤ r
          then ((w.atSide s.opp).get i).2 else 0) = w.cum s.opp |((w.atSide s.opp).get m).1| := by
        unfold Word.cum
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : |((w.atSide s.opp).get i).1| ≤ |((w.atSide s.opp).get m).1|
        · rw [if_pos (hiff i |>.2 h), if_pos h]
        · rw [if_neg (fun h' => h ((hiff i).1 h')), if_neg h]
      rw [heq_cum]
      exact hw.2 _ (abs_nonneg _)
    · rw [Finset.not_nonempty_iff_eq_empty] at hI
      have hzero : (∑ i : Fin (w.atSide s.opp).length,
          if |(((a.reword w t).atSide s.opp).get (Fin.cast (hlen s.opp).symm i)).1| ≤ r
          then ((w.atSide s.opp).get i).2 else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hni : i ∉ I := by rw [hI]; exact Finset.notMem_empty _
        rw [if_neg (fun h => hni (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))]
      rw [hzero]
      exact avoid_nonpos hk
  -- 3. Strict decrease `sepSiteCount s (a.reword w t) < sepSiteCount s w`!
  -- From `hthr` + `avoid k ≤ (a.reword w t).cum s.opp 0` + `-2 < avoid k`, we get `(a.reword w t).cum s 0 ≤ -2`!
  have hsum_zero_re : ∀ d : Side,
      (∑ i ∈ Finset.univ.filter (fun i => (((a.reword w t).atSide d).get i).1 = 0),
        (((a.reword w t).atSide d).get i).2) = (a.reword w t).cum d 0 := fun d => by
    unfold Word.cum; rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by simp [abs_nonpos_iff]
  have hcum_s0_re : (a.reword w t).cum s 0 ≤ -2 := by
    have hav_gt : -2 < avoid k := by unfold avoid; linarith [hk.1]
    have hopp_gt : -2 < (a.reword w t).cum s.opp 0 := hav_gt.trans_le (hopp_ok 0 le_rfl)
    rcases hthr with hL | hR
    · have hL' : (a.reword w t).cum .left 0 ≤ -2 := by
        rw [← hsum_zero_re .left]
        let e := Fin.castOrderIso (hlen .left).symm
        have heq : (∑ i ∈ Finset.univ.filter (fun i : Fin w.left.length => a.toDrive.left w i t = a.W t), w.ρL i) =
            ∑ i ∈ Finset.univ.filter (fun i => (((a.reword w t).atSide .left).get i).1 = 0),
              (((a.reword w t).atSide .left).get i).2 := by
          rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp e.toEquiv]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [e, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply,
            Stage.reword, Word.atSide, Side.select, ↓reduceIte, List.get_eq_getElem, List.getElem_ofFn,
            Fin.val_cast, sub_eq_zero]
          rfl
        rw [← heq]; exact hL
      cases s
      · exact hL'
      · change -2 < (a.reword w t).cum .left 0 at hopp_gt; linarith
    · have hR' : (a.reword w t).cum .right 0 ≤ -2 := by
        rw [← hsum_zero_re .right]
        let e := Fin.castOrderIso (hlen .right).symm
        have heq : (∑ j ∈ Finset.univ.filter (fun j : Fin w.right.length => a.toDrive.right w j t = a.W t), w.ρR j) =
            ∑ j ∈ Finset.univ.filter (fun j => (((a.reword w t).atSide .right).get j).1 = 0),
              (((a.reword w t).atSide .right).get j).2 := by
          rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp e.toEquiv]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [e, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply,
            Stage.reword, Word.atSide, Side.select, reduceCtorEq, ↓reduceIte, List.get_eq_getElem, List.getElem_ofFn,
            Fin.val_cast, sub_eq_zero, Word.ρR]
          rfl
        rw [← heq]; exact hR
      cases s
      · change -2 < (a.reword w t).cum .right 0 at hopp_gt; linarith
      · exact hR'
  have hcum_s0_old : -2 < w.cum s 0 := by
    have hsum_old : ∀ d : Side,
        (∑ i ∈ Finset.univ.filter (fun i => ((w.atSide d).get i).1 = 0), ((w.atSide d).get i).2) = w.cum d 0 := fun d => by
      unfold Word.cum; rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ => by simp [abs_nonpos_iff]
    have h := hrdy.2
    simp only [ForceWord.ThresholdCondition, not_or, not_le] at h
    cases s
    · rw [← hsum_old .left]; exact h.1
    · rw [← hsum_old .right]; exact h.2
  -- Define `I₀ = {i | x_old i = 0}` and `J₀ = {i | x_new i = 0}` on side `s`:
  let J₀ : Finset (Fin (w.atSide s).length) :=
    Finset.univ.filter fun i => (((a.reword w t).atSide s).get (Fin.cast (hlen s).symm i)).1 = 0
  let I₀ : Finset (Fin (w.atSide s).length) :=
    Finset.univ.filter fun i => ((w.atSide s).get i).1 = 0
  have hJ₀_ne : J₀.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have h0 : (a.reword w t).cum s 0 = 0 := by
      let e := Fin.castOrderIso (hlen s).symm
      unfold Word.cum; rw [← Equiv.sum_comp e.toEquiv]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [e, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, abs_nonpos_iff]
      have hni : i ∉ J₀ := by rw [hne]; exact Finset.notMem_empty _
      rw [if_neg (fun h => hni (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))]
    linarith
  let m₀ := J₀.max' hJ₀_ne
  have hm₀_eq : (((a.reword w t).atSide s).get (Fin.cast (hlen s).symm m₀)).1 = 0 :=
    (Finset.mem_filter.1 (Finset.max'_mem J₀ hJ₀_ne)).2
  have hI₀_sub_J₀ : I₀ ⊆ J₀ := by
    intro i hi
    have hi0 : ((w.atSide s).get i).1 = 0 := (Finset.mem_filter.1 hi).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rcases le_or_gt i m₀ with him | hmi
    · have hle := habs_mono_new s i m₀ him
      rw [hm₀_eq, abs_zero, abs_nonpos_iff] at hle; exact hle
    · have hle := habs_mono_old s m₀ i hmi.le
      rw [hi0, abs_zero, abs_nonpos_iff] at hle
      rw [hsame_x s i m₀ (hi0.trans hle.symm), hm₀_eq]
  have hJ₀_sdiff_ne : (J₀ \ I₀).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
    have heq : I₀ = J₀ := Finset.Subset.antisymm hI₀_sub_J₀ hne
    have hcum_eq : (a.reword w t).cum s 0 = w.cum s 0 := by
      let e := Fin.castOrderIso (hlen s).symm
      have h1 : (a.reword w t).cum s 0 = ∑ i ∈ J₀, ((w.atSide s).get i).2 := by
        unfold Word.cum; rw [← Equiv.sum_comp e.toEquiv, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [e, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, abs_nonpos_iff]
        rw [hcast_ρ s i]
      have h2 : w.cum s 0 = ∑ i ∈ I₀, ((w.atSide s).get i).2 := by
        unfold Word.cum; rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun i _ => by simp [abs_nonpos_iff]
      rw [h1, h2, heq]
    linarith
  obtain ⟨i₁, hi₁⟩ := hJ₀_sdiff_ne
  have hi₁_J : (((a.reword w t).atSide s).get (Fin.cast (hlen s).symm i₁)).1 = 0 :=
    (Finset.mem_filter.1 (Finset.mem_sdiff.1 hi₁).1).2
  have hi₁_notI : ((w.atSide s).get i₁).1 ≠ 0 := fun h0 =>
    (Finset.mem_sdiff.1 hi₁).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩)
  set x₁ := ((w.atSide s).get i₁).1
  have hx₁_mem : x₁ ∈ w.sites s ∩ s.ray := by
    refine ⟨⟨((w.atSide s).get i₁).2, List.get_mem _ _⟩, ?_⟩
    cases s
    · show 0 < (-1 : ℝ) * x₁
      have hlt : x₁ < 0 := lt_of_le_of_ne (hw.1.2.1 i₁) hi₁_notI
      nlinarith
    · show 0 < (1 : ℝ) * x₁
      have hgt : 0 < x₁ := lt_of_le_of_ne (hw.1.2.2.2 i₁) (Ne.symm hi₁_notI)
      nlinarith
  -- Map `φ : ℝ → ℝ` sending each old site `x` to its new position (well-defined by `hsame_x`!)
  let φ : ℝ → ℝ := fun x =>
    if h : ∃ i : Fin (w.atSide s).length, ((w.atSide s).get i).1 = x
    then (((a.reword w t).atSide s).get (Fin.cast (hlen s).symm h.choose)).1
    else 0
  have hsub : (a.reword w t).sites s ∩ s.ray ⊆ φ '' ((w.sites s ∩ s.ray) \ {x₁}) := by
    rintro z ⟨⟨b, hzb⟩, hzr⟩
    have hz0 : z ≠ 0 := fun h0 => by rw [h0] at hzr; simp [Side.ray] at hzr
    obtain ⟨k_idx, hk_idx⟩ := List.mem_iff_get.1 hzb
    let i : Fin (w.atSide s).length := Fin.cast (hlen s) k_idx
    have hzi : (((a.reword w t).atSide s).get (Fin.cast (hlen s).symm i)).1 = z := by
      have : Fin.cast (hlen s).symm i = k_idx := by simp [i]
      rw [this, hk_idx]
    have hi_notJ : i ∉ J₀ := fun h => hz0 (hzi.symm.trans (Finset.mem_filter.1 h).2)
    have hi_notI : i ∉ I₀ := fun h => hi_notJ (hI₀_sub_J₀ h)
    have hxi0 : ((w.atSide s).get i).1 ≠ 0 := fun h0 => hi_notI (Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩)
    have hxi_ne : ((w.atSide s).get i).1 ≠ x₁ := fun h => by
      have := (hsame_x s i i₁ h).trans hi₁_J
      exact hz0 (hzi.symm.trans this)
    have hxi_mem : ((w.atSide s).get i).1 ∈ (w.sites s ∩ s.ray) \ {x₁} := by
      refine ⟨⟨⟨((w.atSide s).get i).2, List.get_mem _ _⟩, ?_⟩, Set.notMem_singleton_iff.2 hxi_ne⟩
      cases s
      · show 0 < (-1 : ℝ) * ((w.atSide .left).get i).1
        have hlt : ((w.atSide .left).get i).1 < 0 := lt_of_le_of_ne (hw.1.2.1 i) hxi0; linarith
      · show 0 < (1 : ℝ) * ((w.atSide .right).get i).1
        have hgt : 0 < ((w.atSide .right).get i).1 := lt_of_le_of_ne (hw.1.2.2.2 i) (Ne.symm hxi0); linarith
    refine ⟨((w.atSide s).get i).1, hxi_mem, ?_⟩
    have hex : ∃ j : Fin (w.atSide s).length, ((w.atSide s).get j).1 = ((w.atSide s).get i).1 := ⟨i, rfl⟩
    simp only [φ, dif_pos hex]
    exact (hsame_x s hex.choose i hex.choose_spec).trans hzi
  have hEfin : (w.sites s ∩ s.ray).Finite := (finite_sites s w).subset inter_subset_left
  have hcard_lt : sepSiteCount s (a.reword w t) < sepSiteCount s w := by
    unfold sepSiteCount
    calc ((a.reword w t).sites s ∩ s.ray).ncard
        ≤ (φ '' ((w.sites s ∩ s.ray) \ {x₁})).ncard :=
          Set.ncard_le_ncard hsub (hEfin.diff.image _)
      _ ≤ ((w.sites s ∩ s.ray) \ {x₁}).ncard := Set.ncard_image_le hEfin.diff
      _ < (w.sites s ∩ s.ray).ncard :=
          Set.ncard_lt_ncard ⟨Set.diff_subset, fun h => (h hx₁_mem).2 rfl⟩ hEfin
  exact ⟨⟨hord_re, hopp_ok⟩, hcard_lt⟩

/-- Upper bound on the initial separated site count of `passWord k s u`: at most `u.steps.length`. -/
theorem sepSiteCount_passWord_le (k : ℝ) (s : Side) (u : Wall) :
    sepSiteCount s (passWord k s u) ≤ u.steps.length := by
  have hsub : (passWord k s u).sites s ∩ s.ray ⊆
      (fun m : ℝ × ℝ => s.sign * m.1) '' ((u.change fun x => -2 + x).steps.toFinset : Set (ℝ × ℝ)) := by
    rintro x ⟨⟨b, hxb⟩, hxr⟩
    have hx0 : x ≠ 0 := fun h0 => by rw [h0] at hxr; simp [Side.ray] at hxr
    have hside : (passWord k s u).atSide s = (u.change fun x => -2 + x).marks s := by
      cases s <;> rfl
    rw [hside, Wall.marks, List.mem_cons] at hxb
    rcases hxb with heq | hmem
    · exact absurd (congrArg Prod.fst heq) hx0
    · obtain ⟨m, hm, hmeq⟩ := List.mem_map.1 hmem
      exact ⟨m, Finset.mem_coe.2 (List.mem_toFinset.2 hm), congrArg Prod.fst hmeq⟩
  unfold sepSiteCount
  calc ((passWord k s u).sites s ∩ s.ray).ncard
      ≤ ((fun m : ℝ × ℝ => s.sign * m.1) '' ((u.change fun x => -2 + x).steps.toFinset : Set (ℝ × ℝ))).ncard :=
        Set.ncard_le_ncard hsub ((Finset.finite_toSet _).image _)
    _ ≤ ((u.change fun x => -2 + x).steps.toFinset : Set (ℝ × ℝ)).ncard :=
        Set.ncard_image_le (Finset.finite_toSet _)
    _ = (u.change fun x => -2 + x).steps.toFinset.card := Set.ncard_coe_finset _
    _ ≤ (u.change fun x => -2 + x).steps.length := List.toFinset_card_le _
    _ = u.steps.length := by simp [Wall.change]

/-! ### 5. Measurability helpers for `turnedField`, `Wall.flip`, `Stage.reword`, `Word.field`, and `incident.inPocket` -/

/-- `Pass.turnedField` pullback map `h ↦ pullAdd hWin (z ↦ -z⁻¹) g h` is measurable on `HField`. -/
theorem measurable_turnedField {k : ℝ} (hk : 0 < k) (s : Side) :
    Measurable (turnedField k s) := by
  have hne0 : ∀ z ∈ H, z ≠ 0 := fun z hz h0 => by rw [h0] at hz; simp [H, QuantumZipper.H] at hz
  have hf_mem : ∀ z ∈ H, -z⁻¹ ∈ H := fun z hz => by
    show 0 < (-z⁻¹).im; rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hz (Complex.normSq_pos.2 (hne0 z hz))
  have hf_diff : DifferentiableOn ℂ (fun z : ℂ => -z⁻¹) (points hWin) :=
    fun z hz => (differentiableAt_inv (hne0 z hz)).neg.differentiableWithinAt
  have hf_inj : InjOn (fun z : ℂ => -z⁻¹) (points hWin) := fun a _ b _ h => by
    have : a⁻¹ = b⁻¹ := neg_injective h; exact inv_injective this
  have harg_cont : ContinuousOn Complex.arg (points hWin) := fun z hz =>
    (Complex.continuousAt_arg (Or.inr (show (0 : ℝ) < z.im from hz).ne')).continuousWithinAt
  have hg_cont : ContinuousOn (fun z : ℂ => chi k * (2 * z.arg - π) + s.sign * 2 * lp k) (points hWin) :=
    (continuousOn_const.mul ((continuousOn_const.mul harg_cont).sub continuousOn_const)).add continuousOn_const
  exact (N29_2.measurable_pullAdd_chartFamily (Ω := Unit) (U := hWin) (V := hWin)
    (fun _ z => -z⁻¹) (fun _ z => chi k * (2 * z.arg - π) + s.sign * 2 * lp k)
    (fun _ => hf_diff) (fun _ => hf_inj) (fun _ z hz => hf_mem z hz) (fun _ _ => measurable_const)
    (fun _ => hg_cont) (fun _ _ => measurable_const)).comp (measurable_id.prodMk (measurable_const (a := ())))

/-- Elementary Option projections are measurable on `Option (ℝ × ℝ)`. -/
theorem measurable_option_fst : Measurable fun o : Option (ℝ × ℝ) => match o with | some p => p.1 | none => 0 := by
  intro s hs
  by_cases h0 : (0 : ℝ) ∈ s
  · have hpre : (fun o : Option (ℝ × ℝ) => match o with | some p => p.1 | none => 0) ⁻¹' s =
        {none} ∪ Option.some '' ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' s) := by
      ext o; cases o with | none => simp [h0] | some p => simp
    rw [hpre]
    exact (MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)).union
      (MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨_, measurable_fst hs, rfl⟩))
  · have hpre : (fun o : Option (ℝ × ℝ) => match o with | some p => p.1 | none => 0) ⁻¹' s =
        Option.some '' ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' s) := by
      ext o; cases o with | none => simp [h0] | some p => simp
    rw [hpre]
    exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨_, measurable_fst hs, rfl⟩)

theorem measurable_option_snd : Measurable fun o : Option (ℝ × ℝ) => match o with | some p => p.2 | none => 0 := by
  intro s hs
  by_cases h0 : (0 : ℝ) ∈ s
  · have hpre : (fun o : Option (ℝ × ℝ) => match o with | some p => p.2 | none => 0) ⁻¹' s =
        {none} ∪ Option.some '' ((Prod.snd : ℝ × ℝ → ℝ) ⁻¹' s) := by
      ext o; cases o with | none => simp [h0] | some p => simp
    rw [hpre]
    exact (MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)).union
      (MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨_, measurable_snd hs, rfl⟩))
  · have hpre : (fun o : Option (ℝ × ℝ) => match o with | some p => p.2 | none => 0) ⁻¹' s =
        Option.some '' ((Prod.snd : ℝ × ℝ → ℝ) ⁻¹' s) := by
      ext o; cases o with | none => simp [h0] | some p => simp
    rw [hpre]
    exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨_, measurable_snd hs, rfl⟩)

/-- `Word.mean k` is measurable as a function `(w, z) ↦ w.mean k z` (via `N4_5Y.jumpSum` on `H`). -/
theorem measurable_word_field (k : ℝ) (hk : 0 < k) :
    Measurable (fun w : Word => w.field k) := by
  -- Express `w.mean k` on `H` as a finite jump sum of `w.left` and `w.right`, jointly measurable in `(w, z)`!
  refine N7_3Pocket.measurable_gffLaw_comp
    (fun w => (continuousOn_word_mean hk w).locallyIntegrableOn QuantumZipper.isOpen_H.measurableSet) ?_
  intro φ
  -- For each `w`, `w.mean k z = lim_{N → ∞} ...` via `jumpSum` over `w.left` and `w.right` (evaluated by `List.getElem?`)!
  let termL : ℕ → Word → ℂ → ℝ := fun n w z =>
    match w.left[n]? with
    | some p => (Real.pi / Real.sqrt k * p.2) * InteractingSLE.Impl.jumpExt (min 0 p.1) z
    | none => 0
  let termR : ℕ → Word → ℂ → ℝ := fun n w z =>
    match w.right[n]? with
    | some p => (Real.pi / Real.sqrt k * p.2) * InteractingSLE.Impl.jumpExt (max 0 p.1) z
    | none => 0
  let c0 : Word → ℝ := fun w => Real.pi / Real.sqrt k * (-1 - ∑ i : Fin w.left.length, w.ρL i)
  let M_fn : Word → ℂ → ℝ := fun w z =>
    c0 w + (2 * (Real.pi / Real.sqrt k)) * InteractingSLE.Impl.jumpExt 0 z +
      (∑' n : ℕ, termL n w z) + (∑' n : ℕ, termR n w z)
  have hEq : ∀ w : Word, EqOn (w.mean k) (M_fn w) QuantumZipper.H := by
    intro w z hz
    have h1 := word_mean_spec hk w
    have h2 := InteractingSLE.Impl.isBoundedHarmonicExtension_forceExt k (N4_5W.fword w) w.xL w.xR
    have hfin := InteractingSLE.Impl.forceJumpSet_finite (N4_5W.fword w) w.xL w.xR
    have hmean_eq := InteractingSLE.Impl.eqOn_of_isBoundedHarmonicExtension hfin h2 h1 hz
    rw [hmean_eq]
    rw [show InteractingSLE.Impl.forceExt k (N4_5W.fword w) w.xL w.xR z =
      IGBlueprint.Lib.N4_5Y.jumpSum (Real.pi / Real.sqrt k * (-1 - ∑ i, (N4_5W.fword w).ρL i))
        (Sum.elim (fun _ : Unit => 2 * (Real.pi / Real.sqrt k))
          (Sum.elim (fun i => Real.pi / Real.sqrt k * (N4_5W.fword w).ρL i)
            (fun i => Real.pi / Real.sqrt k * (N4_5W.fword w).ρR i)))
        (Sum.elim (fun _ : Unit => 0) (Sum.elim (fun i => min 0 (w.xL i)) (fun i => max 0 (w.xR i)))) z
      from IGBlueprint.Lib.N4_5Y.forceExt_eq_jumpSum k (N4_5W.fword w) w.xL w.xR z]
    unfold IGBlueprint.Lib.N4_5Y.jumpSum M_fn c0
    have htL : (∑' n : ℕ, termL n w z) = ∑ i : Fin w.left.length,
        (Real.pi / Real.sqrt k * w.ρL i) * InteractingSLE.Impl.jumpExt (min 0 (w.xL i)) z := by
      rw [tsum_eq_sum (s := Finset.range w.left.length) fun n hn => by
        simp [termL, List.getElem?_eq_none (not_lt.1 (Finset.mem_range.not.1 hn))]]
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => by simp [termL, Word.xL, Word.ρL, List.get_eq_getElem]
    have htR : (∑' n : ℕ, termR n w z) = ∑ j : Fin w.right.length,
        (Real.pi / Real.sqrt k * w.ρR j) * InteractingSLE.Impl.jumpExt (max 0 (w.xR j)) z := by
      rw [tsum_eq_sum (s := Finset.range w.right.length) fun n hn => by
        simp [termR, List.getElem?_eq_none (not_lt.1 (Finset.mem_range.not.1 hn))]]
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => by simp [termR, Word.xR, Word.ρR, List.get_eq_getElem]
    rw [htL, htR]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Finset.univ_unique, Finset.sum_singleton, Sum.elim_inl, Sum.elim_inr, N4_5W.fword, PUnit.default_eq_unit]
    simp only [add_assoc]; rfl
  have hint_eq : (fun w : Word => ∫ z, w.mean k z * φ z) = fun w => ∫ z, M_fn w z * φ z := by
    funext w; refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ QuantumZipper.H
    · dsimp only; rw [hEq w hz]
    · simp [φ.zero_on_compl hz]
  rw [hint_eq]
  have hM_meas : Measurable (fun p : Word × ℂ => M_fn p.1 p.2) := by
    have hgetL (n : ℕ) : Measurable fun w : Word => w.left[n]? :=
      (N42_1ListCode.measurable_get n).comp (measurable_fst.comp (comap_measurable (fun w : Word => (w.left, w.right))))
    have hgetR (n : ℕ) : Measurable fun w : Word => w.right[n]? :=
      (N42_1ListCode.measurable_get n).comp (measurable_snd.comp (comap_measurable (fun w : Word => (w.left, w.right))))
    have hj_m : Measurable (fun q : ℝ × ℂ => InteractingSLE.Impl.jumpExt q.1 q.2) :=
      @N7_3Pocket.measurable_jumpExt ℝ _ id measurable_id
    have hnone_m : MeasurableSet ({none} : Set (Option (ℝ × ℝ))) :=
      MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
    have hopt_term (clamp : ℝ → ℝ) (hc : Measurable clamp) : Measurable (fun q : Option (ℝ × ℝ) × ℂ =>
        match q.1 with | some a => (Real.pi / Real.sqrt k * a.2) * InteractingSLE.Impl.jumpExt (clamp a.1) q.2 | none => 0) := by
      let f1 : Option (ℝ × ℝ) × ℂ → ℝ := fun q => Real.pi / Real.sqrt k * (match q.1 with | some a => a.2 | none => 0)
      let f2 : Option (ℝ × ℝ) × ℂ → ℝ := fun q => clamp (match q.1 with | some a => a.1 | none => 0)
      have h1 : Measurable f1 := measurable_const.mul (measurable_option_snd.comp measurable_fst)
      have h2 : Measurable f2 := hc.comp (measurable_option_fst.comp measurable_fst)
      have h3 : Measurable (fun q : Option (ℝ × ℝ) × ℂ => InteractingSLE.Impl.jumpExt (f2 q) q.2) :=
        Measurable.comp (g := fun r : ℝ × ℂ => InteractingSLE.Impl.jumpExt r.1 r.2)
          (f := fun q => (f2 q, q.2)) hj_m (h2.prodMk measurable_snd)
      have heq : (fun q : Option (ℝ × ℝ) × ℂ =>
          match q.1 with | some a => (Real.pi / Real.sqrt k * a.2) * InteractingSLE.Impl.jumpExt (clamp a.1) q.2 | none => 0) =
          fun q => f1 q * InteractingSLE.Impl.jumpExt (f2 q) q.2 := by
        funext ⟨o, z⟩; cases o <;> simp [f1, f2]
      rw [heq]; exact h1.mul h3
    have hmin_m : Measurable (fun x : ℝ => min 0 x) := measurable_const.min measurable_id
    have hmax_m : Measurable (fun x : ℝ => max 0 x) := measurable_const.max measurable_id
    have htLm (n : ℕ) : Measurable (fun p : Word × ℂ => termL n p.1 p.2) :=
      (hopt_term (fun x => min 0 x) hmin_m).comp (((hgetL n).comp measurable_fst).prodMk measurable_snd)
    have htRm (n : ℕ) : Measurable (fun p : Word × ℂ => termR n p.1 p.2) :=
      (hopt_term (fun x => max 0 x) hmax_m).comp (((hgetR n).comp measurable_fst).prodMk measurable_snd)
    have hsum_m : ∀ (f : ℕ → Word × ℂ → ℝ) (len : Word → ℕ),
        (∀ n, Measurable (f n)) → (∀ p n, len p.1 ≤ n → f n p = 0) →
        Measurable fun p : Word × ℂ => ∑' n : ℕ, f n p := fun f len hfm hzero =>
      measurable_of_tendsto_metrizable (f := fun N p => ∑ n ∈ Finset.range N, f n p)
        (fun N => Finset.measurable_sum _ fun n _ => hfm n)
        (tendsto_pi_nhds.2 fun p => (summable_of_ne_finset_zero (s := Finset.range (len p.1))
          fun n hn => hzero p n (not_lt.1 (Finset.mem_range.not.1 hn))).hasSum.tendsto_sum_nat)
    have hc0m : Measurable c0 := by
      have hsum_eq : (fun w : Word => ∑ i : Fin w.left.length, w.ρL i) =
          fun w => ∑' n : ℕ, match w.left[n]? with | some p => p.2 | none => 0 := by
        funext w
        rw [tsum_eq_sum (s := Finset.range w.left.length) fun n hn => by
          simp [List.getElem?_eq_none (not_lt.1 (Finset.mem_range.not.1 hn))]]
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => by simp [Word.ρL, List.get_eq_getElem]
      have hts : Measurable fun w : Word => ∑' n : ℕ, match w.left[n]? with | some p => p.2 | none => 0 :=
        measurable_of_tendsto_metrizable (f := fun N w => ∑ n ∈ Finset.range N, match w.left[n]? with | some p => p.2 | none => 0)
          (fun N => Finset.measurable_sum _ fun n _ => measurable_option_snd.comp (hgetL n))
          (tendsto_pi_nhds.2 fun w => (summable_of_ne_finset_zero (s := Finset.range w.left.length)
            fun n hn => by simp [List.getElem?_eq_none (not_lt.1 (Finset.mem_range.not.1 hn))]).hasSum.tendsto_sum_nat)
      have hsum_w : ∀ w : Word, (∑ i : Fin w.left.length, w.ρL i) =
          ∑' n : ℕ, match w.left[n]? with | some p => p.2 | none => 0 := congrFun hsum_eq
      simp only [c0, hsum_w]
      exact measurable_const.mul (measurable_const.sub hts)
    have htsL := hsum_m (fun n p => termL n p.1 p.2) (fun w => w.left.length) htLm
      (fun p n hn => by simp [termL, List.getElem?_eq_none hn])
    have htsR := hsum_m (fun n p => termR n p.1 p.2) (fun w => w.right.length) htRm
      (fun p n hn => by simp [termR, List.getElem?_eq_none hn])
    exact (((hc0m.comp measurable_fst).add (measurable_const.mul (hj_m.comp (measurable_const.prodMk measurable_snd)))).add htsL).add htsR
  exact ((hM_meas.mul (φ.continuous.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem aemeasurable_word_field_apply {k : ℝ} (hk : 0 < k) (B : Set HField) (hB : MeasurableSet B) :
    Measurable fun w : Word => w.field k B :=
  (Measure.measurable_coe hB).comp (measurable_word_field k hk)

theorem aemeasurable_word_field_proj {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {k : ℝ} (hk : 0 < k) {μ : Measure (X × Y × Word)} :
    AEMeasurable (fun z : X × Y × Word => z.2.2.field k) μ :=
  ((measurable_word_field k hk).comp measurable_snd.snd).aemeasurable

/-- Regularized `rewordC` is jointly measurable in `(a, w, t)` (`N42_1WordReads.measurable_rewordC`)
and agrees with `a.reword w t` on every frozen stage (`N42_1WordReads.rewordC_eq`)! -/
theorem measurable_reword_stage :
    Measurable fun p : (Stage × Word) × ℝ≥0 => N42_1WordReads.rewordC p.1.1 p.1.2 p.2 :=
  N42_1WordReads.measurable_rewordC.comp
    (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst))

/-- Measurability of `List.length` on `Marks = List (ℝ × ℝ)`. -/
theorem measurable_marks_length : Measurable (List.length : Marks → ℕ) :=
  N42_1ListCode.measurable_length

/-- Measurability of `Wall.val` and `Wall.prior` jointly in `(u, r)`. -/
theorem measurable_wall_val_joint : Measurable (fun p : Wall × ℝ => p.1.val p.2) := by
  have hbot : Measurable (fun u : Wall => u.bottom) := measurable_fst.comp (comap_measurable (fun w : Wall => (w.bottom, w.steps)))
  have hsteps : Measurable (fun u : Wall => u.steps) := measurable_snd.comp (comap_measurable (fun w : Wall => (w.bottom, w.steps)))
  have hget (n : ℕ) : Measurable (fun u : Wall => u.steps[n]?) :=
    (N42_1ListCode.measurable_get n).comp hsteps
  have hterm (n : ℕ) : Measurable (fun p : Wall × ℝ =>
      match p.1.steps[n]? with | some m => if m.1 ≤ p.2 then m.2 else 0 | none => 0) := by
    let g : Option (ℝ × ℝ) × ℝ → ℝ := fun q =>
      match q.1 with | some m => if m.1 ≤ q.2 then m.2 else 0 | none => 0
    have hnone : MeasurableSet ({none} : Set (Option (ℝ × ℝ))) :=
      MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
    have hgm : Measurable g := by
      have heq_g : g = fun q => if q.1 = none then 0 else
          if (match q.1 with | some m => m.1 | none => 0) ≤ q.2 then
            (match q.1 with | some m => m.2 | none => 0) else 0 := by
        funext ⟨o, r⟩; cases o <;> simp [g]
      rw [heq_g]
      exact Measurable.ite (hnone.preimage measurable_fst) measurable_const
        (Measurable.ite (measurableSet_le (measurable_option_fst.comp measurable_fst) measurable_snd)
          (measurable_option_snd.comp measurable_fst) measurable_const)
    exact hgm.comp (((hget n).comp measurable_fst).prodMk measurable_snd)
  have hts : Measurable (fun p : Wall × ℝ =>
      ∑' n : ℕ, match p.1.steps[n]? with | some m => if m.1 ≤ p.2 then m.2 else 0 | none => 0) :=
    measurable_of_tendsto_metrizable
      (f := fun N p => ∑ n ∈ Finset.range N, match p.1.steps[n]? with | some m => if m.1 ≤ p.2 then m.2 else 0 | none => 0)
      (fun N => Finset.measurable_sum _ fun n _ => hterm n)
      (tendsto_pi_nhds.2 fun p => (summable_of_ne_finset_zero (s := Finset.range p.1.steps.length)
        fun n hn => by simp [List.getElem?_eq_none (not_lt.1 (Finset.mem_range.not.1 hn))]).hasSum.tendsto_sum_nat)
  have heq : (fun p : Wall × ℝ => p.1.val p.2) = fun p => p.1.bottom +
      ∑' n : ℕ, match p.1.steps[n]? with | some m => if m.1 ≤ p.2 then m.2 else 0 | none => 0 := by
    funext ⟨u, r⟩; unfold Wall.val; congr 1
    rw [tsum_eq_sum (s := Finset.range u.steps.length) fun n hn => by
      simp [List.getElem?_eq_none (not_lt.1 (Finset.mem_range.not.1 hn))]]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => by
      simp only [List.getElem?_eq_getElem i.2, Wall.pos, Wall.diff, List.get_eq_getElem]
      by_cases h : u.steps[i.1].1 ≤ r <;> simp [h]
  rw [heq]; exact (hbot.comp measurable_fst).add hts

theorem measurable_word_mk : Measurable fun p : Marks × Marks => Word.mk p.1 p.2 :=
  measurable_comap_iff.2 measurable_id

/-- Measurability of a function defined piecewise over a countable measurable partition indexed by `ℕ`. -/
theorem measurable_of_countable_partition {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {N : X → ℕ} (hN : Measurable N) {f : ℕ → X → Y} (hf : ∀ n, Measurable (f n)) :
    Measurable fun x => f (N x) x := by
  intro s hs
  have heq : (fun x => f (N x) x) ⁻¹' s = ⋃ n : ℕ, (N ⁻¹' {n}) ∩ (f n ⁻¹' s) := by
    ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨N x, rfl, h⟩, fun ⟨n, hn, h⟩ => hn ▸ h⟩
  rw [heq]
  exact MeasurableSet.iUnion fun n => (hN (measurableSet_singleton n)).inter (hf n hs)

/-- `Wall.change f : Wall → Wall` is measurable for every measurable `f : ℝ → ℝ`. -/
theorem measurable_wall_change (f : ℝ → ℝ) (hf : Measurable f) :
    Measurable fun u : Wall => u.change f := by
  have hbot : Measurable (fun u : Wall => u.bottom) := measurable_fst.comp (comap_measurable (fun w : Wall => (w.bottom, w.steps)))
  have hsteps : Measurable (fun u : Wall => u.steps) := measurable_snd.comp (comap_measurable (fun w : Wall => (w.bottom, w.steps)))
  have hlen : Measurable (fun u : Wall => u.steps.length) := N42_1ListCode.measurable_length.comp hsteps
  refine measurable_comap_iff.2 ?_
  have hb' : Measurable fun u : Wall => f u.bottom := hf.comp hbot
  let fn : Wall → ℕ × (ℕ → ℝ × ℝ) := fun u =>
    (u.steps.length, fun i =>
      let p := u.steps.getD i (0, 0)
      (p.1, f (u.val p.1) - f (u.prior p.1)))
  have hprior : Measurable fun p : Wall × ℝ => p.1.prior p.2 := by
    have hts : Measurable fun p : Wall × ℝ => ∑' n : ℕ, match p.1.steps[n]? with | some m => if m.1 < p.2 then m.2 else 0 | none => 0 :=
      measurable_of_tendsto_metrizable
        (f := fun N p => ∑ n ∈ Finset.range N, match p.1.steps[n]? with | some m => if m.1 < p.2 then m.2 else 0 | none => 0)
        (fun N => Finset.measurable_sum _ fun n _ => by
          have hget : Measurable fun p : Wall × ℝ => p.1.steps[n]? :=
            (N42_1ListCode.measurable_get n).comp (hsteps.comp measurable_fst)
          have hite : Measurable fun p : Wall × ℝ =>
              if (match p.1.steps[n]? with | some m => m.1 | none => 0) < p.2
              then (match p.1.steps[n]? with | some m => m.2 | none => 0) else 0 :=
            Measurable.ite (measurableSet_lt (measurable_option_fst.comp hget) measurable_snd)
              (measurable_option_snd.comp hget) measurable_const
          have heq_t : (fun p : Wall × ℝ => if (match p.1.steps[n]? with | some m => m.1 | none => 0) < p.2
              then (match p.1.steps[n]? with | some m => m.2 | none => 0) else 0) =
              fun p : Wall × ℝ => match p.1.steps[n]? with | some m => if m.1 < p.2 then m.2 else 0 | none => 0 := by
            funext p; cases p.1.steps[n]? <;> simp
          exact heq_t ▸ hite)
        (tendsto_pi_nhds.2 fun p => (summable_of_ne_finset_zero (s := Finset.range p.1.steps.length)
          fun n hn => by simp [List.getElem?_eq_none (not_lt.1 (Finset.mem_range.not.1 hn))]).hasSum.tendsto_sum_nat)
    have heq : (fun p : Wall × ℝ => p.1.prior p.2) = fun p => p.1.bottom +
        ∑' n : ℕ, match p.1.steps[n]? with | some m => if m.1 < p.2 then m.2 else 0 | none => 0 := by
      funext ⟨u, x⟩; unfold Wall.prior; congr 1
      rw [tsum_eq_sum (s := Finset.range u.steps.length) fun n hn => by
        simp [List.getElem?_eq_none (not_lt.1 (Finset.mem_range.not.1 hn))]]
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => by
        simp only [List.getElem?_eq_getElem i.2, Wall.pos, Wall.diff, List.get_eq_getElem]
        by_cases h : u.steps[i.1].1 < x <;> simp [h]
    rw [heq]; exact (hbot.comp measurable_fst).add hts
  have hfn : Measurable fn := hlen.prodMk (measurable_pi_iff.2 fun i => by
    have hp : Measurable fun u : Wall => u.steps.getD i (0, 0) :=
      (N42_1ListCode.measurable_getD ((0 : ℝ), (0 : ℝ)) i).comp hsteps
    have hx : Measurable fun u : Wall => (u.steps.getD i (0, 0)).1 := measurable_fst.comp hp
    exact hx.prodMk ((hf.comp (measurable_wall_val_joint.comp (measurable_id.prodMk hx))).sub
      (hf.comp (hprior.comp (measurable_id.prodMk hx)))))
  have heq : (fun u : Wall => (u.change f).steps) = N42_1ListCode.decode ∘ fn := by
    funext u
    refine List.ext_getElem (by simp [Wall.change, N42_1ListCode.decode, fn]) fun i hi1 hi2 => ?_
    have hi : i < u.steps.length := by simpa [Wall.change] using hi1
    simp [Wall.change, N42_1ListCode.decode, fn, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, Wall.pos, List.get_eq_getElem]
  exact hb'.prodMk (heq ▸ N42_1ListCode.measurable_decode.comp hfn)

/-- `Wall.flip : Wall → Wall` is measurable. -/
theorem measurable_wall_flip : Measurable Wall.flip := by
  have hbot : Measurable (fun u : Wall => u.bottom) := measurable_fst.comp (comap_measurable (fun w : Wall => (w.bottom, w.steps)))
  have hsteps : Measurable (fun u : Wall => u.steps) := measurable_snd.comp (comap_measurable (fun w : Wall => (w.bottom, w.steps)))
  have hlen : Measurable (fun u : Wall => u.steps.length) := N42_1ListCode.measurable_length.comp hsteps
  have hrev : Measurable Wall.reverse := by
    refine measurable_comap_iff.2 ?_
    have htop : Measurable Wall.top := by
      have hts : Measurable fun u : Wall => ∑' n : ℕ, match u.steps[n]? with | some m => m.2 | none => 0 :=
        measurable_of_tendsto_metrizable
          (f := fun N u => ∑ n ∈ Finset.range N, match u.steps[n]? with | some m => m.2 | none => 0)
          (fun N => Finset.measurable_sum _ fun n _ =>
            measurable_option_snd.comp ((N42_1ListCode.measurable_get n).comp hsteps))
          (tendsto_pi_nhds.2 fun u => (summable_of_ne_finset_zero (s := Finset.range u.steps.length)
            fun n hn => by simp [List.getElem?_eq_none (not_lt.1 (Finset.mem_range.not.1 hn))]).hasSum.tendsto_sum_nat)
      have heq : Wall.top = fun u => u.bottom + ∑' n : ℕ, match u.steps[n]? with | some m => m.2 | none => 0 := by
        funext u; unfold Wall.top; congr 1
        rw [tsum_eq_sum (s := Finset.range u.steps.length) fun n hn => by
          simp [List.getElem?_eq_none (not_lt.1 (Finset.mem_range.not.1 hn))]]
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => by simp [Wall.diff, List.get_eq_getElem]
      rw [heq]; exact hbot.add hts
    have hst : Measurable fun u : Wall => u.steps.reverse.map fun x => (x.1⁻¹, -x.2) := by
      let fn : Wall → ℕ × (ℕ → ℝ × ℝ) := fun u =>
        (u.steps.length, fun i =>
          let x := u.steps.getD (u.steps.length - 1 - i) (0, 0)
          (x.1⁻¹, -x.2))
      have hfn : Measurable fn := hlen.prodMk (measurable_pi_iff.2 fun i => by
        have hidx : Measurable fun u : Wall => u.steps.getD (u.steps.length - 1 - i) (0, 0) :=
          measurable_of_countable_partition hlen fun N =>
            (N42_1ListCode.measurable_getD ((0 : ℝ), (0 : ℝ)) (N - 1 - i)).comp hsteps
        exact (measurable_fst.comp hidx).inv.prodMk (measurable_snd.comp hidx).neg)
      have heq : (fun u : Wall => u.steps.reverse.map fun x => (x.1⁻¹, -x.2)) = N42_1ListCode.decode ∘ fn := by
        funext u
        refine List.ext_getElem (by simp [N42_1ListCode.decode, fn]) fun i hi1 hi2 => ?_
        have hi : i < u.steps.length := by simpa using hi1
        simp only [Function.comp_apply, N42_1ListCode.decode, fn, List.getElem_map, List.getElem_reverse,
          List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show u.steps.length - 1 - i < u.steps.length by omega)]
        rfl
      rw [heq]; exact N42_1ListCode.measurable_decode.comp hfn
    exact htop.prodMk hst
  exact (measurable_wall_change (fun x => -x) measurable_neg).comp hrev

/-- `passWord k s : Wall → Word` is measurable for every `k : ℝ` and `s : Side`. -/
theorem measurable_passWord (k : ℝ) (s : Side) : Measurable (passWord k s) := by
  have hmarks : Measurable fun u : Wall => u.marks s := by
    have hbot : Measurable (fun u : Wall => u.bottom) := measurable_fst.comp (comap_measurable (fun w : Wall => (w.bottom, w.steps)))
    have hsteps : Measurable (fun u : Wall => u.steps) := measurable_snd.comp (comap_measurable (fun w : Wall => (w.bottom, w.steps)))
    have hlen : Measurable (fun u : Wall => u.steps.length) := N42_1ListCode.measurable_length.comp hsteps
    let fn : Wall → ℕ × (ℕ → ℝ × ℝ) := fun u =>
      (u.steps.length + 1, fun i =>
        match i with
        | 0 => (0, u.bottom)
        | j + 1 => let p := u.steps.getD j (0, 0); (s.sign * p.1, p.2))
    have hfn : Measurable fn := (hlen.add measurable_const).prodMk (measurable_pi_iff.2 fun i => by
      cases i with
      | zero => exact measurable_const.prodMk hbot
      | succ j =>
        have hp := (N42_1ListCode.measurable_getD ((0 : ℝ), (0 : ℝ)) j).comp hsteps
        exact (measurable_const.mul (measurable_fst.comp hp)).prodMk (measurable_snd.comp hp))
    have heq : (fun u : Wall => u.marks s) = N42_1ListCode.decode ∘ fn := by
      funext u
      refine List.ext_getElem (by simp [Wall.marks, N42_1ListCode.decode, fn]) fun i hi1 hi2 => ?_
      cases i with
      | zero => simp [Wall.marks, N42_1ListCode.decode, fn]
      | succ j =>
        have hj : j < u.steps.length := by simpa [Wall.marks] using hi1
        simp [Wall.marks, N42_1ListCode.decode, fn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    rw [heq]; exact N42_1ListCode.measurable_decode.comp hfn
  have hm : Measurable fun u : Wall => (u.change (fun x => -2 + x)).marks s :=
    hmarks.comp (measurable_wall_change (fun x => -2 + x) (measurable_const.add measurable_id))
  unfold passWord; cases s
  · exact measurable_word_mk.comp (hm.prodMk measurable_const)
  · exact measurable_word_mk.comp (measurable_const.prodMk hm)

/-- Joint measurability of `hist ↦ (passWord k s.opp (remOf hist).flip).field k`. -/
theorem aemeasurable_turned_word_field {X : Type} [MeasurableSpace X] {k : ℝ} (hk : ordinary k)
    (s : Side) (remOf : X → Wall) (hrem : Measurable remOf) {μ : Measure X} :
    AEMeasurable (fun x : X => (passWord k s.opp (remOf x).flip).field k) μ :=
  ((measurable_word_field k hk.1).comp ((measurable_passWord k s.opp).comp (measurable_wall_flip.comp hrem))).aemeasurable

/-- Joint `AEMeasurable` of `(c, h) ↦ (incident c s.sign).inPocket k h` on full-ray curves. -/
theorem aemeasurable_incident_inPocket {k : ℝ} (hk : ordinary k) (s : Side)
    (μ : Measure (Curve × HField))
    (hfull : ∀ᵐ p ∂μ, (incident p.1 s.sign).ofChord p.1 ∧
      N9_8.ispec p.1 s.sign (incident p.1 s.sign)) :
    AEMeasurable (fun p : Curve × HField => (incident p.1 s.sign).inPocket k p.2) μ := by
  obtain ⟨E, hEm, hEe⟩ := N7_3Pocket.exists_pocket_field_code k s
  have hs_ray : s.sign ∈ s.ray := by show 0 < s.sign * s.sign; rw [Side.sign_sq]; exact one_pos
  refine ⟨fun p => E (N7_3Pocket.wallChartAt s s.sign p.1, p.2),
    hEm.comp (((N7_3Pocket.measurable_wallChartAt s s.sign).comp measurable_fst).prodMk measurable_snd), ?_⟩
  filter_upwards [hfull] with p ⟨hof, hsp⟩
  have hside : (incident p.1 s.sign).side = s :=
    N6_6.side_eq_of_sign (N6_6.ispec_sign hsp) hs_ray
  have hspec := N7_3Pocket.wallChartAt_spec hs_ray hsp
  exact (hEe _ p.1 _ hof hside hspec p.2).symm

/-- `AEMeasurable` of `c ↦ (incident c s.sign).pocketWord w (-2) .field k B` via `N7_3Pocket.bankWord`! -/
theorem aemeasurable_pocket_gffLaw_apply {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ordered) (s : Side)
    (b : ℝ) (B : Set HField) (hB : MeasurableSet B) :
    Measurable fun c : Curve => (N7_3Pocket.bankWord s w b (N7_3Pocket.wallChartAt s s.sign c)).field k B :=
  (aemeasurable_word_field_apply hk.1 B hB).comp
    ((N7_3Pocket.measurable_bankWord s w b).comp (N7_3Pocket.measurable_wallChartAt s s.sign))

/-- `{w : Wall | w.valid ∧ ∀ i, w.diff i ≠ 0}` is a Borel measurable set of `Wall`. -/
theorem measurableSet_wall_valid_nonzero :
    MeasurableSet {w : Wall | w.valid ∧ ∀ i : w.Idx, w.diff i ≠ 0} := by
  have hsteps : Measurable (fun u : Wall => u.steps) := measurable_snd.comp (comap_measurable (fun w : Wall => (w.bottom, w.steps)))
  have hlen : Measurable (fun u : Wall => u.steps.length) := measurable_marks_length.comp hsteps
  have hget : ∀ i : ℕ, Measurable (fun u : Wall => u.steps[i]?) := fun i =>
    (N42_1ListCode.measurable_get i).comp hsteps
  have hpos_i : ∀ i : ℕ, Measurable (fun u : Wall => match u.steps[i]? with | some p => p.1 | none => 0) :=
    fun i => measurable_option_fst.comp (hget i)
  have hdiff_i : ∀ i : ℕ, Measurable (fun u : Wall => match u.steps[i]? with | some p => p.2 | none => 0) :=
    fun i => measurable_option_snd.comp (hget i)
  have heq : {w : Wall | w.valid ∧ ∀ i : w.Idx, w.diff i ≠ 0} =
      (⋂ i : ℕ, {w : Wall | i < w.steps.length → 0 < match w.steps[i]? with | some p => p.1 | none => 0} ∩
        {w : Wall | i < w.steps.length → (match w.steps[i]? with | some p => p.2 | none => 0) ≠ 0} ∩
        {w : Wall | i + 1 < w.steps.length →
          (match w.steps[i]? with | some p => p.1 | none => 0) <
          (match w.steps[i + 1]? with | some p => p.1 | none => 0)}) := by
    ext w; simp only [mem_setOf_eq, mem_iInter, mem_inter_iff]
    constructor
    · rintro ⟨⟨hm, hp⟩, hnz⟩ i
      refine ⟨⟨fun hi => by simpa [List.getElem?_eq_getElem hi, Wall.pos, List.get_eq_getElem] using hp ⟨i, hi⟩,
        fun hi => by simpa [List.getElem?_eq_getElem hi, Wall.diff, List.get_eq_getElem] using hnz ⟨i, hi⟩⟩,
        fun hi1 => by
          have hi : i < w.steps.length := Nat.lt_of_succ_lt hi1
          simpa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi1, Wall.pos, List.get_eq_getElem] using
            hm (show (⟨i, hi⟩ : w.Idx) < ⟨i + 1, hi1⟩ from Nat.lt_succ_self i)⟩
    · intro hall
      refine ⟨⟨fun i j hij => ?_, fun i => ?_⟩, fun i => ?_⟩
      · -- Strict monotonicity from adjacent strict inequalities!
        have hadj : ∀ (a : ℕ) (ha : a + 1 < w.steps.length),
            w.pos ⟨a, Nat.lt_of_succ_lt ha⟩ < w.pos ⟨a + 1, ha⟩ := fun a ha => by
          have := (hall a).2 ha
          simpa [List.getElem?_eq_getElem (Nat.lt_of_succ_lt ha), List.getElem?_eq_getElem ha,
            Wall.pos, List.get_eq_getElem] using this
        have hstep : ∀ (d : ℕ) (h : i.1 + d + 1 < w.steps.length),
            w.pos i < w.pos ⟨i.1 + d + 1, h⟩ := by
          intro d; induction d with
          | zero => intro h; exact hadj i.1 h
          | succ d ih =>
            intro h
            exact (ih (Nat.lt_of_succ_lt h)).trans (hadj (i.1 + d + 1) h)
        have hd : i.1 + (j.1 - i.1 - 1) + 1 = j.1 := by have : i.1 < j.1 := hij; omega
        have hjlt : j.1 < w.steps.length := j.2
        have hidx_lt : i.1 + (j.1 - i.1 - 1) + 1 < w.steps.length := by omega
        have h := hstep (j.1 - i.1 - 1) hidx_lt
        have hjeq : (⟨i.1 + (j.1 - i.1 - 1) + 1, hidx_lt⟩ : w.Idx) = j := Fin.ext hd
        exact hjeq ▸ h
      · have := (hall i.1).1.1 i.2
        simpa [List.getElem?_eq_getElem i.2, Wall.pos, List.get_eq_getElem] using this
      · have := (hall i.1).1.2 i.2
        simpa [List.getElem?_eq_getElem i.2, Wall.diff, List.get_eq_getElem] using this
  rw [heq]
  refine MeasurableSet.iInter fun i => ?_
  have hlt1 : MeasurableSet {w : Wall | i < w.steps.length} := measurableSet_lt measurable_const hlen
  have hlt2 : MeasurableSet {w : Wall | i + 1 < w.steps.length} := measurableSet_lt measurable_const hlen
  refine (((hlt1.compl.union (measurableSet_lt measurable_const (hpos_i i))).inter
    (hlt1.compl.union (measurableSet_eq_fun (hdiff_i i) measurable_const).compl)).inter
    (hlt2.compl.union (measurableSet_lt (hpos_i i) (hpos_i (i + 1))))).congr (by
      ext w; simp only [mem_inter_iff, mem_union, mem_compl_iff, mem_setOf_eq, imp_iff_not_or, not_le, not_lt]; tauto)

/-- `{w : Word | w.ready}` is a Borel measurable set of `Word`. -/
private theorem measurableSet_word_ordered : MeasurableSet {w : Word | w.ordered} := by
  have hlist : ∀ t : Side, Measurable fun w : Word => w.atSide t := fun t => by
    cases t
    · exact measurable_fst.comp (comap_measurable (fun w : Word => (w.left, w.right)))
    · exact measurable_snd.comp (comap_measurable (fun w : Word => (w.left, w.right)))
  have hlen : ∀ t : Side, Measurable fun w : Word => (w.atSide t).length := fun t =>
    measurable_marks_length.comp (hlist t)
  have hpos : ∀ (t : Side) (i : ℕ), Measurable fun w : Word =>
      match (w.atSide t)[i]? with | some p => p.1 | none => 0 := fun t i =>
    measurable_option_fst.comp ((N42_1ListCode.measurable_get i).comp (hlist t))
  have heq : {w : Word | w.ordered} =
      (⋂ i : ℕ, ⋂ j : ℕ,
        ({w : Word | ¬ (i ≤ j ∧ j < w.left.length)} ∪ {w | (match w.left[j]? with | some p => p.1 | none => 0) ≤ match w.left[i]? with | some p => p.1 | none => 0}) ∩
        ({w : Word | ¬ (i ≤ j ∧ j < w.right.length)} ∪ {w | (match w.right[i]? with | some p => p.1 | none => 0) ≤ match w.right[j]? with | some p => p.1 | none => 0})) ∩
      (⋂ i : ℕ,
        ({w : Word | ¬ (i < w.left.length)} ∪ {w | (match w.left[i]? with | some p => p.1 | none => 0) ≤ 0}) ∩
        ({w : Word | ¬ (i < w.right.length)} ∪ {w | 0 ≤ match w.right[i]? with | some p => p.1 | none => 0})) := by
    ext w; simp only [mem_setOf_eq, mem_inter_iff, mem_iInter, mem_union, Word.ordered]
    constructor
    · rintro ⟨hL, hL0, hR, hR0⟩
      refine ⟨fun i j => ⟨?_, ?_⟩, fun i => ⟨?_, ?_⟩⟩
      · by_cases h : i ≤ j ∧ j < w.left.length
        · have hle_ij : (⟨i, h.1.trans_lt h.2⟩ : Fin w.left.length) ≤ ⟨j, h.2⟩ := Fin.le_def.2 h.1
          exact Or.inr (by simpa [List.getElem?_eq_getElem (h.1.trans_lt h.2), List.getElem?_eq_getElem h.2, Word.xL, List.get_eq_getElem] using hL hle_ij)
        · exact Or.inl h
      · by_cases h : i ≤ j ∧ j < w.right.length
        · have hle_ij : (⟨i, h.1.trans_lt h.2⟩ : Fin w.right.length) ≤ ⟨j, h.2⟩ := Fin.le_def.2 h.1
          exact Or.inr (by simpa [List.getElem?_eq_getElem (h.1.trans_lt h.2), List.getElem?_eq_getElem h.2, Word.xR, List.get_eq_getElem] using hR hle_ij)
        · exact Or.inl h
      · by_cases h : i < w.left.length
        · exact Or.inr (by simpa [List.getElem?_eq_getElem h, Word.xL, List.get_eq_getElem] using hL0 ⟨i, h⟩)
        · exact Or.inl h
      · by_cases h : i < w.right.length
        · exact Or.inr (by simpa [List.getElem?_eq_getElem h, Word.xR, List.get_eq_getElem] using hR0 ⟨i, h⟩)
        · exact Or.inl h
    · rintro ⟨h1, h2⟩
      refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
      · rcases (h1 i.1 j.1).1 with hn | hle
        · exact (hn ⟨Fin.le_def.1 hij, j.2⟩).elim
        · simpa [List.getElem?_eq_getElem i.2, List.getElem?_eq_getElem j.2, Word.xL, List.get_eq_getElem] using hle
      · rcases (h2 i.1).1 with hn | hle
        · exact (hn i.2).elim
        · simpa [List.getElem?_eq_getElem i.2, Word.xL, List.get_eq_getElem] using hle
      · rcases (h1 i.1 j.1).2 with hn | hle
        · exact (hn ⟨Fin.le_def.1 hij, j.2⟩).elim
        · simpa [List.getElem?_eq_getElem i.2, List.getElem?_eq_getElem j.2, Word.xR, List.get_eq_getElem] using hle
      · rcases (h2 i.1).2 with hn | hle
        · exact (hn i.2).elim
        · simpa [List.getElem?_eq_getElem i.2, Word.xR, List.get_eq_getElem] using hle
  rw [heq]
  refine (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_).inter (MeasurableSet.iInter fun i => ?_)
  · exact ((MeasurableSet.const (i ≤ j)).inter (measurableSet_lt measurable_const (hlen .left))).compl.union
      (measurableSet_le (hpos .left j) (hpos .left i)) |>.inter <|
      ((MeasurableSet.const (i ≤ j)).inter (measurableSet_lt measurable_const (hlen .right))).compl.union
      (measurableSet_le (hpos .right i) (hpos .right j))
  · exact (measurableSet_lt measurable_const (hlen .left)).compl.union (measurableSet_le (hpos .left i) measurable_const) |>.inter <|
      (measurableSet_lt measurable_const (hlen .right)).compl.union (measurableSet_le measurable_const (hpos .right i))

theorem measurableSet_word_ready : MeasurableSet {w : Word | w.ready} := by
  have hcumL : Measurable fun w : Word => w.cum Side.left 0 :=
    (N42_1WordReads.measurable_cum Side.left).comp (measurable_const.prodMk measurable_id)
  have hcumR : Measurable fun w : Word => w.cum Side.right 0 :=
    (N42_1WordReads.measurable_cum Side.right).comp (measurable_const.prodMk measurable_id)
  have hsum0 : ∀ (w : Word) (d : Side), (∑ i ∈ Finset.univ.filter (fun i => ((w.atSide d).get i).1 = 0), ((w.atSide d).get i).2) = w.cum d 0 := fun w d => by
    unfold Word.cum; rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by simp [abs_nonpos_iff]
  have heq : {w : Word | w.ready} =
      {w : Word | w.ordered} ∩ ({w : Word | -2 < w.cum Side.left 0} ∩ {w : Word | -2 < w.cum Side.right 0}) := by
    ext w; simp only [mem_setOf_eq, mem_inter_iff, Word.ready, ForceWord.ThresholdCondition, not_or, not_le]
    have hL : (∑ i ∈ Finset.univ.filter (fun i => w.xL i = 0), w.ρL i) = w.cum .left 0 := hsum0 w .left
    have hR : (∑ i ∈ Finset.univ.filter (fun i => w.xR i = 0), w.ρR i) = w.cum .right 0 := hsum0 w .right
    rw [hL, hR]
  rw [heq]
  exact measurableSet_word_ordered.inter
    ((measurableSet_lt measurable_const hcumL).inter (measurableSet_lt measurable_const hcumR))

/-- `{w : Word | w.sites s ∩ s.ray = ∅}` is a Borel measurable set of `Word`. -/
theorem measurableSet_sites_ray_empty (s : Side) :
    MeasurableSet {w : Word | w.sites s ∩ s.ray = ∅} := by
  have hlist : Measurable fun w : Word => w.atSide s := by
    cases s
    · exact measurable_fst.comp (comap_measurable (fun w : Word => (w.left, w.right)))
    · exact measurable_snd.comp (comap_measurable (fun w : Word => (w.left, w.right)))
  have hlen : Measurable fun w : Word => (w.atSide s).length := measurable_marks_length.comp hlist
  have hpos_i : ∀ i : ℕ, Measurable fun w : Word => match (w.atSide s)[i]? with | some p => s.sign * p.1 | none => 0 := fun i => by
    have heq : (fun w : Word => match (w.atSide s)[i]? with | some p => s.sign * p.1 | none => 0) =
        fun w => s.sign * match (w.atSide s)[i]? with | some p => p.1 | none => 0 := by
      funext w; cases (w.atSide s)[i]? <;> simp
    rw [heq]; exact measurable_const.mul (measurable_option_fst.comp ((N42_1ListCode.measurable_get i).comp hlist))
  have heq : {w : Word | w.sites s ∩ s.ray = ∅} =
      ⋂ i : ℕ, {w : Word | ¬ (i < (w.atSide s).length ∧ 0 < match (w.atSide s)[i]? with | some p => s.sign * p.1 | none => 0)} := by
    ext w; simp only [mem_setOf_eq, mem_iInter]
    constructor
    · intro hE i ⟨hi, hpos⟩
      have hp_pos : 0 < s.sign * ((w.atSide s)[i]).1 := by simpa [List.getElem?_eq_getElem hi] using hpos
      have hmem : ((w.atSide s)[i]).1 ∈ w.sites s ∩ s.ray :=
        ⟨⟨((w.atSide s)[i]).2, List.getElem_mem hi⟩, hp_pos⟩
      rw [hE] at hmem; exact hmem.elim
    · intro hall
      ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      rintro ⟨b, hb⟩ hx_ray
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hb
      have hx_eq : ((w.atSide s)[i]).1 = x := congrArg Prod.fst hget
      have hp_pos : 0 < s.sign * ((w.atSide s)[i]).1 := hx_eq ▸ hx_ray
      exact hall i ⟨hi, by simpa [List.getElem?_eq_getElem hi] using hp_pos⟩
  rw [heq]
  exact MeasurableSet.iInter fun i =>
    ((measurableSet_lt measurable_const hlen).inter (measurableSet_lt measurable_const (hpos_i i))).compl

/-- `connectX s w := s.sign * sInf (abs '' (w.sites s ∩ s.ray))` is Borel measurable in `w : Word`. -/
theorem measurable_connectX (s : Side) :
    Measurable fun w : Word => s.sign * sInf (abs '' (w.sites s ∩ s.ray)) := by
  have hlist : Measurable fun w : Word => w.atSide s := by
    cases s
    · exact measurable_fst.comp (comap_measurable (fun w : Word => (w.left, w.right)))
    · exact measurable_snd.comp (comap_measurable (fun w : Word => (w.left, w.right)))
  have hlen : Measurable fun w : Word => (w.atSide s).length := measurable_marks_length.comp hlist
  have hpos_i : ∀ i : ℕ, Measurable fun w : Word => match (w.atSide s)[i]? with | some p => s.sign * p.1 | none => 0 := fun i => by
    have heq : (fun w : Word => match (w.atSide s)[i]? with | some p => s.sign * p.1 | none => 0) =
        fun w => s.sign * match (w.atSide s)[i]? with | some p => p.1 | none => 0 := by
      funext w; cases (w.atSide s)[i]? <;> simp
    rw [heq]; exact measurable_const.mul (measurable_option_fst.comp ((N42_1ListCode.measurable_get i).comp hlist))
  let val (i : ℕ) (w : Word) : ℝ := match (w.atSide s)[i]? with | some p => s.sign * p.1 | none => 0
  let infN : ℕ → Word → ℝ := fun N w =>
    let S := (Finset.range N).filter fun i => i < (w.atSide s).length ∧ 0 < val i w
    if h : S.Nonempty then S.inf' h (fun i => val i w) else 0
  have hinfN_m : ∀ N : ℕ, Measurable (infN N) := fun N => by
    have hfin_pow : ∀ T : Finset ℕ, MeasurableSet {w : Word |
        ((Finset.range N).filter fun i => i < (w.atSide s).length ∧ 0 < val i w) = T} := fun T => by
      have heq : {w : Word | ((Finset.range N).filter fun i => i < (w.atSide s).length ∧ 0 < val i w) = T} =
          (⋂ i ∈ Finset.range N, if i ∈ T
            then {w | i < (w.atSide s).length ∧ 0 < val i w}
            else {w | ¬ (i < (w.atSide s).length ∧ 0 < val i w)}) ∩
          {w | T ⊆ Finset.range N} := by
        ext w; simp only [mem_setOf_eq, mem_inter_iff, mem_iInter]
        constructor
        · intro hT; refine ⟨fun i hi => ?_, by rw [← hT]; exact Finset.filter_subset _ _⟩
          split_ifs with hiT
          · have hmem : i ∈ (Finset.range N).filter fun i => i < (w.atSide s).length ∧ 0 < val i w := hT.symm ▸ hiT
            exact (Finset.mem_filter.1 hmem).2
          · intro h; exact hiT (hT ▸ Finset.mem_filter.2 ⟨hi, h⟩)
        · rintro ⟨hall, hsub⟩
          ext i; simp only [Finset.mem_filter]
          by_cases hi : i ∈ Finset.range N
          · have h1 := hall i hi
            by_cases hiT : i ∈ T
            · simp only [hiT, ↓reduceIte, mem_setOf_eq] at h1; simp [hi, hiT]; exact h1
            · simp only [hiT, ↓reduceIte, mem_setOf_eq] at h1; simp [hi, hiT]; exact fun hlt => not_lt.1 fun hp => h1 ⟨hlt, hp⟩
          · simp [hi]; exact fun hT => hi (hsub hT)
      rw [heq]
      refine (MeasurableSet.biInter (s := (Finset.range N : Set ℕ)) (Finset.countable_toSet _) fun i _ => ?_).inter (MeasurableSet.const _)
      by_cases hiT : i ∈ T <;> simp only [hiT, ↓reduceIte]
      · exact (measurableSet_lt measurable_const hlen).inter (measurableSet_lt measurable_const (hpos_i i))
      · exact ((measurableSet_lt measurable_const hlen).inter (measurableSet_lt measurable_const (hpos_i i))).compl
    have hsum_eq : infN N = fun w => ∑ T ∈ (Finset.range N).powerset,
        if ((Finset.range N).filter fun i => i < (w.atSide s).length ∧ 0 < val i w) = T then
          (if h : T.Nonempty then T.inf' h (fun i => val i w) else 0)
        else 0 := by
      funext w
      rw [Finset.sum_eq_single ((Finset.range N).filter fun i => i < (w.atSide s).length ∧ 0 < val i w)]
      · simp [infN]
      · intro T _ hne; simp [hne.symm]
      · intro hnot; exact (hnot (Finset.mem_powerset.2 (Finset.filter_subset _ _))).elim
    have hmeas_inf' : ∀ {α : Type} (T : Finset α) (hT : T.Nonempty) (f : α → Word → ℝ),
        (∀ a ∈ T, Measurable (f a)) → Measurable fun w : Word => T.inf' hT (fun a => f a w) := by
      intro α T hT f hf
      induction hT using Finset.Nonempty.cons_induction with
      | singleton a => simpa using hf a (Finset.mem_singleton_self a)
      | cons a s' ha hs ih =>
        have heq : (fun w : Word => (Finset.cons a s' ha).inf' (Finset.cons_nonempty ha) (fun b => f b w)) =
            fun w => min (f a w) (s'.inf' hs (fun b => f b w)) := by
          funext w; exact Finset.inf'_cons hs (fun b => f b w)
        rw [heq]
        exact (hf a (Finset.mem_cons_self a s')).min (ih fun b hb => hf b (Finset.mem_cons_of_mem hb))
    rw [hsum_eq]
    refine Finset.measurable_sum _ fun T _ => Measurable.ite (hfin_pow T) ?_ measurable_const
    by_cases hT : T.Nonempty
    · simp only [hT, ↓reduceDIte]
      exact hmeas_inf' T hT (fun i w => val i w) (fun i _ => hpos_i i)
    · simp only [hT, ↓reduceDIte]; exact measurable_const
  have hlim : ∀ w : Word, Tendsto (fun N => infN N w) atTop (𝓝 (sInf (abs '' (w.sites s ∩ s.ray)))) := fun w => by
    refine tendsto_const_nhds.congr' (eventually_ge_atTop (w.atSide s).length |>.mono fun N hN => ?_)
    symm; dsimp only [infN]
    split_ifs with hne
    · have hImg : abs '' (w.sites s ∩ s.ray) =
          ↑(((Finset.range N).filter fun i => i < (w.atSide s).length ∧ 0 < val i w).image fun i => val i w) := by
        ext r; simp only [mem_image, mem_inter_iff, Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨x, ⟨⟨b, hb⟩, hxr⟩, rfl⟩
          obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hb
          have hx_eq : ((w.atSide s)[i]).1 = x := congrArg Prod.fst hget
          have hp_pos : 0 < s.sign * x := hxr
          refine ⟨i, ⟨hi.trans_le hN, hi, by simp [val, List.getElem?_eq_getElem hi, hx_eq, hp_pos]⟩, ?_⟩
          have habs : |x| = s.sign * x := by
            cases s <;> simp only [Side.sign] at hp_pos ⊢
            · rw [abs_of_neg (by linarith)]; ring
            · rw [abs_of_pos (by linarith)]; ring
          simp [val, List.getElem?_eq_getElem hi, hx_eq, habs]
        · rintro ⟨i, ⟨_, hi, hpos⟩, rfl⟩
          have hp_pos : 0 < s.sign * ((w.atSide s)[i]).1 := by simpa [val, List.getElem?_eq_getElem hi] using hpos
          refine ⟨((w.atSide s)[i]).1, ⟨⟨((w.atSide s)[i]).2, List.getElem_mem hi⟩, hp_pos⟩, ?_⟩
          have habs : |((w.atSide s)[i]).1| = s.sign * ((w.atSide s)[i]).1 := by
            cases s <;> simp only [Side.sign] at hp_pos ⊢
            · rw [abs_of_neg (by linarith)]; ring
            · rw [abs_of_pos (by linarith)]; ring
          simp [val, List.getElem?_eq_getElem hi, habs]
      rw [hImg]
      refine le_antisymm ?_ ?_
      · set FS := ((Finset.range N).filter fun i => i < (w.atSide s).length ∧ 0 < val i w).image fun i => val i w
        have hne_s : (FS : Set ℝ).Nonempty := Finset.coe_nonempty.2 (hne.image _)
        refine le_csInf hne_s fun r hr => ?_
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hr)
        exact Finset.inf'_le (f := fun i => val i w) hi
      · obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' hne (fun i => val i w)
        set FS := ((Finset.range N).filter fun i => i < (w.atSide s).length ∧ 0 < val i w).image fun i => val i w
        have hmem_s : val i w ∈ (FS : Set ℝ) := Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi)
        rw [show ((Finset.range N).filter fun i => i < (w.atSide s).length ∧ 0 < val i w).inf' hne (fun i => val i w) = val i w from heq]
        exact csInf_le FS.bddBelow hmem_s
    · have hE : abs '' (w.sites s ∩ s.ray) = ∅ := by
        ext r; simp only [mem_image, mem_inter_iff, mem_empty_iff_false, iff_false, not_exists, not_and]
        rintro x ⟨⟨b, hb⟩, hxr⟩ _
        obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hb
        have hx_eq : ((w.atSide s)[i]).1 = x := congrArg Prod.fst hget
        exact hne ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 (hi.trans_le hN), hi,
          by simp [val, List.getElem?_eq_getElem hi, hx_eq, show 0 < s.sign * x from hxr]⟩⟩
      rw [hE, Real.sInf_empty]
  exact measurable_const.mul (measurable_of_tendsto_metrizable hinfN_m (tendsto_pi_nhds.2 hlim))

/-- Borel version of `(w, x) ↦ w.atNewRoot k x` agreeing on all ordered words (`N7_3Pocket.root_eq`). -/
theorem measurable_atNewRoot (k : ℝ) : Measurable fun p : Word × ℝ => N42_1RootCode.root k p.1 p.2 :=
  N42_1RootCode.measurable_root k

/-- `(s, u) ↦ passWord k s u` is jointly Borel measurable on `Side × Wall`. -/
theorem measurable_passWord_joint (k : ℝ) : Measurable fun p : Side × Wall => passWord k p.1 p.2 := by
  have hL : MeasurableSet {p : Side × Wall | p.1 = Side.left} :=
    (measurableSet_singleton Side.left).preimage measurable_fst
  have heq : (fun p : Side × Wall => passWord k p.1 p.2) = fun p =>
      if p.1 = Side.left then passWord k Side.left p.2 else passWord k Side.right p.2 := by
    funext ⟨s, u⟩; cases s <;> simp
  rw [heq]
  exact Measurable.ite hL ((measurable_passWord k Side.left).comp measurable_snd)
    ((measurable_passWord k Side.right).comp measurable_snd)

/-- `(x, h) ↦ pullAdd hWin (fun z => z + x) (fun _ => 0) h` is jointly Borel measurable! -/
theorem measurable_translate_field :
    Measurable fun p : ℝ × HField => pullAdd hWin (fun z => z + (p.1 : ℂ)) (fun _ => 0) p.2 := by
  -- Real translation `z ↦ z + x` is a continuous conformal family on `QH` with zero additive drift!
  have h1 := N29_2.measurable_pullAdd_chartFamily
    (U := hWin) (V := hWin)
    (f := fun (x : ℝ) (z : ℂ) => z + (x : ℂ))
    (g := fun (_ : ℝ) (_ : ℂ) => (0 : ℝ))
    (fun x => differentiableOn_id.add (differentiableOn_const _))
    (fun x z₁ _ z₂ _ h => add_right_cancel h)
    (fun x z hz => by show 0 < (z + (x : ℂ)).im; simpa using (show (0 : ℝ) < z.im from hz))
    (fun z _ => (continuous_const.add Complex.continuous_ofReal).measurable)
    (fun _ => continuousOn_const)
    (fun _ _ => measurable_const)
  exact h1.comp (measurable_snd.prodMk measurable_fst)

/-- Measurability of `w ↦ w.field k B` for every Borel set `B : Set HField` and `0 < k`. -/
theorem measurable_word_field_apply {k : ℝ} (hk : 0 < k) {B : Set HField} (hB : MeasurableSet B) :
    Measurable fun w : Word => w.field k B :=
  (Measure.measurable_coe hB).comp (measurable_word_field k hk)

/-- `{w : Word | PassWordOK k s w}` is a Borel measurable set of `Word`. -/
theorem measurableSet_passWordOK (k : ℝ) (s : Side) :
    MeasurableSet {w : Word | PassWordOK k s w} := by
  have hlist : ∀ t : Side, Measurable fun w : Word => w.atSide t := fun t => by
    cases t
    · exact measurable_fst.comp (comap_measurable (fun w : Word => (w.left, w.right)))
    · exact measurable_snd.comp (comap_measurable (fun w : Word => (w.left, w.right)))
  have hlen : ∀ t : Side, Measurable fun w : Word => (w.atSide t).length := fun t =>
    measurable_marks_length.comp (hlist t)
  have hpos : ∀ (t : Side) (i : ℕ), Measurable fun w : Word =>
      match (w.atSide t)[i]? with | some p => p.1 | none => 0 := fun t i =>
    measurable_option_fst.comp ((N42_1ListCode.measurable_get i).comp (hlist t))
  -- 1. `{w : Word | w.ordered}` is a countable intersection of coordinate inequalities.
  have hord : MeasurableSet {w : Word | w.ordered} := by
    have heq : {w : Word | w.ordered} =
        (⋂ i : ℕ, ⋂ j : ℕ,
          ({w : Word | ¬ (i ≤ j ∧ j < w.left.length)} ∪ {w | (match w.left[j]? with | some p => p.1 | none => 0) ≤ match w.left[i]? with | some p => p.1 | none => 0}) ∩
          ({w : Word | ¬ (i ≤ j ∧ j < w.right.length)} ∪ {w | (match w.right[i]? with | some p => p.1 | none => 0) ≤ match w.right[j]? with | some p => p.1 | none => 0})) ∩
        (⋂ i : ℕ,
          ({w : Word | ¬ (i < w.left.length)} ∪ {w | (match w.left[i]? with | some p => p.1 | none => 0) ≤ 0}) ∩
          ({w : Word | ¬ (i < w.right.length)} ∪ {w | 0 ≤ match w.right[i]? with | some p => p.1 | none => 0})) := by
      ext w; simp only [mem_setOf_eq, mem_inter_iff, mem_iInter, mem_union, Word.ordered]
      constructor
      · rintro ⟨hL, hL0, hR, hR0⟩
        refine ⟨fun i j => ⟨?_, ?_⟩, fun i => ⟨?_, ?_⟩⟩
        · by_cases h : i ≤ j ∧ j < w.left.length
          · have hle_ij : (⟨i, h.1.trans_lt h.2⟩ : Fin w.left.length) ≤ ⟨j, h.2⟩ := Fin.le_def.2 h.1
            exact Or.inr (by simpa [List.getElem?_eq_getElem (h.1.trans_lt h.2), List.getElem?_eq_getElem h.2, Word.xL, List.get_eq_getElem] using hL hle_ij)
          · exact Or.inl h
        · by_cases h : i ≤ j ∧ j < w.right.length
          · have hle_ij : (⟨i, h.1.trans_lt h.2⟩ : Fin w.right.length) ≤ ⟨j, h.2⟩ := Fin.le_def.2 h.1
            exact Or.inr (by simpa [List.getElem?_eq_getElem (h.1.trans_lt h.2), List.getElem?_eq_getElem h.2, Word.xR, List.get_eq_getElem] using hR hle_ij)
          · exact Or.inl h
        · by_cases h : i < w.left.length
          · exact Or.inr (by simpa [List.getElem?_eq_getElem h, Word.xL, List.get_eq_getElem] using hL0 ⟨i, h⟩)
          · exact Or.inl h
        · by_cases h : i < w.right.length
          · exact Or.inr (by simpa [List.getElem?_eq_getElem h, Word.xR, List.get_eq_getElem] using hR0 ⟨i, h⟩)
          · exact Or.inl h
      · rintro ⟨h1, h2⟩
        refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
        · rcases (h1 i.1 j.1).1 with hn | hle
          · exact (hn ⟨Fin.le_def.1 hij, j.2⟩).elim
          · simpa [List.getElem?_eq_getElem i.2, List.getElem?_eq_getElem j.2, Word.xL, List.get_eq_getElem] using hle
        · rcases (h2 i.1).1 with hn | hle
          · exact (hn i.2).elim
          · simpa [List.getElem?_eq_getElem i.2, Word.xL, List.get_eq_getElem] using hle
        · rcases (h1 i.1 j.1).2 with hn | hle
          · exact (hn ⟨Fin.le_def.1 hij, j.2⟩).elim
          · simpa [List.getElem?_eq_getElem i.2, List.getElem?_eq_getElem j.2, Word.xR, List.get_eq_getElem] using hle
        · rcases (h2 i.1).2 with hn | hle
          · exact (hn i.2).elim
          · simpa [List.getElem?_eq_getElem i.2, Word.xR, List.get_eq_getElem] using hle
    rw [heq]
    refine (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      (((MeasurableSet.const (i ≤ j)).inter (measurableSet_lt measurable_const (hlen Side.left))).compl.union
        (measurableSet_le (hpos Side.left j) (hpos Side.left i))).inter
      (((MeasurableSet.const (i ≤ j)).inter (measurableSet_lt measurable_const (hlen Side.right))).compl.union
        (measurableSet_le (hpos Side.right i) (hpos Side.right j)))).inter
      (MeasurableSet.iInter fun i =>
        ((measurableSet_lt measurable_const (hlen Side.left)).compl.union (measurableSet_le (hpos Side.left i) measurable_const)).inter
        ((measurableSet_lt measurable_const (hlen Side.right)).compl.union (measurableSet_le measurable_const (hpos Side.right i))))
  -- 2. `∀ r ≥ 0, avoid k ≤ w.cum s.opp r` holds iff it holds at `r = 0` and every `|(w.atSide s.opp)[i]?.1|`.
  have hcum_m : Measurable fun p : ℝ × Word => p.2.cum s.opp p.1 := N42_1WordReads.measurable_cum s.opp
  have hbd : MeasurableSet {w : Word | ∀ r : ℝ, 0 ≤ r → avoid k ≤ w.cum s.opp r} := by
    have heq : {w : Word | ∀ r : ℝ, 0 ≤ r → avoid k ≤ w.cum s.opp r} =
        {w | avoid k ≤ w.cum s.opp 0} ∩
        ⋂ i : ℕ, {w | avoid k ≤ w.cum s.opp |(match (w.atSide s.opp)[i]? with | some p => p.1 | none => 0)|} := by
      ext w; simp only [mem_setOf_eq, mem_inter_iff, mem_iInter]
      constructor
      · intro h; exact ⟨h 0 le_rfl, fun i => h _ (abs_nonneg _)⟩
      · rintro ⟨h0, hall⟩ r hr
        let S : Finset (Fin (w.atSide s.opp).length) :=
          Finset.univ.filter fun i => |((w.atSide s.opp)[i.1]).1| ≤ r
        by_cases hS : S.Nonempty
        · obtain ⟨i₀, hi₀S, hi₀max⟩ := S.exists_max_image (fun i : Fin (w.atSide s.opp).length => |((w.atSide s.opp)[i.1]).1|) hS
          have hi₀_le : |((w.atSide s.opp)[i₀.1]).1| ≤ r := (Finset.mem_filter.1 hi₀S).2
          have hcum_eq : w.cum s.opp r = w.cum s.opp |((w.atSide s.opp)[i₀.1]).1| := by
            unfold Word.cum
            refine Finset.sum_congr rfl fun j _ => ?_
            have hiff : |((w.atSide s.opp).get j).1| ≤ r ↔ |((w.atSide s.opp).get j).1| ≤ |((w.atSide s.opp)[i₀.1]).1| :=
              ⟨fun hle => hi₀max j (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [List.get_eq_getElem] using hle⟩),
               fun hle => hle.trans hi₀_le⟩
            rw [List.get_eq_getElem] at hiff ⊢; simp [hiff]
          rw [hcum_eq]
          simpa [List.getElem?_eq_getElem i₀.2] using hall i₀.1
        · have hcum_eq : w.cum s.opp r = w.cum s.opp 0 := by
            unfold Word.cum
            refine Finset.sum_congr rfl fun j _ => ?_
            have hnot_r : ¬ |((w.atSide s.opp).get j).1| ≤ r := fun hle =>
              hS ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [List.get_eq_getElem] using hle⟩⟩
            have hnot_0 : ¬ |((w.atSide s.opp).get j).1| ≤ 0 := fun hle => hnot_r (hle.trans hr)
            rw [List.get_eq_getElem] at hnot_r hnot_0 ⊢; simp [hnot_r, hnot_0]
          rw [hcum_eq]; exact h0
    rw [heq]
    exact (measurableSet_le measurable_const (hcum_m.comp (measurable_const.prodMk measurable_id))).inter
      (MeasurableSet.iInter fun i =>
        measurableSet_le measurable_const (hcum_m.comp ((hpos s.opp i).abs.prodMk measurable_id)))
  exact hord.inter hbd

/-- `sepSiteCount s : Word → ℕ` is Borel measurable. -/
theorem measurable_sepSiteCount (s : Side) : Measurable (sepSiteCount s) := by
  have hlist : Measurable fun w : Word => w.atSide s := by
    cases s
    · exact measurable_fst.comp (comap_measurable (fun w : Word => (w.left, w.right)))
    · exact measurable_snd.comp (comap_measurable (fun w : Word => (w.left, w.right)))
  have hlen : Measurable fun w : Word => (w.atSide s).length := measurable_marks_length.comp hlist
  have hpos : ∀ i : ℕ, Measurable fun w : Word =>
      match (w.atSide s)[i]? with | some p => s.sign * p.1 | none => 0 := fun i => by
    have heq : (fun w : Word => match (w.atSide s)[i]? with | some p => s.sign * p.1 | none => 0) =
        fun w => s.sign * match (w.atSide s)[i]? with | some p => p.1 | none => 0 := by
      funext w; cases (w.atSide s)[i]? <;> simp
    rw [heq]; exact measurable_const.mul (measurable_option_fst.comp ((N42_1ListCode.measurable_get i).comp hlist))
  let val (i : ℕ) (w : Word) : ℝ := match (w.atSide s)[i]? with | some p => s.sign * p.1 | none => 0
  let f : ℕ → Word → ℕ := fun n w => ∑ i ∈ Finset.range n,
    if (0 < val i w) ∧ ∀ j ∈ Finset.range i, val j w ≠ val i w then 1 else 0
  have hf_m : ∀ n : ℕ, Measurable (f n) := fun n => Finset.measurable_sum _ fun i _ =>
    Measurable.ite
      ((measurableSet_lt measurable_const (hpos i)).inter
        (show MeasurableSet {w : Word | ∀ j ∈ Finset.range i, val j w ≠ val i w} from by
          have heq_s : {w : Word | ∀ j ∈ Finset.range i, val j w ≠ val i w} = ⋂ j ∈ (Finset.range i : Set ℕ), {w : Word | val j w ≠ val i w} := by
            ext w; simp
          rw [heq_s]; exact MeasurableSet.biInter (Finset.countable_toSet _) fun j _ => (measurableSet_eq_fun (hpos j) (hpos i)).compl))
      measurable_const measurable_const
  have hEq : ∀ w : Word, sepSiteCount s w = f (w.atSide s).length w := fun w => by
    unfold sepSiteCount
    let S : Finset ℕ := (Finset.range (w.atSide s).length).filter fun i =>
      (0 < val i w) ∧ ∀ j ∈ Finset.range i, val j w ≠ val i w
    have hsum : f (w.atSide s).length w = S.card := by simp only [f, S, Finset.card_filter]
    rw [hsum]
    have hImg : w.sites s ∩ s.ray = ↑(S.image fun i => s.sign * val i w) := by
      ext x; simp only [mem_inter_iff, Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_range, S]
      constructor
      · rintro ⟨⟨b, hb⟩, hxr⟩
        have hex_i : ∃ i, i < (w.atSide s).length ∧ val i w = s.sign * x := by
          obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hb
          exact ⟨i, hi, by simp [val, List.getElem?_eq_getElem hi, congrArg Prod.fst hget]⟩
        let i₀ := Nat.find hex_i
        have hi₀ := Nat.find_spec hex_i
        refine ⟨i₀, ⟨hi₀.1, by rw [hi₀.2]; exact hxr, fun j hj hjeq =>
          Nat.find_min hex_i hj ⟨hj.trans hi₀.1, hjeq.trans hi₀.2⟩⟩, ?_⟩
        rw [hi₀.2, ← mul_assoc, Side.sign_sq, one_mul]
      · rintro ⟨i, ⟨hi, hpos_i, _⟩, rfl⟩
        have hx_eq : s.sign * val i w = ((w.atSide s)[i]).1 := by
          simp [val, List.getElem?_eq_getElem hi, ← mul_assoc, Side.sign_sq]
        refine ⟨⟨((w.atSide s)[i]).2, by rw [hx_eq]; exact List.getElem_mem hi⟩, ?_⟩
        show 0 < s.sign * (s.sign * val i w)
        rwa [← mul_assoc, Side.sign_sq, one_mul]
    rw [hImg, Set.ncard_coe_finset]
    refine Finset.card_image_of_injOn fun i hi j hj hij => ?_
    have hi' := Finset.mem_filter.1 hi
    have hj' := Finset.mem_filter.1 hj
    have heq_pos : val i w = val j w := mul_left_cancel₀ (by cases s <;> norm_num [Side.sign]) hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact (hj'.2.2 i (Finset.mem_range.2 hlt) heq_pos).elim
    · rfl
    · exact (hi'.2.2 j (Finset.mem_range.2 hgt) heq_pos.symm).elim
  refine measurable_to_countable fun w0 => ?_
  set m := sepSiteCount s w0
  have hpre : sepSiteCount s ⁻¹' ({m} : Set ℕ) = ⋃ n : ℕ, {w : Word | (w.atSide s).length = n} ∩ (f n ⁻¹' ({m} : Set ℕ)) := by
    ext w; simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_inter_iff, mem_setOf_eq]
    exact ⟨fun hm => ⟨(w.atSide s).length, rfl, (hEq w).symm.trans hm⟩, fun ⟨n, hn, hm⟩ => (hEq w).trans (hn ▸ hm)⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun n =>
    (measurableSet_eq_fun hlen measurable_const).inter (hf_m n (measurableSet_singleton m))

/-- Any function `g : ℝ → ℝ` locally constant off a finite set `S` admits a bounded harmonic extension on `ℍ`. -/
theorem exists_isBoundedHarmonicExtension_of_locallyConst {g : ℝ → ℝ} {S : Set ℝ}
    (hS : S.Finite) (hconst : ∀ x y : ℝ, x < y → Icc x y ∩ S = ∅ → g x = g y) :
    ∃ u : ℂ → ℝ, InteractingSLE.IsBoundedHarmonicExtension g S u := by
  let F : Finset ℝ := hS.toFinset
  let m : ℕ := F.card
  let e : Fin m ↪o ℝ := F.orderEmbOfFin rfl
  let c₀ : ℝ := g (if h : 0 < m then e ⟨0, h⟩ - 1 else 0)
  let L : Fin m → ℝ := fun i =>
    if h : 0 < i.1 then (e ⟨i.1 - 1, by omega⟩ + e i) / 2 else e i - 1
  let R : Fin m → ℝ := fun i =>
    if h : i.1 + 1 < m then (e i + e ⟨i.1 + 1, h⟩) / 2 else e i + 1
  let a : Fin m → ℝ := fun i => g (R i) - g (L i)
  let E : Fin m → EReal := fun i => (e i : EReal)
  have hS_eq : ∀ x : ℝ, x ∈ S ↔ ∃ i : Fin m, e i = x := fun x => by
    rw [← hS.mem_toFinset]
    constructor
    · intro hx; have := Finset.range_orderEmbOfFin F rfl; exact Set.mem_range.1 (this.symm ▸ hx)
    · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem F rfl i
  have hconst_symm : ∀ x y : ℝ, Icc (min x y) (max x y) ∩ S = ∅ → g x = g y := fun x y h => by
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact hconst x y hlt (by simpa only [min_eq_left hlt.le, max_eq_right hlt.le] using h)
    · rfl
    · exact (hconst y x hgt (by simpa only [min_eq_right hgt.le, max_eq_left hgt.le] using h)).symm
  have hjset : N4_5Y.jset E ⊆ S := by
    intro x ⟨i, hi⟩; exact (hS_eq x).2 ⟨i, EReal.coe_injective hi⟩
  have hval : ∀ x ∉ S, N4_5Y.jstepSum c₀ a E x = g x := fun x hx => by
    -- Let `k` be the number of indices `i : Fin m` with `e i ≤ x` (equivalently `e i < x`).
    have hne_e : ∀ i : Fin m, e i ≠ x := fun i h => hx ((hS_eq x).2 ⟨i, h⟩)
    let K : Finset (Fin m) := Finset.univ.filter fun i => e i ≤ x
    have hK_down : ∀ i j : Fin m, i ≤ j → j ∈ K → i ∈ K := fun i j hij hj =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (e.monotone hij).trans (Finset.mem_filter.1 hj).2⟩
    -- Prove by induction on `k ≤ m` that the partial sum of the first `k` jumps telescopes to `g (sample k)`.
    have htelesc : ∀ k : ℕ, (hk : k ≤ m) →
        c₀ + ∑ i : Fin m, a i * (if i.1 < k then (1 : ℝ) else 0) =
        if h0 : 0 < k then g (R ⟨k - 1, by omega⟩) else c₀ := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hsum_split : (∑ i : Fin m, a i * (if i.1 < k + 1 then (1 : ℝ) else 0)) =
            (∑ i : Fin m, a i * (if i.1 < k then (1 : ℝ) else 0)) + a ⟨k, hk⟩ := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨k, hk⟩ : Fin m)),
            ← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨k, hk⟩ : Fin m))]
          have h1 : a ⟨k, hk⟩ * (if k < k + 1 then (1 : ℝ) else 0) = a ⟨k, hk⟩ := by simp
          have h2 : a ⟨k, hk⟩ * (if k < k then (1 : ℝ) else 0) = 0 := by simp
          rw [h1, h2, add_zero]
          congr 1; refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i.1 ≠ k := fun h => (Finset.mem_erase.1 hi).1 (Fin.ext h)
          have hiff : i.1 < k + 1 ↔ i.1 < k := by omega
          simp [hiff]
        rw [hsum_split, ← add_assoc, ih (Nat.le_of_succ_le hk)]
        simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
        by_cases hk0 : 0 < k
        · simp only [hk0, ↓reduceDIte]
          have hRL : R ⟨k - 1, by omega⟩ = L ⟨k, hk⟩ := by
            simp only [R, L, hk0, ↓reduceDIte, show k - 1 + 1 < m by omega]
            have h1 : (⟨k - 1 + 1, by omega⟩ : Fin m) = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
            simp only [h1]
          simp only [a, hRL]; ring
        · have hk_eq : k = 0 := by omega
          subst hk_eq
          simp only [lt_irrefl, ↓reduceDIte]
          have hc0L : c₀ = g (L ⟨0, hk⟩) := by
            dsimp only [c₀, L]; rw [dif_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hk), dif_neg (lt_irrefl 0)]
          simp only [a, hc0L]; ring
    have hK_iff : ∀ i : Fin m, i ∈ K ↔ i.1 < K.card := fun i => by
      have hcard_le : K.card ≤ m := (Finset.card_le_univ K).trans_eq (Fintype.card_fin m)
      constructor
      · intro hi
        have hsub : (Finset.univ.filter fun j : Fin m => j.1 ≤ i.1) ⊆ K := fun j hj =>
          hK_down j i (Finset.mem_filter.1 hj).2 hi
        have hcard_s : (Finset.univ.filter fun j : Fin m => j.1 ≤ i.1).card = i.1 + 1 := by
          have : (Finset.univ.filter fun j : Fin m => j.1 ≤ i.1) =
              (Finset.range (i.1 + 1)).attach.map ⟨fun t => ⟨t.1, by have := Finset.mem_range.1 t.2; have := i.2; omega⟩,
                fun a b h => Subtype.ext (congrArg Fin.val h)⟩ := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach,
              Function.Embedding.coeFn_mk, true_and, Subtype.exists, Finset.mem_range]
            exact ⟨fun h => ⟨j.1, by have := j.2; omega, rfl⟩, fun ⟨t, ht, hEq⟩ => by have : j.1 = t := congrArg Fin.val hEq.symm; omega⟩
          rw [this, Finset.card_map, Finset.card_attach, Finset.card_range]
        have := Finset.card_le_card hsub; omega
      · intro hi; by_contra hnot
        have hsub : K ⊆ Finset.univ.filter fun j : Fin m => j.1 < i.1 := fun j hj => by
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          by_contra hge; push_neg at hge; exact hnot (hK_down i j hge hj)
        have hcard_s : (Finset.univ.filter fun j : Fin m => j.1 < i.1).card = i.1 := by
          have : (Finset.univ.filter fun j : Fin m => j.1 < i.1) =
              (Finset.range i.1).attach.map ⟨fun t => ⟨t.1, by have := Finset.mem_range.1 t.2; have := i.2; omega⟩,
                fun a b h => Subtype.ext (congrArg Fin.val h)⟩ := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach,
              Function.Embedding.coeFn_mk, true_and, Subtype.exists, Finset.mem_range]
            exact ⟨fun h => ⟨j.1, h, rfl⟩, fun ⟨t, ht, hEq⟩ => by have : j.1 = t := congrArg Fin.val hEq.symm; omega⟩
          rw [this, Finset.card_map, Finset.card_attach, Finset.card_range]
        have := Finset.card_le_card hsub; omega
    have hjstep_eq : N4_5Y.jstepSum c₀ a E x = c₀ + ∑ i : Fin m, a i * (if i.1 < K.card then (1 : ℝ) else 0) := by
      unfold N4_5Y.jstepSum N4_5Y.jstep; congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hiff : E i ≤ (x : EReal) ↔ i.1 < K.card := by
        rw [← hK_iff i]; simp [K, E]
      simp [hiff]
    rw [hjstep_eq, htelesc K.card ((Finset.card_le_univ K).trans_eq (Fintype.card_fin m))]
    by_cases hk0 : 0 < K.card
    · simp only [hk0, ↓reduceDIte]
      have hkm : K.card - 1 < m := by have := (Finset.card_le_univ K).trans_eq (Fintype.card_fin m); omega
      let i₁ : Fin m := ⟨K.card - 1, hkm⟩
      have hi₁_lt : e i₁ < x := lt_of_le_of_ne (Finset.mem_filter.1 ((hK_iff i₁).2 (by dsimp only [i₁]; omega))).2 (hne_e i₁)
      have hR_gt : e i₁ < R i₁ := by
        simp only [R]; split_ifs with hnext
        · have := e.strictMono (show i₁ < ⟨i₁.1 + 1, hnext⟩ from Nat.lt_succ_self i₁.1); linarith
        · linarith
      refine hconst_symm (R i₁) x ?_
      ext y; simp only [mem_inter_iff, mem_Icc, mem_empty_iff_false, iff_false, not_and]
      intro hy hyS; obtain ⟨j, rfl⟩ := (hS_eq y).1 hyS
      have hle_j : i₁.1 < j.1 := by
        by_contra hle; push_neg at hle
        have : e j ≤ e i₁ := e.monotone hle
        linarith [lt_min hR_gt hi₁_lt, hy.1]
      have hj_notK : j ∉ K := by rw [hK_iff]; dsimp only [i₁] at hle_j; omega
      have hx_lt_j : x < e j := not_le.1 fun hle => hj_notK (Finset.mem_filter.2 ⟨Finset.mem_univ _, hle⟩)
      have hR_lt_j : R i₁ < e j := by
        simp only [R]; split_ifs with hnext
        · have hle_next : e ⟨i₁.1 + 1, hnext⟩ ≤ e j := e.monotone (show (⟨i₁.1 + 1, hnext⟩ : Fin m) ≤ j by exact hle_j)
          have hlt_i1 : e i₁ < e ⟨i₁.1 + 1, hnext⟩ := e.strictMono (Nat.lt_succ_self i₁.1)
          linarith
        · omega
      linarith [max_lt hR_lt_j hx_lt_j, hy.2]
    · simp only [hk0, ↓reduceDIte]
      have hK_empty : K.card = 0 := by omega
      have hall_gt : ∀ j : Fin m, x < e j := fun j => not_le.1 fun hle => by
        have := (hK_iff j).1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hle⟩); omega
      refine hconst_symm _ x ?_
      ext y; simp only [mem_inter_iff, mem_Icc, mem_empty_iff_false, iff_false, not_and]
      intro hy hyS; obtain ⟨j, rfl⟩ := (hS_eq y).1 hyS
      have hm_pos : 0 < m := Nat.zero_lt_of_lt j.2
      simp only [hm_pos, ↓reduceDIte] at hy
      have h0j : e ⟨0, hm_pos⟩ ≤ e j := e.monotone (Nat.zero_le j.1)
      have : max (e ⟨0, hm_pos⟩ - 1) x < e j := max_lt (by linarith) (hall_gt j)
      linarith [hy.2]
  exact ⟨N4_5Y.jlimSum c₀ a E,
    N4_5W.isBHE_mono (N4_5Y.isBoundedHarmonicExtension_jlimSum c₀ a E) hjset hval⟩

/-- Every chord pocket `p.ofChord c` admits a bounded harmonic extension of `p.pocketHeights w k` off `p.changes w`. -/
theorem exists_pocket_bhe {p : Pocket} {c : Curve} (hp : p.ofChord c) (w : Word) (k : ℝ) :
    ∃ u : ℂ → ℝ, InteractingSLE.IsBoundedHarmonicExtension (p.pocketHeights w k) (p.changes w) u := by
  refine exists_isBoundedHarmonicExtension_of_locallyConst (N4_5J.changes_finite hp w) fun x y hxy hdisj => ?_
  have hnot_mem : ∀ t ∈ Icc x y, t ∉ p.changes w := fun t ht hm =>
    Set.notMem_empty t (hdisj ▸ ⟨ht, hm⟩)
  have h0_not : (0 : ℝ) ∉ Icc x y := fun h0 => hnot_mem 0 h0 (Or.inl rfl)
  have hsame_sign : (y < 0) ∨ (0 < x) := by
    by_contra h; push_neg at h; exact h0_not ⟨h.2, h.1⟩
  have hray_iff : ∀ t ∈ Icc x y, t ∈ p.side.ray ↔ x ∈ p.side.ray := fun t ht => by
    rcases hsame_sign with hyn | hxp
    · cases p.side <;> simp [Side.ray, Side.sign] <;> constructor <;> intro _ <;> linarith [ht.1, ht.2]
    · cases p.side <;> simp [Side.ray, Side.sign] <;> constructor <;> intro _ <;> linarith [ht.1, ht.2]
  by_cases hxr : x ∈ p.side.ray
  · have hyr : y ∈ p.side.ray := (hray_iff y ⟨hxy.le, le_rfl⟩).2 hxr
    simp only [Pocket.pocketHeights, hxr, hyr, ↓reduceIte]
    -- `p.atReal` is continuous on `Icc x y` (since `p.chart (realPt t) ∈ p.base ⊆ p.side.physicalRay`, avoiding `pole`).
    have hcont : ContinuousOn p.atReal (Icc x y) := by
      intro t ht
      have htr : t ∈ p.side.ray := (hray_iff t ht).2 hxr
      have hbase_mem : p.chart (realPt t) ∈ p.side.physicalRay :=
        hp.2.2.2.2.2.1 ⟨realPt t, ⟨t, htr, rfl⟩, rfl⟩
      have hne_pole : p.chart (realPt t) ≠ pole := by
        obtain ⟨r, _, hr⟩ := hbase_mem; rw [← hr]; exact OnePoint.coe_ne_infty _
      have h1 : ContinuousAt (fun z : Sph => (value z).re) (p.chart (realPt t)) :=
        Complex.continuous_re.continuousAt.comp (N4_5.continuousAt_value hne_pole)
      have h2 : ContinuousWithinAt (fun u : ℝ => p.chart (realPt u)) (Icc x y) t :=
        (hp.2.2.2.2.1.1.1.2.comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn
          (fun u _ => N4_5J.realPt_mem_closure u)).continuousWithinAt ht
      exact ContinuousAt.comp_continuousWithinAt (g := fun z : Sph => (value z).re) (f := fun u : ℝ => p.chart (realPt u)) h1 h2
    -- By IVT, `Icc (min (p.atReal x) (p.atReal y)) (max (p.atReal x) (p.atReal y))` avoids `w.marks`!
    have hivt : ∀ z ∈ Icc (min (p.atReal x) (p.atReal y)) (max (p.atReal x) (p.atReal y)), z ∉ w.marks := fun z hz => by
      have hmem_img : z ∈ p.atReal '' Icc x y := by
        rcases le_total (p.atReal x) (p.atReal y) with hle | hle
        · rw [min_eq_left hle, max_eq_right hle] at hz
          exact intermediate_value_Icc hxy.le hcont hz
        · rw [min_eq_right hle, max_eq_left hle] at hz
          exact intermediate_value_Icc' hxy.le hcont hz
      obtain ⟨t, ht, rfl⟩ := hmem_img
      exact fun hm => hnot_mem t ht (Or.inr ⟨(hray_iff t ht).2 hxr, hm⟩)
    unfold Word.heights InteractingSLE.forceBoundaryData
    have h0m : (0 : ℝ) ∉ Icc (min (p.atReal x) (p.atReal y)) (max (p.atReal x) (p.atReal y)) :=
      fun h0 => hivt 0 h0 (Or.inl rfl)
    have hsign_at : (p.atReal x < 0 ∧ p.atReal y < 0) ∨ (0 < p.atReal x ∧ 0 < p.atReal y) := by
      by_contra h
      have hne0x : p.atReal x ≠ 0 := fun h0 => hivt 0 ⟨by rw [← h0]; exact min_le_left _ _, by rw [← h0]; exact le_max_left _ _⟩ (Or.inl rfl)
      have hne0y : p.atReal y ≠ 0 := fun h0 => hivt 0 ⟨by rw [← h0]; exact min_le_right _ _, by rw [← h0]; exact le_max_right _ _⟩ (Or.inl rfl)
      rcases lt_or_gt_of_ne hne0x with hx0 | hx0 <;> rcases lt_or_gt_of_ne hne0y with hy0 | hy0
      · exact h (Or.inl ⟨hx0, hy0⟩)
      · exact h0m ⟨by simp [le_of_lt hx0], by simp [le_of_lt hy0]⟩
      · exact h0m ⟨by simp [le_of_lt hy0], by simp [le_of_lt hx0]⟩
      · exact h (Or.inr ⟨hx0, hy0⟩)
    rcases hsign_at with ⟨hxn, hyn⟩ | ⟨hxp, hyp⟩
    · simp only [hxn, hyn, ↓reduceIte]; congr 3
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> intro hlt <;> by_contra hge <;> push_neg at hge
      · exact hivt (w.xL i) ⟨min_le_of_left_le hlt.le, le_max_of_le_right hge⟩ (Or.inr (Or.inl ⟨i, rfl⟩))
      · exact hivt (w.xL i) ⟨min_le_of_right_le hlt.le, le_max_of_le_left hge⟩ (Or.inr (Or.inl ⟨i, rfl⟩))
    · simp only [not_lt.2 hxp.le, not_lt.2 hyp.le, ↓reduceIte]; congr 3
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> intro hle <;> by_contra hgt <;> push_neg at hgt
      · exact hivt (w.xR j) ⟨min_le_of_right_le hgt.le, le_max_of_le_left hle⟩ (Or.inr (Or.inr ⟨j, rfl⟩))
      · exact hivt (w.xR j) ⟨min_le_of_left_le hgt.le, le_max_of_le_right hle⟩ (Or.inr (Or.inr ⟨j, rfl⟩))
  · have hyr : y ∉ p.side.ray := fun hy => hxr ((hray_iff y ⟨hxy.le, le_rfl⟩).1 hy)
    simp [Pocket.pocketHeights, hxr, hyr]

/-! ### 6. Elementary `Curve` and `alongRay` helper lemmas -/

theorem curve_const_run (z : Sph) (t : ℝ) : (Curve.const z).run t = z := by
  have hraw : Curve.const z = Curve.ofRaw (ContinuousMap.const unitInterval z) :=
    N1_2.ofFun_eq_ofRaw fun _ => rfl
  have htr : (Curve.const z).trace = {z} := by
    rw [hraw, N4_1.trace_ofRaw]; ext w; simp [eq_comm]
  have hrep : ∀ u : unitInterval, (Curve.const z).rep u = z := fun u => by
    have hm : (Curve.const z).rep u ∈ ({z} : Set Sph) := htr ▸ N17_2Chart.rep_mem_trace _ u
    exact mem_singleton_iff.1 hm
  unfold Curve.run
  split_ifs <;> exact hrep _

theorem curve_trace_const (z : Sph) : (Curve.const z).trace = {z} := by
  ext w; simp only [Curve.trace, mem_image, mem_singleton_iff]
  exact ⟨fun ⟨t, _, ht⟩ => (curve_const_run z t).symm.trans ht |>.symm, fun hw => ⟨0, unitInterval.zero_mem, hw ▸ curve_const_run z 0⟩⟩

theorem curve_finish_mem_trace (c : Curve) : c.finish ∈ c.trace :=
  ⟨1, unitInterval.one_mem, rfl⟩

theorem curve_openTrace_subset_trace (c : Curve) : c.openTrace ⊆ c.trace :=
  fun _ ⟨t, ht, h⟩ => ⟨t, ⟨ht.1.le, ht.2.le⟩, h⟩

theorem curve_finish_join {a b : Curve} (h : a.finish = b.start) : (a.join b).finish = b.finish := by
  rw [← N1_1J.joinC_eq_join h]; unfold N1_1J.joinC
  rw [N4_3Rep.finish_ofRaw]
  have hrep : a.rep 1 = b.rep 0 := by rw [← N1_2.run_eq_rep a 1, ← N1_2.run_eq_rep b 0]; exact h
  simp only [N1_1J.conc, dif_pos hrep, ContinuousMap.coe_mk, N1_1J.concF]
  rw [if_neg (by norm_num : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2)]
  have hp1 : projIcc (0 : ℝ) 1 N1_1J.concF._proof_2 (2 * ((1 : unitInterval) : ℝ) - 1) = 1 := by
    have h1 : (2 : ℝ) * ((1 : unitInterval) : ℝ) - 1 = 1 := by norm_num
    rw [h1, N1_1J.proj_one]
  rw [hp1, ← N1_2.run_eq_rep b 1]; rfl

theorem curve_finiteTrace_join {a b : Curve} (h : a.finish = b.start) :
    (a.join b).finiteTrace = a.finiteTrace ∪ b.finiteTrace := by
  have htr : (a.join b).trace = a.trace ∪ b.trace := by
    rw [N1_1J.join_eq, N5_2.trace_ofFun (N1_1J.continuous_joinF h).continuousOn]
    ext z; constructor
    · rintro ⟨t, ht, rfl⟩
      by_cases hhalf : t ≤ 1 / 2
      · exact Or.inl ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, (if_pos hhalf).symm⟩
      · exact Or.inr ⟨2 * t - 1, ⟨by linarith [lt_of_not_ge hhalf], by linarith [ht.2]⟩, (if_neg hhalf).symm⟩
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · refine ⟨u / 2, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
        change (if u / 2 ≤ 1 / 2 then a.run (2 * (u / 2)) else b.run (2 * (u / 2) - 1)) = _
        rw [if_pos (by linarith [hu.2])]; congr 1; ring
      · refine ⟨(u + 1) / 2, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
        by_cases hu0 : u = 0
        · subst hu0
          change (if (0 + 1 : ℝ) / 2 ≤ 1 / 2 then a.run (2 * ((0 + 1) / 2)) else b.run (2 * ((0 + 1) / 2) - 1)) = b.run 0
          rw [if_pos (by norm_num)]; simpa [Curve.finish, Curve.start] using h
        · have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
          change (if (u + 1) / 2 ≤ 1 / 2 then a.run (2 * ((u + 1) / 2)) else b.run (2 * ((u + 1) / 2) - 1)) = b.run u
          rw [if_neg (by linarith)]; congr 1; ring
  unfold Curve.finiteTrace; rw [htr, preimage_union]

theorem curve_start_map {c : Curve} {f : Sph → Sph} {K : Set Sph} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hc : c.trace ⊆ K) : (c.map f).start = f c.start := by
  rw [N17_2Chart.map_eq hK hc hf, N4_3Rep.start_ofRaw]
  change f (c.rep 0) = f (c.run ((0 : unitInterval) : ℝ))
  rw [N1_2.run_eq_rep c 0]

theorem curve_finish_map {c : Curve} {f : Sph → Sph} {K : Set Sph} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hc : c.trace ⊆ K) : (c.map f).finish = f c.finish := by
  rw [N17_2Chart.map_eq hK hc hf, N4_3Rep.finish_ofRaw]
  change f (c.rep 1) = f (c.run ((1 : unitInterval) : ℝ))
  rw [N1_2.run_eq_rep c 1]

theorem curve_trace_map {c : Curve} {f : Sph → Sph} {K : Set Sph} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hc : c.trace ⊆ K) : (c.map f).trace = f '' c.trace := by
  rw [N17_2Chart.map_eq hK hc hf, N4_1.trace_ofRaw]
  ext z; constructor
  · rintro ⟨u, rfl⟩; exact ⟨c.rep u, N17_2Chart.rep_mem_trace c u, rfl⟩
  · rintro ⟨w, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨⟨t, ht⟩, ?_⟩
    change f (c.rep ⟨t, ht⟩) = f (c.run t)
    rw [N1_2.run_eq_rep c ⟨t, ht⟩]

theorem curve_map_congr_trace {c : Curve} {f g : Sph → Sph}
    (heq : ∀ z ∈ c.trace, f z = g z) : c.map f = c.map g := by
  unfold Curve.map
  exact N17_2Chart.ofFun_congr fun u => heq _ ⟨u, u.2, rfl⟩

theorem curve_map_id (c : Curve) : c.map id = c := by
  unfold Curve.map; exact N1_2.ofFun_run (N4_3Rep.hasRep c)

theorem curve_map_const (z : Sph) (f : Sph → Sph) : (Curve.const z).map f = Curve.const (f z) := by
  unfold Curve.map Curve.const
  refine N17_2Chart.ofFun_congr fun u => ?_
  change f ((Curve.ofFun fun _ => z).run u) = f z
  change f ((Curve.const z).run u) = f z
  rw [curve_const_run]

theorem curve_map_map {c : Curve} {g f : Sph → Sph} {K L : Set Sph}
    (hK : IsCompact K) (hL : IsCompact L) (hg : ContinuousOn g L) (hf : ContinuousOn f K)
    (hfg : MapsTo f K L) (hc : c.trace ⊆ K) : (c.map f).map g = c.map (g ∘ f) :=
  N17_2Chart.map_map hK hL hc hf hfg hg

theorem curve_simple_map {c : Curve} (hs : c.Simple) {f : Sph → Sph} {K : Set Sph}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hc : c.trace ⊆ K) (hinj : InjOn f K) :
    (c.map f).Simple := by
  rw [N17_2Chart.map_eq hK hc hf]
  refine N4_5B.simple_ofRaw fun u v huv => ?_
  have h1 : c.rep u = c.rep v :=
    hinj (hc (N17_2Chart.rep_mem_trace c u)) (hc (N17_2Chart.rep_mem_trace c v)) huv
  rw [← N1_2.run_eq_rep c u, ← N1_2.run_eq_rep c v] at h1
  exact Subtype.ext (hs u.2 v.2 h1)

theorem curve_trace_rev (c : Curve) : c.rev.trace = c.trace := by
  have hrep := N17_2Chart.ofRaw_rep c
  rw [← hrep, N17_2Rev.rev_ofRaw, N4_1.trace_ofRaw, N4_1.trace_ofRaw]
  ext z; constructor
  · rintro ⟨u, rfl⟩; exact ⟨unitInterval.symm u, rfl⟩
  · rintro ⟨u, rfl⟩; exact ⟨unitInterval.symm u, by simp [N17_2Rev.revRaw]⟩

theorem continuousOn_alongRayFun (s : Side) :
    ContinuousOn (fun t : ℝ => if t < 1 then realPt (s.sign * t / (1 - t)) else pole) unitInterval := by
  intro t ht
  by_cases ht1 : t < 1
  · have h1 : ContinuousAt (fun r : ℝ => realPt (s.sign * r / (1 - r))) t :=
      (N1_1.continuous_pt.comp Complex.continuous_ofReal).continuousAt.comp
        ((continuousAt_const.mul continuousAt_id).div (continuousAt_const.sub continuousAt_id) (sub_ne_zero.2 ht1.ne'))
    exact (h1.congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds ht1) fun r hr => by simp [show r < 1 from hr])).continuousWithinAt
  · have ht_eq : t = 1 := le_antisymm ht.2 (not_lt.1 ht1)
    subst ht_eq
    rw [ContinuousWithinAt, if_neg (lt_irrefl 1), Filter.tendsto_def]
    intro U hU
    change U ∈ 𝓝 OnePoint.infty at hU
    rw [OnePoint.nhds_infty_eq] at hU
    have hU' : OnePoint.some ⁻¹' U ∈ cocompact ℂ := by
      have h1 : OnePoint.some ⁻¹' U ∈ coclosedCompact ℂ := Filter.mem_map.1 hU.1
      rwa [coclosedCompact_eq_cocompact] at h1
    obtain ⟨C_k, hC_comp, hC_sub⟩ := Filter.mem_cocompact.1 hU'
    obtain ⟨R, hR⟩ := hC_comp.isBounded.subset_closedBall (0 : ℂ)
    set R₀ : ℝ := max R 1
    have hR₀ : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    have hball : Metric.ball (1 : ℝ) (1 / (2 * R₀ + 2)) ∈ 𝓝 (1 : ℝ) :=
      Metric.ball_mem_nhds _ (by positivity)
    filter_upwards [nhdsWithin_le_nhds hball] with r hr
    by_cases hr1 : r < 1
    · change (if r < 1 then realPt (s.sign * r / (1 - r)) else pole) ∈ U
      rw [if_pos hr1]
      have h1mr : 1 - r < 1 / (2 * R₀ + 2) := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.2 hr1)] at hr; linarith
      have hr_gt : 1 / 2 < r := by
        have : 1 / (2 * R₀ + 2) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith)
        linarith
      have hnorm : R₀ < ‖((s.sign * r / (1 - r) : ℝ) : ℂ)‖ := by
        have hsabs : |s.sign| = 1 := by cases s <;> norm_num [Side.sign]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, hsabs, one_mul,
            abs_of_pos (by linarith), abs_of_pos (sub_pos.2 hr1)]
        rw [lt_div_iff₀ (sub_pos.2 hr1)]
        have hmul := mul_lt_mul_of_pos_left h1mr hR₀
        have hle : R₀ * (1 / (2 * R₀ + 2)) < 1 / 2 := by
          rw [mul_one_div, div_lt_div_iff₀ (by positivity) two_pos]; linarith
        linarith
      have hnotC : ((s.sign * r / (1 - r) : ℝ) : ℂ) ∉ C_k := fun h => by
        have hle := Metric.mem_closedBall.1 (hR h); rw [dist_zero_right] at hle
        linarith [le_max_left R 1]
      exact hC_sub hnotC
    · change (if r < 1 then realPt (s.sign * r / (1 - r)) else pole) ∈ U
      rw [if_neg hr1]; exact hU.2

def rawAlongRay (s : Side) : RawCurve :=
  ⟨fun u : unitInterval => if (u : ℝ) < 1 then realPt (s.sign * (u : ℝ) / (1 - (u : ℝ))) else pole,
   (continuousOn_iff_continuous_restrict.1 (continuousOn_alongRayFun s))⟩

theorem alongRay_eq_ofRaw (s : Side) : alongRay s = Curve.ofRaw (rawAlongRay s) := by
  unfold alongRay
  exact N1_2.ofFun_eq_ofRaw fun u => rfl

theorem alongRay_trace_subset (s : Side) : (alongRay s).trace ⊆ closure half := by
  rw [alongRay_eq_ofRaw, N4_1.trace_ofRaw]
  rintro _ ⟨u, rfl⟩
  dsimp only [rawAlongRay, ContinuousMap.coe_mk]
  change (if (u : ℝ) < 1 then realPt (s.sign * (u : ℝ) / (1 - (u : ℝ))) else pole) ∈ closure half
  by_cases h : (u : ℝ) < 1
  · rw [if_pos h]; exact N4_5J.realPt_mem_closure _
  · rw [if_neg h]; exact N1_1.pole_mem_closure_half

theorem alongRay_start (s : Side) : (alongRay s).start = pt 0 := by
  rw [alongRay_eq_ofRaw, N4_3Rep.start_ofRaw]
  simp [rawAlongRay, realPt]

theorem alongRay_finish (s : Side) : (alongRay s).finish = pole := by
  rw [alongRay_eq_ofRaw, N4_3Rep.finish_ofRaw]
  simp [rawAlongRay]


end IGBlueprint.Lib.N7_3Base
