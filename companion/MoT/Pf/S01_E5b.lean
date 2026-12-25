import MoT.Pf.S01_E5a
import MoT.Pf.S01_E4

/-!
# 1.E5: the two processes never vanish together

Same ends: reflection (1.E4) turns both processes into absolute values. Opposite ends: a Gaussian variable
independent of everything else smooths the reversed motion, so no density formula is needed.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.Pf.S01_E5

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {w₁ w₂ : ℝ≥0 → Ω → ℝ}

/-- The motion minus its minimum between the end `0` (`e = false`) or `L` (`e = true`) and the present time. -/
noncomputable def Q (L : ℝ≥0) (e : Bool) (x : ℝ≥0 → ℝ) (r : ℝ≥0) : ℝ :=
  x r - sInf (x '' uIcc (cond e L 0) r)

lemma Q_false (L : ℝ≥0) (w : ℝ≥0 → Ω → ℝ) (r : ℝ≥0) (ω : Ω) :
    Q L false (fun t => w t ω) r = MoT.Pf.S01_E4.Rp w r ω := by
  simp only [Q, Bool.cond_false, uIcc_of_le (zero_le (a := r)), MoT.Pf.S01_E4.Rp, MoT.Pf.S01_E4.infTo]

lemma continuous_Rp {x : ℝ≥0 → ℝ} (hx : Continuous x) : Continuous fun r => x r - MoT.Pf.S01_E4.infTo x r := by
  refine hx.sub ?_
  have h : Continuous fun r : ℝ≥0 => sInf ((fun v => x (r * v)) '' Icc (0 : ℝ≥0) 1) :=
    isCompact_Icc.continuous_sInf (f := fun r v : ℝ≥0 => x (r * v)) (hx.comp (continuous_fst.mul continuous_snd))
  have e : (fun r => MoT.Pf.S01_E4.infTo x r) = fun r => sInf ((fun v => x (r * v)) '' Icc (0 : ℝ≥0) 1) := by
    funext r
    have himg : (fun v => r * v) '' Icc (0 : ℝ≥0) 1 = Icc 0 r := by
      ext y
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨zero_le, mul_le_of_le_one_right zero_le hv.2⟩
      · intro hy
        rcases eq_or_ne r 0 with h0 | h0
        · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [le_antisymm (h0 ▸ hy.2) zero_le]⟩
        · exact ⟨y / r, ⟨zero_le, div_le_one_of_le₀ hy.2 zero_le⟩, mul_div_cancel₀ _ h0⟩
    rw [MoT.Pf.S01_E4.infTo, ← himg, image_image]
  change Continuous fun r => MoT.Pf.S01_E4.infTo x r
  rw [e]
  exact h

/-- Reversing the motion on `[0, L]` exchanges the two ends. -/
lemma Q_true_eq {x : ℝ≥0 → ℝ} (hx : Continuous x) {y : ℝ≥0 → ℝ} {L r : ℝ≥0} (hr : r ≤ L)
    (hy : ∀ u ≤ L, y u = x (L - u) - x L) : Q L true x r = Q L false y (L - r) := by
  have himg : y '' Icc 0 (L - r) = (OrderIso.subRight (x L)) '' (x '' Icc r L) := by
    rw [image_image]
    ext v
    constructor
    · rintro ⟨u, hu, rfl⟩
      have huL : u ≤ L := hu.2.trans tsub_le_self
      refine ⟨L - u, ⟨?_, tsub_le_self⟩, (hy u huL).symm⟩
      exact le_tsub_of_add_le_left ((le_tsub_iff_right hr).1 hu.2)
    · rintro ⟨z, hz, rfl⟩
      refine ⟨L - z, ⟨zero_le, tsub_le_tsub_left hz.1 L⟩, ?_⟩
      rw [hy _ tsub_le_self, tsub_tsub_cancel_of_le hz.2]
      rfl
  have hne : (x '' Icc r L).Nonempty := (nonempty_Icc.2 hr).image x
  have hbdd : BddBelow (x '' Icc r L) := (isCompact_Icc.image hx).bddBelow
  have e1 : uIcc L r = Icc r L := by rw [uIcc_comm, uIcc_of_le hr]
  simp only [Q, Bool.cond_true, Bool.cond_false, e1, uIcc_of_le (zero_le (a := L - r))]
  rw [himg, ← (OrderIso.subRight (x L)).map_csInf' hne hbdd, hy _ tsub_le_self, tsub_tsub_cancel_of_le hr]
  simp only [OrderIso.subRight_apply]
  ring

/-- Reflection for countably many times at once. -/
lemma map_Rp_seq {w : ℝ≥0 → Ω → ℝ} (hw : IsPreBrownianReal w P) (hwm : ∀ t, Measurable (w t))
    (hwc : ∀ ω, Continuous (w · ω)) (t : ℕ → ℝ≥0) :
    P.map (fun ω k => MoT.Pf.S01_E4.Rp w (t k) ω) = P.map (fun ω k => |w (t k) ω|) := by
  have : IsProbabilityMeasure P := hw.isGaussianProcess.isProbabilityMeasure
  have hB : IsBrownianReal w P := { toIsPreBrownianReal := hw, cont := ae_of_all _ hwc }
  have h1 : ∀ k, AEMeasurable (fun ω => MoT.Pf.S01_E4.Rp w (t k) ω) P := fun k =>
    (MoT.Pf.S01_E4.measurable_Rp hwc hwm _).aemeasurable
  have h2 : ∀ k, AEMeasurable (fun ω => |w (t k) ω|) P := fun k =>
    (continuous_abs.measurable.comp (hwm _)).aemeasurable
  refine (map_eq_iff_forall_finset_map_restrict_eq (aemeasurable_pi_iff.2 h1)
    (aemeasurable_pi_iff.2 h2)).2 fun J => ?_
  have hI := MoT.Pf.S01_E4.sub_runningMin_law hB (J.image t)
  set ρ : (J.image t → ℝ) → (J → ℝ) := fun v k => v ⟨t k.1, Finset.mem_image_of_mem t k.2⟩ with hρ
  have hρm : Measurable ρ := measurable_pi_iff.2 fun k => measurable_pi_apply _
  have h := (hI.comp hρm).map_eq
  exact h

/-- The values along sequences of times, with the running minimum subtracted, behave as absolute values. -/
lemma prob_hit_Rp (h : BMPair w₁ w₂ P) (t₁ t₂ : ℕ → ℝ≥0) :
    P {ω | Hit (fun k => MoT.Pf.S01_E4.Rp w₁ (t₁ k) ω) (fun k => MoT.Pf.S01_E4.Rp w₂ (t₂ k) ω)} =
      P {ω | Hit (fun k => |w₁ (t₁ k) ω|) (fun k => |w₂ (t₂ k) ω|)} := by
  have := h.prob
  -- as functions of the paths
  set Φ : (ℕ → ℝ≥0) → (ℝ≥0 → ℝ) → ℕ → ℝ := fun t x k => x (t k) - ⨅ n, x (t k * MoT.Pf.S01_E4.u n) with hΦ
  have hΦm : ∀ t, Measurable (Φ t) := fun t => measurable_pi_iff.2 fun k =>
    (measurable_pi_apply _).sub (Measurable.iInf fun n => measurable_pi_apply (t k * MoT.Pf.S01_E4.u n))
  set Ψ : (ℕ → ℝ≥0) → (ℝ≥0 → ℝ) → ℕ → ℝ := fun t x k => |x (t k)| with hΨ
  have hΨm : ∀ t, Measurable (Ψ t) := fun t => measurable_pi_iff.2 fun k =>
    continuous_abs.measurable.comp (measurable_pi_apply (t k))
  have hR : ∀ {w : ℝ≥0 → Ω → ℝ}, (∀ ω, Continuous (w · ω)) → ∀ t,
      (fun ω k => MoT.Pf.S01_E4.Rp w (t k) ω) = fun ω => Φ t (fun s => w s ω) := by
    intro w hw t
    funext ω k
    simp only [hΦ, MoT.Pf.S01_E4.Rp, MoT.Pf.S01_E4.infTo_eq_iInf (hw ω)]
  have law : ∀ (X Y : Ω → ℕ → ℝ), Measurable X → Measurable Y → IndepFun X Y P →
      P {ω | Hit (X ω) (Y ω)} = ((P.map X).prod (P.map Y)) {p | Hit p.1 p.2} := by
    intro X Y hX hY hi
    rw [← (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 hi,
      Measure.map_apply (hX.prodMk hY) (measurableSet_hit measurable_fst measurable_snd)]
    rfl
  have hm₁ : Measurable fun ω k => MoT.Pf.S01_E4.Rp w₁ (t₁ k) ω :=
    measurable_pi_iff.2 fun k => MoT.Pf.S01_E4.measurable_Rp h.cont₁ h.meas₁ _
  have hm₂ : Measurable fun ω k => MoT.Pf.S01_E4.Rp w₂ (t₂ k) ω :=
    measurable_pi_iff.2 fun k => MoT.Pf.S01_E4.measurable_Rp h.cont₂ h.meas₂ _
  have hi : IndepFun (fun ω k => MoT.Pf.S01_E4.Rp w₁ (t₁ k) ω) (fun ω k => MoT.Pf.S01_E4.Rp w₂ (t₂ k) ω) P := by
    rw [hR h.cont₁, hR h.cont₂]
    exact h.indep.comp (hΦm t₁) (hΦm t₂)
  have ha₁ : Measurable fun ω k => |w₁ (t₁ k) ω| := (hΨm t₁).comp h.path₁
  have ha₂ : Measurable fun ω k => |w₂ (t₂ k) ω| := (hΨm t₂).comp h.path₂
  have hj : IndepFun (fun ω k => |w₁ (t₁ k) ω|) (fun ω k => |w₂ (t₂ k) ω|) P :=
    h.indep.comp (hΨm t₁) (hΨm t₂)
  rw [law _ _ hm₁ hm₂ hi, law _ _ ha₁ ha₂ hj, map_Rp_seq h.pre₁ h.meas₁ h.cont₁,
    map_Rp_seq h.pre₂ h.meas₂ h.cont₂]

lemma ae_eval_ne_zero {w : ℝ≥0 → Ω → ℝ} (hw : IsPreBrownianReal w P) (hwm : ∀ t, Measurable (w t)) {t : ℝ≥0}
    (ht : t ≠ 0) : ∀ᵐ ω ∂P, w t ω ≠ 0 := by
  have : NullSingletonClass (gaussianReal 0 t) := nullSingletonClass_gaussianReal ht
  have h : P (w t ⁻¹' {0}) = 0 := by
    rw [← Measure.map_apply (hwm t) (measurableSet_singleton 0), (hw.hasLaw_eval t).map_eq, measure_singleton]
  exact ae_iff.2 (by simpa [preimage] using h)

/-- Two independent motions are not zero together at a positive time. -/
lemma ae_not_both_zero (h : BMPair w₁ w₂ P) {γ δ : ℝ≥0} (hγ : γ ≠ 0) (hγδ : γ ≤ δ) :
    ∀ᵐ ω ∂P, ∀ r ∈ Icc γ δ, ¬ (w₁ r ω = 0 ∧ w₂ r ω = 0) := by
  have := h.prob
  have hsh := h.shift γ
  have hξ : Measurable (w₁ γ) := h.meas₁ γ
  have hη : Measurable (w₂ γ) := h.meas₂ γ
  have hi : IndepFun (fun ω => (w₁ γ ω, w₂ γ ω))
      (fun ω => ((fun t => w₁ (γ + t) ω - w₁ γ ω), (fun t => w₂ (γ + t) ω - w₂ γ ω))) P := by
    have hm : Measurable fun p : (Iic γ → ℝ) × (Iic γ → ℝ) => (p.1 ⟨γ, self_mem_Iic⟩, p.2 ⟨γ, self_mem_Iic⟩) :=
      ((measurable_pi_apply _).comp measurable_fst).prodMk ((measurable_pi_apply _).comp measurable_snd)
    exact ((h.indep_after γ).comp measurable_id hm).symm
  have h0 : ∀ᵐ ω ∂P, ¬ (w₁ γ ω = 0 ∧ w₂ γ ω = 0) :=
    (ae_eval_ne_zero h.pre₁ h.meas₁ hγ).mono fun ω hω hh => hω hh.1
  filter_upwards [hsh.ae_not_hit_random (fun ω => by simp) (fun ω => by simp) hξ hη hi h0 (δ - γ)] with ω hω r hr
  intro hz
  refine hω (r - γ) ⟨zero_le, tsub_le_tsub_right hr.2 γ⟩ ?_
  simp only [add_tsub_cancel_of_le hr.1]
  constructor
  · rw [hz.1]
    ring
  · rw [hz.2]
    ring

/-- The same when the second motion is read backwards from `L`. -/
lemma ae_not_both_zero_reversed (h : BMPair w₁ w₂ P) {γ δ L : ℝ≥0} (hγ : γ ≠ 0) (hγδ : γ ≤ δ) (hδL : δ < L) :
    ∀ᵐ ω ∂P, ∀ r ∈ Icc γ δ, ¬ (w₁ r ω = 0 ∧ w₂ (L - r) ω = 0) := by
  have := h.prob
  obtain ⟨m, hm0, hmL⟩ : ∃ m, m ≠ 0 ∧ L = m + δ :=
    ⟨L - δ, (tsub_pos_of_lt hδL).ne', (tsub_add_cancel_of_le hδL.le).symm⟩
  obtain ⟨H, hH⟩ : ∃ H, δ = γ + H := ⟨δ - γ, (add_tsub_cancel_of_le hγδ).symm⟩
  -- the second motion after `m`, read backwards on `[0, H]`
  set β : ℝ≥0 → Ω → ℝ := fun t ω => w₂ (m + t) ω - w₂ m ω with hβ
  have hβb : IsBrownianReal β P :=
    { toIsPreBrownianReal := h.pre₂.shift m
      cont := ae_of_all _ (h.shift m).cont₂ }
  set V : ℝ≥0 → Ω → ℝ := QuantumZipper.Thm14FromThm13.revBM β H with hV
  have hVb : IsPreBrownianReal V P := (QuantumZipper.Thm14FromThm13.isBrownianReal_revBM hβb H).toIsPreBrownianReal
  have hVm : ∀ t, Measurable (V t) := fun t => ((h.shift m).meas₂ _).sub ((h.shift m).meas₂ _)
  have hVc : ∀ ω, Continuous (V · ω) := fun ω => by
    have hc : Continuous fun t => β t ω := (h.shift m).cont₂ ω
    simp only [hV, QuantumZipper.Thm14FromThm13.revBM]
    exact (hc.comp (continuous_const.sub (continuous_id.min continuous_const))).sub
      (hc.comp (continuous_id.max continuous_const))
  have hV0 : ∀ ω, V 0 ω = 0 := fun ω => by simp [hV, QuantumZipper.Thm14FromThm13.revBM]
  have hVpath : Measurable fun ω t => V t ω := measurable_pi_iff.2 hVm
  -- independence
  set ρ : (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ) := fun x t =>
    (x (m + (H - min t H)) - x m) - (x (m + max t H) - x m) with hρ
  have hρm : Measurable ρ := measurable_pi_iff.2 fun t =>
    ((measurable_pi_apply (m + (H - min t H))).sub (measurable_pi_apply m)).sub
      ((measurable_pi_apply (m + max t H)).sub (measurable_pi_apply m))
  have h1V : IndepFun (fun ω t => w₁ t ω) (fun ω => ((fun t => V t ω), w₂ m ω)) P :=
    h.indep.comp measurable_id (hρm.prodMk (measurable_pi_apply m))
  have hVκ : IndepFun (fun ω t => V t ω) (w₂ m) P := by
    have hr : Measurable fun x : ℝ≥0 → ℝ => fun t => x (H - min t H) - x (max t H) :=
      measurable_pi_iff.2 fun t => (measurable_pi_apply (H - min t H)).sub (measurable_pi_apply (max t H))
    exact (h.pre₂.indepFun_shift m).comp hr (measurable_pi_apply (⟨m, self_mem_Iic⟩ : Iic m))
  have h1Vκ : IndepFun (fun ω => ((fun t => w₁ t ω), (fun t => V t ω))) (w₂ m) P := by
    have := indep_pairs (P := P) (C₁ := fun _ => ()) h.path₁ hVpath measurable_const (h.meas₂ m)
      (indepFun_const_right _ _) hVκ
      (h1V.comp (measurable_id.prodMk (measurable_const (a := ()))) measurable_id)
    exact this.comp measurable_id measurable_snd
  -- the first motion after `γ`
  set U : ℝ≥0 → Ω → ℝ := fun t ω => w₁ (γ + t) ω - w₁ γ ω with hU
  have hUV : BMPair U V P :=
    { pre₁ := h.pre₁.shift γ
      pre₂ := hVb
      meas₁ := (h.shift γ).meas₁
      meas₂ := hVm
      cont₁ := (h.shift γ).cont₁
      cont₂ := hVc
      indep := by
        have hs : Measurable fun x : ℝ≥0 → ℝ => fun t => x (γ + t) - x γ :=
          measurable_pi_iff.2 fun t => (measurable_pi_apply (γ + t)).sub (measurable_pi_apply γ)
        exact h1V.comp hs measurable_fst }
  have hUξ : IndepFun (fun ω => ((fun t => U t ω), (fun t => V t ω))) (fun ω => (w₁ γ ω, ())) P := by
    have hs : Measurable fun x : ℝ≥0 → ℝ => fun t => x (γ + t) - x γ :=
      measurable_pi_iff.2 fun t => (measurable_pi_apply (γ + t)).sub (measurable_pi_apply γ)
    refine indep_pairs (P := P) (C₂ := fun _ => ()) (measurable_pi_iff.2 hUV.meas₁) hVpath (h.meas₁ γ)
      measurable_const ?_ (indepFun_const_right _ _) ?_
    · exact (h.pre₁.indepFun_shift γ).comp measurable_id (measurable_pi_apply (⟨γ, self_mem_Iic⟩ : Iic γ))
    · exact h1V.comp (hs.prodMk (measurable_pi_apply γ))
        (measurable_fst.prodMk (measurable_const (a := ())))
  have : Nonempty (Icc (0 : ℝ≥0) H) := ⟨⟨0, le_rfl, zero_le⟩⟩
  set σ := TopologicalSpace.denseSeq (Icc (0 : ℝ≥0) H) with hσ
  -- no constant `z` is taken
  have hz : ∀ z : ℝ, P {ω | Hit (fun k => w₁ (γ + (σ k).1) ω) (fun k => z + V (σ k).1 ω)} = 0 := by
    intro z
    have hi : IndepFun (fun ω => (w₁ γ ω, z)) (fun ω => ((fun t => U t ω), (fun t => V t ω))) P :=
      (hUξ.comp measurable_id (measurable_fst.prodMk (measurable_const (a := z)))).symm
    have h0 : ∀ᵐ ω ∂P, ¬ (w₁ γ ω = 0 ∧ z = 0) :=
      (ae_eval_ne_zero h.pre₁ h.meas₁ hγ).mono fun ω hω hh => hω hh.1
    have key := hUV.ae_not_hit_random (fun ω => by simp [hU]) hV0 (h.meas₁ γ) measurable_const hi h0 H
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 key)
    have e : (fun k => w₁ (γ + (σ k).1) ω) = fun k => (fun t : Icc (0 : ℝ≥0) H => w₁ (γ + t.1) ω) (σ k) := rfl
    have := (hit_iff (α := Icc (0 : ℝ≥0) H) (F := fun t => w₁ (γ + t.1) ω) (G := fun t => z + V t.1 ω)
      ((h.cont₁ ω).comp (continuous_const.add continuous_subtype_val))
      (continuous_const.add ((hVc ω).comp continuous_subtype_val))
      (TopologicalSpace.denseRange_denseSeq (Icc (0 : ℝ≥0) H))).1 hω
    obtain ⟨s, hs1, hs2⟩ := this
    intro hall
    refine hall s.1 s.2 ⟨?_, hs2⟩
    simp only [hU]
    rw [← hs1]
    ring
  -- so the set of constants taken is Lebesgue null
  set S : Ω → Set ℝ := fun ω => {z | Hit (fun k => w₁ (γ + (σ k).1) ω) (fun k => z + V (σ k).1 ω)} with hS
  have hSm : MeasurableSet {p : Ω × ℝ | p.2 ∈ S p.1} := by
    refine measurableSet_hit (α := Ω × ℝ) (measurable_pi_iff.2 fun k => (h.meas₁ _).comp measurable_fst)
      (measurable_pi_iff.2 fun k => measurable_snd.add ((hVm _).comp measurable_fst))
  have hSnull : ∀ᵐ ω ∂P, volume (S ω) = 0 := by
    have : (P.prod volume) {p : Ω × ℝ | p.2 ∈ S p.1} = 0 := by
      rw [Measure.prod_apply_symm hSm]
      exact lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun z => hz z)
    exact (Measure.measure_prod_null hSm).1 this
  -- now average over the independent Gaussian `w₂ m`
  set A : Set (((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) × ℝ) := {p | Hit (fun k => p.1.1 (γ + (σ k).1))
    (fun k => p.2 - p.1.2 H + p.1.2 (σ k).1)} with hA
  have hAm : MeasurableSet A := by
    refine measurableSet_hit (measurable_pi_iff.2 fun k => ?_) (measurable_pi_iff.2 fun k => ?_)
    · exact (measurable_pi_apply _).comp measurable_fst.fst
    · exact (measurable_snd.sub ((measurable_pi_apply _).comp measurable_fst.snd)).add
        ((measurable_pi_apply _).comp measurable_fst.snd)
  have hXm : Measurable fun ω => ((fun t => w₁ t ω), (fun t => V t ω)) := h.path₁.prodMk hVpath
  have hA0 : P {ω | (((fun t => w₁ t ω), (fun t => V t ω)), w₂ m ω) ∈ A} = 0 := by
    refine measure_eq_zero_of_indep hXm (h.meas₂ m) h1Vκ hAm ?_
    have hmeas : MeasurableSet {x : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) | P (w₂ m ⁻¹' (Prod.mk x ⁻¹' A)) = 0} := by
      have e : (fun x => P (w₂ m ⁻¹' (Prod.mk x ⁻¹' A))) = fun x => (P.map (w₂ m)) (Prod.mk x ⁻¹' A) := by
        funext x
        exact (Measure.map_apply (h.meas₂ m) (measurable_prodMk_left hAm)).symm
      have hm : Measurable fun x => P (w₂ m ⁻¹' (Prod.mk x ⁻¹' A)) := by
        rw [e]
        exact measurable_measure_prodMk_left hAm
      exact hm (measurableSet_singleton 0)
    refine (ae_map_iff hXm.aemeasurable hmeas).2 ?_
    filter_upwards [hSnull] with ω hω
    show P (w₂ m ⁻¹' (Prod.mk ((fun t => w₁ t ω), (fun t => V t ω)) ⁻¹' A)) = 0
    rw [← Measure.map_apply (h.meas₂ m) (measurable_prodMk_left hAm), (h.pre₂.hasLaw_eval m).map_eq]
    refine gaussianReal_absolutelyContinuous 0 hm0 ?_
    have e : Prod.mk ((fun t => w₁ t ω), (fun t => V t ω)) ⁻¹' A = (fun κ => κ - V H ω) ⁻¹' S ω := rfl
    rw [e]
    simp only [sub_eq_add_neg]
    rw [measure_preimage_add_right]
    exact hω
  refine ae_iff.2 (measure_mono_null (fun ω hω => ?_) hA0)
  simp only [mem_ofPred_eq, not_forall, not_not] at hω
  obtain ⟨r, hr, h1, h2⟩ := hω
  have hs : r - γ ≤ H := tsub_le_iff_left.2 (hH ▸ hr.2)
  refine (hit_iff (α := Icc (0 : ℝ≥0) H) (F := fun t => w₁ (γ + t.1) ω) (G := fun t => w₂ m ω - V H ω + V t.1 ω)
    ((h.cont₁ ω).comp (continuous_const.add continuous_subtype_val))
    (continuous_const.add ((hVc ω).comp continuous_subtype_val))
    (TopologicalSpace.denseRange_denseSeq (Icc (0 : ℝ≥0) H))).2 ⟨⟨r - γ, zero_le, hs⟩, ?_, ?_⟩
  · simp only [add_tsub_cancel_of_le hr.1, h1]
  · have e1 : V (r - γ) ω = β (H - (r - γ)) ω - β H ω := by
      simp only [hV, QuantumZipper.Thm14FromThm13.revBM, min_eq_left hs, max_eq_right hs]
    have e2 : V H ω = β 0 ω - β H ω := by
      simp only [hV, QuantumZipper.Thm14FromThm13.revBM, min_self, max_self, tsub_self]
    have e3 : m + (H - (r - γ)) = L - r := by
      symm
      refine tsub_eq_of_eq_add ?_
      rw [hmL, hH]
      have k1 : γ + (r - γ) = r := add_tsub_cancel_of_le hr.1
      have k2 : (r - γ) + (H - (r - γ)) = H := add_tsub_cancel_of_le hs
      calc m + (γ + H) = m + (γ + ((r - γ) + (H - (r - γ)))) := by rw [k2]
        _ = m + (H - (r - γ)) + (γ + (r - γ)) := by ring
        _ = m + (H - (r - γ)) + r := by rw [k1]
    show w₂ m ω - V H ω + V (r - γ) ω = 0
    rw [e1, e2]
    simp only [hβ, e3, add_zero, h2]
    ring

/-- **The Brownian statement.** Strictly inside `[0, L]` the two processes never vanish together. -/
theorem ae_not_both_Q (h : BMPair w₁ w₂ P) {γ δ L : ℝ≥0} (hγ : γ ≠ 0) (hγδ : γ ≤ δ) (hδL : δ < L)
    (e₁ e₂ : Bool) :
    ∀ᵐ ω ∂P, ∀ r ∈ Icc γ δ, ¬ (Q L e₁ (fun t => w₁ t ω) r = 0 ∧ Q L e₂ (fun t => w₂ t ω) r = 0) := by
  -- the two cases with the first end `0`
  have hsame : ∀ {v₁ v₂ : ℝ≥0 → Ω → ℝ}, BMPair v₁ v₂ P → ∀ {a b : ℝ≥0}, a ≠ 0 → a ≤ b →
      ∀ᵐ ω ∂P, ∀ r ∈ Icc a b, ¬ (Q L false (fun t => v₁ t ω) r = 0 ∧ Q L false (fun t => v₂ t ω) r = 0) := by
    intro v₁ v₂ hv a b ha hab
    have : Nonempty (Icc a b) := ⟨⟨a, le_rfl, hab⟩⟩
    set d := TopologicalSpace.denseSeq (Icc a b) with hd
    have dd := TopologicalSpace.denseRange_denseSeq (Icc a b)
    have h0 : P {ω | Hit (fun k => |v₁ (d k).1 ω|) (fun k => |v₂ (d k).1 ω|)} = 0 := by
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 (ae_not_both_zero hv ha hab))
      obtain ⟨x, h1, h2⟩ := (hit_iff (α := Icc a b) (F := fun r => |v₁ r.1 ω|) (G := fun r => |v₂ r.1 ω|)
        ((hv.cont₁ ω).comp continuous_subtype_val).abs ((hv.cont₂ ω).comp continuous_subtype_val).abs dd).1 hω
      exact fun hall => hall x.1 x.2 ⟨abs_eq_zero.1 h1, abs_eq_zero.1 h2⟩
    rw [← prob_hit_Rp hv (fun k => (d k).1) (fun k => (d k).1)] at h0
    refine ae_iff.2 (measure_mono_null (fun ω hω => ?_) h0)
    simp only [mem_ofPred_eq, not_forall, not_not] at hω
    obtain ⟨r, hr, h1, h2⟩ := hω
    rw [Q_false] at h1 h2
    exact (hit_iff (α := Icc a b) (F := fun r => MoT.Pf.S01_E4.Rp v₁ r.1 ω)
      (G := fun r => MoT.Pf.S01_E4.Rp v₂ r.1 ω)
      ((continuous_Rp (hv.cont₁ ω)).comp continuous_subtype_val)
      ((continuous_Rp (hv.cont₂ ω)).comp continuous_subtype_val) dd).2 ⟨⟨r, hr⟩, h1, h2⟩
  have hopp : ∀ {v₁ v₂ : ℝ≥0 → Ω → ℝ}, BMPair v₁ v₂ P →
      ∀ᵐ ω ∂P, ∀ r ∈ Icc γ δ, ¬ (Q L false (fun t => v₁ t ω) r = 0 ∧ Q L false (fun t => v₂ t ω) (L - r) = 0) := by
    intro v₁ v₂ hv
    have : Nonempty (Icc γ δ) := ⟨⟨γ, le_rfl, hγδ⟩⟩
    set d := TopologicalSpace.denseSeq (Icc γ δ) with hd
    have dd := TopologicalSpace.denseRange_denseSeq (Icc γ δ)
    have hsub : Continuous fun r : Icc γ δ => L - r.1 := continuous_const.sub continuous_subtype_val
    have h0 : P {ω | Hit (fun k => |v₁ (d k).1 ω|) (fun k => |v₂ (L - (d k).1) ω|)} = 0 := by
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 (ae_not_both_zero_reversed hv hγ hγδ hδL))
      obtain ⟨x, h1, h2⟩ := (hit_iff (α := Icc γ δ) (F := fun r => |v₁ r.1 ω|) (G := fun r => |v₂ (L - r.1) ω|)
        ((hv.cont₁ ω).comp continuous_subtype_val).abs ((hv.cont₂ ω).comp hsub).abs dd).1 hω
      exact fun hall => hall x.1 x.2 ⟨abs_eq_zero.1 h1, abs_eq_zero.1 h2⟩
    rw [← prob_hit_Rp hv (fun k => (d k).1) (fun k => L - (d k).1)] at h0
    refine ae_iff.2 (measure_mono_null (fun ω hω => ?_) h0)
    simp only [mem_ofPred_eq, not_forall, not_not] at hω
    obtain ⟨r, hr, h1, h2⟩ := hω
    rw [Q_false] at h1 h2
    exact (hit_iff (α := Icc γ δ) (F := fun r => MoT.Pf.S01_E4.Rp v₁ r.1 ω)
      (G := fun r => MoT.Pf.S01_E4.Rp v₂ (L - r.1) ω)
      ((continuous_Rp (hv.cont₁ ω)).comp continuous_subtype_val)
      ((continuous_Rp (hv.cont₂ ω)).comp hsub) dd).2 ⟨⟨r, hr⟩, h1, h2⟩
  -- reversal on `[0, L]`
  have hrev : ∀ {v₁ v₂ : ℝ≥0 → Ω → ℝ}, BMPair v₁ v₂ P →
      BMPair (QuantumZipper.Thm14FromThm13.revBM v₁ L) v₂ P := by
    intro v₁ v₂ hv
    have hB : IsBrownianReal v₁ P := { toIsPreBrownianReal := hv.pre₁, cont := ae_of_all _ hv.cont₁ }
    have hr : Measurable fun x : ℝ≥0 → ℝ => fun t => x (L - min t L) - x (max t L) :=
      measurable_pi_iff.2 fun t => (measurable_pi_apply (L - min t L)).sub (measurable_pi_apply (max t L))
    exact
      { pre₁ := (QuantumZipper.Thm14FromThm13.isBrownianReal_revBM hB L).toIsPreBrownianReal
        pre₂ := hv.pre₂
        meas₁ := fun t => (hv.meas₁ _).sub (hv.meas₁ _)
        meas₂ := hv.meas₂
        cont₁ := fun ω => by
          simp only [QuantumZipper.Thm14FromThm13.revBM]
          exact ((hv.cont₁ ω).comp (continuous_const.sub (continuous_id.min continuous_const))).sub
            ((hv.cont₁ ω).comp (continuous_id.max continuous_const))
        cont₂ := hv.cont₂
        indep := hv.indep.comp hr measurable_id }
  have hQ : ∀ {v₁ v₂ : ℝ≥0 → Ω → ℝ}, BMPair v₁ v₂ P → ∀ ω, ∀ r ≤ L,
      Q L true (fun t => v₁ t ω) r = Q L false (fun t => QuantumZipper.Thm14FromThm13.revBM v₁ L t ω) (L - r) := by
    intro v₁ v₂ hv ω r hr
    refine Q_true_eq (hv.cont₁ ω) hr fun u hu => ?_
    simp only [QuantumZipper.Thm14FromThm13.revBM, min_eq_left hu, max_eq_right hu]
  have hmix : ∀ {v₁ v₂ : ℝ≥0 → Ω → ℝ}, BMPair v₁ v₂ P →
      ∀ᵐ ω ∂P, ∀ r ∈ Icc γ δ, ¬ (Q L false (fun t => v₁ t ω) r = 0 ∧ Q L true (fun t => v₂ t ω) r = 0) := by
    intro v₁ v₂ hv
    have hv' := (hrev hv.symm).symm
    filter_upwards [hopp hv'] with ω hω r hr hh
    exact hω r hr ⟨hh.1, (hQ hv.symm ω r (hr.2.trans hδL.le)).symm.trans hh.2⟩
  cases e₁ <;> cases e₂
  · exact hsame h hγ hγδ
  · exact hmix h
  · filter_upwards [hmix h.symm] with ω hω r hr hh
    exact hω r hr ⟨hh.2, hh.1⟩
  · have hv := (hrev (hrev h).symm).symm
    have hLδ : L - δ ≠ 0 := (tsub_pos_of_lt hδL).ne'
    filter_upwards [hsame hv hLδ (tsub_le_tsub_left hγδ L)] with ω hω r hr hh
    have hrL : r ≤ L := hr.2.trans hδL.le
    exact hω (L - r) ⟨tsub_le_tsub_left hr.2 L, tsub_le_tsub_left hr.1 L⟩
      ⟨(hQ h ω r hrL).symm.trans hh.1, (hQ h.symm ω r hrL).symm.trans hh.2⟩

end MoT.Pf.S01_E5
