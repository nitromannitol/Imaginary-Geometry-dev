import Mathlib.MeasureTheory.Measure.MeasuredSets
import MoT.Pf.S01_E2a
import MoT.Pf.S01_E2c
import MoT.TopDefs

/-!
# Lemma 1.2, node E2: absolute continuity of an excursion away from its ends

The bridge is replaced by three-dimensional Brownian motion (`br_ac`), the motion is restarted at time
`a`, and the norm of the motion from a point `v ≠ 0` is compared with one-dimensional Brownian motion
from `‖v‖` (`walk_bound`).
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal symmDiff

namespace MoT.Pf.S01_E2

lemma pi_absolutelyContinuous {α : Type*} [MeasurableSpace α] :
    ∀ {n : ℕ} (μ ν : Fin n → Measure α) [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)],
      (∀ i, μ i ≪ ν i) → Measure.pi μ ≪ Measure.pi ν
  | 0, μ, ν, _, _, _ => by rw [Measure.pi_of_empty μ, Measure.pi_of_empty ν]
  | n + 1, μ, ν, _, _, h => by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
    have m : Measurable (s.indicator (1 : (Fin (n + 1) → α) → ℝ≥0∞)) := measurable_one.indicator hs
    have mc : Measurable fun p : α × (Fin n → α) => (Fin.cons p.1 p.2 : Fin (n + 1) → α) :=
      measurable_pi_iff.2 fun i => by
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using measurable_fst
        · simp only [Fin.cons_succ]; exact (measurable_pi_apply j).comp measurable_snd
    rw [← lintegral_indicator_one hs, lintegral_pi_cons _ _ m] at h0 ⊢
    have mi : ∀ ρ : Fin n → Measure α, [∀ i, IsFiniteMeasure (ρ i)] →
        Measurable fun a => ∫⁻ w, s.indicator (1 : (Fin (n + 1) → α) → ℝ≥0∞) (Fin.cons a w) ∂Measure.pi ρ :=
      fun ρ _ => Measurable.lintegral_prod_right' (f := fun p : α × (Fin n → α) =>
        s.indicator 1 (Fin.cons p.1 p.2)) (m.comp mc)
    rw [lintegral_eq_zero_iff (mi _)] at h0 ⊢
    filter_upwards [(h 0).ae_le h0] with a ha
    have ma : Measurable fun w : Fin n → α => s.indicator (1 : (Fin (n + 1) → α) → ℝ≥0∞) (Fin.cons a w) :=
      (m.comp mc).comp measurable_prodMk_left
    rw [Pi.zero_apply, lintegral_eq_zero_iff ma] at ha ⊢
    exact (pi_absolutelyContinuous (fun i => μ i.succ) (fun i => ν i.succ) fun i => h i.succ).ae_le ha

lemma psum_apply {κ : Type*} : ∀ (n : ℕ) (w : Fin n → κ → ℝ) (i : Fin n) (k : κ),
    psum n w i k = psum n (fun j => w j k) i
  | 0, _, i, _ => i.elim0
  | n + 1, w, i, k => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [psum]
    · simp only [psum, Fin.cons_succ, Pi.add_apply]
      rw [psum_apply n]
      rfl

lemma psum_last : ∀ (n : ℕ) (w : Fin (n + 1) → ℝ), psum (n + 1) w (Fin.last n) = ∑ i, w i
  | 0, w => by simp [psum]
  | n + 1, w => by
    rw [Fin.sum_univ_succ, ← Fin.succ_last]
    simp only [psum, Fin.cons_succ]
    exact congrArg _ (psum_last n (Fin.tail w))

/-- Domination on the cylinders over finite sets containing one point gives absolute continuity. -/
lemma ac_of_cylinders {J : Type*} [Countable J] (μ ν : Measure (J → ℝ)) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (j0 : J)
    (h : ∀ I : Finset J, j0 ∈ I → ∀ A : Set (I → ℝ), MeasurableSet A → μ (cylinder (α := fun _ : J => ℝ) I A) ≤ ν (cylinder (α := fun _ : J => ℝ) I A)) :
    μ ≪ ν := by
  classical
  refine Measure.AbsolutelyContinuous.mk fun E hE h0 => ?_
  by_contra hne
  have h1 : (μ + ν) (univ \ univ) = 0 := by simp
  obtain ⟨C, hC, hlt⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := μ + ν)
    (C := measurableCylinders fun _ : J => ℝ) isSetRing_measurableCylinders
    ⟨{univ}, countable_singleton _, by
      rw [singleton_subset_iff]; exact univ_mem_measurableCylinders _, by simp⟩
    generateFrom_measurableCylinders.symm hE (pos_iff_ne_zero.2 hne)
  obtain ⟨I, A, hA, rfl⟩ := (mem_measurableCylinders _).1 hC
  have hle : μ (cylinder (α := fun _ : J => ℝ) I A) ≤ ν (cylinder (α := fun _ : J => ℝ) I A) := by
    have hsub : I ⊆ insert j0 I := Finset.subset_insert _ _
    have e : cylinder (α := fun _ : J => ℝ) I A = cylinder (α := fun _ : J => ℝ) (insert j0 I)
        (Finset.restrict₂ (π := fun _ => ℝ) hsub ⁻¹' A) := by
      ext y; rfl
    rw [e]
    exact h _ (Finset.mem_insert_self _ _) _ ((Finset.measurable_restrict₂ hsub) hA)
  refine lt_irrefl (μ E) (lt_of_le_of_lt ?_ hlt)
  set C' := cylinder (α := fun _ : J => ℝ) I A with hC'
  calc μ E ≤ μ C' + μ (C' ∆ E) := by
        refine (measure_mono fun y hy => ?_).trans (measure_union_le _ _)
        by_cases hc : y ∈ C'
        · exact Or.inl hc
        · exact Or.inr (Or.inr ⟨hy, hc⟩)
    _ ≤ ν C' + μ (C' ∆ E) := by gcongr
    _ ≤ (ν E + ν (C' ∆ E)) + μ (C' ∆ E) := by
        gcongr
        refine (measure_mono fun y hy => ?_).trans (measure_union_le _ _)
        by_cases he : y ∈ E
        · exact Or.inl he
        · exact Or.inr (Or.inl ⟨hy, he⟩)
    _ = (μ + ν) (C' ∆ E) := by rw [h0, zero_add, add_comm, Measure.add_apply]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **E0.** For `0 < b < T` the three-dimensional Brownian bridge of duration `T`, at countably many
times in `[0,b]`, has a law which is absolutely continuous with respect to the law of three-dimensional
Brownian motion at these times. -/
theorem bridge_ac {B : Fin 3 → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsPreBrownianReal (B i) P)
    (hi : iIndepFun (fun i ω t => B i t ω) P) {b T : ℝ≥0} (hb : 0 < b) (hbT : b < T) {ι : Type*}
    [Countable ι] (τ : ι → ℝ≥0) (hτ : ∀ j, τ j ≤ b) :
    P.map (fun ω i => br T (B i) τ ω) ≪ P.map (fun ω i j => B i (τ j) ω) := by
  have := (hB 0).isGaussianProcess.isProbabilityMeasure
  have mBr : ∀ i, AEMeasurable (br T (B i) τ) P := fun i => aemeasurable_br (hB i) T τ
  have mBm : ∀ i, AEMeasurable (fun ω j => B i (τ j) ω) P := fun i =>
    .of_eval fun j => (hB i).aemeasurable _
  have iBr : iIndepFun (fun i => br T (B i) τ) P := by
    refine hi.comp (fun _ (p : ℝ≥0 → ℝ) (j : ι) => p (τ j) - τ j / T * p T) fun _ => ?_
    exact measurable_pi_iff.2 fun j => (measurable_pi_apply _).sub ((measurable_pi_apply _).const_mul _)
  have iBm : iIndepFun (fun i ω j => B i (τ j) ω) P := by
    refine hi.comp (fun _ (p : ℝ≥0 → ℝ) (j : ι) => p (τ j)) fun _ => ?_
    exact measurable_pi_iff.2 fun j => measurable_pi_apply _
  rw [(iIndepFun_iff_map_fun_eq_pi_map mBr).1 iBr, (iIndepFun_iff_map_fun_eq_pi_map mBm).1 iBm]
  exact pi_absolutelyContinuous _ _ fun i => br_ac (hB i) hb hbT τ hτ

/-- The norm of three-dimensional Brownian motion from `v ≠ 0`, at countably many times of which one is
the largest, against one-dimensional Brownian motion from `‖v‖`. -/
lemma radial_ac {W : Fin 3 → ℝ≥0 → Ω → ℝ} (hW : ∀ i, IsPreBrownianReal (W i) P)
    (hWi : iIndepFun (fun i ω t => W i t ω) P) {β : ℝ≥0 → Ω → ℝ} (hβ : IsPreBrownianReal β P)
    {J : Type*} [Countable J] (σ : J → ℝ≥0) (jm : J) (hm : ∀ j, σ j ≤ σ jm)
    {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    P.map (fun ω j => nrm fun i => v i + W i (σ j) ω) ≪ P.map (fun ω j => nrm v + β (σ j) ω) := by
  have := hβ.isGaussianProcess.isProbabilityMeasure
  set x := nrm v with hxdef
  have hx : 0 < x := by rw [hxdef, nrm, norm_pos_iff, Ne, WithLp.toLp_eq_zero]; exact hv
  set U : Ω → J → ℝ := fun ω j => nrm fun i => v i + W i (σ j) ω with hU
  set Y : Ω → J → ℝ := fun ω j => x + β (σ j) ω with hY
  have mU : AEMeasurable U P := .of_eval fun j => measurable_nrm.comp_aemeasurable
    (.of_eval fun i => ((hW i).aemeasurable _).const_add _)
  have mY : AEMeasurable Y P := .of_eval fun j => (hβ.aemeasurable _).const_add _
  have mw : Measurable fun y : J → ℝ => ENNReal.ofReal (y jm) :=
    (measurable_pi_apply jm).ennreal_ofReal
  set lam : Measure (J → ℝ) := (ENNReal.ofReal x)⁻¹ •
    (P.map Y).withDensity (fun y => ENNReal.ofReal (y jm)) with hlam
  have hfin : IsFiniteMeasure lam := by
    have hint : Integrable (fun ω => Y ω jm) P :=
      (integrable_const x).add (hβ.integrable_eval _)
    have : IsFiniteMeasure ((P.map Y).withDensity fun y => ENNReal.ofReal (y jm)) := by
      refine isFiniteMeasure_withDensity ?_
      rw [lintegral_map' mw.aemeasurable mY]
      exact ne_top_of_le_ne_top hint.hasFiniteIntegral.ne
        (lintegral_mono fun ω => Real.ofReal_le_enorm _)
    exact Measure.smul_finite _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hx).ne')
  have hac : lam ≪ P.map Y :=
    Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  refine (ac_of_cylinders _ lam jm fun I hI A hA => ?_).trans hac
  classical
  -- list the finite set in increasing order of the times
  obtain ⟨n, hn⟩ : ∃ n, I.card = n + 1 := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero_of_mem hI)
  set e0 : Fin (n + 1) ≃ I := (finCongr hn.symm).trans I.equivFin.symm with he0
  set e : Fin (n + 1) ≃ I := (Tuple.sort fun i => σ (e0 i)).trans e0 with he
  set t : Fin (n + 1) → ℝ≥0 := fun i => σ (e i) with ht
  have htm : Monotone t := Tuple.monotone_sort fun i => σ (e0 i)
  have hlast : t (Fin.last n) = σ jm := by
    refine le_antisymm (hm _) ?_
    have h1 := htm (Fin.le_last (e.symm ⟨jm, hI⟩))
    simpa [ht] using h1
  set f : (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun r => A.indicator 1 (fun k => r (e.symm k)) with hf
  have mf : Measurable f := (measurable_one.indicator hA).comp
    (measurable_pi_iff.2 fun k => measurable_pi_apply _)
  have cyl : ∀ y : J → ℝ, f (fun i => y (e i)) = (cylinder (α := fun _ : J => ℝ) I A).indicator 1 y := by
    intro y
    have h1 : (fun k : I => y (e (e.symm k))) = I.restrict y := by
      funext k; rw [e.apply_symm_apply]; rfl
    simp only [hf, h1]
    rfl
  have key := walk_bound (n + 1) v hv (steps t) f mf
  rw [← law_incr3 hW hWi htm, ← law_incr hβ htm, ← hxdef] at key
  have mI : AEMeasurable (fun ω i j => incr (W j) t ω i) P :=
    .of_eval fun i => .of_eval fun j => (aemeasurable_incr (hW j) t).eval i
  have mI1 := aemeasurable_incr hβ t
  have mL : Measurable fun w : Fin (n + 1) → Fin 3 → ℝ => f fun i => nrm (v + psum (n + 1) w i) :=
    mf.comp (measurable_pi_iff.2 fun i => measurable_nrm.comp
      (((measurable_pi_apply i).comp (measurable_psum (n + 1))).const_add v))
  have mR : Measurable fun z : Fin (n + 1) → ℝ =>
      f (fun i => x + psum (n + 1) z i) * ENNReal.ofReal (x + ∑ i, z i) :=
    (mf.comp (measurable_pi_iff.2 fun i =>
      ((measurable_pi_apply i).comp (measurable_psum (n + 1))).const_add x)).mul
      (Measurable.ennreal_ofReal (by fun_prop))
  rw [lintegral_map' mL.aemeasurable mI, lintegral_map' mR.aemeasurable mI1] at key
  have h0W : ∀ᵐ ω ∂P, ∀ j, W j 0 ω = 0 := ae_all_iff.2 fun j => (hW j).eval_zero_ae_eq_zero
  have mc : MeasurableSet (cylinder (α := fun _ : J => ℝ) I A) := .cylinder I hA
  have L : ∫⁻ ω, f (fun i => nrm (v + psum (n + 1) (fun i j => incr (W j) t ω i) i)) ∂P
      = P.map U (cylinder (α := fun _ : J => ℝ) I A) := by
    rw [← lintegral_indicator_one mc, lintegral_map' (measurable_one.indicator mc).aemeasurable mU]
    refine lintegral_congr_ae ?_
    filter_upwards [h0W] with ω h0
    have e1 : (fun i => nrm (v + psum (n + 1) (fun i j => incr (W j) t ω i) i)) = fun i => U ω (e i) := by
      funext i
      refine congrArg nrm (funext fun j => ?_)
      rw [Pi.add_apply, psum_apply, psum_incr t (h0 j)]
    rw [e1]
    exact cyl (U ω)
  have R : (ENNReal.ofReal x)⁻¹ * ∫⁻ ω, f (fun i => x + psum (n + 1) (incr β t ω) i) *
      ENNReal.ofReal (x + ∑ i, incr β t ω i) ∂P = lam (cylinder (α := fun _ : J => ℝ) I A) := by
    rw [hlam, Measure.smul_apply, smul_eq_mul, withDensity_apply _ mc, ← lintegral_indicator mc,
      lintegral_map' (mw.indicator mc).aemeasurable mY]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hβ.eval_zero_ae_eq_zero] with ω h0
    have h1 : f (fun i => x + psum (n + 1) (incr β t ω) i) = (cylinder (α := fun _ : J => ℝ) I A).indicator 1 (Y ω) := by
      have e1 : (fun i => x + psum (n + 1) (incr β t ω) i) = fun i => Y ω (e i) := by
        funext i
        rw [psum_incr t h0]
      rw [e1]
      exact cyl (Y ω)
    have h2 : x + ∑ i, incr β t ω i = Y ω jm := by
      rw [← psum_last, psum_incr t h0]
      simp only [hlast, hY]
    rw [h1, h2]
    by_cases hc : Y ω ∈ cylinder (α := fun _ : J => ℝ) I A <;> simp [hc]
  rw [L, R] at key
  exact key

/-- An excursion and the norm of the bridge have the same law at countably many times. -/
lemma map_path_eq {T : ℝ} {X : ℝ → Ω → ℝ} {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {B : Fin 3 → ℝ≥0 → Ω' → ℝ}
    (hlaw : ∀ I : Finset (Icc (0 : ℝ) T), IdentDistrib (fun ω (t : I) => X t.1.1 ω)
      (fun ω (t : I) => MoT.Top.bridgeNorm T B t.1.1 ω) P P')
    {J : Type*} [Countable J] (u : J → Icc (0 : ℝ) T) :
    AEMeasurable (fun ω j => X (u j).1 ω) P ∧
      AEMeasurable (fun ω j => MoT.Top.bridgeNorm T B (u j).1 ω) P' ∧
      P.map (fun ω j => X (u j).1 ω) = P'.map (fun ω j => MoT.Top.bridgeNorm T B (u j).1 ω) := by
  classical
  set XJ : Ω → J → ℝ := fun ω j => X (u j).1 ω with hXJ
  set YJ : Ω' → J → ℝ := fun ω j => MoT.Top.bridgeNorm T B (u j).1 ω with hYJ
  have mXJ : AEMeasurable XJ P := .of_eval fun j =>
    (measurable_pi_apply (⟨u j, Finset.mem_singleton_self _⟩ : ({u j} : Finset _))).comp_aemeasurable
      (hlaw {u j}).aemeasurable_fst
  have mYJ : AEMeasurable YJ P' := .of_eval fun j =>
    (measurable_pi_apply (⟨u j, Finset.mem_singleton_self _⟩ : ({u j} : Finset _))).comp_aemeasurable
      (hlaw {u j}).aemeasurable_snd
  have : IsProbabilityMeasure P := by
    constructor
    have h := congrArg (fun μ => μ univ) (hlaw ∅).map_eq
    rw [Measure.map_apply_of_aemeasurable (hlaw ∅).aemeasurable_fst .univ,
      Measure.map_apply_of_aemeasurable (hlaw ∅).aemeasurable_snd .univ, preimage_univ, preimage_univ] at h
    exact h.trans measure_univ
  refine ⟨mXJ, mYJ, IsProjectiveLimit.unique (P := fun I : Finset J => (P.map XJ).map I.restrict)
    (fun I => rfl) fun I => ?_⟩
  set g : (↥(I.image u) → ℝ) → (I → ℝ) :=
    fun r i => r ⟨u i.1, Finset.mem_image_of_mem u i.2⟩ with hg
  have mg : Measurable g := measurable_pi_iff.2 fun i => measurable_pi_apply _
  have h := ((hlaw (I.image u)).comp mg).map_eq
  dsimp only
  rw [AEMeasurable.map_map_of_aemeasurable (Finset.measurable_restrict I).aemeasurable mXJ,
    AEMeasurable.map_map_of_aemeasurable (Finset.measurable_restrict I).aemeasurable mYJ]
  exact h.symm

/-- **E2.** On `[a,b] ⊂ (0,T)` the path of an excursion is absolutely continuous with respect to a
Brownian motion with a random starting point. -/
theorem excursion_ac {T : ℝ} {X : ℝ → Ω → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < T)
    (hX : MoT.Top.IsBrownianExcursion T X P) {E : Set (Icc a b → ℝ)} (hE : MeasurableSet E)
    (hBM : ∀ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (B : ℝ≥0 → Ω' → ℝ),
      IsBrownianReal B P' → ∀ c : ℝ, ∀ᵐ ω ∂P', (fun t : Icc a b => c + B (t.1 - a).toNNReal ω) ∉ E) :
    ∀ᵐ ω ∂P, (fun t : Icc a b => X t.1 ω) ∉ E := by
  obtain ⟨J0, hJ0, E0, hE0, rfl⟩ := exists_countable_restrict hE
  set bb : Icc a b := ⟨b, hab.le, le_rfl⟩ with hbb
  set J : Set (Icc a b) := insert bb J0 with hJ
  have : Countable J := (hJ0.insert bb).to_subtype
  set E' : Set (J → ℝ) := (fun g (j : J0) => g ⟨j.1, mem_insert_of_mem _ j.2⟩) ⁻¹' E0 with hE'
  have mE' : MeasurableSet E' := (measurable_pi_iff.2 fun j => measurable_pi_apply _) hE0
  set jm : J := ⟨bb, mem_insert _ _⟩ with hjm
  obtain ⟨Ω', _, P', B, hB, hi, hlaw⟩ := hX.law
  have := (hB 0).isGaussianProcess.isProbabilityMeasure
  have hpos : ∀ j : J, 0 < (j.1.1 : ℝ) := fun j => ha.trans_le j.1.2.1
  have hT : 0 < T := ha.trans (hab.trans hb)
  set u : J → Icc (0 : ℝ) T := fun j => ⟨j.1.1, (hpos j).le, j.1.2.2.trans hb.le⟩ with hu
  set XJ : Ω → J → ℝ := fun ω j => X j.1.1 ω with hXJ
  set YJ : Ω' → J → ℝ := fun ω j => MoT.Top.bridgeNorm T B j.1.1 ω with hYJ
  obtain ⟨mXJ, mYJ, hlawJ⟩ : AEMeasurable XJ P ∧ AEMeasurable YJ P' ∧ P.map XJ = P'.map YJ :=
    map_path_eq hlaw u
  suffices h : P'.map YJ E' = 0 by
    rw [← hlawJ, Measure.map_apply_of_aemeasurable mXJ mE', measure_eq_zero_iff_ae_notMem] at h
    exact h
  -- from the bridge to Brownian motion
  set T' : ℝ≥0 := T.toNNReal with hT'
  set b' : ℝ≥0 := b.toNNReal with hb'
  set τ : J → ℝ≥0 := fun j => (j.1.1 : ℝ).toNNReal with hτ
  have hτb : ∀ j, τ j ≤ b' := fun j => Real.toNNReal_le_toNNReal j.1.2.2
  have hb'0 : 0 < b' := Real.toNNReal_pos.2 (ha.trans hab)
  have hbT' : b' < T' := (Real.toNNReal_lt_toNNReal_iff hT).2 hb
  set Br : Fin 3 → Ω' → J → ℝ := fun i => br T' (B i) τ with hBr
  set Bm : Fin 3 → Ω' → J → ℝ := fun i ω j => B i (τ j) ω with hBm
  have mBr : ∀ i, AEMeasurable (Br i) P' := fun i => aemeasurable_br (hB i).toIsPreBrownianReal T' τ
  have mBm : ∀ i, AEMeasurable (Bm i) P' := fun i => .of_eval fun j => (hB i).aemeasurable _
  set Φ : (Fin 3 → J → ℝ) → J → ℝ := fun g j => nrm fun i => g i j with hΦ
  have mΦ : Measurable Φ := measurable_pi_iff.2 fun j => measurable_nrm.comp
    (measurable_pi_iff.2 fun i => (measurable_pi_apply j).comp (measurable_pi_apply i))
  have eY : P'.map YJ = (P'.map fun ω i => Br i ω).map Φ := by
    rw [AEMeasurable.map_map_of_aemeasurable mΦ.aemeasurable (.of_eval mBr)]
    congr 1
    funext ω j
    have h1 : ((τ j : ℝ≥0) : ℝ) = j.1.1 := Real.coe_toNNReal _ (hpos j).le
    have h2 : ((T' : ℝ≥0) : ℝ) = T := Real.coe_toNNReal _ hT.le
    change nrm (fun i => B i (j.1.1 : ℝ).toNNReal ω - (j.1.1 : ℝ) / T * B i T.toNNReal ω) = _
    simp only [Function.comp, hΦ, hBr, br, h1, h2]
    rfl
  set WJ : Ω' → J → ℝ := fun ω => Φ fun i => Bm i ω with hWJ
  have eW : P'.map WJ = (P'.map fun ω i => Bm i ω).map Φ := by
    rw [AEMeasurable.map_map_of_aemeasurable mΦ.aemeasurable (.of_eval mBm)]
    rfl
  have ac1 : P'.map YJ ≪ P'.map WJ := by
    rw [eY, eW]
    exact (bridge_ac (fun i => (hB i).toIsPreBrownianReal) hi hb'0 hbT' τ hτb).map mΦ
  refine ac1 ?_
  -- restart at time `a`
  set α : ℝ≥0 := a.toNNReal with hα
  have hα0 : α ≠ 0 := (Real.toNNReal_pos.2 ha).ne'
  set σ : J → ℝ≥0 := fun j => ((j.1.1 : ℝ) - a).toNNReal with hσ
  have hτσ : ∀ j, τ j = α + σ j := fun j => by
    simp only [hτ, hα, hσ]
    rw [← Real.toNNReal_add ha.le (sub_nonneg.2 j.1.2.1), add_sub_cancel]
  set W' : Fin 3 → ℝ≥0 → Ω' → ℝ := fun i s ω => B i (α + s) ω - B i α ω with hW'
  have hW'B : ∀ i, IsPreBrownianReal (W' i) P' := fun i => (hB i).toIsPreBrownianReal.shift α
  have hW'i : iIndepFun (fun i ω s => W' i s ω) P' := by
    refine hi.comp (fun _ (p : ℝ≥0 → ℝ) (s : ℝ≥0) => p (α + s) - p α) fun _ => ?_
    exact measurable_pi_iff.2 fun s => (measurable_pi_apply _).sub (measurable_pi_apply _)
  set V : Fin 3 → Ω' → ℝ := fun i => B i α with hV
  set Z : Fin 3 → Ω' → J → ℝ := fun i ω j => W' i (σ j) ω with hZ
  have mV : ∀ i, AEMeasurable (V i) P' := fun i => (hB i).aemeasurable _
  have mZ : ∀ i, AEMeasurable (Z i) P' := fun i => .of_eval fun j => (hW'B i).aemeasurable _
  have mVZ : ∀ i, AEMeasurable (fun ω => (V i ω, Z i ω)) P' := fun i => (mV i).prodMk (mZ i)
  have hVlaw : ∀ i, P'.map (V i) = gaussianReal 0 α := fun i =>
    ((hB i).toIsPreBrownianReal.hasLaw_eval α).map_eq
  have hind : ∀ i, IndepFun (V i) (Z i) P' := fun i => by
    have h := (hB i).toIsPreBrownianReal.indepFun_shift α
    exact (h.symm).comp (φ := fun p : Set.Iic α → ℝ => p ⟨α, Set.self_mem_Iic⟩)
      (ψ := fun p : ℝ≥0 → ℝ => fun j => p (σ j))
      (measurable_pi_apply (X := fun _ : Set.Iic α => ℝ) ⟨α, Set.self_mem_Iic⟩)
      (measurable_pi_iff.2 fun j => measurable_pi_apply _)
  have iVZ : iIndepFun (fun i ω => (V i ω, Z i ω)) P' := by
    refine hi.comp (fun _ (p : ℝ≥0 → ℝ) => (p α, fun j : J => p (α + σ j) - p α)) fun _ => ?_
    exact (measurable_pi_apply _).prodMk
      (measurable_pi_iff.2 fun j => (measurable_pi_apply _).sub (measurable_pi_apply _))
  have joint : P'.map (fun ω => ((fun i => V i ω), fun i => Z i ω)) =
      (Measure.pi fun _ : Fin 3 => gaussianReal 0 α).prod (Measure.pi fun i => P'.map (Z i)) := by
    have h1 := (iIndepFun_iff_map_fun_eq_pi_map mVZ).1 iVZ
    have h2 : ∀ i, P'.map (fun ω => (V i ω, Z i ω)) = (gaussianReal 0 α).prod (P'.map (Z i)) :=
      fun i => by rw [(indepFun_iff_map_prod_eq_prod_map_map (mV i) (mZ i)).1 (hind i), hVlaw]
    simp only [h2] at h1
    have h3 := (measurePreserving_arrowProdEquivProdArrow ℝ (J → ℝ) (Fin 3)
      (fun _ => gaussianReal 0 α) (fun i => P'.map (Z i))).map_eq
    rw [← h3, ← h1, AEMeasurable.map_map_of_aemeasurable
      (MeasurableEquiv.measurable _).aemeasurable (.of_eval mVZ)]
    rfl
  set Ψ : (Fin 3 → ℝ) × (Fin 3 → J → ℝ) → J → ℝ := fun p j => nrm fun i => p.1 i + p.2 i j with hΨ
  have mΨ : Measurable Ψ := measurable_pi_iff.2 fun j => measurable_nrm.comp
    (measurable_pi_iff.2 fun i => ((measurable_pi_apply i).comp measurable_fst).add
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)))
  have mpair : AEMeasurable (fun ω => ((fun i => V i ω), fun i => Z i ω)) P' :=
    (AEMeasurable.of_eval mV).prodMk (.of_eval mZ)
  have eW2 : P'.map WJ = (P'.map fun ω => ((fun i => V i ω), fun i => Z i ω)).map Ψ := by
    rw [AEMeasurable.map_map_of_aemeasurable mΨ.aemeasurable mpair]
    congr 1
    funext ω j
    refine congrArg nrm (funext fun i => ?_)
    change B i (τ j) ω = B i α ω + (B i (α + σ j) ω - B i α ω)
    rw [hτσ]
    ring
  rw [eW2, joint, Measure.map_apply mΨ mE', Measure.prod_apply (mΨ mE'),
    lintegral_eq_zero_iff (measurable_measure_prodMk_left (mΨ mE'))]
  have hne : ∀ᵐ v ∂Measure.pi (fun _ : Fin 3 => gaussianReal 0 α), v ≠ 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) hα0
    have h1 : (Measure.pi fun _ : Fin 3 => gaussianReal 0 α) {0} = 0 := measure_singleton _
    exact measure_eq_zero_iff_ae_notMem.1 h1
  filter_upwards [hne] with v hv
  change (Measure.pi fun i => P'.map (Z i)) (Prod.mk v ⁻¹' (Ψ ⁻¹' E')) = 0
  have iZ : iIndepFun Z P' := by
    refine hW'i.comp (fun _ (p : ℝ≥0 → ℝ) (j : J) => p (σ j)) fun _ => ?_
    exact measurable_pi_iff.2 fun j => measurable_pi_apply _
  have mΨv : Measurable fun z => Ψ (v, z) := mΨ.comp measurable_prodMk_left
  have eU : (Measure.pi fun i => P'.map (Z i)).map (fun z => Ψ (v, z)) =
      P'.map (fun ω j => nrm fun i => v i + W' i (σ j) ω) := by
    rw [← (iIndepFun_iff_map_fun_eq_pi_map mZ).1 iZ,
      AEMeasurable.map_map_of_aemeasurable mΨv.aemeasurable (.of_eval mZ)]
    rfl
  change (Measure.pi fun i => P'.map (Z i)) ((fun z => Ψ (v, z)) ⁻¹' E') = 0
  rw [← Measure.map_apply mΨv mE', eU]
  have hm : ∀ j : J, σ j ≤ σ jm := fun j =>
    Real.toNNReal_le_toNNReal (sub_le_sub_right j.1.2.2 a)
  refine radial_ac hW'B hW'i (hB 0).toIsPreBrownianReal σ jm hm hv ?_
  have h := hBM Ω' _ P' (B 0) (hB 0) (nrm v)
  have mY : AEMeasurable (fun ω (j : J) => nrm v + B 0 (σ j) ω) P' :=
    .of_eval fun j => ((hB 0).aemeasurable _).const_add _
  rw [Measure.map_apply_of_aemeasurable mY mE', measure_eq_zero_iff_ae_notMem]
  exact h

end MoT.Pf.S01_E2
