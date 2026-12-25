import MoT.S04B1I

/-!
# B1, part J: the first-hit chart after the first hit of `-m` is a Brownian motion with drift from `-m`
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open QuantumZipper.Williams (GoodBM dpath pastFilt hitLevel)

namespace MoT.S04B1

variable {v d m : ℝ}

theorem isPreBrownianReal_comp {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'} {F : Ω' → Ω}
    (hF : MeasurePreserving F Q P) {X : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X P) (hXm : ∀ t, Measurable (X t)) :
    IsPreBrownianReal (fun t ω => X t (F ω)) Q := by
  have h1 : Measurable fun ω t => X t ω := measurable_pi_iff.2 hXm
  refine isPreBrownianReal_of_map_eq (h1.comp hF.measurable).aemeasurable hX hXm ?_
  rw [← hF.map_eq, Measure.map_map h1 hF.measurable]
  rfl

/-- Two independent Brownian motions as in `QuantumZipper.Williams`; the first with drift `-d` hits `-m` on every path. -/
theorem exists_goodBM (h : LastPassage v d m) (hv : 0 < v) (hd : 0 ≤ d) (hm : 0 < m) :
    ∃ b b' : ℝ≥0 → HalfPath × HalfPath → ℝ, GoodBM b (wiener.prod wiener) ∧ GoodBM b' (wiener.prod wiener) ∧
      IndepFun (fun p t => b t p) (fun p t => b' t p) (wiener.prod wiener) ∧ (∀ p, ∃ t, dpath (√v) (-d) b p t = -m) ∧
      ∀ᵐ p ∂wiener.prod wiener, (∀ t, b t p = p.1 t) ∧ ∀ t, b' t p = -p.2 t := by
  classical
  have h0 : ∀ᵐ w ∂wiener, (w : HalfPath) 0 = 0 := isPreBrownianReal_coord.eval_zero_ae_eq_zero
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 (h0.and (ae_exists_zero h)))
  have hG : ∀ w ∈ Nᶜ, (w : HalfPath) 0 = 0 ∧ ∃ t, dn v d m w t = 0 := fun w hw => by
    by_contra hc; exact hw (hN hc)
  have hN1 : ∀ᵐ w ∂wiener, w ∈ Nᶜ := measure_eq_zero_iff_ae_notMem.1 hN0
  set a : ℝ≥0 → HalfPath → ℝ := fun t w => if w ∈ Nᶜ then w t else -(t : ℝ)
  have ham : ∀ t, Measurable (a t) := fun t => Measurable.ite hNm.compl (S04L1.measurable_eval t) measurable_const
  have hapre : IsPreBrownianReal a wiener := isPreBrownianReal_coord.congr fun t => by
    filter_upwards [hN1] with w hw; exact (ite_eq_left hw).symm
  have ha'm : ∀ t : ℝ≥0, Measurable fun w : HalfPath => -(w t - w 0) := fun t =>
    ((S04L1.measurable_eval t).sub (S04L1.measurable_eval 0)).neg
  have ha'pre : IsPreBrownianReal (fun (t : ℝ≥0) (w : HalfPath) => -(w t - w 0)) wiener := isPreBrownianReal_coord.neg.congr fun t => by
    filter_upwards [h0] with w hw; simp [hw]
  refine ⟨fun t p => a t p.1, fun t p => -(p.2 t - p.2 0), ⟨?_, fun t => (ham t).comp measurable_fst, fun p => ?_, fun p => ?_⟩,
    ⟨?_, fun t => (ha'm t).comp measurable_snd, fun p => by fun_prop, fun p => by simp⟩, ?_, fun p => ?_, ?_⟩
  · exact isPreBrownianReal_comp (F := Prod.fst) measurePreserving_fst hapre ham
  · by_cases hp : p.1 ∈ Nᶜ
    · simp only [a, hp, ite_true]; exact p.1.continuous
    · simp only [a, hp, ite_false]; fun_prop
  · by_cases hp : p.1 ∈ Nᶜ
    · simp only [a, hp, ite_true]; exact (hG _ hp).1
    · simp only [a, hp, ite_false, NNReal.coe_zero, neg_zero]
  · exact isPreBrownianReal_comp (F := Prod.snd) measurePreserving_snd ha'pre ha'm
  · exact indepFun_prod (X := fun w t => a t w) (Y := fun (w : HalfPath) (t : ℝ≥0) => -(w t - w 0)) (measurable_pi_iff.2 ham) (measurable_pi_iff.2 ha'm)
  · by_cases hp : p.1 ∈ Nᶜ
    · obtain ⟨t, ht⟩ := (hG _ hp).2
      refine ⟨t, ?_⟩
      simp only [dn, ContinuousMap.coe_mk] at ht
      simp only [dpath, a, hp, ite_true]; linarith
    · have hs : 0 < √v + d := by positivity
      refine ⟨(m / (√v + d)).toNNReal, ?_⟩
      simp only [dpath, a, hp, ite_false]
      rw [Real.coe_toNNReal _ (by positivity)]; field_simp; ring
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hN1, Measure.quasiMeasurePreserving_snd.ae h0] with p h1 h2
    exact ⟨fun t => ite_eq_left h1, fun t => by simp [h2]⟩

/-- `(X + m - d s)/√v`. -/
def undrift (v d m : ℝ) (f : ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ := (f s + m - d * s) / √v

theorem measurable_undrift : Measurable (undrift v d m) :=
  measurable_pi_iff.2 fun s => (((measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ) s).add_const m).sub_const (d * s)).div_const (√v)

/-- Gluing. -/
theorem map_undrift_glueUp (h : LastPassage v d m) (hv : 0 < v) (hd : 0 ≤ d) (hm : 0 < m) :
    ∃ Y : ℝ≥0 → HalfPath × HalfPath → ℝ, IsPreBrownianReal Y (wiener.prod wiener) ∧ (∀ t, Measurable (Y t)) ∧
      (wiener.prod wiener).map (fun p => undrift v d m (glueUp v d (stopMap (dn v d m p.1), p.2))) =
        (wiener.prod wiener).map fun p t => Y t p := by
  obtain ⟨b, b', hb, hb', hi, hhit, hae⟩ := exists_goodBM h hv hd hm
  have hg := QuantumZipper.Williams.map_glue_eq hb hb' (√v) (-d) hi (QuantumZipper.Williams.isStoppingTime_hitLevel hb (√v) (-d) (-m) hhit)
  set θ : (ℝ≥0 → ℝ) → ℝ≥0 → ℝ := fun f s => (-f s - d * s) / √v
  have hθ : Measurable θ := measurable_pi_iff.2 fun s => ((measurable_pi_apply s).neg.sub_const _).div_const _
  have hsv : √v ≠ 0 := (Real.sqrt_pos.2 hv).ne'
  have hY : Measurable fun (p : HalfPath × HalfPath) (t : ℝ≥0) => dpath (√v) (-d) b p t :=
    measurable_pi_iff.2 fun t => ((hb.meas t).const_mul _).add_const _
  have hT : Measurable fun p => hitLevel (dpath (√v) (-d) b p) (-m) := QuantumZipper.Williams.measurable_hitLevel_dpath hb _ _ _
  have hev : ∀ {b₀ : ℝ≥0 → HalfPath × HalfPath → ℝ}, GoodBM b₀ (wiener.prod wiener) → ∀ {σ : HalfPath × HalfPath → ℝ≥0}, Measurable σ →
      Measurable fun p => dpath (√v) (-d) b₀ p (σ p) := fun {b₀} h0 {σ} hσ =>
    ((QuantumZipper.StrongMarkov.measurable_randomTime_eval h0.cont h0.meas hσ).const_mul _).add ((measurable_coe_nnreal_real.comp hσ).const_mul _)
  have hZ : Measurable fun (p : HalfPath × HalfPath) (t : ℝ≥0) => if t ≤ hitLevel (dpath (√v) (-d) b p) (-m) then dpath (√v) (-d) b p t
        else dpath (√v) (-d) b p (hitLevel (dpath (√v) (-d) b p) (-m)) + dpath (√v) (-d) b' p (t - hitLevel (dpath (√v) (-d) b p) (-m)) :=
    measurable_pi_iff.2 fun t => Measurable.ite (measurableSet_le measurable_const hT) (measurable_pi_iff.1 hY t)
      ((hev hb hT).add (hev hb' (measurable_const.sub hT)))
  refine ⟨fun t p => -b t p, hb.pre.neg, fun t => (hb.meas t).neg, ?_⟩
  have e1 := congrArg (Measure.map θ) hg
  rw [Measure.map_map hθ hZ, Measure.map_map hθ hY] at e1
  have e2 : θ ∘ (fun (p : HalfPath × HalfPath) (t : ℝ≥0) => dpath (√v) (-d) b p t) = fun p t => -b t p := by
    funext p t; simp only [θ, Function.comp, dpath]; field_simp; ring
  rw [e2] at e1
  rw [← e1]
  refine Measure.map_congr ?_
  filter_upwards [hae] with p ⟨h1, h2⟩
  have hd1 : ∀ t, dn v d m p.1 t = m + dpath (√v) (-d) b p t := fun t => by simp only [dn, ContinuousMap.coe_mk, dpath, h1]; ring
  have hTe : Lev.hitZero (dn v d m p.1) = hitLevel (dpath (√v) (-d) b p) (-m) := by
    unfold Lev.hitZero hitLevel; congr 1; ext t
    simp only [mem_ofPred_eq, hd1]; constructor <;> intro h <;> linarith
  have hTm : dpath (√v) (-d) b p (hitLevel (dpath (√v) (-d) b p) (-m)) = -m :=
    (isClosed_eq (QuantumZipper.Williams.continuous_dpath hb _ _ p) continuous_const).csInf_mem (hhit p) (OrderBot.bddBelow _)
  funext s
  simp only [undrift, glueUp, stopMap, θ, Function.comp, hTe, ContinuousMap.coe_mk]
  by_cases hs : s ≤ hitLevel (dpath (√v) (-d) b p) (-m)
  · simp only [hs, ite_true, min_eq_left hs, hd1]; ring
  · simp only [hs, ite_false, hTm]
    simp only [dpath, h2]; ring

/-! ### The first-hit chart -/

/-- The time `T` between the first hit of `-m` and time zero. -/
def hitT (v d m : ℝ) (b : TwoSided) : ℝ≥0 := Lev.lastVisit (rPath v d b.2.1) m

theorem measurePreserving_pair (v d : ℝ) :
    MeasurePreserving (fun b : TwoSided => (rPath v d b.2.1, b.1)) twoSided ((Lev.condPosLaw v d).prod wiener) := by
  have h1 : MeasurePreserving (rPath v d) (Measure.pi fun _ : Fin 3 => wiener) (Lev.condPosLaw v d) := ⟨measurable_rPath v d, map_rPath v d⟩
  have := isProbabilityMeasure_condPosLaw v d
  have h2 := (MeasurePreserving.id wiener).prod
    (h1.comp (measurePreserving_fst (μ := Measure.pi fun _ : Fin 3 => wiener) (ν := Measure.pi fun _ : Fin 3 => wiener)))
  exact Measure.measurePreserving_swap.comp h2

theorem ae_zero (v d : ℝ) : ∀ᵐ b ∂twoSided, b.1 0 = 0 ∧ condPos v d b.2.1 0 = 0 := by
  have h0 : ∀ᵐ b ∂Measure.pi fun _ : Fin 3 => wiener, condPos v d b 0 = 0 := by
    have h0 : ∀ i : Fin 3, ∀ᵐ b ∂Measure.pi fun _ : Fin 3 => wiener, b i 0 = 0 := fun i =>
      (measurePreserving_eval (fun _ : Fin 3 => wiener) i).quasiMeasurePreserving.ae isPreBrownianReal_coord.eval_zero_ae_eq_zero
    filter_upwards [h0 0, h0 1, h0 2] with b b0 b1 b2
    simp [condPos, b0, b1, b2]
  have h1 := (measurePreserving_fst (μ := wiener) (ν := (Measure.pi fun _ : Fin 3 => wiener).prod (Measure.pi fun _ : Fin 3 => wiener))).quasiMeasurePreserving.ae
    isPreBrownianReal_coord.eval_zero_ae_eq_zero
  have h2 := ((measurePreserving_fst (μ := Measure.pi fun _ : Fin 3 => wiener) (ν := Measure.pi fun _ : Fin 3 => wiener)).comp
    (measurePreserving_snd (μ := wiener) (ν := (Measure.pi fun _ : Fin 3 => wiener).prod (Measure.pi fun _ : Fin 3 => wiener)))).quasiMeasurePreserving.ae h0
  exact h1.and h2

/-- **The first-hit chart after the first hit of `-m`** is Brownian motion of variance rate `v` and drift `d` from `-m`. -/
theorem isPreBrownianReal_shift (h : LastPassage v d m) (hv : 0 < v) (hd : 0 ≤ d) (hm : 0 < m) :
    IsPreBrownianReal (fun (s : ℝ≥0) (b : TwoSided) => undrift v d m (fun s => firstHit v d b (-(hitT v d m b : ℝ) + s)) s) twoSided := by
  obtain ⟨Y, hY, hYm, he⟩ := map_undrift_glueUp h hv hd hm
  obtain ⟨⟨g, hg, hgb⟩, hlaw⟩ := map_backMap h
  have hF := measurePreserving_pair v d
  have := isProbabilityMeasure_condPosLaw v d
  have hS : Measurable fun w => stopMap (dn v d m w) := measurable_stopMap.comp (measurable_dn v d m)
  have hH : Measurable fun q : HalfPath × HalfPath => undrift v d m (glueUp v d (g q.1, q.2)) :=
    measurable_undrift.comp ((measurable_glueUp v d).comp ((hg.comp measurable_fst).prodMk measurable_snd))
  have hae : (fun (b : TwoSided) (s : ℝ≥0) => undrift v d m (fun s => firstHit v d b (-(hitT v d m b : ℝ) + s)) s) =ᵐ[twoSided]
      fun b => undrift v d m (glueUp v d (g (rPath v d b.2.1), b.1)) := by
    filter_upwards [ae_zero v d, hF.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae hgb)] with b ⟨h1, h2⟩ h3
    have h3 : backMap m (rPath v d b.2.1) = g (rPath v d b.2.1) := h3
    funext s
    rw [← h3]
    simp only [undrift]
    congr 3
    simp only [glueUp, backMap, ContinuousMap.coe_mk]
    change firstHit v d b (-(hitT v d m b : ℝ) + s) = if s ≤ hitT v d m b then -condPos v d b.2.1 (hitT v d m b - s) else _
    unfold firstHit
    change _ = if s ≤ hitT v d m b then _ else √v * b.1 (s - hitT v d m b) + d * ((s - hitT v d m b : ℝ≥0) : ℝ)
    set T := hitT v d m b
    rcases lt_trichotomy s T with hs | hs | hs
    · have hs' : ¬ (0 : ℝ) ≤ -(T : ℝ) + s := by have := NNReal.coe_lt_coe.2 hs; linarith
      rw [ite_eq_right hs', ite_eq_left hs.le]
      congr 2
      rw [show -(-(T : ℝ) + s) = ((T - s : ℝ≥0) : ℝ) by rw [NNReal.coe_sub hs.le]; ring, Real.toNNReal_coe]
    · subst hs; simp [h1, h2]
    · have hs' : (0 : ℝ) ≤ -(T : ℝ) + s := by have := NNReal.coe_lt_coe.2 hs; linarith
      rw [ite_eq_left hs', ite_eq_right (not_le.2 hs), NNReal.coe_sub hs.le]
      congr 2
      · congr 1
        rw [show -(T : ℝ) + s = ((s - T : ℝ≥0) : ℝ) by rw [NNReal.coe_sub hs.le]; ring, Real.toNNReal_coe]
      · ring
  refine isPreBrownianReal_of_map_eq ((hH.comp hF.measurable).aemeasurable.congr hae.symm) hY hYm ?_
  rw [Measure.map_congr hae, ← he]
  have e1 := Measure.map_map (μ := twoSided) hH hF.measurable
  rw [hF.map_eq] at e1
  refine e1.symm.trans ?_
  have hU : Measurable fun q : (ℝ≥0 × HalfPath) × HalfPath => undrift v d m (glueUp v d q) := measurable_undrift.comp (measurable_glueUp v d)
  have e2 : (((Lev.condPosLaw v d).prod wiener).map (Prod.map g id)) = (wiener.prod wiener).map (Prod.map (fun w => stopMap (dn v d m w)) id) := by
    rw [← Measure.map_prod_map _ _ hg measurable_id, ← Measure.map_prod_map _ _ hS measurable_id, ← hlaw, Measure.map_congr hgb]
  have e3 := congrArg (Measure.map fun q => undrift v d m (glueUp v d q)) e2
  rw [Measure.map_map hU (hg.prodMap measurable_id), Measure.map_map hU (hS.prodMap measurable_id)] at e3
  exact e3

end MoT.S04B1
