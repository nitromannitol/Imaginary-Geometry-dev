import IGBlueprint.Lib.N21_2FinGlueJ

/-! # Node 21.2: the disk field attached to the coupling, and the exterior chart at a random time

`exists_triple`: the coupling `J` carries, for every `n`, a disk field `k` such that `(e,k)` has the
joint law at the time `-n` and the whole-plane field restricted to `farWin n` is the plane field of
`(e,k)`. `aem_rawBack`: the rechart of the plane field at a random time is measurable. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_2Fin

open N20_0 N21_3 RadSew

section Triple

variable {p : Seed} [hg : Fact p.good]
variable (K : Kernel CircleWord DiskPair) [IsMarkovKernel K]

/-- The coupling with a disk field read at the time `-n`. -/
structure IsTriple (p : Seed) [Fact p.good] (J : Measure (PlaneRay × WPField p.r)) (n : ℕ)
    (Q : Measure ((PlaneRay × WPField p.r) × DiskField)) : Prop where
  prob : IsProbabilityMeasure Q
  fst : Q.map Prod.fst = J
  disk : Q.map (fun x => (x.1.1, x.2)) = jt K p (-(n : ℝ))
  win : ∀ᵐ x ∂Q, winRestr p n x.1.2.rep = winField p n (x.1.1, x.2)

theorem exists_triple {J : Measure (PlaneRay × WPField p.r)} (hJ : IsGlue K p J) (n : ℕ) :
    ∃ Q, IsTriple K p J n Q := by
  have := hJ.prob
  have hr := r_pos (p := p)
  let X : PlaneRay × DiskField → PlaneRay × Fld (farWin n) := fun x => (x.1, winField p n x)
  have hX : AEMeasurable X (jt K p (-(n : ℝ))) := measurable_fst.aemeasurable.prodMk (aem_winField K n)
  let Z : PlaneRay × WPField p.r → PlaneRay × Fld (farWin n) := fun x => (x.1, winRestr p n x.2.rep)
  have hZ : Measurable Z :=
    measurable_fst.prodMk ((measurable_winRestr n).comp ((measurable_rep hr).comp measurable_snd))
  let κ : Kernel (PlaneRay × Fld (farWin n)) DiskField := condDistrib Prod.snd X (jt K p (-(n : ℝ)))
  have hκ : IsMarkovKernel κ := by show IsMarkovKernel (condDistrib _ _ _); infer_instance
  let Q : Measure ((PlaneRay × WPField p.r) × DiskField) := J ⊗ₘ κ.comap Z hZ
  have hZm : Measurable fun x : (PlaneRay × WPField p.r) × DiskField => (Z x.1, x.2) :=
    (hZ.comp measurable_fst).prodMk measurable_snd
  have h1 : Q.map (fun x => (Z x.1, x.2)) = (jt K p (-(n : ℝ))).map fun x => (X x, x.2) := by
    rw [show Q.map (fun x => (Z x.1, x.2)) = (J.map Z) ⊗ₘ κ from map_comp_kernel hZ κ, hJ.win n]
    exact compProd_map_condDistrib (X := X) (Y := Prod.snd) hX measurable_snd.aemeasurable
  have h2 : Q.map (fun x => (x.1.1, x.2)) = jt K p (-(n : ℝ)) := by
    have hm : Measurable fun y : (PlaneRay × Fld (farWin n)) × DiskField => (y.1.1, y.2) :=
      measurable_fst.fst.prodMk measurable_snd
    have h3 := congrArg (Measure.map fun y : (PlaneRay × Fld (farWin n)) × DiskField => (y.1.1, y.2)) h1
    rw [Measure.map_map hm hZm, AEMeasurable.map_map_of_aemeasurable hm.aemeasurable
      (hX.prodMk measurable_snd.aemeasurable)] at h3
    exact h3.trans Measure.map_id
  refine ⟨Q, inferInstance, Measure.fst_compProd _ _, h2, ?_⟩
  obtain ⟨F, hF, hFe⟩ := aem_winField K (p := p) n
  have h4 : ∀ᵐ y ∂(jt K p (-(n : ℝ))).map (fun x => (X x, x.2)), y.1.2 = F (y.1.1, y.2) :=
    (ae_map_iff (hX.prodMk measurable_snd.aemeasurable) (measurableSet_eq_fun measurable_fst.snd
      (hF.comp (measurable_fst.fst.prodMk measurable_snd)))).2 hFe
  rw [← h1] at h4
  have h5 := ae_of_ae_map hZm.aemeasurable h4
  rw [← h2] at hFe
  have h6 := ae_of_ae_map (measurable_fst.fst.prodMk measurable_snd).aemeasurable hFe
  exact (h5.and h6).mono fun x hx => hx.1.trans hx.2.symm

variable {K}
variable {J : Measure (PlaneRay × WPField p.r)} {n : ℕ} {Q : Measure ((PlaneRay × WPField p.r) × DiskField)}

theorem IsTriple.disk_ae (hQ : IsTriple K p J n Q) {q : PlaneRay × DiskField → Prop}
    (h : ∀ᵐ x ∂jt K p (-(n : ℝ)), q x) : ∀ᵐ x ∂Q, q (x.1.1, x.2) := by
  rw [← hQ.disk] at h
  exact ae_of_ae_map (measurable_fst.fst.prodMk measurable_snd).aemeasurable h

/-- The field on any window of `farWin n`, up to a multiple of the modulus. -/
theorem IsTriple.window (hQ : IsTriple K p J n Q) : ∀ᵐ x ∂Q, ∀ W : Window, (points W).Nonempty →
    W ≤ farWin n → ∃ j : ℤ, restrictField W x.1.2.rep =
      shift (planeField W x.1.1 p (-(n : ℝ)) x.2) (j * p.r) := by
  refine (hQ.win.and (hQ.disk_ae (q := fun x => FineRay x.1) (IGBlueprint.Lib.N21_2Fin.ae_jt K _ (ae_fine hg.out)))).mono
    fun x hx W hne hW => ?_
  have : Fact (points W).Nonempty := ⟨hne⟩
  obtain ⟨hx, he⟩ := hx
  have h1 : fieldCongr p.r (restrictField (farWin n) x.1.2.rep) (winField p n (x.1.1, x.2)) := by
    rw [← hx]; exact canon_rel p.r _
  have h2 : fieldCongr p.r (planeField (farWin n) x.1.1 p (-(n : ℝ)) x.2) (winField p n (x.1.1, x.2)) :=
    canon_rel p.r _
  have h3 : fieldCongr p.r (planeField (farWin n) x.1.1 p (-(n : ℝ)) x.2)
      (restrictField (farWin n) x.1.2.rep) :=
    (fieldCongr_equivalence p.r).trans h2 ((fieldCongr_equivalence p.r).symm h1)
  have h4 := restrict_rel hW h3
  rw [restrict_restrict hW le_top, planeField_restrict hW he.1 p (farWin_subset n _ he.1)] at h4
  exact h4

end Triple

/-! ## Growth of the exterior chart -/

theorem chart_growth {e : PlaneRay} (he : e.generated) (s : ℝ) {w : ℂ} (hw : w ∈ points punctured) :
    Real.exp s * (1 - ‖w‖) ^ QuantumZipper.CA.Koebe.koebeDistExp ≤ ‖localCoord (e.inv s) w‖ := by
  rw [points_punctured] at hw
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw.1
  have hw0 : 0 < 1 - ‖w‖ := sub_pos.2 hw1
  have hEc : (Real.exp s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos s).ne'
  have hinj : InjOn (normG e s) (Metric.ball 0 1) := fun x hx y hy h =>
    injOn_recipChart (rd he s) (zero_mem_trace e s) hx hy (mul_left_cancel₀ hEc h)
  have h1 := QuantumZipper.CA.Koebe.norm_sub_le_growth_global (differentiableOn_normG he s) hinj hw.1
  have hd : ‖deriv (normG e s) 0‖ ≤ 1 := by
    have := normG_deriv he s (w := 0) (by rw [norm_zero]; norm_num)
    rw [norm_zero, mul_zero] at this
    rw [sub_eq_zero.1 (norm_le_zero_iff.1 this), norm_one]
  set κ := QuantumZipper.CA.Koebe.koebeDistExp
  rw [normG_zero he, sub_zero, dist_zero_right, div_one] at h1
  have hP : 0 < (1 - ‖w‖) ^ κ := Real.rpow_pos_of_pos hw0 κ
  have h2 : ‖normG e s w‖ ≤ ((1 - ‖w‖) ^ κ)⁻¹ := by
    refine h1.trans ?_
    rw [← Real.rpow_neg hw0.le]
    have h3 : 0 ≤ (1 - ‖w‖) ^ (-κ) := Real.rpow_nonneg hw0.le _
    calc ‖w‖ * (‖deriv (normG e s) 0‖ * (1 - ‖w‖) ^ (-κ)) ≤ 1 * (1 * (1 - ‖w‖) ^ (-κ)) := by
          gcongr
      _ = _ := by ring
  have hR : recipChart (e.inv s) w ≠ 0 := recipChart_ne_zero (rd he s) (zero_mem_trace e s) hw
  have hF : localCoord (e.inv s) w = (recipChart (e.inv s) w)⁻¹ := by
    rw [recipChart_eq (rd he s) hw, inv_inv]; rfl
  have h4 : ‖normG e s w‖ = Real.exp s * ‖recipChart (e.inv s) w‖ := by
    rw [normG, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos s)]
  rw [h4] at h2
  have hR' : 0 < ‖recipChart (e.inv s) w‖ := norm_pos_iff.2 hR
  rw [hF, norm_inv, le_inv_comm₀ (mul_pos (Real.exp_pos s) hP) hR', mul_inv]
  rw [← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos s), mul_comm]
  exact h2

/-- The images of a compact set under the exterior charts stay away from the origin. -/
theorem exists_growth (φ : Test punctured) : ∃ c : ℝ, 0 < c ∧ ∀ e : PlaneRay, e.generated → ∀ s : ℝ,
    ∀ w ∈ tsupport (φ : ℂ → ℝ), c * Real.exp s ≤ ‖localCoord (e.inv s) w‖ := by
  have hcont : ContinuousOn (fun w : ℂ => (1 - ‖w‖) ^ QuantumZipper.CA.Koebe.koebeDistExp)
      (tsupport (φ : ℂ → ℝ)) := fun w _ =>
    ((continuous_const.sub continuous_norm).continuousAt.rpow_const
      (Or.inr QuantumZipper.CA.Koebe.koebeDistExp_pos.le)).continuousWithinAt
  have hpos : ∀ w ∈ tsupport (φ : ℂ → ℝ), 0 < (1 - ‖w‖) ^ QuantumZipper.CA.Koebe.koebeDistExp :=
    fun w hw => Real.rpow_pos_of_pos (sub_pos.2 (mem_ball_zero_iff.1 (by
      have := φ.tsupport_subset hw
      have h2 : w ∈ (puncDisc : Set ℂ) := by rw [← points_punctured]; exact this
      exact h2.1))) _
  rcases (tsupport (φ : ℂ → ℝ)).eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, fun _ _ _ w hw => absurd hw (by rw [h]; exact notMem_empty w)⟩
  · obtain ⟨w₀, hw₀, hmin⟩ := φ.hasCompactSupport.exists_isMinOn h hcont
    refine ⟨_, hpos w₀ hw₀, fun e he s w hw => ?_⟩
    refine le_trans ?_ (chart_growth he s (φ.tsupport_subset hw))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hmin hw) (Real.exp_pos s).le

/-! ## The rechart at a random time -/

/-- The pull back of the plane field through the exterior chart, before reduction. -/
def rawBack (p : Seed) (e : PlaneRay) (s : ℝ) (H : PlaneField) : Fld punctured :=
  pullAdd punctured (localCoord (e.inv s)) (fun z => -e.chartTerm p s (localCoord (e.inv s) z)) H

theorem rechart_eq (p : Seed) (e : PlaneRay) (s : ℝ) (h : WPField p.r) :
    e.rechart p s h = reduceField p.r (rawBack p e s h.rep) := rfl

/-- The composed chart: a fixed exterior chart after a radial map. -/
def compChart (R : PlaneRay → PlaneRay) (s : ℝ) (ω : PlaneRay × (ℝ≥0 × Radial)) (w : ℂ) : ℂ :=
  localCoord ((R ω.1).inv s) ((radC ω.2.2).inv ω.2.1 w)

/-- The correction of the composed chart. -/
def compTerm (p : Seed) (R : PlaneRay → PlaneRay) (s : ℝ) (ω : PlaneRay × (ℝ≥0 × Radial)) (w : ℂ) : ℝ :=
  corrC p.a p.σ p.b ω.2 w +
    -(R ω.1).chartTerm p s (localCoord ((R ω.1).inv s) ((radC ω.2.2).inv ω.2.1 w))

theorem radC_punc (ω : ℝ≥0 × Radial) : MapsTo ((radC ω.2).inv ω.1) (points punctured) (points punctured) := by
  rw [points_punctured]
  intro w hw
  have hW := contOn_radC ω.2 ω.1
  have h0 : radialInv (radC ω.2).W ω.1 0 = 0 := radialInv_zero hW
  have hD : (radC ω.2).inv ω.1 w ∈ D := radialDomain_subset_D ((RadGen.bijOn_radialInv hW).mapsTo hw.1)
  exact ⟨hD, fun h => hw.2 (RadGen.injOn_radialInv hW hw.1 (Metric.mem_ball_self one_pos)
    ((show _ = _ from h).trans h0.symm))⟩

theorem measurable_compBack (p : Seed) {R : PlaneRay → PlaneRay} (hR : Measurable R)
    (hg : ∀ e, (R e).generated) (s : ℝ) :
    Measurable fun x : PlaneField × (PlaneRay × (ℝ≥0 × Radial)) =>
      pullAdd punctured (compChart R s x.2) (compTerm p R s x.2) x.1 := by
  obtain ⟨F, G, hF, hG, -, hE⟩ := exists_measurable_exteriorCorrection_from_trace p s
  have hη : Measurable fun e => (R e).η := measurable_planeη.comp hR
  have hD : points punctured ⊆ D := by rw [points_punctured]; exact fun w hw => hw.1
  have hinv : ∀ {z : ℂ}, z ∈ points punctured → Measurable fun ω : PlaneRay × (ℝ≥0 × Radial) =>
      (radC ω.2.2).inv ω.2.1 z := fun {z} hz => by
    have h : Measurable fun ω : ℝ≥0 × Radial => invRead (ω, z) :=
      measurable_invRead.comp (measurable_id.prodMk measurable_const)
    have h2 : (fun ω : PlaneRay × (ℝ≥0 × Radial) => (radC ω.2.2).inv ω.2.1 z) =
        (fun ω => invRead (ω, z)) ∘ Prod.snd := funext fun ω => (ite_eq_left (hD hz)).symm
    rw [h2]; exact h.comp measurable_snd
  have hu1 : Measurable (Function.uncurry fun (w : points punctured) e => F (R e).η w) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun e => continuousOn_iff_continuous_domRestrict.1
        ((chart_conf (hg e) s).1.continuousOn.congr (hE (R e) (hg e)).1))
      fun w => (measurable_pi_apply (w : ℂ)).comp (hF.comp hη)
  have hu2 : Measurable (Function.uncurry fun (w : points punctured) e => G (R e).η w) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun e => continuousOn_iff_continuous_domRestrict.1
        ((contOn_chart_back (hg e) p s).congr (hE (R e) (hg e)).2))
      fun w => (measurable_pi_apply (w : ℂ)).comp (hG.comp hη)
  have hinvc : ∀ ω : PlaneRay × (ℝ≥0 × Radial), ContinuousOn ((radC ω.2.2).inv ω.2.1) (points punctured) :=
    fun ω => ((radialInv_differentiableOn (contOn_radC ω.2.2 ω.2.1)).mono hD).continuousOn
  refine measurable_pullAdd_chartFamily (U := ⊤) (V := punctured) (compChart R s) (compTerm p R s)
    (fun ω => ?_) (fun ω => ?_) (fun ω z _ => trivial) (fun z hz => ?_) (fun ω => ?_) (fun z hz => ?_)
  · exact (chart_conf (hg ω.1) s).1.comp
      ((radialInv_differentiableOn (contOn_radC ω.2.2 ω.2.1)).mono hD) (radC_punc ω.2)
  · exact (chart_conf (hg ω.1) s).2.1.comp
      ((RadGen.injOn_radialInv (contOn_radC ω.2.2 ω.2.1)).mono hD) (radC_punc ω.2)
  · have h1 := hu1.comp (((hinv hz).subtype_mk (h := fun ω => radC_punc ω.2 hz)).prodMk measurable_fst)
    refine (congrArg Measurable ?_).mp h1
    funext ω
    exact (hE (R ω.1) (hg ω.1)).1 (radC_punc ω.2 hz)
  · refine ((contOn_corrC p.a p.σ p.b ω.2).mono hD).add ?_
    exact ContinuousOn.comp (g := fun z => -(R ω.1).chartTerm p s (localCoord ((R ω.1).inv s) z))
      (contOn_chart_back (hg ω.1) p s) (hinvc ω) (radC_punc ω.2)
  · refine ((measurable_corrC p.a p.σ p.b (hD hz)).comp measurable_snd).add ?_
    have h1 := hu2.comp (((hinv hz).subtype_mk (h := fun ω => radC_punc ω.2 hz)).prodMk measurable_fst)
    refine (congrArg Measurable ?_).mp h1
    funext ω
    exact (hE (R ω.1) (hg ω.1)).2 (radC_punc ω.2 hz)

theorem rawBack_comp (p : Seed) {R : PlaneRay → PlaneRay} {e : PlaneRay} (he : FineRay e) (hec : e ∈ planeCont)
    (hRe : R e = e) {s t : ℝ} (hst : s ≤ t) (H : PlaneField) : rawBack p e t H =
      pullAdd punctured (compChart R s (e, ((t - s).toNNReal, e.inward s)))
        (compTerm p R s (e, ((t - s).toNNReal, e.inward s))) H := by
  have ht : s + ((t - s).toNNReal : ℝ) = t := by rw [Real.coe_toNNReal _ (sub_nonneg.2 hst)]; ring
  have hc : radC (e.inward s) = e.inward s := radC_of_mem (inward_mem_Cset hec s)
  unfold rawBack
  refine pullAdd_congr_window H (fun w hw => ?_) fun w hw => ?_
  · rw [points_punctured] at hw
    have := chart_step he.1 s (t - s).toNNReal hw
    rw [ht] at this
    unfold compChart
    rw [hRe, hc]; exact this
  · have hw' : w ∈ (puncDisc : Set ℂ) := by rw [← points_punctured]; exact hw
    have h1 := chart_step he.1 s (t - s).toNNReal hw'
    have h2 := (chart_conf he.1 t).2.2 hw
    have h3 := chartTerm_step he.1 p s (t - s).toNNReal (z := localCoord (e.inv t) w) (by rw [ht]; exact h2)
    rw [ht] at h1 h3
    have h4 : e.jCoord t (localCoord (e.inv t) w) = w := jCoord_chart (rd he.1 t) hw'
    rw [h4] at h3
    unfold compTerm
    rw [hRe, hc]
    unfold corrC
    rw [hc]
    have h5 : localCoord (e.inv s) ((e.inward s).inv (t - s).toNNReal w) = localCoord (e.inv t) w := h1.symm
    rw [h5, ← h3]
    unfold corr
    ring

/-- **The rechart at a random time is measurable.** -/
theorem aem_rawBack {p : Seed} [hg : Fact p.good] {Y : Type} [MeasurableSpace Y]
    {μ : Measure (PlaneRay × Y)} (hμ : μ.map Prod.fst = p.rayLaw) {τ : PlaneRay → ℝ}
    (hτ : AEMeasurable τ p.rayLaw) {H : Y → PlaneField} (hH : Measurable H) :
    AEMeasurable (fun x => rawBack p x.1 (τ x.1) (H x.2)) μ := by
  obtain ⟨R, hR, hRf, hRe⟩ := exists_fine_version (p := p)
  have hfst : ∀ {f : PlaneRay → ℝ≥0 × Radial}, AEMeasurable f p.rayLaw → AEMeasurable (fun x => f x.1) μ :=
    fun {f} hf => by rw [← hμ] at hf; exact hf.comp_aemeasurable measurable_fst.aemeasurable
  have hfa : ∀ᵐ x ∂μ, (FineRay x.1 ∧ x.1 ∈ planeCont) ∧ R x.1 = x.1 := by
    have h := ((ae_fine hg.out).and (ae_cont hg.out)).and hRe
    rw [← hμ] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have hcov : (⋃ n : ℕ, {x : PlaneRay × Y | -(n : ℝ) ≤ τ x.1}) = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (-τ x.1)
    exact ⟨n, by show -(n : ℝ) ≤ τ x.1; linarith⟩
  rw [← Measure.restrict_univ (μ := μ), ← hcov, aemeasurable_iUnion_iff]
  intro n
  have h1 : AEMeasurable (fun x : PlaneRay × Y => (H x.2, (x.1, ((τ x.1 - -(n : ℝ)).toNNReal,
      x.1.inward (-(n : ℝ)))))) μ := by
    refine (hH.comp measurable_snd).aemeasurable.prodMk (measurable_fst.aemeasurable.prodMk ?_)
    exact hfst (f := fun e => ((τ e - -(n : ℝ)).toNNReal, e.inward (-(n : ℝ))))
      ((hτ.sub_const _).real_toNNReal.prodMk (aem_inward hg.out aemeasurable_const))
  have h2 := ((measurable_compBack p hR (fun e => (hRf e).1) (-(n : ℝ))).comp_aemeasurable h1).mono_measure
    (Measure.restrict_le_self (s := {x : PlaneRay × Y | -(n : ℝ) ≤ τ x.1}))
  refine h2.congr ?_
  have hset : NullMeasurableSet {x : PlaneRay × Y | -(n : ℝ) ≤ τ x.1} μ := by
    have h3 : AEMeasurable (fun x : PlaneRay × Y => τ x.1) μ := by
      rw [← hμ] at hτ; exact hτ.comp_aemeasurable measurable_fst.aemeasurable
    exact nullMeasurableSet_le aemeasurable_const h3
  refine ((ae_restrict_mem₀ hset).and (ae_restrict_of_ae hfa)).mono fun x hx => ?_
  exact (rawBack_comp p hx.2.1.1 hx.2.1.2 hx.2.2 hx.1 (H x.2)).symm

end IGBlueprint.Lib.N21_2Fin
