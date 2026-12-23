import IGBlueprint.Lib.N25_1FinFd

/-!
# Node 25.3: the field in one of the three gauges

`Core b P h` collects what is used about a field with the background law: the isometry `L` of the
Dirichlet space, the decorrelation of `rg (U \ T)` from the field inside `T`, the locality of the
remaining part of an allowed pairing, the rule for translations and the determination by allowed
characters. It is the structure of node 25.1 with the allowed tests of a general gauge.
`core_local`: a weight that reacts to translations supported off `T` as a constant does is local.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real RealInnerProductSpace ENNReal

namespace IGBlueprint.Lib.N25_3Fin

open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric.MarkovExt LQGMetric.MarkovGerm
  N25_1Fin

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- The tests that can be read in the gauge. -/
abbrev Fr (b : Background) (φ : Test b.U) : Prop := b.gauge.frequencies φ

variable {b : Background} {h : Ω → Fld b.U}

theorem fr_neg {φ : Test b.U} (hφ : Fr b φ) : Fr b (-φ) := by
  unfold Fr Gauge.frequencies at *
  split at hφ
  · trivial
  · show mass (-φ) = 0
    rw [N21_2Fin.mass_eq, map_neg, ← N21_2Fin.mass_eq, hφ, neg_zero]
  · exact N22_1Fin.resonant_neg hφ

theorem fr_add {φ ψ : Test b.U} (hφ : Fr b φ) (hψ : Fr b ψ) : Fr b (φ + ψ) := by
  obtain ⟨U, m, g⟩ := b
  cases g with
  | absolute => trivial
  | constants =>
    show mass (φ + ψ) = 0
    rw [N22_1Fin.mass_add, show mass φ = 0 from hφ, show mass ψ = 0 from hψ, add_zero]
  | turns r => exact N22_1Fin.resonant_add (show resonant r φ from hφ) (show resonant r ψ from hψ)

theorem fr_of_mass {φ : Test b.U} (hφ : mass φ = 0) : Fr b φ := by
  obtain ⟨U, m, g⟩ := b
  cases g with
  | absolute => trivial
  | constants => exact hφ
  | turns r => exact resonant_zero hφ

/-- The weight `W` reacts to translations supported off `T` as the constant weight does. -/
def FarG (b : Background) (P : Measure Ω) (h : Ω → Fld b.U) (T : Set ℂ) (hT : IsClosed T)
    (W : Ω → ℝ) : Prop :=
  ∀ (f : zsSub (off b.U T hT : Set ℂ)) (χ : Test b.U), Fr b χ →
    ∫ x, (W x : ℂ) * (cis (h x χ) * cis (h x (cmTestOn (upU f)))) ∂P =
      ((Real.exp (-(‖gd (up f)‖ ^ 2 / 2) - ∫ z, extC b.U χ z * f.1 z) : ℝ) : ℂ) *
        ∫ x, (W x : ℂ) * cis (h x χ) ∂P

/-- What is used about the field. -/
structure Core (b : Background) (P : Measure Ω) (h : Ω → Fld b.U) where
  L : HH →L[ℝ] Lp ℝ 2 P
  lap : ∀ f : zsSub (b.U : Set ℂ), (L (gd (up f)) : Ω → ℝ) =ᵐ[P] fun x => h x (cmTestOn f)
  decor : ∀ (T : Set ℂ) (hT : IsClosed T), ∀ v ∈ rg (off b.U T hT),
    ∀ B, MeasurableSet[sees b h (win (points b.U ∩ T))] B →
      ∫ x in B, cis (L v x) ∂P = P.real B • egau (‖v‖ ^ 2)
  loc : ∀ (T : Set ℂ) (hT : IsClosed T) (ε : ℝ) (S : Set ℂ) (O : Window), 0 < ε →
    thickening ε T ⊆ S → (Bornology.IsBounded T ∨ Bornology.IsBounded Tᶜ) →
    ZBAdmissible (off b.U T hT) → (b.U = ⊤ → (interior T).Nonempty) → O ≤ b.U →
    points b.U ∩ S ⊆ points O → ∀ φ : Test b.U, Fr b φ →
      AEStronglyMeasurable[sees b h O]
        (fun x => cis (h x φ - L (rv (off b.U T hT) (extC b.U φ)) x)) P
  meas : Measurable h
  far : ∀ (T : Set ℂ) (hT : IsClosed T), FarG b P h T hT fun _ => 1
  det : ∀ u : Ω → ℝ, Integrable u P → (∀ χ : Test b.U, Fr b χ →
    ∫ x, (u x : ℂ) * cis (h x χ) ∂P = 0) → P[u | observed h] =ᵐ[P] 0
  le : ∀ O ≤ b.U, sees b h O ≤ observed h

/-- The structure of node 25.1 is the case of two gauges. -/
def coreOf {r : ℝ} (F : Fd b P h r) (hr : ∀ φ : Test b.U, Fr b φ ↔ resonant r φ) : Core b P h where
  L := F.iso.L
  lap := F.iso.lap
  decor := F.iso.decor
  loc T hT ε S O h1 h2 h3 h4 h5 h6 h7 φ hφ := F.iso.loc T hT ε S O h1 h2 h3 h4 h5 h6 h7 φ ((hr φ).1 hφ)
  meas := F.meas
  far T hT f χ hχ := F.far T hT f χ ((hr χ).1 hχ)
  det u hu h0 := F.det u hu fun χ hχ => h0 χ ((hr χ).2 hχ)
  le := F.le

/-- The rule for translations in the whole closed span. -/
theorem FarG.ext [IsProbabilityMeasure P] (I : Core b P h) {T : Set ℂ}
    {hT : IsClosed T} (hA : ZBAdmissible (off b.U T hT)) {W : Ω → ℝ} (hW : Measurable W)
    (hW1 : ∀ x, |W x| ≤ 1) (hf : FarG b P h T hT W) {χ : Test b.U} (hχ : Fr b χ)
    {v : HH} (hv : v ∈ rg (off b.U T hT)) :
    ∫ x, (W x : ℂ) * (cis (h x χ) * cis (I.L v x)) ∂P =
      ((Real.exp (-(‖v‖ ^ 2 / 2) - ⟪rv (off b.U T hT) (extC b.U χ), v⟫) : ℝ) : ℂ) *
        ∫ x, (W x : ℂ) * cis (h x χ) ∂P := by
  obtain ⟨f, hfv⟩ := exists_seq_rg hv
  have hchi : Measurable fun x => h x χ := (measurable_distOn_apply χ).comp I.meas
  have hi : ∀ X : Ω → ℝ, AEMeasurable X P →
      Integrable (fun x => (W x : ℂ) * (cis (h x χ) * cis (X x))) P := fun X hX => by
    refine Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun x => ?_)
    · exact ((Complex.measurable_ofReal.comp hW).aemeasurable.mul
        ((measurable_cis.comp hchi).aemeasurable.mul
          (measurable_cis.comp_aemeasurable hX))).aestronglyMeasurable
    · rw [norm_mul, norm_mul, norm_cis, norm_cis, mul_one, mul_one, Complex.norm_real]
      exact hW1 x
  have h1 : Tendsto (fun n => ∫ x, (W x : ℂ) * (cis (h x χ) * cis (I.L (gd (up (f n))) x)) ∂P)
      atTop (𝓝 (∫ x, (W x : ℂ) * (cis (h x χ) * cis (I.L v x)) ∂P)) := by
    have hLt := (I.L.continuous.tendsto v).comp hfv
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => ?_) (tendsto_iff_norm_sub_tendsto_zero.1 hLt))
    rw [← integral_sub (hi _ (aemeasurable_Lp _)) (hi _ (aemeasurable_Lp _))]
    have hi2 : Integrable (fun x => |(I.L (gd (up (f n))) - I.L v : Lp ℝ 2 P) x|) P :=
      ((Lp.memLp _).integrable (by norm_num)).abs
    refine (norm_integral_le_of_norm_le hi2 ?_).trans (integral_abs_le_norm _)
    filter_upwards [Lp.coeFn_sub (I.L (gd (up (f n)))) (I.L v)] with x hx
    rw [← mul_sub, ← mul_sub, norm_mul, norm_mul, norm_cis, one_mul, Complex.norm_real, hx]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hW1 x)).trans ?_
    exact norm_cis_sub_le _ _
  have h2 : ∀ n, ∫ x, (W x : ℂ) * (cis (h x χ) * cis (I.L (gd (up (f n))) x)) ∂P =
      ((Real.exp (-(‖gd (up (f n))‖ ^ 2 / 2) -
        ⟪rv (off b.U T hT) (extC b.U χ), gd (up (f n))⟫) : ℝ) : ℂ) *
        ∫ x, (W x : ℂ) * cis (h x χ) ∂P := fun n => by
    rw [inner_rv_gd hA, ← hf (f n) χ hχ]
    refine integral_congr_ae ?_
    filter_upwards [I.lap (upU (f n))] with x hx
    have : (I.L (gd (up (f n))) : Ω → ℝ) x = h x (cmTestOn (upU (f n))) := hx
    rw [this]
  refine tendsto_nhds_unique (h1.congr h2) ?_
  refine Tendsto.mul ((Complex.continuous_ofReal.tendsto _).comp
    ((Real.continuous_exp.tendsto _).comp ?_)) tendsto_const_nhds
  exact (((hfv.norm).pow 2).div_const 2).neg.sub (tendsto_const_nhds.inner hfv)

/-- **Weights that do not see the far field are local.** -/
theorem core_local [IsProbabilityMeasure P] (F : Core b P h) {T : Set ℂ} {hT : IsClosed T}
    (hA : ZBAdmissible (off b.U T hT)) {O : Window} (hO : O ≤ b.U)
    (hloc : ∀ φ : Test b.U, Fr b φ → AEStronglyMeasurable[sees b h O]
      (fun x => cis (h x φ - F.L (rv (off b.U T hT) (extC b.U φ)) x)) P)
    {W : Ω → ℝ} (hW : Measurable W) (hW1 : ∀ x, |W x| ≤ 1) (hf : FarG b P h T hT W) :
    AEStronglyMeasurable[sees b h O] (P[W | observed h]) P := by
  have hle : sees b h O ≤ mΩ := (F.le O hO).trans F.meas.comap_le
  let I := F
  let ι := {φ : Test b.U // Fr b φ}
  let v : Test b.U → HH := fun φ => rv (off b.U T hT) (extC b.U φ)
  have hv : ∀ φ, v φ ∈ rg (off b.U T hT) := fun φ => rv_mem _ _
  let X : Test b.U → Ω → ℂ := fun φ x => cis (h x φ)
  let Y : Test b.U → Ω → ℂ := fun φ x => cis (h x φ - I.L (v φ) x)
  have hev : ∀ φ : Test b.U, Measurable fun x => h x φ := fun φ =>
    (measurable_distOn_apply φ).comp F.meas
  have hXm : ∀ φ, MemLp (X φ) 2 P := fun φ =>
    MemLp.of_bound (measurable_cis.comp (hev φ)).aestronglyMeasurable 1
      (ae_of_all _ fun x => (norm_cis _).le)
  have hYm : ∀ φ, MemLp (Y φ) 2 P := fun φ =>
    MemLp.of_bound (measurable_cis.comp_aemeasurable
      ((hev φ).aemeasurable.sub (aemeasurable_Lp _))).aestronglyMeasurable 1
      (ae_of_all _ fun x => (norm_cis _).le)
  have hWm : MemLp (fun x => (W x : ℂ)) 2 P :=
    MemLp.of_bound (Complex.measurable_ofReal.comp hW).aestronglyMeasurable 1
      (ae_of_all _ fun x => by rw [Complex.norm_real]; exact hW1 x)
  have hconj : ∀ s : ℝ, starRingEnd ℂ (cis s) = cis (-s) := fun s => by
    rw [N22_1Fin.cis_neg']
  -- inner products
  have hin : ∀ (A : Ω → ℂ) (B : Ω → ℂ) (hAm : MemLp A 2 P) (hBm : MemLp B 2 P),
      inner ℂ (hAm.toLp A) (hBm.toLp B) = ∫ x, B x * starRingEnd ℂ (A x) ∂P := by
    intro A B hAm hBm
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hAm.coeFn_toLp, hBm.coeFn_toLp] with x h1 h2
    rw [RCLike.inner_apply, h1, h2]
  -- the identity for one weight
  have key : ∀ (w : Ω → ℝ), Measurable w → (∀ x, |w x| ≤ 1) → FarG b P h T hT w →
      ∀ φ : Test b.U, Fr b φ → ∀ u ∈ rg (off b.U T hT),
      ∫ x, (w x : ℂ) * cis (h x φ - I.L u x) ∂P =
        ((Real.exp (-(‖u‖ ^ 2 / 2) + ⟪v φ, u⟫) : ℝ) : ℂ) * ∫ x, (w x : ℂ) * cis (h x φ) ∂P := by
    intro w hw hw1 hwf φ hφ u hu
    have h1 := FarG.ext I hA hw hw1 hwf hφ (neg_mem hu)
    rw [norm_neg, inner_neg_right, sub_neg_eq_add] at h1
    rw [← h1]
    refine integral_congr_ae ?_
    have h2 : (I.L (-u) : Ω → ℝ) =ᵐ[P] fun x => -I.L u x := by
      rw [map_neg]; exact Lp.coeFn_neg _
    filter_upwards [h2] with x hx
    rw [hx, sub_eq_add_neg, cis_add]
  let S := lpMeas ℂ ℂ (sees b h O) 2 P
  have hSc : IsClosed (S : Set (Lp ℂ 2 P)) := by
    have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
    exact isClosed_aestronglyMeasurable hle
  let c : ι → ℂ := fun φ => ((Real.exp (-(‖v φ.1‖ ^ 2 / 2)) : ℝ) : ℂ)
  have hres : ∀ {φ ψ : Test b.U}, Fr b φ → Fr b ψ → Fr b (ψ - φ) :=
    fun {φ ψ} h1 h2 => by
      rw [sub_eq_add_neg]; exact fr_add h2 (fr_neg h1)
  obtain ⟨g, hgS, hg⟩ := exists_of_split (E := Lp ℂ 2 P) (fun φ : ι => (hXm φ.1).toLp _)
    (fun φ : ι => (hYm φ.1).toLp _) c S hSc
    (fun φ => mem_lpMeas_iff_aestronglyMeasurable.2 ((hloc φ.1 φ.2).congr
      (hYm φ.1).coeFn_toLp.symm))
    (fun φ ψ => by
      rw [inner_sub_left, inner_smul_left, hin, hin, Complex.conj_ofReal]
      have e1 : ∫ x, Y ψ.1 x * starRingEnd ℂ (X φ.1 x) ∂P =
          ∫ x, ((1 : ℝ) : ℂ) * cis (h x (ψ.1 - φ.1) - I.L (v ψ.1) x) ∂P := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        show cis _ * starRingEnd ℂ (cis _) = ((1 : ℝ) : ℂ) * cis (h x (ψ.1 - φ.1) - _)
        rw [hconj, ← cis_add, Complex.ofReal_one, one_mul, map_sub]
        congr 1; ring
      have e2 : ∫ x, Y ψ.1 x * starRingEnd ℂ (Y φ.1 x) ∂P =
          ∫ x, ((1 : ℝ) : ℂ) * cis (h x (ψ.1 - φ.1) - I.L (v ψ.1 - v φ.1) x) ∂P := by
        rw [map_sub]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (I.L (v ψ.1)) (I.L (v φ.1))] with x hx
        show cis _ * starRingEnd ℂ (cis _) = ((1 : ℝ) : ℂ) * cis (h x (ψ.1 - φ.1) - _)
        rw [hconj, ← cis_add, Complex.ofReal_one, one_mul, map_sub, hx, Pi.sub_apply]
        congr 1; ring
      have hvs : v (ψ.1 - φ.1) = v ψ.1 - v φ.1 := by
        show rv _ _ = _
        rw [extC_sub, rv_sub hA]
      rw [e1, e2, key _ measurable_const (by simp) (F.far T hT) _ (hres φ.2 ψ.2) _ (hv _),
        key _ measurable_const (by simp) (F.far T hT) _ (hres φ.2 ψ.2) _ (sub_mem (hv _) (hv _)),
        ← mul_assoc, ← sub_mul, hvs, ← Complex.ofReal_mul, ← Real.exp_add, ← Complex.ofReal_sub]
      convert zero_mul _
      rw [Complex.ofReal_eq_zero, sub_eq_zero]
      congr 1
      rw [real_inner_self_eq_norm_sq, norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq,
        real_inner_comm]
      ring)
    (b := hWm.toLp _) (fun φ => by
      rw [inner_sub_left, inner_smul_left, hin, hin, Complex.conj_ofReal]
      have hn := fr_neg φ.2
      have hvn : v (-φ.1) = -v φ.1 := by
        show rv _ _ = _
        rw [extC_neg, rv_neg hA]
      have e1 : ∫ x, (W x : ℂ) * starRingEnd ℂ (X φ.1 x) ∂P =
          ∫ x, (W x : ℂ) * cis (h x (-φ.1)) ∂P := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        show _ * starRingEnd ℂ (cis _) = _ * cis (h x (-φ.1))
        rw [hconj, map_neg]
      have e2 : ∫ x, (W x : ℂ) * starRingEnd ℂ (Y φ.1 x) ∂P =
          ∫ x, (W x : ℂ) * cis (h x (-φ.1) - I.L (v (-φ.1)) x) ∂P := by
        rw [hvn, map_neg]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_neg (I.L (v φ.1))] with x hx
        show _ * starRingEnd ℂ (cis _) = _ * cis (h x (-φ.1) - _)
        rw [hconj, map_neg, hx, Pi.neg_apply]
        congr 2; ring
      rw [e1, e2, key W hW hW1 hf _ hn _ (hv _), ← mul_assoc, ← Complex.ofReal_mul,
        ← Real.exp_add, hvn, norm_neg, real_inner_self_eq_norm_sq, norm_neg]
      have : -(‖v φ.1‖ ^ 2 / 2) + (-(‖v φ.1‖ ^ 2 / 2) + ‖v φ.1‖ ^ 2) = 0 := by ring
      rw [this, Real.exp_zero, Complex.ofReal_one, one_mul, sub_self])
  -- back to conditional means
  have hgm : AEStronglyMeasurable[sees b h O] g P := mem_lpMeas_iff_aestronglyMeasurable.1 hgS
  have hgre : AEStronglyMeasurable[sees b h O] (fun x => (g x).re) P :=
    Complex.continuous_re.comp_aestronglyMeasurable hgm
  have hgi : Integrable g P := (Lp.memLp g).integrable (by norm_num)
  have hWi : Integrable W P := Integrable.of_bound hW.aestronglyMeasurable 1 (ae_of_all _ hW1)
  have hWc : Integrable (fun x => (W x : ℂ)) P := hWi.ofReal
  have hd : ∀ φ : Test b.U, Fr b φ → ∫ x, ((W x : ℂ) - g x) * cis (h x φ) ∂P = 0 :=
    fun φ hφ => by
      have h1 := hg ⟨-φ, fr_neg hφ⟩
      rw [L2.inner_def] at h1
      rw [← h1]
      refine integral_congr_ae ?_
      filter_upwards [(hXm (-φ)).coeFn_toLp, hWm.coeFn_toLp, Lp.coeFn_sub (hWm.toLp _) g]
        with x h2 h3 h4
      rw [RCLike.inner_apply, h4, Pi.sub_apply, h3]
      show _ = _ * starRingEnd ℂ ((hXm (-φ)).toLp _ x)
      rw [h2]
      show _ = _ * starRingEnd ℂ (cis _)
      rw [hconj, map_neg, neg_neg]
  have hci : ∀ φ : Test b.U, ∀ f : Ω → ℂ, Integrable f P →
      Integrable (fun x => f x * cis (h x φ)) P := fun φ f hf => by
    simp_rw [mul_comm (f _)]
    exact hf.bdd_mul (measurable_cis.comp (hev φ)).aestronglyMeasurable
      (ae_of_all _ fun x => (norm_cis _).le)
  have h0 := F.det (fun x => W x - (g x).re) (hWi.sub hgi.re) fun φ hφ => by
    have h1 := hd φ hφ
    have h2 := congrArg (starRingEnd ℂ) (hd (-φ) (fr_neg hφ))
    rw [← integral_conj, map_zero] at h2
    have h3 : ∀ x, ((W x - (g x).re : ℝ) : ℂ) * cis (h x φ) = (1 / 2 : ℂ) *
        (((W x : ℂ) - g x) * cis (h x φ) + starRingEnd ℂ (((W x : ℂ) - g x) * cis (h x (-φ)))) :=
      fun x => by
        rw [map_mul, hconj, map_neg, neg_neg, map_sub, Complex.conj_ofReal, Complex.ofReal_sub,
          Complex.re_eq_add_conj]
        ring
    simp_rw [h3]
    have hWg : Integrable (fun x => (W x : ℂ) - g x) P := hWc.sub hgi
    have i2 : Integrable (fun x => starRingEnd ℂ (((W x : ℂ) - g x) * cis (h x (-φ)))) P :=
      (LinearIsometryEquiv.integrable_comp_iff (Complex.conjLIE)).2 (hci _ _ hWg)
    rw [integral_const_mul, integral_add (hci _ _ hWg) i2, h1, h2, add_zero, mul_zero]
  have hoh : AEStronglyMeasurable[observed h] (fun x => (g x).re) P := hgre.mono (F.le O hO)
  have h4 : P[W | observed h] =ᵐ[P] fun x => (g x).re := by
    have h5 := condExp_sub hWi hgi.re (observed h)
    have h6 : P[fun x => (g x).re | observed h] =ᵐ[P] fun x => (g x).re :=
      condExp_of_aestronglyMeasurable' F.meas.comap_le hoh hgi.re
    have h7 : P[fun x => W x - (g x).re | observed h] =ᵐ[P]
      P[W | observed h] - P[fun x => (g x).re | observed h] := h5
    filter_upwards [h0, h6, h7] with x a1 a2 a3
    rw [a1, Pi.sub_apply, a2] at a3
    simp only [Pi.zero_apply] at a3
    linarith
  exact hgre.congr h4.symm

end IGBlueprint.Lib.N25_3Fin
