import IGBlueprint.Lib.N21_2FinField

/-! # Node 21.2: the joint law over a fixed record

For almost every ray `e₀`, the joint law at the time `s` over the record of `e₀` is the image of
the disk kernel at the word of `e₀`, by gluing the inward radial path to the past of `e₀`
(`ae_fibre`, `norm_integral_jt_le`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_2Fin

open N20_0

/-- Values at rational times. -/
def ratRead (y : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℂ)) : ℚ → ℝ × ℝ × ℂ :=
  fun q => (y.1 q, y.2.1 q, y.2.2 q)

theorem measurable_ratRead : Measurable ratRead :=
  Measurable.of_eval fun q => ((measurable_pi_apply (q : ℝ)).comp measurable_fst).prodMk
    (((measurable_pi_apply (q : ℝ)).comp measurable_snd.fst).prodMk
      ((measurable_pi_apply (q : ℝ)).comp measurable_snd.snd))

/-- The three paths determine a continuous ray, measurably. -/
theorem exists_readRay : ∃ T : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℂ) → PlaneRay, Measurable T ∧
    (∀ y, T y ∈ planeCont) ∧ ∀ e ∈ planeCont, T (triple e) = e := by
  let ev : RayCode → ℚ → ℝ × ℝ × ℂ := fun c q => c (q : ℝ)
  have hev : Measurable ev := Measurable.of_eval fun q => ContinuousMap.measurable_eval (q : ℝ)
  have hinj : Function.Injective ev := fun c c' h => by
    refine ContinuousMap.coe_injective ?_
    exact Continuous.ext_on Rat.denseRange_cast c.continuous c'.continuous (by
      rintro _ ⟨q, rfl⟩; exact congrFun h q)
  obtain ⟨g, hg, hge⟩ := (hev.measurableEmbedding hinj).exists_measurable_extend measurable_id
    fun _ => ⟨ContinuousMap.const ℝ (0, 0, 0)⟩
  refine ⟨fun y => decodeRay (g (ratRead y)), measurable_decodeRay.comp (hg.comp measurable_ratRead),
    fun y => decodeRay_cont _, fun e he => ?_⟩
  have h1 : ratRead (triple e) = ev (encodeRay e) := by
    funext q
    show (e.U q, e.X q, e.η q) = encodeRay e (q : ℝ)
    unfold encodeRay
    rw [dite_eq_left he]
    rfl
  show decodeRay (g (ratRead (triple e))) = e
  rw [h1, show g (ev (encodeRay e)) = encodeRay e from congrFun hge _, decode_encode he]

/-- A measurable reading of a continuous ray from its three paths. -/
def readRay : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℂ) → PlaneRay := exists_readRay.choose

theorem measurable_readRay : Measurable readRay := exists_readRay.choose_spec.1
theorem readRay_cont (y : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℂ)) : readRay y ∈ planeCont :=
  exists_readRay.choose_spec.2.1 y
theorem readRay_triple {e : PlaneRay} (he : e ∈ planeCont) : readRay (triple e) = e :=
  exists_readRay.choose_spec.2.2 e he

/-- The ray glued from a record at `s` and an inward path. -/
def glueRay (s : ℝ) (z : PlaneRecord × Radial) : PlaneRay := readRay (rayGlue s z)

theorem measurable_glueRay (s : ℝ) : Measurable (glueRay s) :=
  measurable_readRay.comp (measurable_rayGlue s)

theorem glueRay_eq {e : PlaneRay} (he : FineRay e) (hc : e ∈ planeCont) (ρ s : ℝ) :
    glueRay s (e.record ρ s, e.inward s) = e := by
  unfold glueRay
  rw [rayGlue_eq he]
  exact readRay_triple hc

/-- The glued ray fits the record and the inward path, at rational times. -/
def Fits (s : ℝ) (x : PlaneRecord × DiskPair) : Prop :=
  x.2.1 ∈ N21_3.Cset ∧ x.2.1.life = ⊤ ∧
  (∀ q : ℚ, (q : ℝ) ≤ s → (cis ((glueRay s (x.1, x.2.1)).U q), (glueRay s (x.1, x.2.1)).X q,
    (glueRay s (x.1, x.2.1)).η q) = x.1.2.1 q) ∧
  ∀ q : ℚ, ((glueRay s (x.1, x.2.1)).inward s).W (q : ℝ).toNNReal = x.2.1.W (q : ℝ).toNNReal ∧
    ∀ i, ((glueRay s (x.1, x.2.1)).inward s).V i (q : ℝ).toNNReal = x.2.1.V i (q : ℝ).toNNReal

theorem measurable_rayU (t : ℝ) : Measurable fun e : PlaneRay => e.U t :=
  (measurable_pi_apply t).comp measurable_planeU
theorem measurable_rayX (t : ℝ) : Measurable fun e : PlaneRay => e.X t :=
  (measurable_pi_apply t).comp measurable_planeX
theorem measurable_rayη (t : ℝ) : Measurable fun e : PlaneRay => e.η t :=
  (measurable_pi_apply t).comp measurable_planeη

theorem measurable_inwardW (s : ℝ) (u : ℝ≥0) : Measurable fun e : PlaneRay => (e.inward s).W u :=
  ((measurable_fracTurn.comp (measurable_rayU s)).neg).sub
    ((measurable_rayU (s + u)).sub (measurable_rayU s))

theorem measurable_inwardV (s : ℝ) (i : ℕ) (u : ℝ≥0) :
    Measurable fun e : PlaneRay => (e.inward s).V i u := by
  by_cases hi : i = 0
  · have : (fun e : PlaneRay => (e.inward s).V i u) = fun e => (e.inward s).W u - e.X (s + u) := by
      funext e
      show (if i = 0 then _ else (0 : ℝ)) = _
      rw [ite_eq_left hi]
      rfl
    rw [this]
    exact (measurable_inwardW s u).sub (measurable_rayX _)
  · have : (fun e : PlaneRay => (e.inward s).V i u) = fun _ => 0 := by
      funext e
      show (if i = 0 then _ else (0 : ℝ)) = _
      rw [ite_eq_right hi]
    rw [this]; exact measurable_const

theorem measurableSet_fits (s : ℝ) : MeasurableSet {x | Fits s x} := by
  have hg : Measurable fun x : PlaneRecord × DiskPair => glueRay s (x.1, x.2.1) :=
    (measurable_glueRay s).comp (measurable_fst.prodMk measurable_snd.fst)
  have h1 : MeasurableSet {x : PlaneRecord × DiskPair | x.2.1 ∈ N21_3.Cset} :=
    measurable_snd.fst N21_3.measurableSet_Cset
  have h2 : MeasurableSet {x : PlaneRecord × DiskPair | x.2.1.life = ⊤} :=
    (measurable_radlife.comp measurable_snd.fst) (measurableSet_singleton ⊤)
  have h3 : MeasurableSet {x : PlaneRecord × DiskPair | ∀ q : ℚ, (q : ℝ) ≤ s →
      (cis ((glueRay s (x.1, x.2.1)).U q), (glueRay s (x.1, x.2.1)).X q,
        (glueRay s (x.1, x.2.1)).η q) = x.1.2.1 q} := by
    simp only [ofPred_forall]
    refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => measurableSet_eq_fun ?_ ?_
    · exact (N21_2.continuous_cis.measurable.comp ((measurable_rayU q).comp hg)).prodMk
        (((measurable_rayX q).comp hg).prodMk ((measurable_rayη q).comp hg))
    · exact (measurable_pi_apply (q : ℝ)).comp measurable_fst.snd.fst
  have h4 : MeasurableSet {x : PlaneRecord × DiskPair | ∀ q : ℚ,
      ((glueRay s (x.1, x.2.1)).inward s).W (q : ℝ).toNNReal = x.2.1.W (q : ℝ).toNNReal ∧
      ∀ i, ((glueRay s (x.1, x.2.1)).inward s).V i (q : ℝ).toNNReal =
        x.2.1.V i (q : ℝ).toNNReal} := by
    simp only [ofPred_forall, ofPred_and]
    refine MeasurableSet.iInter fun q => MeasurableSet.inter ?_ (MeasurableSet.iInter fun i => ?_)
    · exact measurableSet_eq_fun ((measurable_inwardW s _).comp hg)
        ((measurable_radW _).comp measurable_snd.fst)
    · exact measurableSet_eq_fun ((measurable_inwardV s i _).comp hg)
        ((measurable_radV i _).comp measurable_snd.fst)
  exact h1.inter (h2.inter (h3.inter h4))

theorem inward_mem_Cset {e : PlaneRay} (h : e ∈ planeCont) (s : ℝ) : e.inward s ∈ N21_3.Cset := by
  have hU := h.1.1
  have hX := h.2
  have hW : Continuous (e.inward s).W :=
    continuous_const.sub ((hU.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
  refine ⟨hW, fun i => ?_⟩
  by_cases hi : i = 0
  · have : (e.inward s).V i = fun u : ℝ≥0 => (e.inward s).W u - e.X (s + u) := by
      funext u
      show (if i = 0 then _ else (0 : ℝ)) = _
      rw [ite_eq_left hi]
      rfl
    rw [this]
    exact hW.sub (hX.comp (continuous_const.add NNReal.continuous_coe))
  · have : (e.inward s).V i = fun _ => 0 := by
      funext u
      show (if i = 0 then _ else (0 : ℝ)) = _
      rw [ite_eq_right hi]
    rw [this]; exact continuous_const

theorem fits_toBase {e : PlaneRay} (he : FineRay e) (hc : e ∈ planeCont) (ρ s : ℝ) (k : DiskField) :
    Fits s (e.record ρ s, (e.inward s, k)) := by
  unfold Fits
  simp only [glueRay_eq he hc]
  refine ⟨inward_mem_Cset hc s, rfl, fun q hq => ?_, fun q => ⟨trivial, fun _ => trivial⟩⟩
  show _ = (cis (e.U (min (q : ℝ) s)), e.X (min (q : ℝ) s), e.η (min (q : ℝ) s))
  rw [min_eq_left hq]

/-- Rational times are dense in the past of `s`. -/
theorem eq_past_of_rat {Y : Type} [TopologicalSpace Y] [T2Space Y] {f g : ℝ → Y} (hf : Continuous f)
    (hg : Continuous g) {s : ℝ} (h : ∀ q : ℚ, (q : ℝ) ≤ s → f q = g q) : ∀ t ≤ s, f t = g t := by
  have h1 : ∀ t < s, f t = g t := fun t ht => by
    by_contra hne
    have hO : IsOpen ({u | f u ≠ g u} ∩ Iio s) := (isOpen_ne_fun hf hg).inter isOpen_Iio
    obtain ⟨q, hq1, hq2⟩ := Rat.denseRange_cast.exists_mem_open hO ⟨t, hne, ht⟩
    exact hq1 (h q (le_of_lt hq2))
  intro t ht
  rcases ht.lt_or_eq with h2 | rfl
  · exact h1 t h2
  · have hc : closure (Iio t) ⊆ {u | f u = g u} :=
      closure_minimal (fun u hu => h1 u hu) (isClosed_eq hf hg)
    rw [closure_Iio] at hc
    exact hc self_mem_Iic

theorem initial_of_past {e e₀ : PlaneRay} {s : ℝ} (hU : cis (e.U s) = cis (e₀.U s))
    (hX : e.X s = e₀.X s) (ρ : ℝ) : e.initial ρ s = e₀.initial ρ s := by
  unfold PlaneRay.initial PlaneRay.v PlaneRay.w fracTurn
  rw [hU, hX]

theorem record_of_past {e e₀ : PlaneRay} {s : ℝ}
    (h : ∀ t ≤ s, (cis (e.U t), e.X t, e.η t) = (cis (e₀.U t), e₀.X t, e₀.η t)) (ρ : ℝ) :
    e.record ρ s = e₀.record ρ s := by
  have hs := h s le_rfl
  simp only [Prod.mk.injEq] at hs
  unfold PlaneRay.record
  rw [initial_of_past hs.1 hs.2.1 ρ]
  have : e.past s = e₀.past s := funext fun t => h (min t s) (min_le_right _ _)
  rw [this]

/-- The glued ray has the given record and the given inward path. -/
theorem Fits.spec {e₀ : PlaneRay} (hc : e₀ ∈ planeCont) {ρ s : ℝ} {x : DiskPair}
    (h : Fits s (e₀.record ρ s, x)) :
    (glueRay s (e₀.record ρ s, x.1)).record ρ s = e₀.record ρ s ∧
      (∀ t ≤ s, (glueRay s (e₀.record ρ s, x.1)).η t = e₀.η t) ∧
      (glueRay s (e₀.record ρ s, x.1)).inward s = x.1 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [] at h1 h2 h3 h4
  set e' := glueRay s (e₀.record ρ s, x.1)
  have hc' : e' ∈ planeCont := readRay_cont _
  have h5 : ∀ t ≤ s, (cis (e'.U t), e'.X t, e'.η t) = (cis (e₀.U t), e₀.X t, e₀.η t) := by
    refine eq_past_of_rat ?_ ?_ fun q hq => (h3 q hq).trans ?_
    · exact (N21_2.continuous_cis.comp hc'.1.1).prodMk (hc'.2.prodMk hc'.1.2)
    · exact (N21_2.continuous_cis.comp hc.1.1).prodMk (hc.2.prodMk hc.1.2)
    · show (cis (e₀.U (min (q : ℝ) s)), e₀.X (min (q : ℝ) s), e₀.η (min (q : ℝ) s)) = _
      rw [min_eq_left hq]
  refine ⟨record_of_past h5 ρ, fun t ht => (Prod.mk.inj (Prod.mk.inj (h5 t ht)).2).2, ?_⟩
  have hI := inward_mem_Cset hc' s
  have hd : DenseRange fun q : ℚ => (q : ℝ).toNNReal :=
    (Function.Surjective.denseRange fun u : ℝ≥0 => ⟨(u : ℝ), Real.toNNReal_coe⟩).comp
      Rat.denseRange_cast continuous_real_toNNReal
  have hW : (e'.inward s).W = x.1.W := Continuous.ext_on hd hI.1 h1.1 (by
    rintro _ ⟨q, rfl⟩; exact (h4 q).1)
  have hV : (e'.inward s).V = x.1.V := funext fun i => Continuous.ext_on hd (hI.2 i) (h1.2 i) (by
    rintro _ ⟨q, rfl⟩; exact (h4 q).2 i)
  have hl : (e'.inward s).life = x.1.life := h2.symm
  show e'.inward s = x.1
  rcases hx : x.1 with ⟨W, V, l⟩
  rw [hx] at hW hV hl
  rcases hy : e'.inward s with ⟨W', V', l'⟩
  rw [hy] at hW hV hl
  simp only [] at hW hV hl
  rw [hW, hV, hl]

section Fibre

variable {p : Seed} [hg : Fact p.good]
variable {L : CircleWord → Measure DiskPair} (K : Kernel CircleWord DiskPair) [IsMarkovKernel K]

/-- **The joint law over the record of almost every ray.** -/
theorem ae_fibre (hL : DiskKernels p.q p.b p.C L) (hK : ∀ a : CircleWord, a.ordered → K a = L a)
    (s : ℝ) {Q : PlaneRay × DiskField → Prop} (hQ : ∀ᵐ x ∂jt K p s, Q x) :
    ∀ᵐ e₀ ∂p.rayLaw, FineRay e₀ ∧ e₀ ∈ planeCont ∧ ∀ᵐ x ∂K (e₀.initial p.ρ s),
      let e' := glueRay s (e₀.record p.ρ s, x.1)
      FineRay e' ∧ Q (e', x.2) ∧ e'.record p.ρ s = e₀.record p.ρ s ∧
        (∀ t ≤ s, e'.η t = e₀.η t) ∧ e'.inward s = x.1 := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null
    (ae_iff.1 (hQ.and (ae_jt K s (ae_fine hg.out))))
  have hNa : ∀ᵐ x ∂jt K p s, x ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  have hgm : Measurable fun x : PlaneRecord × DiskPair => (glueRay s (x.1, x.2.1), x.2.2) :=
    ((measurable_glueRay s).comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd
  have hBm : MeasurableSet {x : PlaneRecord × DiskPair | Fits s x ∧
      (glueRay s (x.1, x.2.1), x.2.2) ∉ N} := (measurableSet_fits s).inter (hgm hNm.compl)
  have h1 : ∀ᵐ x ∂baseLaw K p s, Fits s x ∧ (glueRay s (x.1, x.2.1), x.2.2) ∉ N := by
    rw [← jt_base K hL hK s]
    refine (ae_map_iff (aem_toBase K s) hBm).2 ?_
    filter_upwards [hNa, ae_jt K s (ae_fine hg.out), ae_jt K s (ae_cont hg.out)] with x hx hf hc
    refine ⟨fits_toBase hf hc p.ρ s x.2, ?_⟩
    show (glueRay s (x.1.record p.ρ s, x.1.inward s), x.2) ∉ N
    rw [glueRay_eq hf hc]
    exact hx
  have h2 := ae_of_ae_map (aem_record hg.out aemeasurable_const) (Measure.ae_ae_of_ae_compProd h1)
  filter_upwards [h2, ae_fine hg.out, ae_cont hg.out] with e₀ he₀ hf hc
  refine ⟨hf, hc, ?_⟩
  have h3 : ∀ᵐ x ∂K (e₀.initial p.ρ s), Fits s (e₀.record p.ρ s, x) ∧
    (glueRay s (e₀.record p.ρ s, x.1), x.2) ∉ N := he₀
  refine h3.mono fun x hx => ?_
  have h4 := not_not.1 fun h => hx.2 (hN h)
  have h5 := hx.1.spec hc
  exact ⟨h4.2, h4.1, h5.1, h5.2.1, h5.2.2⟩

/-- An integral over the joint law is close to a constant when it is so over almost every record. -/
theorem norm_integral_jt_le (hL : DiskKernels p.q p.b p.C L)
    (hK : ∀ a : CircleWord, a.ordered → K a = L a) (s : ℝ) {f : PlaneRay × DiskField → ℂ}
    (hf : AEStronglyMeasurable f (jt K p s)) (hb : ∀ x, ‖f x‖ ≤ 1) {c : ℂ} {ε : ℝ}
    (h : ∀ᵐ e₀ ∂p.rayLaw,
      ‖(∫ x, f (glueRay s (e₀.record p.ρ s, x.1), x.2) ∂K (e₀.initial p.ρ s)) - c‖ ≤ ε) :
    ‖(∫ x, f x ∂jt K p s) - c‖ ≤ ε := by
  let f' : PlaneRay × DiskField → ℂ := hf.mk f
  have hf' : StronglyMeasurable f' := hf.stronglyMeasurable_mk
  have hgm : Measurable fun x : PlaneRecord × DiskPair => (glueRay s (x.1, x.2.1), x.2.2) :=
    ((measurable_glueRay s).comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd
  let F : PlaneRecord × DiskPair → ℂ := fun x => f' (glueRay s (x.1, x.2.1), x.2.2)
  have hF : StronglyMeasurable F := hf'.comp_measurable hgm
  have hFb : ∀ᵐ x ∂baseLaw K p s, ‖F x‖ ≤ 1 := by
    rw [← jt_base K hL hK s]
    refine (ae_map_iff (aem_toBase K s) (measurableSet_le hF.norm.measurable measurable_const)).2 ?_
    filter_upwards [hf.ae_eq_mk, ae_jt K s (ae_fine hg.out), ae_jt K s (ae_cont hg.out)] with x hx hfi hc
    show ‖f' (glueRay s (x.1.record p.ρ s, x.1.inward s), x.2)‖ ≤ 1
    rw [glueRay_eq hfi hc]
    exact (congrArg norm hx).symm.trans_le (hb x)
  have hFi : Integrable F (baseLaw K p s) := Integrable.of_bound hF.aestronglyMeasurable 1 hFb
  have h1 : (∫ x, f x ∂jt K p s) = ∫ x, F x ∂baseLaw K p s := by
    rw [← jt_base K hL hK s, integral_map (aem_toBase K s) hF.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [hf.ae_eq_mk, ae_jt K s (ae_fine hg.out), ae_jt K s (ae_cont hg.out)] with x hx hfi hc
    show f x = f' (glueRay s (x.1.record p.ρ s, x.1.inward s), x.2)
    rw [glueRay_eq hfi hc]
    exact hx
  have h2 : (∫ x, F x ∂baseLaw K p s) =
      ∫ e₀, (∫ x, F (e₀.record p.ρ s, x) ∂K (e₀.initial p.ρ s)) ∂p.rayLaw := by
    have h3 := Measure.integral_compProd hFi
    refine h3.trans ?_
    exact integral_map (aem_record hg.out aemeasurable_const)
      (hF.integral_kernel_prod_right' (κ := wordK K)).aestronglyMeasurable
  have h4 : ∀ᵐ e₀ ∂p.rayLaw, ‖(∫ x, F (e₀.record p.ρ s, x) ∂K (e₀.initial p.ρ s)) - c‖ ≤ ε := by
    filter_upwards [h, ae_fibre K hL hK s hf.ae_eq_mk] with e₀ he₀ hx
    refine le_trans (le_of_eq ?_) he₀
    congr 2
    exact integral_congr_ae (hx.2.2.mono fun x hx => hx.2.1.symm)
  have hi : Integrable (fun e₀ : PlaneRay => ∫ x, F (e₀.record p.ρ s, x) ∂K (e₀.initial p.ρ s))
      p.rayLaw := by
    have h5 := (hF.integral_kernel_prod_right' (κ := wordK K)).aestronglyMeasurable.comp_aemeasurable
      (aem_record (p := p) hg.out (τ := fun _ => s) aemeasurable_const)
    refine Integrable.of_bound h5 (‖c‖ + ε) (h4.mono fun e₀ he₀ => ?_)
    have := norm_le_norm_add_norm_sub' (∫ x, F (e₀.record p.ρ s, x) ∂K (e₀.initial p.ρ s)) c
    exact this.trans (add_le_add_right (by rwa [norm_sub_rev] at he₀ ⊢) _)
  rw [h1, h2]
  have h6 : (∫ e₀, (∫ x, F (e₀.record p.ρ s, x) ∂K (e₀.initial p.ρ s)) ∂p.rayLaw) - c =
      ∫ e₀, ((∫ x, F (e₀.record p.ρ s, x) ∂K (e₀.initial p.ρ s)) - c) ∂p.rayLaw := by
    rw [integral_sub hi (integrable_const c)]
    simp
  rw [h6]
  refine (norm_integral_le_of_norm_le_const h4).trans (le_of_eq ?_)
  simp

end Fibre

end IGBlueprint.Lib.N21_2Fin
