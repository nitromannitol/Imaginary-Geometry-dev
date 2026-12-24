import IGBlueprint.Lib.PrintedP10c
import IGBlueprint.Lib.N56_9FinMap
import IGBlueprint.Lib.N65_4FinAsm
import IGBlueprint.Lib.N67_1FinUnq
import IGBlueprint.Lib.N49_5FinAsm

/-!
# Theorems 4.1 and 4.6 of Imaginary Geometry IV: the statements in the domain

The counterflow line and its two sides are carried from the cover to a Jordan domain `D` by the map
`Φ = translate z ∘ F ∘ coneProjection`.

* `p10d_line`: the line and its two sides in `D`;
* `p10d_images`: the two sides in the cover are a measurable function of their images in `D`;
* `p10d_given`: the conditional law given these images, chamber by chamber;
* `p10d_shape`: the shape of the two sides in the cover.

`Side.right` is the left side of the print (angle `π/2`), `Side.left` is the right side of the print
(angle `3π/2`). The sides are conditioned on as curves, not as point sets.

What stays less than the print: after the first hit of the boundary the sides are followed only as
local walks; the boundaries of the lift are described only in the cover; the boundary data are those
of the words which `ConeProfile.good` allows.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

open IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

private instance : Countable Side :=
  Function.Injective.countable (f := fun s : Side => decide (s = .left)) (by
    intro a b h
    cases a <;> cases b <;> simp at h ⊢)

/-! ### A conditional law given the two sides -/

/-- An almost sure property of the two sides holds for almost every value under their law, and the
conditional law given a value lives on the disk pairs which have these sides. -/
private theorem sides_fibre {P : Measure DiskPair} [IsFiniteMeasure P] {F : DiskPair → BankPair}
    {κ : BankPair → Measure DiskPair} (h : Given P F id κ) {Q : BankPair → Prop}
    (hQ : ∀ᵐ x ∂P, Q (F x)) : ∀ᵐ Z ∂P.map F, Q Z ∧ ∀ᵐ x ∂κ Z, F x = Z := by
  obtain ⟨hF, -, hκ, hprob, hdis⟩ := h
  set g := hF.mk F with hg
  have hgm : Measurable g := hF.measurable_mk
  have hmap : P.map F = P.map g := Measure.map_congr hF.ae_eq_mk
  rw [hmap] at hκ hprob ⊢
  set k := hκ.mk κ with hk
  have hkm : Measurable k := hκ.measurable_mk
  have hkk : ∀ᵐ Z ∂P.map g, κ Z = k Z := hκ.ae_eq_mk
  have hQg : ∀ᵐ x ∂P, Q (g x) ∧ F x = g x := by
    filter_upwards [hQ, hF.ae_eq_mk] with x a b
    refine ⟨?_, b⟩
    rwa [← show F x = g x from b]
  -- the measurable hull of the failure set
  set N := toMeasurable P {x | ¬(Q (g x) ∧ F x = g x)} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : P N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 hQg
  have key : ∀ B : Set DiskPair, MeasurableSet B → ∀ A : Set BankPair, MeasurableSet A →
      P (g ⁻¹' A ∩ B) = ∫⁻ Z in A, k Z B ∂P.map g := by
    intro B hB A hA
    have h1 := hdis A B hA hB
    have h2 : P {ω | F ω ∈ A ∧ id ω ∈ B} = P (g ⁻¹' A ∩ B) := by
      refine measure_congr ?_
      filter_upwards [hF.ae_eq_mk] with x e
      show (F x ∈ A ∧ x ∈ B) = (g x ∈ A ∧ x ∈ B)
      rw [show F x = g x from e]
    have e1 : ∫⁻ Z in A, k Z B ∂P.map g = ∫⁻ x in g ⁻¹' A, k (g x) B ∂P :=
      setLIntegral_map hA (show Measurable (fun Z => k Z B) from (Measure.measurable_coe hB).comp hkm) hgm
    rw [← h2, h1, e1]
    have h3 : (F ⁻¹' A : Set DiskPair) =ᵐ[P] g ⁻¹' A := by
      filter_upwards [hF.ae_eq_mk] with x e
      show (F x ∈ A) = (g x ∈ A)
      rw [show F x = g x from e]
    rw [setLIntegral_congr h3]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hF.ae_eq_mk, ae_of_ae_map hgm.aemeasurable hkk] with x e e'
    rw [show F x = g x from e, e']
  have h0 : ∀ᵐ Z ∂P.map g, k Z N = 0 := by
    have h1 := key N hNm univ MeasurableSet.univ
    rw [preimage_univ, univ_inter, hN0, setLIntegral_univ] at h1
    exact (lintegral_eq_zero_iff ((Measure.measurable_coe hNm).comp hkm)).1 h1.symm
  have hfib : ∀ᵐ Z ∂P.map g, k Z (g ⁻¹' {Z}ᶜ) = 0 := by
    have hdiag : MeasurableSet {q : BankPair × DiskPair | g q.2 ≠ q.1} :=
      (measurableSet_eq_fun (hgm.comp measurable_snd) measurable_fst).compl
    have hpair : Measurable (fun x : DiskPair => (g x, x)) := hgm.prodMk measurable_id
    have hsub : ∀ A : Set BankPair, MeasurableSet A → ∀ B : Set DiskPair, MeasurableSet B →
        (P.map (fun x => (g x, x))) (A ×ˢ B) = ∫⁻ Z in A, k Z B ∂P.map g := by
      intro A hA B hB
      rw [Measure.map_apply hpair (hA.prod hB)]
      exact key B hB A hA
    have hprobk : ∀ᵐ Z ∂P.map g, IsProbabilityMeasure (k Z) := by
      filter_upwards [hprob, hkk] with Z a b
      rwa [← b]
    -- a version of the kernel which is finite everywhere
    let k' : Kernel BankPair DiskPair :=
      ⟨fun Z => if k Z univ = 1 then k Z else P.map (fun x => x) , by
        refine Measurable.ite ?_ hkm measurable_const
        exact ((Measure.measurable_coe MeasurableSet.univ).comp hkm) (measurableSet_singleton 1)⟩
    have hk' : ∀ᵐ Z ∂P.map g, k' Z = k Z := by
      filter_upwards [hprobk] with Z a
      show (if k Z univ = 1 then k Z else _) = k Z
      rw [ite_eq_left a.measure_univ]
    have : IsSFiniteKernel k' := by
      have : IsFiniteKernel k' := by
        refine ⟨⟨max 1 (P univ), max_lt ENNReal.one_lt_top (measure_lt_top _ _), fun Z => ?_⟩⟩
        show (if k Z univ = 1 then k Z else P.map (fun x => x)) univ ≤ _
        split_ifs with e
        · rw [e]; exact le_max_left _ _
        · rw [show (fun x : DiskPair => x) = id from rfl, Measure.map_id]; exact le_max_right _ _
      infer_instance
    have hcomp : P.map (fun x => (g x, x)) = (P.map g) ⊗ₘ k' := by
      refine Measure.ext_prod fun {A B} hA hB => ?_
      rw [hsub A hA B hB, Measure.compProd_apply_prod hA hB]
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hk'] with Z e
      rw [e]
    have h1 : (P.map (fun x => (g x, x))) {q | g q.2 ≠ q.1} = 0 := by
      rw [Measure.map_apply hpair hdiag]
      simp
    rw [hcomp, Measure.compProd_apply hdiag] at h1
    have h2 := (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hdiag)).1 h1
    filter_upwards [h2, hk'] with Z a b
    rw [b] at a
    exact a
  have hprobk : ∀ᵐ Z ∂P.map g, IsProbabilityMeasure (k Z) := by
    filter_upwards [hprob, hkk] with Z a b
    rwa [← b]
  filter_upwards [h0, hfib, hprobk, hkk] with Z a b c d
  have h1 : k Z (N ∪ g ⁻¹' {Z}ᶜ) = 0 := measure_union_null a b
  have h4 : ∀ᵐ x ∂k Z, x ∉ N ∪ g ⁻¹' {Z}ᶜ := measure_eq_zero_iff_ae_notMem.1 h1
  have h5 : ∀ x, x ∉ N ∪ g ⁻¹' {Z}ᶜ → g x = Z ∧ Q (g x) ∧ F x = g x := by
    intro x hx
    rw [mem_union, not_or] at hx
    refine ⟨by simpa using hx.2, ?_⟩
    by_contra h
    exact hx.1 (subset_toMeasurable _ _ h)
  constructor
  · obtain ⟨x, hx⟩ := h4.exists
    obtain ⟨e, hq, -⟩ := h5 x hx
    rwa [e] at hq
  · rw [d]
    filter_upwards [h4] with x hx
    obtain ⟨e, -, e'⟩ := h5 x hx
    exact e'.trans e

/-! ### The lift and its two sides -/

/-- What the shape gives for the lift and the two sides. -/
private structure Lifted (p : ConeProfile) (x : DiskPair) (Z : BankPair) : Prop where
  start : (p.lift x).start = pole
  finish : (p.lift x).finish = pt 0
  sub : (p.lift x).trace ⊆ closure half
  cont : ContinuousOn coneProjection (p.lift x).trace
  map : (p.lift x).map coneProjection = x.1.path
  closed : Z.closed = coverFill (p.lift x).trace
  sides : ∀ s, (Z s).Simple ∧ (Z s).start = pt 0 ∧ (Z s).finish = pole ∧ (Z s).trace ⊆ closure half ∧
    ContinuousOn (coverDisk Complex.I) (Z s).trace
  inFill : ∀ s, (Z s).trace ⊆ (p.lift x).trace

private theorem side_rim (Z : BankPair) (s : Side) : (Z s).trace ⊆ Z.rim := by
  cases s
  · exact subset_union_left
  · exact subset_union_right

private theorem frontier_fill {A : Set Sph} (hA : IsClosed A) : frontier (coverFill A) ⊆ A := by
  unfold coverFill
  rw [frontier_compl]
  intro y hy
  by_contra h
  have : LocallyConnectedSpace Sph := inferInstance
  have hCo : IsOpen (connectedComponentIn Aᶜ (north (-1))) := hA.isOpen_compl.connectedComponentIn
  have hyC : y ∉ connectedComponentIn Aᶜ (north (-1)) := fun hc => hy.2 (by rwa [hCo.interior_eq])
  have ho : IsOpen (connectedComponentIn Aᶜ y) := hA.isOpen_compl.connectedComponentIn
  obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hy.1 _ ho (mem_connectedComponentIn h)
  apply hyC
  rw [connectedComponentIn_eq hw2, ← connectedComponentIn_eq hw1]
  exact mem_connectedComponentIn h

private theorem lifted (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r) :
    ∀ᵐ x ∂p.markedLaw, Lifted p x (p.banks x) := by
  have hs : ∀ᵐ x ∂p.markedLaw, p.shape x (p.banks x) :=
    ((n72_1 p hp hr).2.1 (fun _ _ => univ) (fun _ _ _ _ _ => ae_of_all _ fun _ => mem_univ _)).mono
      fun _ hx => hx.1
  filter_upwards [hs, p10c_components p hp hr] with x h hc
  obtain ⟨-, -, -, hcont, hmap⟩ := hc
  obtain ⟨⟨-, hstart, hsub, -, -, -⟩, hfin, henc, hFc, -⟩ := h
  obtain ⟨hord, hclosed, hZsub, -⟩ := henc
  have hrim : frontier (p.banks x).closed = (p.banks x).rim := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hfr⟩ := hord
    exact hfr
  have hsides := hord.1
  refine ⟨hstart, hfin, hsub, hcont, hmap, hclosed, fun s => ?_, fun s => ?_⟩
  · have hZ : ((p.banks x) s).trace ⊆ (p.banks x).closed := (side_rim _ s).trans subset_union_right
    exact ⟨(hsides s).1, (hsides s).2.1.trans hfin, (hsides s).2.2.trans hstart, hZ.trans hZsub,
      hFc.mono hZ⟩
  · refine (side_rim _ s).trans ?_
    rw [← hrim, hclosed]
    exact frontier_fill (N62_6Fin.trace_compact (p.lift x)).isClosed

/-- **The shape of the two sides in the cover.** -/
theorem p10d_shape (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r) :
    ∀ᵐ x ∂p.markedLaw, p.shape x (p.banks x) :=
  ((n72_1 p hp hr).2.1 (fun _ _ => univ) (fun _ _ _ _ _ => ae_of_all _ fun _ => mem_univ _)).mono
    fun _ hx => hx.1

/-! ### The map to the domain -/

private theorem cone_closure : MapsTo coneProjection (closure half) (closure disc) := by
  intro y hy
  rw [Lib.N46_1.closure_disc]
  rcases Lib.N29_5.closure_half ▸ hy with rfl | ⟨w, hw, rfl⟩
  · rw [Lib.N72_7Fin.cone_pole]
    exact ⟨1, by simp, rfl⟩
  · by_cases h0 : w = 0
    · subst h0
      rw [Lib.N72_5Fin.cone_zero]
      exact ⟨0, by simp, rfl⟩
    · rw [Lib.N72_6Fin.cone_pt h0]
      refine ⟨_, ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp, ← Real.exp_zero, Real.exp_le_exp]
      have h4 : (coverTurn w).re = -w.im / Complex.normSq w := by
        simp [coverTurn, Complex.div_re, neg_div]
      rw [h4]
      exact div_nonpos_of_nonpos_of_nonneg (by simpa using hw) (Complex.normSq_nonneg _)

private theorem cone_measurable : Measurable coneProjection :=
  Lib.N17_2Rev.continuous_dilation_neg_one.measurable.comp
    (measurable_of_continuousOn_compl_singleton (pt 0) fun _ hx =>
      (Lib.N56_9Fin.continuousAt_coverDisk Complex.I hx).continuousWithinAt)

private theorem cone_side {c : Curve} (h : ContinuousOn (coverDisk Complex.I) c.trace) :
    ContinuousOn coneProjection c.trace :=
  Lib.N17_2Rev.continuous_dilation_neg_one.comp_continuousOn h

private theorem neg_neg_sph (y : Sph) : dilation (-1) (dilation (-1) y) = y := by
  induction y using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show pt (((-1 : ℝ) : ℂ) * (((-1 : ℝ) : ℂ) * z)) = pt z
    congr 1
    push_cast
    ring

private theorem inv_cont {f : Sph → Sph} {K : Set Sph} (hK : IsCompact K) (hf : ContinuousOn f K)
    (hi : InjOn f K) : ContinuousOn (Function.invFunOn f K) (f '' K) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨f '' (K ∩ t), ((hK.inter_right ht).image_of_continuousOn (hf.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, x, hx, rfl⟩
    rw [mem_preimage, hi.leftInvOn_invFunOn hx] at hy
    exact ⟨⟨x, ⟨hx, hy⟩, rfl⟩, x, hx, rfl⟩
  · rintro ⟨⟨x, ⟨hx, hxt⟩, rfl⟩, -⟩
    refine ⟨?_, x, hx, rfl⟩
    rwa [mem_preimage, hi.leftInvOn_invFunOn hx]

/-- The properties of the two sides which the next lemmas use. -/
private def Sided (Z : BankPair) : Prop :=
  ∀ s, (Z s).Simple ∧ (Z s).start = pt 0 ∧ (Z s).finish = pole ∧ (Z s).trace ⊆ closure half ∧
    ContinuousOn (coverDisk Complex.I) (Z s).trace

/-- The images of the sides determine the sides. -/
private theorem images_injective {Ψ : SphereMap} (hΨ : ContinuousOn Ψ (closure disc))
    (hΨi : InjOn Ψ (closure disc)) {Z Z' : BankPair} (h : Sided Z) (h' : Sided Z')
    (e : (fun s => (Z s).map (Ψ ∘ coneProjection)) = fun s => (Z' s).map (Ψ ∘ coneProjection)) :
    Z = Z' := by
  funext s
  set g := Function.invFunOn Ψ (closure disc) with hg
  have hK : IsCompact (closure disc) := isClosed_closure.isCompact
  have hgc : ContinuousOn g (Ψ '' closure disc) := inv_cont hK hΨ hΨi
  have key : ∀ c : Curve, c.trace ⊆ closure half → ContinuousOn (coverDisk Complex.I) c.trace →
      (c.map (Ψ ∘ coneProjection)).map g = c.map coneProjection ∧
      (c.map coneProjection).map (toOut Complex.I ∘ dilation (-1)) = c.map (coverOut Complex.I) := by
    intro c hsub hc
    have hcc := cone_side hc
    have hm : MapsTo coneProjection c.trace (closure disc) := fun y hy => cone_closure (hsub hy)
    have hΦc : ContinuousOn (Ψ ∘ coneProjection) c.trace := hΨ.comp hcc hm
    have hout : Continuous (toOut Complex.I ∘ dilation (-1)) :=
      (Lib.N49_5Fin.toOut_cont (show Complex.I ∈ H by show (0:ℝ) < Complex.I.im; simp)).comp
        Lib.N17_2Rev.continuous_dilation_neg_one
    constructor
    · rw [Lib.N67_1Fin.map_map' hΦc (hgc.mono (by
        rintro _ ⟨y, hy, rfl⟩; exact ⟨_, hm hy, rfl⟩))]
      refine Lib.N17_2Chart.map_congr subset_rfl fun y hy => ?_
      exact hΨi.leftInvOn_invFunOn (hm hy)
    · rw [Lib.N67_1Fin.map_map' hcc hout.continuousOn]
      refine Lib.N17_2Chart.map_congr subset_rfl fun y _ => ?_
      show toOut Complex.I (dilation (-1) (dilation (-1) (coverDisk Complex.I y))) = _
      rw [neg_neg_sph]
      rfl
  obtain ⟨hs, h0, h1, hsub, hc⟩ := h s
  obtain ⟨hs', h0', h1', hsub', hc'⟩ := h' s
  have ec : (Z s).map coneProjection = (Z' s).map coneProjection := by
    rw [← (key _ hsub hc).1, ← (key _ hsub' hc').1]
    exact congrArg (fun c : Curve => c.map g) (congrFun e s)
  have eo : (Z s).map (coverOut Complex.I) = (Z' s).map (coverOut Complex.I) := by
    rw [← (key _ hsub hc).2, ← (key _ hsub' hc').2, ec]
  have hI : Complex.I ∈ H := by show (0:ℝ) < Complex.I.im; simp
  have off : ∀ c : Curve, c.Simple → c.start = pt 0 → ∀ r ∈ Ioc (0:ℝ) 1, c.run r ≠ pt 0 := by
    intro c hcs hc0 r hr hbad
    have := hcs (show r ∈ unitInterval from ⟨hr.1.le, hr.2⟩) (show (0:ℝ) ∈ unitInterval from
      ⟨le_rfl, zero_le_one⟩) (hbad.trans hc0.symm)
    exact hr.1.ne' this
  have k : ∀ c : Curve, ContinuousOn (coverDisk Complex.I) c.trace → ContinuousOn (coverOut Complex.I) c.trace :=
    fun c hcc => (Lib.N49_5Fin.toOut_cont hI).comp_continuousOn hcc
  exact Lib.N67_1Fin.lift_fin hI hs hs' (off _ hs h0) (off _ hs' h0') (k _ hc) (k _ hc') eo
    (show (Z s).finish = (Z' s).finish from h1.trans h1'.symm)

/-- The images of the sides are a measurable function of the sides. -/
private theorem images_measurable {Ψ : SphereMap} (hΨ : ContinuousOn Ψ (closure disc))
    {μ : Measure BankPair} (h : ∀ᵐ Z ∂μ, Sided Z) :
    AEMeasurable (fun Z : BankPair => fun s => (Z s).map (Ψ ∘ coneProjection)) μ := by
  set Ψ' : SphereMap := (closure disc).piecewise Ψ (fun _ => pt 0) with hΨ'
  have hm : Measurable (Ψ' ∘ coneProjection) :=
    (hΨ.measurable_piecewise continuousOn_const isClosed_closure.measurableSet).comp cone_measurable
  have hon : ∀ c : Curve, c.trace ⊆ closure half → ∀ y ∈ c.trace,
      (Ψ' ∘ coneProjection) y = (Ψ ∘ coneProjection) y := by
    intro c hc y hy
    show Ψ' (coneProjection y) = Ψ (coneProjection y)
    exact piecewise_eq_of_mem _ _ _ (cone_closure (hc hy))
  have h1 : ∀ s : Side, AEMeasurable (fun Z : BankPair => (Z s).map (Ψ' ∘ coneProjection)) μ := by
    intro s
    refine Lib.N56_9Fin.aem_map hm (measurable_pi_apply s).aemeasurable (h.mono fun Z hZ => ?_)
    obtain ⟨-, -, -, hsub, hc⟩ := hZ s
    refine ContinuousOn.congr (hΨ.comp (cone_side hc) fun y hy => cone_closure (hsub hy)) ?_
    exact fun y hy => hon _ hsub y hy
  refine (aemeasurable_pi_iff.2 h1).congr (h.mono fun Z hZ => ?_)
  funext s
  exact Lib.N17_2Chart.map_congr subset_rfl (hon _ (hZ s).2.2.2.1)

private theorem chart_map {V : Window} {F : SphereMap} (hF : Extended F disc (onSphere V))
    (hFi : InjOn F (closure disc)) (z : ℂ) :
    ContinuousOn (translate z ∘ F) (closure disc) ∧ InjOn (translate z ∘ F) (closure disc) := by
  refine ⟨(Lib.N30_2Trace.continuous_translate z).comp_continuousOn hF.2, Function.Injective.comp_injOn ?_ hFi⟩
  intro u v h
  exact (Option.map_injective (add_left_injective z)) h

/-! ### The three theorems -/

/-- **The line and its two sides in the domain.** -/
theorem p10d_line (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r)
    (V : Window) (f g : ℂ → ℂ) (a : ℂ → ℝ)
    (hc : (InteriorChart.mk dWin V f g a).good)
    (F : SphereMap) (hF : Extended F disc (onSphere V)) (hFi : InjOn F (closure disc))
    (hFf : EqOn F (atInfinity f) disc) (z : ℂ) :
    let Φ : SphereMap := translate z ∘ F ∘ coneProjection
    let D : Region := translate z '' onSphere V
    ∀ᵐ x ∂p.markedLaw,
      let Z := p.banks x
      let Y := x.1.path.map (translate z ∘ F)
      Y.start = translate z (F (pt 1)) ∧ Y.finish = pt z ∧ (∀ t ∈ unitInterval, Y.run t ∈ closure D) ∧
      ContinuousOn Φ (p.lift x).trace ∧ (p.lift x).map Φ = Y ∧
      (∀ s, Φ '' (Z s).trace ⊆ Y.trace) ∧ Y.trace ⊆ Φ '' Z.closed := by
  intro Φ D
  filter_upwards [lifted p hp hr] with x h
  intro Z Y
  obtain ⟨hΨ, -⟩ := chart_map hF hFi z
  set Ψ : SphereMap := translate z ∘ F with hΨdef
  have hm : MapsTo coneProjection (p.lift x).trace (closure disc) := fun y hy => cone_closure (h.sub hy)
  have hΦc : ContinuousOn Φ (p.lift x).trace := hΨ.comp h.cont hm
  have hmapΦ : (p.lift x).map Φ = Y := by
    show (p.lift x).map (Ψ ∘ coneProjection) = x.1.path.map Ψ
    rw [← h.map, Lib.N67_1Fin.map_map' h.cont (hΨ.mono hm.image_subset)]
  have htr : x.1.path.trace = coneProjection '' (p.lift x).trace := by
    rw [← h.map, N62_6Fin.trace_map' h.cont]
  have hpc : x.1.path.trace ⊆ closure disc := htr ▸ hm.image_subset
  have hΨp : ContinuousOn Ψ x.1.path.trace := hΨ.mono hpc
  have hYtr : Y.trace = Φ '' (p.lift x).trace := by
    rw [← hmapΦ, N62_6Fin.trace_map' hΦc]
  have hstart : x.1.path.start = pt 1 := by
    rw [← h.map, N62_6Fin.start_map' h.cont, h.start, Lib.N72_7Fin.cone_pole]
  have hfinish : x.1.path.finish = pt 0 := by
    rw [← h.map, N62_6Fin.finish_map' h.cont, h.finish, Lib.N72_5Fin.cone_zero]
  have h00 : pt 0 ∈ disc := ⟨0, Metric.mem_ball_self one_pos, rfl⟩
  refine ⟨?_, ?_, fun t ht => ?_, hΦc, hmapΦ, fun s => ?_, ?_⟩
  · show (x.1.path.map Ψ).start = _
    rw [N62_6Fin.start_map' hΨp, hstart]
    rfl
  · show (x.1.path.map Ψ).finish = _
    rw [N62_6Fin.finish_map' hΨp, hfinish]
    show translate z (F (pt 0)) = pt z
    rw [hFf h00]
    show pt (f 0 + z) = pt z
    rw [show f 0 = 0 from hc.2.2.1, zero_add]
  · have h1 : Y.run t ∈ Y.trace := mem_image_of_mem _ ht
    have h2 : Y.trace = Ψ '' x.1.path.trace := N62_6Fin.trace_map' hΨp
    have hD : D = Ψ '' disc := by
      show translate z '' onSphere V = _
      rw [hΨdef, image_comp, hF.1.2.2.1.image_eq]
    rw [h2] at h1
    rw [hD]
    exact hΨ.image_closure (image_mono hpc h1)
  · rw [hYtr]
    exact image_mono (h.inFill s)
  · rw [hYtr]
    refine image_mono ?_
    show (p.lift x).trace ⊆ (p.banks x).closed
    rw [h.closed]
    intro y hy hbad
    exact connectedComponentIn_subset _ _ hbad hy

/-- **The two sides in the cover are a function of their images in the domain.** -/
theorem p10d_images (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r)
    (V : Window) (f g : ℂ → ℂ) (a : ℂ → ℝ)
    (hc : (InteriorChart.mk dWin V f g a).good)
    (F : SphereMap) (hF : Extended F disc (onSphere V)) (hFi : InjOn F (closure disc))
    (hFf : EqOn F (atInfinity f) disc) (z : ℂ) :
    let Φ : SphereMap := translate z ∘ F ∘ coneProjection
    Recovers p.markedLaw (fun x s => (p.banks x s).map Φ) p.banks := by
  intro Φ
  have : IsProbabilityMeasure p.markedLaw := Lib.N72_8Fin.prob hp (Lib.N72_8Fin.low hp hr)
  obtain ⟨hb, -, κ, hκ, -⟩ := n72_1 p hp hr
  obtain ⟨hΨ, hΨi⟩ := chart_map hF hFi z
  set images : BankPair → BankPair := fun Z s => (Z s).map Φ with himages
  have hQ : ∀ᵐ Z ∂p.markedLaw.map p.banks, Sided Z :=
    (sides_fibre hκ ((lifted p hp hr).mono fun x h => (show Sided (p.banks x) from h.sides))).mono
      fun _ h => h.1
  have hmeas : AEMeasurable images (p.markedLaw.map p.banks) := images_measurable hΨ hQ
  set A := hmeas.mk images with hA
  have hAm : Measurable A := hmeas.measurable_mk
  have hAe : images =ᵐ[p.markedLaw.map p.banks] A := hmeas.ae_eq_mk
  have h1 := Lib.N65_4Fin.recovers_of (P := p.markedLaw.map p.banks) (A := A) (f := fun Z => Z) hAm
    measurable_id.aemeasurable (G := {Z | Sided Z ∧ images Z = A Z}) (by
      filter_upwards [hQ, hAe] with Z h1 h2
      exact ⟨h1, h2⟩) (by
      rintro Z ⟨hz, e⟩ Z' ⟨hz', e'⟩ h
      exact images_injective hΨ hΨi hz hz' (e.trans (h.trans e'.symm)))
  obtain ⟨-, f0, hf0, hfe⟩ := h1
  have hX : ∀ᵐ x ∂p.markedLaw, A (p.banks x) = images (p.banks x) :=
    ae_of_ae_map hb (hAe.mono fun _ h => h.symm)
  refine ⟨(hAm.comp_aemeasurable hb).congr hX, f0, hf0, ?_⟩
  filter_upwards [hX, ae_of_ae_map hb hfe] with x e e'
  show f0 (images (p.banks x)) = p.banks x
  rw [← e]
  exact e'

/-- **The conditional law given the images of the two sides.** -/
theorem p10d_given (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r)
    (V : Window) (f g : ℂ → ℂ) (a : ℂ → ℝ)
    (hc : (InteriorChart.mk dWin V f g a).good)
    (F : SphereMap) (hF : Extended F disc (onSphere V)) (hFi : InjOn F (closure disc))
    (hFf : EqOn F (atInfinity f) disc) (z : ℂ) :
    let Φ : SphereMap := translate z ∘ F ∘ coneProjection
    let D : Region := translate z '' onSphere V
    Conditional p.markedLaw (fun x s => (p.banks x s).map Φ) id fun W J =>
      ∃ Z : BankPair, (∀ s, (Z s).map Φ = W s) ∧ (∀ᵐ x ∂J, p.banks x = Z) ∧
      ∃ h : Chamber → SphereMap, ∃ γ : Chamber → DiskPair → Curve,
        (∀ C ∈ Z.disks, Z.fits C (h C) ∧
          (¬TracesCircle (h C) →
            let G : SphereMap := Φ ∘ h C ∘ exchange
            IsComp (D \ ((W .left).trace ∪ (W .right).trace)) (Φ '' C.U) ∧
            IsUniformization G half (Φ '' C.U) ∧
            G (pt 0) = Φ C.enter ∧ G pole = Φ C.leave ∧
            HasLawOn J (γ C) (criticalLaw p.K) ∧
            ∀ᵐ x ∂J, (γ C x).trace ⊆ closure half ∧ ContinuousOn Φ (C.piece (p.lift x)).trace ∧
              ContinuousOn G (γ C x).trace ∧ (C.piece (p.lift x)).map Φ = (γ C x).map G)) ∧
        iIndepFun (fun C : {C : Chamber // C ∈ Z.disks ∧ ¬TracesCircle (h C)} => γ C.val) J := by
  intro Φ D
  have : IsProbabilityMeasure p.markedLaw := Lib.N72_8Fin.prob hp (Lib.N72_8Fin.low hp hr)
  obtain ⟨κ, hκ, hR⟩ := p10c_jordan p hp hr V f g a hc F hF hFi hFf z
  obtain ⟨hXm, g0, hg0, hg0e⟩ := p10d_images p hp hr V f g a hc F hF hFi hFf z
  obtain ⟨hΨ, -⟩ := chart_map hF hFi z
  set images : BankPair → BankPair := fun Z s => (Z s).map Φ with himages
  set X : DiskPair → BankPair := fun x => images (p.banks x) with hXdef
  have hXm' : AEMeasurable X p.markedLaw := hXm
  have hg0e' : ∀ᵐ x ∂p.markedLaw, g0 (X x) = p.banks x := hg0e
  have hb : AEMeasurable p.banks p.markedLaw := hκ.1
  have hmap : p.markedLaw.map p.banks = (p.markedLaw.map X).map g0 := by
    rw [AEMeasurable.map_map_of_aemeasurable hg0.aemeasurable hXm']
    exact (Measure.map_congr hg0e').symm
  have hall : ∀ᵐ Z ∂p.markedLaw.map p.banks, Sided Z ∧ ∀ᵐ x ∂κ Z, p.banks x = Z :=
    sides_fibre hκ ((lifted p hp hr).mono fun x h => (show Sided (p.banks x) from h.sides))
  have hmeas : AEMeasurable images (p.markedLaw.map p.banks) :=
    images_measurable hΨ (hall.mono fun _ h => h.1)
  set A := hmeas.mk images with hA
  have hAm : Measurable A := hmeas.measurable_mk
  have hAe : images =ᵐ[p.markedLaw.map p.banks] A := hmeas.ae_eq_mk
  have hXA : ∀ᵐ x ∂p.markedLaw, X x = A (p.banks x) := ae_of_ae_map hb hAe
  obtain ⟨-, -, hκm, hprob, hdis⟩ := hκ
  refine ⟨fun W => κ (g0 W), ⟨hXm', aemeasurable_id, ?_, ?_, ?_⟩, ?_⟩
  · rw [hmap] at hκm
    exact hκm.comp_measurable hg0
  · rw [hmap] at hprob
    exact ae_of_ae_map hg0.aemeasurable hprob
  · intro S B hS hB
    have e1 : {x | X x ∈ S ∧ id x ∈ B} =ᵐ[p.markedLaw] {x | p.banks x ∈ A ⁻¹' S ∧ id x ∈ B} := by
      filter_upwards [hXA] with x e
      show (X x ∈ S ∧ x ∈ B) = (A (p.banks x) ∈ S ∧ x ∈ B)
      rw [e]
    have e2 : (p.banks ⁻¹' (A ⁻¹' S) : Set DiskPair) =ᵐ[p.markedLaw] X ⁻¹' S := by
      filter_upwards [hXA] with x e
      show (A (p.banks x) ∈ S) = (X x ∈ S)
      rw [e]
    rw [measure_congr e1, hdis _ B (hAm hS) hB, setLIntegral_congr e2]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hg0e'] with x e
    rw [e]
  · have hW : ∀ᵐ W ∂p.markedLaw.map X, A (g0 W) = W := by
      refine (ae_map_iff hXm' (measurableSet_eq_fun (hAm.comp hg0) measurable_id)).2 ?_
      filter_upwards [hg0e', hXA] with x e e'
      show A (g0 (X x)) = X x
      rw [e, ← e']
    have hZ : ∀ᵐ Z ∂p.markedLaw.map p.banks, images Z = A Z ∧ (Sided Z ∧ ∀ᵐ x ∂κ Z, p.banks x = Z) ∧
        (∃ h : Chamber → SphereMap, ∃ γ : Chamber → DiskPair → Curve,
          (∀ C ∈ Z.disks, Z.fits C (h C) ∧
            (¬TracesCircle (h C) →
              let G : SphereMap := Φ ∘ h C ∘ exchange
              IsComp (D \ Φ '' Z.rim) (Φ '' C.U) ∧ IsUniformization G half (Φ '' C.U) ∧
              G (pt 0) = Φ C.enter ∧ G pole = Φ C.leave ∧
              HasLawOn (κ Z) (γ C) (criticalLaw p.K) ∧
              ∀ᵐ x ∂κ Z, (γ C x).trace ⊆ closure half ∧ ContinuousOn Φ (C.piece (p.lift x)).trace ∧
                ContinuousOn G (γ C x).trace ∧ (C.piece (p.lift x)).map Φ = (γ C x).map G)) ∧
          iIndepFun (fun C : {C : Chamber // C ∈ Z.disks ∧ ¬TracesCircle (h C)} => γ C.val) (κ Z)) := by
      filter_upwards [hAe, hall, hR] with Z h1 h2 h3
      exact ⟨h1, h2, h3⟩
    rw [hmap] at hZ
    filter_upwards [hW, ae_of_ae_map hg0.aemeasurable hZ] with W hw hz
    obtain ⟨hz1, ⟨hzQ, hzfib⟩, h, γ, hC, hind⟩ := hz
    have himg : images (g0 W) = W := hz1.trans hw
    refine ⟨g0 W, fun s => congrFun himg s, hzfib, h, γ, fun C hCm => ⟨(hC C hCm).1, fun ht => ?_⟩, hind⟩
    intro G
    obtain ⟨h1, h2⟩ := (hC C hCm).2 ht
    refine ⟨?_, h2⟩
    have htr : ∀ s, (W s).trace = Φ '' ((g0 W) s).trace := by
      intro s
      obtain ⟨-, -, -, hsub, hcc⟩ := hzQ s
      have hΦc : ContinuousOn Φ ((g0 W) s).trace :=
        hΨ.comp (cone_side hcc) fun y hy => cone_closure (hsub hy)
      rw [← congrFun himg s]
      exact N62_6Fin.trace_map' hΦc
    rw [htr, htr, ← image_union]
    exact h1

end IGBlueprint.PrintedIV
