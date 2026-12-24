import IGBlueprint.Lib.N11_4TfdCrv
import IGBlueprint.Lib.N11_4TfdBnd

/-! # Node 11.4, the Borel choice of the third gate (4): the test of a gate is a Borel condition

For a family of charts `F a` and flanks `c a`: each clause of `Test` for a fixed gate is measurable in `a`. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfd
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tfa IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
open IGBlueprint.Lib.N11_4Tch (dst dst_nonneg dst_cont dst_zero meas_zero)

local instance : BorelSpace Sph := ⟨rfl⟩
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] IGBlueprint.curveTopology

variable {α : Type} [MeasurableSpace α] {J : Junction} {N : Set Sph} {Q : Side → Set Sph} {ε : ℝ}

/-- A measurable family of charts and flanks. -/
structure Fm (J : Junction) (F : α → SphereMap) (c : α → Side → Curve) : Prop where
  meas : ∀ x, Measurable fun a => F a x
  cont : ∀ a, ContinuousOn (F a) (closure half)
  hol : ∀ a, Hol (F a)
  far : ∀ a, F a pole = farPt J
  cur : Measurable c

/-! ## What the gate keeps off -/

/-- The core, in the plane. -/
def Dc (J : Junction) (N : Set Sph) (g : Side → Curve) : Set ℂ := vt J '' N ∪ ⋃ t, range (fp J (g t))

theorem vN_cpt (hF : Fat J N Q) : IsCompact (vt J '' N) :=
  hF.closed.isCompact.image_of_continuousOn fun _ hp =>
    (vt_at J fun e => far_lev J 5 (e ▸ subset_closure (hF.near hp))).continuousWithinAt

theorem Dc_cpt (hF : Fat J N Q) (g : Side → Curve) : IsCompact (Dc J N g) :=
  (vN_cpt hF).union (isCompact_iUnion fun t => isCompact_range (fp_cont J (g t)))

theorem Dc_core {g : Side → Curve} {z : ℂ} : z ∈ Dc J N g ↔ ∃ q ∈ core J N g, vt J q = z := by
  constructor
  · rintro (⟨q, hq, rfl⟩ | h)
    · exact ⟨q, Or.inl hq, rfl⟩
    · obtain ⟨t, h⟩ := mem_iUnion.1 h
      obtain ⟨q, hq, e⟩ := (vt_first J).2 h
      exact ⟨q, Or.inr (mem_iUnion.2 ⟨t, hq⟩), e⟩
  · rintro ⟨q, hq | hq, rfl⟩
    · exact Or.inl ⟨q, hq, rfl⟩
    · obtain ⟨t, hq⟩ := mem_iUnion.1 hq
      exact Or.inr (mem_iUnion.2 ⟨t, (vt_first J).1 ⟨q, hq, rfl⟩⟩)

theorem not_off (hF : Fat J N Q) {g : Side → Curve} {p : Sph} :
    p ∉ off J N ε g ↔ p ∈ closure (lev J 11) ∧ ∃ d ∈ Dc J N g, ‖vt J p - d‖ ≤ ε := by
  unfold off
  rw [mem_union, not_or, notMem_compl_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    by_contra h1
    push Not at h1
    refine h ?_
    rcases (Dc J N g).eq_empty_or_nonempty with h2 | h2
    · refine ⟨ε + 1, lt_add_one ε, fun q hq => ?_⟩
      have : vt J q ∈ Dc J N g := Dc_core.2 ⟨q, hq, rfl⟩
      rw [h2] at this
      exact absurd this (notMem_empty _)
    · obtain ⟨d, hd, hm⟩ := (Dc_cpt hF g).exists_isMinOn h2 (f := fun d => ‖vt J p - d‖) (by fun_prop)
      exact ⟨_, h1 d hd, fun q hq => hm (Dc_core.2 ⟨q, hq, rfl⟩)⟩
  · rintro ⟨d, hd, h⟩ ⟨η, hη, h1⟩
    obtain ⟨q, hq, rfl⟩ := Dc_core.1 hd
    exact absurd ((h1 q hq).trans h) (not_le.2 hη)

theorem tp_cont : Continuous fun z : ℂ => J.e.turn (pt z) := (turn_cont J.e).comp OnePoint.continuous_coe

theorem off_open (hF : Fat J N Q) (g : Side → Curve) : IsOpen (off J N ε g) := by
  rw [← isClosed_compl_iff]
  have e : (off J N ε g)ᶜ = (fun x : ℂ × ℂ => J.e.turn (pt x.1)) ''
      ((closedBall 0 (Real.exp (11 * J.L)) ×ˢ Dc J N g) ∩ {x | J.e.turn (pt x.1) ∈ closure (lev J 11) ∧ ‖x.1 - x.2‖ ≤ ε}) := by
    ext p
    rw [mem_compl_iff, not_off hF]
    constructor
    · rintro ⟨h, d, hd, h1⟩
      obtain ⟨h2, h3⟩ := lev_cl J h
      exact ⟨(vt J p, d), ⟨⟨mem_closedBall_zero_iff.2 h3, hd⟩, ⟨h2 ▸ h, h1⟩⟩, h2.symm⟩
    · rintro ⟨⟨w, d⟩, ⟨h1, h2, h3⟩, rfl⟩
      refine ⟨h2, d, h1.2, ?_⟩
      show ‖vt J (J.e.turn (pt w)) - d‖ ≤ ε
      rwa [vt_turn]
  rw [e]
  refine ((((isCompact_closedBall _ _).prod (Dc_cpt hF g)).inter_right ?_).image (tp_cont.comp continuous_fst)).isClosed
  exact (isClosed_closure.preimage (tp_cont.comp continuous_fst)).inter (isClosed_le (continuous_fst.sub continuous_snd).norm continuous_const)

/-- Whether a compact piece of the chart comes close to a compact family of points of the plane. -/
theorem hit_meas {F : α → SphereMap} {c : α → Side → Curve} (H : Fm J F c) {C : Set Sph} (hC : IsCompact C) (hCh : C ⊆ closure half)
    {K : Type} [TopologicalSpace K] [CompactSpace K] [SecondCountableTopology K] {h : α → K → ℂ} (hm : ∀ l, Measurable fun a => h a l)
    (hc : ∀ a, Continuous (h a)) : MeasurableSet {a | ∃ k ∈ C, F a k ∈ closure (lev J 11) ∧ ∃ l, ‖vt J (F a k) - h a l‖ ≤ ε} := by
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  have : CompactSpace (closedBall (0 : ℂ) (Real.exp (11 * J.L))) := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have h1 := meas_zero (α := α) (K := C × closedBall (0 : ℂ) (Real.exp (11 * J.L)) × K)
    (G := fun a x => dist (F a x.1) (J.e.turn (pt x.2.1)) + dst (closure (lev J 11)) (J.e.turn (pt x.2.1)) + max (‖(x.2.1 : ℂ) - h a x.2.2‖ - ε) 0)
    (fun a x => add_nonneg (add_nonneg dist_nonneg (dst_nonneg _ _)) (le_max_right _ _))
    (fun x => (((H.meas _).dist measurable_const).add measurable_const).add (((measurable_const.sub (hm _)).norm.sub_const _).max measurable_const))
    (fun a => by
      have e1 : Continuous fun x : C × closedBall (0 : ℂ) (Real.exp (11 * J.L)) × K => F a x.1 :=
        ((H.cont a).comp_continuous continuous_subtype_val fun k => hCh k.2).comp continuous_fst
      have e0 : Continuous fun x : C × closedBall (0 : ℂ) (Real.exp (11 * J.L)) × K => (x.2.1 : ℂ) := continuous_subtype_val.comp continuous_snd.fst
      have e2 : Continuous fun x : C × closedBall (0 : ℂ) (Real.exp (11 * J.L)) × K => J.e.turn (pt x.2.1) := tp_cont.comp e0
      have e3 : Continuous fun x : C × closedBall (0 : ℂ) (Real.exp (11 * J.L)) × K => h a x.2.2 := (hc a).comp continuous_snd.snd
      exact ((e1.dist e2).add ((dst_cont _).comp e2)).add (((e0.sub e3).norm.sub continuous_const).max continuous_const))
  convert h1 using 1
  ext a
  constructor
  · rintro ⟨k, hk, h2, l, h3⟩
    obtain ⟨h4, h5⟩ := lev_cl J h2
    refine ⟨(⟨k, hk⟩, ⟨vt J (F a k), mem_closedBall_zero_iff.2 h5⟩, l), ?_⟩
    show dist (F a k) (J.e.turn (pt (vt J (F a k)))) + dst (closure (lev J 11)) (J.e.turn (pt (vt J (F a k)))) + max (‖vt J (F a k) - h a l‖ - ε) 0 = 0
    rw [← h4, dist_self, (dst_zero isClosed_closure).2 h2, max_eq_right (sub_nonpos.2 h3)]
    norm_num
  · rintro ⟨⟨k, w, l⟩, h2⟩
    have n1 := dist_nonneg (x := F a k) (y := J.e.turn (pt w))
    have n2 := dst_nonneg (closure (lev J 11)) (J.e.turn (pt w))
    have n3 := le_max_right (‖(w : ℂ) - h a l‖ - ε) 0
    have h2' : dist (F a k) (J.e.turn (pt w)) + dst (closure (lev J 11)) (J.e.turn (pt w)) + max (‖(w : ℂ) - h a l‖ - ε) 0 = 0 := h2
    have h3 : F a k = J.e.turn (pt w) := dist_le_zero.1 (by linarith)
    have h4 : J.e.turn (pt w) ∈ closure (lev J 11) := (dst_zero isClosed_closure).1 (by linarith)
    refine ⟨k, k.2, h3 ▸ h4, l, ?_⟩
    rw [h3, vt_turn]
    linarith [le_max_left (‖(w : ℂ) - h a l‖ - ε) 0]

theorem sub_meas (hF : Fat J N Q) {F : α → SphereMap} {c : α → Side → Curve} (H : Fm J F c) {C : Set Sph} (hC : IsCompact C)
    (hCh : C ⊆ closure half) : MeasurableSet {a | C ⊆ F a ⁻¹' off J N ε (c a)} := by
  have : CompactSpace (vt J '' N) := isCompact_iff_compactSpace.1 (vN_cpt hF)
  have h1 := hit_meas (ε := ε) H hC hCh (h := fun _ (l : vt J '' N) => (l : ℂ)) (fun _ => measurable_const) fun _ => continuous_subtype_val
  have h2 := fun t => hit_meas (ε := ε) H hC hCh (h := fun a (l : unitInterval) => fp J (c a t) l)
    (fun l => fp_meas J ((measurable_pi_apply t).comp H.cur) l) fun a => fp_cont J _
  have e : {a | C ⊆ F a ⁻¹' off J N ε (c a)} = ({a | ∃ k ∈ C, F a k ∈ closure (lev J 11) ∧ ∃ l : vt J '' N, ‖vt J (F a k) - l‖ ≤ ε} ∪
      ⋃ t, {a | ∃ k ∈ C, F a k ∈ closure (lev J 11) ∧ ∃ l : unitInterval, ‖vt J (F a k) - fp J (c a t) l‖ ≤ ε})ᶜ := by
    ext a
    rw [mem_compl_iff, ← not_iff_not, not_not]
    show ¬ C ⊆ F a ⁻¹' off J N ε (c a) ↔ _
    rw [not_subset]
    constructor
    · rintro ⟨k, hk, h⟩
      obtain ⟨h3, d, hd | hd, h4⟩ := (not_off hF).1 h
      · exact Or.inl ⟨k, hk, h3, ⟨d, hd⟩, h4⟩
      · obtain ⟨t, l, rfl⟩ := mem_iUnion.1 hd
        exact Or.inr (mem_iUnion.2 ⟨t, k, hk, h3, l, h4⟩)
    · rintro (⟨k, hk, h3, l, h4⟩ | h)
      · exact ⟨k, hk, (not_off hF).2 ⟨h3, l, Or.inl l.2, h4⟩⟩
      · obtain ⟨t, k, hk, h3, l, h4⟩ := mem_iUnion.1 h
        exact ⟨k, hk, (not_off hF).2 ⟨h3, _, Or.inr (mem_iUnion.2 ⟨t, l, rfl⟩), h4⟩⟩
  rw [e]
  exact (h1.union (.iUnion h2)).compl

theorem pre_rel (hF : Fat J N Q) {f : SphereMap} (hf : ContinuousOn f (closure half)) (g : Side → Curve) :
    ∃ V, IsOpen V ∧ closure half ∩ f ⁻¹' off J N ε g = closure half ∩ V := by
  obtain ⟨V, hV, e⟩ := continuousOn_iff'.1 hf _ (off_open (ε := ε) hF g)
  exact ⟨V, hV, by rw [inter_comm, e, inter_comm]⟩

theorem clear_meas (hF : Fat J N Q) {F : α → SphereMap} {c : α → Side → Curve} (H : Fm J F c) {K : Type} [TopologicalSpace K]
    [TopologicalSpace.SeparableSpace K] {x : K → Sph} (hx : Continuous x) (hxh : ∀ k, x k ∈ closure half) :
    MeasurableSet {a | ∀ k, x k ∉ Wc J N ε (c a) (F a)} := by
  refine meas_all (fun a => ?_) fun k => (meas_comp (fun a => pre_rel hF (H.cont a) _) (fun C hC hCh => sub_meas hF H hC hCh) _ _).compl
  obtain ⟨V, hV, e⟩ := pre_rel (ε := ε) hF (H.cont a) (c a)
  obtain ⟨W, hW, e2⟩ := comp_open hV pole
  have e3 : {k | x k ∉ Wc J N ε (c a) (F a)} = (x ⁻¹' W)ᶜ := by
    ext k
    show x k ∉ connectedComponentIn (closure half ∩ F a ⁻¹' off J N ε (c a)) pole ↔ x k ∉ W
    rw [e, e2, mem_inter_iff, and_iff_right (hxh k)]
  rw [e3]
  exact (hW.preimage hx).isClosed_compl

/-! ## The other clauses -/

theorem in_meas {F : α → SphereMap} {c : α → Side → Curve} (H : Fm J F c) {C : Set Sph} (hC : IsClosed C) {K : Type} [TopologicalSpace K]
    [TopologicalSpace.SeparableSpace K] {x : K → Sph} (hx : Continuous x) (hxh : ∀ k, x k ∈ closure half) : MeasurableSet {a | ∀ k, F a (x k) ∈ C} :=
  meas_all (fun a => hC.preimage ((H.cont a).comp_continuous hx hxh)) fun _ => H.meas _ hC.measurableSet

theorem front_closed (c : Curve) : IsClosed (front J c) := by
  by_cases h : c.run (ti J 8 c) ∉ lev J 8
  · have e : front J c = (fun u : unitInterval => c.run u) '' {u : unitInterval | max (ti J 8 c - u) 0 + max (u - ti J 11 c) 0 = 0} := by
      ext p
      rw [mem_front, and_iff_right h]
      exact ⟨fun ⟨u, h1, h2⟩ => ⟨u, h2, h1⟩, fun ⟨u, h2, h1⟩ => ⟨u, h1, h2⟩⟩
    rw [e]
    refine ((isClosed_eq ?_ continuous_const).isCompact.image ((N17_2Window.continuous_run c).comp continuous_subtype_val)).isClosed
    fun_prop
  · rw [eq_empty_of_forall_notMem fun p hp => h ((mem_front J).1 hp).1]
    exact isClosed_empty

theorem rail_meas {F : α → SphereMap} {c : α → Side → Curve} (H : Fm J F c) (t : Side) {K : Type} [TopologicalSpace K]
    [TopologicalSpace.SeparableSpace K] {x : K → Sph} (hx : Continuous x) (hxh : ∀ k, x k ∈ closure half) :
    MeasurableSet {a | ∀ k, F a (x k) ∈ front J (c a t)} := by
  have hct : Measurable fun a => c a t := (measurable_pi_apply t).comp H.cur
  refine meas_all (fun a => (front_closed _).preimage ((H.cont a).comp_continuous hx hxh)) fun k => ?_
  have h8 := (ti_meas J 8).comp hct
  have h11 := (ti_meas J 11).comp hct
  have h1 := meas_zero (α := α) (K := unitInterval)
    (G := fun a u => dist ((c a t).run u) (F a (x k)) + (max (ti J 8 (c a t) - u) 0 + max (u - ti J 11 (c a t)) 0))
    (fun a u => add_nonneg dist_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _)))
    (fun u => ((N11_4Tch.meas_run hct u).dist (H.meas _)).add (((h8.sub_const _).max measurable_const).add ((h11.const_sub _).max measurable_const)))
    (fun a => (((N17_2Window.continuous_run _).comp continuous_subtype_val).dist continuous_const).add (by fun_prop))
  have h2 : MeasurableSet {a | (c a t).run (ti J 8 (c a t)) ∉ lev J 8} :=
    (run_meas hct h8 fun a => ti_mem J 8 _) (lev_open J 8).measurableSet.compl
  convert h2.inter h1 using 1
  ext a
  show _ ↔ _ ∧ _
  rw [show (a ∈ {a | F a (x k) ∈ front J (c a t)}) = (F a (x k) ∈ front J (c a t)) from rfl, mem_front]
  refine and_congr_right fun _ => exists_congr fun u => ?_
  rw [add_eq_zero_iff_of_nonneg dist_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _)), dist_eq_zero]

/-- The line outside an interval, with the point at infinity. -/
def far2 (A B : ℝ) : Set Sph := {p | p = pole ∨ ∃ y : ℝ, (y ≤ A ∨ B ≤ y) ∧ p = realPt y}

theorem far2_closed (A B : ℝ) : IsClosed (far2 A B) := by
  rw [← isOpen_compl_iff]
  have e : (far2 A B)ᶜ = pt '' {z : ℂ | z.im = 0 ∧ (z.re ≤ A ∨ B ≤ z.re)}ᶜ := by
    ext p
    constructor
    · intro h
      induction p using OnePoint.rec with
      | infty => exact absurd (Or.inl rfl) h
      | coe z =>
        refine ⟨z, fun hz => h (Or.inr ⟨z.re, hz.2, ?_⟩), rfl⟩
        exact congrArg pt (Complex.ext rfl hz.1)
    · rintro ⟨z, hz, rfl⟩ (h | ⟨y, hy, h⟩)
      · exact OnePoint.coe_ne_infty z h
      · obtain rfl : z = (y : ℂ) := OnePoint.coe_injective h
        exact hz ⟨Complex.ofReal_im y, by rwa [Complex.ofReal_re]⟩
  rw [e]
  refine OnePoint.isOpenEmbedding_coe.isOpenMap _ (IsClosed.isOpen_compl (self := ?_))
  exact (isClosed_eq Complex.continuous_im continuous_const).inter
    ((isClosed_le Complex.continuous_re continuous_const).union (isClosed_le continuous_const Complex.continuous_re))

theorem outer_meas (hF : Fat J N Q) {F : α → SphereMap} {c : α → Side → Curve} (H : Fm J F c) (A B : ℝ) :
    MeasurableSet {a | ∀ y : ℝ, y ≤ A ∨ B ≤ y → F a (realPt y) ∉ N} := by
  have : CompactSpace (far2 A B) := isCompact_iff_compactSpace.1 (far2_closed A B).isCompact
  have hh : ∀ k : far2 A B, (k : Sph) ∈ closure half := by
    rintro ⟨k, rfl | ⟨y, -, rfl⟩⟩
    exacts [N1_1.pole_mem_closure_half, N2_9.realPt_mem_closure_half y]
  have h1 := meas_zero (α := α) (K := far2 A B) (G := fun a k => dst N (F a k)) (fun _ _ => dst_nonneg _ _)
    (fun k => (dst_cont N).measurable.comp (H.meas _)) fun a => (dst_cont N).comp ((H.cont a).comp_continuous continuous_subtype_val hh)
  convert h1.compl using 1
  ext a
  simp only [mem_ofPred_eq, mem_compl_iff, dst_zero hF.closed, not_exists]
  constructor
  · rintro h ⟨k, rfl | ⟨y, hy, rfl⟩⟩
    · show F a pole ∉ N
      rw [H.far]
      exact fun h1 => far_lev J 5 (subset_closure (hF.near h1))
    · exact h y hy
  · exact fun h y hy => h ⟨realPt y, Or.inr ⟨y, hy, rfl⟩⟩

theorem level_meas : Measurable level := Real.measurable_log.comp N1_1.measurable_value.norm

/-! ## The test -/

theorem arch_cl {γ : Gate} {a b : ℝ → ℝ} (hA : Arch γ a b) {z : ℂ} (hz : z ∈ full) : γ z ∈ closure half := by
  have h4 : z.re ∈ Icc (-4 : ℝ) 4 := abs_le.1 hz.1
  rcases hz.2.1.eq_or_lt with h | h
  · have e : z = ⟨z.re, 0⟩ := Complex.ext rfl h.symm
    rw [e, hA.left _ h4]
    exact N2_9.realPt_mem_closure_half _
  rcases hz.2.2.eq_or_lt with h' | h'
  · have e : z = ⟨z.re, 1⟩ := Complex.ext rfl h'
    rw [e, hA.right _ h4]
    exact N2_9.realPt_mem_closure_half _
  · exact subset_closure (hA.maps z hz ⟨h, h'⟩)

theorem full_line {t y : ℝ} (ht : t ∈ Icc (-4 : ℝ) 4) (hy : y ∈ Icc (0 : ℝ) 1) : (⟨t, y⟩ : ℂ) ∈ full := ⟨abs_le.2 ht, hy⟩

theorem line_cont (y : ℝ) : Continuous fun t : ℝ => (⟨t, y⟩ : ℂ) := by
  have e : (fun t : ℝ => (⟨t, y⟩ : ℂ)) = fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I := funext fun t => Complex.ext (by simp) (by simp)
  rw [e]
  fun_prop

/-- **The test of a fixed gate is a measurable condition.** -/
theorem test_meas (hF : Fat J N Q) {F : α → SphereMap} {c : α → Side → Curve} (H : Fm J F c) {γ : Gate} {a b : ℝ → ℝ} (hA : Arch γ a b) (δ M : ℝ) :
    MeasurableSet {x | N11_4Tfa.Test J N ε δ M (c x) (F x) γ a b} := by
  have cg : Continuous fun z : full => γ z := hA.cont.comp_continuous continuous_subtype_val fun z => z.2
  have hg : ∀ z : full, γ z ∈ closure half := fun z => arch_cl hA z.2
  have cl : Continuous fun t : Icc (-4 : ℝ) 4 => realPt (a t) :=
    (hA.cont.comp_continuous ((line_cont 0).comp continuous_subtype_val) fun t => full_line t.2 ⟨le_rfl, zero_le_one⟩).congr fun t => hA.left t t.2
  have cr : Continuous fun t : Icc (-4 : ℝ) 4 => realPt (b t) :=
    (hA.cont.comp_continuous ((line_cont 1).comp continuous_subtype_val) fun t => full_line t.2 ⟨zero_le_one, le_rfl⟩).congr fun t => hA.right t t.2
  have ci : Continuous fun y : Icc (a 4) (b 4) => realPt y := OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp continuous_subtype_val)
  have m1 := outer_meas hF H (a (-4)) (b (-4))
  have m2 := rail_meas H (departSide J.e .left) cl fun _ => N2_9.realPt_mem_closure_half _
  have m3 := rail_meas H (departSide J.e .right) cr fun _ => N2_9.realPt_mem_closure_half _
  have m4 := in_meas H (isClosed_closure (s := lev J 11)) ci fun _ => N2_9.realPt_mem_closure_half _
  have m5 := clear_meas (ε := ε) hF H cg hg
  have m6 := in_meas H (isClosed_closure (s := lev J 11)) cg hg
  have m7 := bound_meas H.meas H.hol (γ := γ) (fun z hz => hA.maps z (rails_full (rect_rails hz)) hz.2) δ
  have m8 : MeasurableSet {x | |level (F x (γ rCenter))| ≤ M} :=
    measurableSet_le (measurable_abs.comp (level_meas.comp (H.meas _))) measurable_const
  convert m1.inter (m2.inter (m3.inter (m4.inter (m5.inter (m6.inter (m7.inter m8)))))) using 1
  ext x
  constructor
  · intro h
    exact ⟨h.outer, fun t => h.railL t t.2, fun t => h.railR t t.2, fun y => h.inner y y.2, fun z => h.clear z z.2, fun z => h.near z z.2, h.bound, h.level⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨h1, fun t ht => h2 ⟨t, ht⟩, fun t ht => h3 ⟨t, ht⟩, fun y hy => h4 ⟨y, hy⟩, fun z hz => h5 ⟨z, hz⟩, fun z hz => h6 ⟨z, hz⟩, h7, h8⟩

end IGBlueprint.Lib.N11_4Tfd
