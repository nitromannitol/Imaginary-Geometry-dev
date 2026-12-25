import IGBlueprint.Lib.N76_4Geom
import IGBlueprint.Lib.CurveRepMeasurable

/-!
# The conditions of the bead code are Borel

The conditions of `Geom` are written for a raw curve `r` and the flag `b` of the orientation,
and are Borel in `(b, r, w)`. At `r = A.rep` they are `Geom A w`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N76_4Geom

open IGBlueprint.Lib.CurveBorel

attribute [local instance] sphMetric sph_secondCountable

lemma countable_side : Countable Side :=
  Function.Injective.countable (f := fun s : Side => decide (s = .left))
    (by intro a b h; cases a <;> cases b <;> first | rfl | simp at h)

attribute [local instance] countable_side

/-- A union of countably many closed sets. -/
def Fsig {X : Type*} [TopologicalSpace X] (s : Set X) : Prop :=
  ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ s = ⋃ n, F n

lemma measurableSet_exists {X T : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace T] [SigmaCompactSpace T] {s : Set (X × T)}
    (hs : Fsig s) : MeasurableSet {x | ∃ t, (x, t) ∈ s} := by
  obtain ⟨F, hF, rfl⟩ := hs
  have : {x : X | ∃ t, (x, t) ∈ ⋃ n, F n}
      = ⋃ n, ⋃ m, Prod.fst '' (F n ∩ univ ×ˢ compactCovering T m) := by
    ext x
    simp only [mem_setOf_eq, mem_iUnion, mem_image]
    constructor
    · rintro ⟨t, n, ht⟩
      obtain ⟨m, hm⟩ := exists_mem_compactCovering t
      exact ⟨n, m, (x, t), ⟨ht, trivial, hm⟩, rfl⟩
    · rintro ⟨n, m, p, hp, rfl⟩
      exact ⟨p.2, n, hp.1⟩
  rw [this]
  refine .iUnion fun n => .iUnion fun m => IsClosed.measurableSet ?_
  haveI : CompactSpace (compactCovering T m) :=
    isCompact_iff_compactSpace.1 (isCompact_compactCovering T m)
  set ι : X × compactCovering T m → X × T := Prod.map id Subtype.val with hι
  have e : Prod.fst '' (F n ∩ univ ×ˢ compactCovering T m) = Prod.fst '' (ι ⁻¹' F n) := by
    ext x
    constructor
    · rintro ⟨p, ⟨hp, _, hm⟩, rfl⟩
      exact ⟨(p.1, ⟨p.2, hm⟩), hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, p.2.1), ⟨hp, trivial, p.2.2⟩, rfl⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace _
    ((hF n).preimage (continuous_id.prodMap continuous_subtype_val))

lemma Fsig.closed {X : Type*} [TopologicalSpace X] {s : Set X} (h : IsClosed s) : Fsig s :=
  ⟨fun _ => s, fun _ => h, (iUnion_const s).symm⟩

lemma Fsig.inter_open {X : Type*} [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
    {s u : Set X} (hs : IsClosed s) (hu : IsOpen u) : Fsig (s ∩ u) := by
  letI := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  obtain ⟨F, hF, _, hU, _⟩ := hu.exists_iUnion_isClosed
  exact ⟨fun n => s ∩ F n, fun n => hs.inter (hF n), by rw [← inter_iUnion, hU]⟩

abbrev RC := C(unitInterval, Sph)

def proj (b : Bool) (z : ℂ) : Sph := pt (Complex.exp (if b then -z else z))

lemma continuous_proj' (b : Bool) : Continuous (proj b) := by
  refine continuous_pt.comp (Complex.continuous_exp.comp ?_)
  cases b <;> simp [continuous_neg, continuous_id']

lemma measurable_of_bool {X : Type*} [MeasurableSpace X] {s : Set (Bool × X)}
    (h : ∀ b, MeasurableSet {x | (b, x) ∈ s}) : MeasurableSet s := by
  have : s = ⋃ b : Bool, {p : Bool × X | p.1 = b} ∩ Prod.snd ⁻¹' {x | (b, x) ∈ s} := by
    ext ⟨b, x⟩
    simp
  rw [this]
  exact .iUnion fun b => (measurable_fst (measurableSet_singleton b)).inter (measurable_snd (h b))

instance : MeasurableSpace Wit := borel Wit
instance : BorelSpace Wit := ⟨rfl⟩

instance : LocallyCompactSpace (Ioo (0:ℝ) 1) := isOpen_Ioo.locallyCompactSpace
instance : LocallyCompactSpace H := isOpen_H.locallyCompactSpace

lemma continuous_pathc : Continuous fun p : Wit × Ioo (0:ℝ) 1 => p.1.1 p.2 :=
  continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)

lemma measurable_path : Measurable fun p : Wit × ℝ => path p.1 p.2 := by
  have hm : MeasurableSet {p : Wit × ℝ | p.2 ∈ Ioo (0:ℝ) 1} := measurable_snd measurableSet_Ioo
  refine Measurable.dite (s := {p : Wit × ℝ | p.2 ∈ Ioo (0:ℝ) 1})
    (f := fun p => p.1.1.1 ⟨p.1.2, p.2⟩) (g := fun _ => 0) ?_ measurable_const hm
  exact (continuous_pathc.comp ((continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _))).measurable

lemma continuous_sel {X : Type*} [TopologicalSpace X] (s : Side) :
    Continuous fun x : X × X => sel x s := by
  cases s <;> simp [sel, continuous_fst, continuous_snd]

lemma continuous_lo (s : Side) : Continuous fun w : Wit => lo w s :=
  continuous_fst.comp ((continuous_sel s).comp (continuous_fst.comp continuous_snd))

lemma continuous_hi (s : Side) : Continuous fun w : Wit => hi w s :=
  continuous_snd.comp ((continuous_sel s).comp (continuous_fst.comp continuous_snd))

lemma continuous_bk (s : Side) : Continuous fun w : Wit => bk w s :=
  (continuous_sel s).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))

lemma continuous_bkx (s : Side) : Continuous fun p : Wit × ℝ => bk p.1 s p.2 :=
  continuous_eval.comp (((continuous_bk s).comp continuous_fst).prodMk continuous_snd)

lemma continuous_f : Continuous fun w : Wit => w.2.2.2 :=
  continuous_snd.comp (continuous_snd.comp continuous_snd)

lemma continuous_chart {Y : Type*} [TopologicalSpace Y] {g : Y → Wit} {h : Y → ℂ}
    (hg : Continuous g) (hh : Continuous h) (him : ∀ y, 0 ≤ (h y).im) :
    Continuous fun y => chart (g y) (h y) := by
  have hk : Continuous fun y => kp (h y) := by
    rw [continuous_induced_rng]
    have : (Subtype.val ∘ fun y => kp (h y)) = fun y => pt (h y) := by
      funext y; exact kp_val (him y)
    rw [this]; exact continuous_pt.comp hh
  exact continuous_eval.comp ((continuous_f.comp hg).prodMk hk)

lemma measurable_chart {z : ℂ} (hz : 0 ≤ z.im) : Measurable fun w : Wit => chart w z :=
  (continuous_chart continuous_id continuous_const fun _ => hz).measurable

lemma measurable_wall (s : Side) {t : Wit → ℝ} (ht : Measurable t) :
    Measurable fun w => beadWall (path w) s (t w) := by
  have h := measurable_path.comp (measurable_id.prodMk ht)
  unfold beadWall
  split_ifs
  exacts [h.add_const _, h]

lemma continuousOn_wallc (s : Side) :
    Continuous fun p : Wit × Ioo (0:ℝ) 1 => beadWall (path p.1) s p.2 := by
  have h : Continuous fun p : Wit × Ioo (0:ℝ) 1 => path p.1 p.2 := by
    have : (fun p : Wit × Ioo (0:ℝ) 1 => path p.1 p.2) = fun p => p.1.1 p.2 := by
      funext p; exact dif_pos p.2.2
    rw [this]; exact continuous_pathc
  unfold beadWall
  split_ifs
  exacts [h.add continuous_const, h]

lemma im_H (z : H) : 0 ≤ (z:ℂ).im := H_im z.2

lemma dense_ball {c : ℂ} {ρ : ℝ} {P : ℂ → Prop} (g h : ℂ → ℂ)
    (hg : ContinuousOn g (Metric.ball c ρ)) (hh : ContinuousOn h (Metric.ball c ρ))
    (e : ∀ n, TopologicalSpace.denseSeq ℂ n ∈ Metric.ball c ρ →
      g (TopologicalSpace.denseSeq ℂ n) = h (TopologicalSpace.denseSeq ℂ n)) :
    EqOn g h (Metric.ball c ρ) := by
  refine EqOn.of_subset_closure (s := Metric.ball c ρ ∩ range (TopologicalSpace.denseSeq ℂ))
    ?_ hg hh inter_subset_left ?_
  · rintro _ ⟨hz, n, rfl⟩; exact e n hz
  · exact (TopologicalSpace.denseRange_denseSeq ℂ).open_subset_closure_inter Metric.isOpen_ball

/-- Holomorphy of the chart is a Borel condition: Cauchy's formula on countably many discs. -/
lemma measurableSet_holo : MeasurableSet {w : Wit | DifferentiableOn ℂ (chart w) H} := by
  set c := TopologicalSpace.denseSeq ℂ with hc
  have key : {w : Wit | DifferentiableOn ℂ (chart w) H} =
      ⋂ n : ℕ, ⋂ ρ : ℚ, ⋂ (_ : 0 < (ρ:ℝ) ∧ Metric.closedBall (c n) ρ ⊆ H), ⋂ m : ℕ,
        ⋂ (_ : c m ∈ Metric.ball (c n) (ρ:ℝ)),
        {w | (2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(c n, ρ), (z - c m)⁻¹ • chart w z
          = chart w (c m)} := by
    ext w
    simp only [mem_setOf_eq, mem_iInter]
    constructor
    · intro h n ρ hρ m hm
      have hd : DiffContOnCl ℂ (chart w) (Metric.ball (c n) ρ) :=
        ⟨h.mono (Metric.ball_subset_closedBall.trans hρ.2),
          (h.continuousOn.mono hρ.2).mono Metric.closure_ball_subset_closedBall⟩
      exact hd.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hm
    · intro h z hz
      obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 isOpen_H z hz
      obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt z
        (show 0 < ε/4 by positivity)
      obtain ⟨ρ, hρ1, hρ2⟩ := exists_rat_btwn (show ε/4 < ε/2 by linarith)
      have hρ0 : 0 < (ρ:ℝ) := lt_trans (by positivity) hρ1
      have hball : Metric.closedBall (c n) ρ ⊆ H := by
        refine (Metric.closedBall_subset_ball' ?_).trans hsub
        rw [dist_comm]; linarith
      have hzb : z ∈ Metric.ball (c n) (ρ:ℝ) := hn.trans hρ1
      have hcont : ContinuousOn (chart w) (Metric.sphere (c n) ρ) :=
        (continuousOn_chart w).mono fun y hy => H_im (hball (Metric.sphere_subset_closedBall hy))
      have hR : (0:NNReal) < ⟨ρ, hρ0.le⟩ := hρ0
      have hF := hasFPowerSeriesOn_cauchy_integral (E := ℂ) (R := ⟨ρ, hρ0.le⟩) (c := c n)
        (f := chart w) (hcont.circleIntegrable hρ0.le) hR
      have hA : DifferentiableOn ℂ (fun y => (2 * π * Complex.I : ℂ)⁻¹ •
          ∮ ζ in C(c n, ρ), (ζ - y)⁻¹ • chart w ζ) (Metric.ball (c n) ρ) := by
        refine hF.differentiableOn.mono fun y hy => ?_
        rw [Metric.mem_eball, edist_dist]
        exact (ENNReal.ofReal_lt_iff_lt_toReal dist_nonneg ENNReal.coe_ne_top).2 hy
      have heq : EqOn (fun y => (2 * π * Complex.I : ℂ)⁻¹ •
          ∮ ζ in C(c n, ρ), (ζ - y)⁻¹ • chart w ζ) (chart w) (Metric.ball (c n) ρ) := by
        refine dense_ball (P := fun _ => True) _ _ hA.continuousOn ?_ fun m hm => ?_
        · exact (continuousOn_chart w).mono fun y hy =>
            H_im (hball (Metric.ball_subset_closedBall hy))
        · exact h n ρ ⟨hρ0, hball⟩ m hm
      exact ((hA.congr fun y hy => (heq hy).symm).differentiableAt
        (Metric.isOpen_ball.mem_nhds hzb)).differentiableWithinAt
  rw [key]
  refine .iInter fun n => .iInter fun ρ => .iInter fun hρ => .iInter fun m => .iInter fun hm => ?_
  refine (isClosed_eq ?_ ?_).measurableSet
  swap
  · exact continuous_chart continuous_id continuous_const fun _ =>
      H_im (hρ.2 (Metric.ball_subset_closedBall hm))
  refine Continuous.const_smul ?_ (2 * π * Complex.I : ℂ)⁻¹
  unfold circleIntegral
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (w : Wit) θ => deriv (circleMap (c n) ρ) θ •
      ((circleMap (c n) ρ θ - c m)⁻¹ • chart w (circleMap (c n) ρ θ))) ?_ 0 (2*π)
  have hs : ∀ θ, circleMap (c n) ρ θ ∈ Metric.sphere (c n) (ρ:ℝ) := fun θ =>
    circleMap_mem_sphere _ hρ.1.le θ
  have hcm : Continuous fun p : Wit × ℝ => circleMap (c n) ρ p.2 :=
    (continuous_circleMap _ _).comp continuous_snd
  simp only [Function.uncurry_def, deriv_circleMap]
  refine Continuous.smul (((continuous_circleMap _ _).comp continuous_snd).mul continuous_const)
    (Continuous.smul ((hcm.sub continuous_const).inv₀ fun p => ?_)
      (continuous_chart continuous_fst hcm fun p =>
        H_im (hρ.2 (Metric.sphere_subset_closedBall (hs p.2)))))
  intro h0
  have h1 := hs p.2
  have h0' : circleMap (c n) ρ p.2 = c m := sub_eq_zero.1 h0
  rw [h0'] at h1
  exact (ne_of_lt (Metric.mem_ball.1 hm)) (Metric.mem_sphere.1 h1)

structure Geom' (b : Bool) (r : RC) (w : Wit) : Prop where
  inj : InjOn (path w) (Ioo 0 1)
  lift : ∀ t : Ioo (0:ℝ) 1, proj b (path w t) = r ⟨t, Ioo_subset_Icc_self t.2⟩
  order : ∀ s, 0 < lo w s ∧ lo w s < hi w s ∧ hi w s < 1
  enter_eq : enter w = beadWall (path w) .left (lo w .left)
  leave_eq : leave w = beadWall (path w) .left (hi w .left)
  disj : ∀ s, Disjoint (beadWall (path w) s '' Ioo (lo w s) (hi w s))
    (beadWall (path w) s.opp '' Ioo 0 1)
  chart_inj : Function.Injective w.2.2.2
  holo : DifferentiableOn ℂ (chart w) H
  at_edge : ∀ s x, chart w (edge s x) = beadWall (path w) s (bk w s x)
  at_zero : chart w 0 = enter w
  at_pole : w.2.2.2 ⟨pole, pole_mem⟩ = leave w
  mono : ∀ s, StrictMono (bk w s)
  range_eq : ∀ s, range (bk w s) = Ioo (lo w s) (hi w s)
  proj_inj : InjOn (proj b) (dom w)
  off : ∀ z ∈ dom w, ∀ t : unitInterval, proj b z ≠ r t

lemma measurableSet_inj : MeasurableSet {w : Wit | InjOn (path w) (Ioo 0 1)} := by
  have key : {w : Wit | InjOn (path w) (Ioo 0 1)}
      = {w : Wit | ∃ t : Ioo (0:ℝ) 1 × Ioo (0:ℝ) 1, w.1 t.1 = w.1 t.2 ∧ t.1 ≠ t.2}ᶜ := by
    ext w
    have e : ∀ t : Ioo (0:ℝ) 1, path w t = w.1 t := fun t => dif_pos t.2
    simp only [mem_setOf_eq, mem_compl_iff]
    constructor
    · rintro h ⟨⟨s, t⟩, h1, h2⟩
      exact h2 (Subtype.ext (h s.2 t.2 (by rw [e, e]; exact h1)))
    · intro h s hs t ht hst
      by_contra hne
      exact h ⟨(⟨s, hs⟩, ⟨t, ht⟩), by rw [← e, ← e]; exact hst,
        fun c => hne (congrArg Subtype.val c)⟩
  rw [key]
  refine (measurableSet_exists (s := {p : Wit × (Ioo (0:ℝ) 1 × Ioo (0:ℝ) 1) |
    p.1.1 p.2.1 = p.1.1 p.2.2} ∩ {p | p.2.1 ≠ p.2.2}) (Fsig.inter_open ?_ ?_)).compl
  · exact isClosed_eq (continuous_pathc.comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))) (continuous_pathc.comp (continuous_fst.prodMk
      (continuous_snd.comp continuous_snd)))
  · exact (isClosed_eq (continuous_fst.comp continuous_snd)
      (continuous_snd.comp continuous_snd)).isOpen_compl

lemma measurableSet_inj_chart : MeasurableSet {w : Wit | Function.Injective w.2.2.2} := by
  have key : {w : Wit | Function.Injective w.2.2.2}
      = {w : Wit | ∃ t : K × K, w.2.2.2 t.1 = w.2.2.2 t.2 ∧ t.1 ≠ t.2}ᶜ := by
    ext w
    simp only [mem_setOf_eq, mem_compl_iff]
    constructor
    · rintro h ⟨t, h1, h2⟩; exact h2 (h h1)
    · intro h s t hst
      by_contra hne
      exact h ⟨(s, t), hst, hne⟩
  rw [key]
  have hev : Continuous fun p : Wit × K => p.1.2.2.2 p.2 :=
    continuous_eval.comp ((continuous_f.comp continuous_fst).prodMk continuous_snd)
  refine (measurableSet_exists (s := {p : Wit × (K × K) |
    p.1.2.2.2 p.2.1 = p.1.2.2.2 p.2.2} ∩ {p | p.2.1 ≠ p.2.2}) (Fsig.inter_open ?_ ?_)).compl
  · exact isClosed_eq (hev.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
      (hev.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  · exact (isClosed_eq (continuous_fst.comp continuous_snd)
      (continuous_snd.comp continuous_snd)).isOpen_compl

lemma im_edge (s : Side) (x : ℝ) : 0 ≤ (edge s x).im := by
  unfold edge
  rw [Complex.exp_im]
  cases s <;> simp [Real.sin_pi]

lemma continuous_edge (s : Side) : Continuous (edge s) :=
  Complex.continuous_exp.comp (Complex.continuous_ofReal.add continuous_const)

lemma continuous_wall {Y : Type*} [TopologicalSpace Y] (s : Side) {g : Y → Wit}
    {h : Y → Ioo (0:ℝ) 1} (hg : Continuous g) (hh : Continuous h) :
    Continuous fun y => beadWall (path (g y)) s (h y) :=
  (continuousOn_wallc s).comp (hg.prodMk hh)

lemma measurableSet_edge (s : Side) : MeasurableSet {w : Wit | ∀ (x : ℝ) (t : Ioo (0:ℝ) 1),
    (t:ℝ) = bk w s x → chart w (edge s x) = beadWall (path w) s t} := by
  have key : {w : Wit | ∀ (x : ℝ) (t : Ioo (0:ℝ) 1),
        (t:ℝ) = bk w s x → chart w (edge s x) = beadWall (path w) s t}
      = {w : Wit | ∃ q : ℝ × Ioo (0:ℝ) 1, (q.2:ℝ) = bk w s q.1 ∧
          chart w (edge s q.1) ≠ beadWall (path w) s q.2}ᶜ := by
    ext w
    simp only [mem_setOf_eq, mem_compl_iff]
    constructor
    · rintro h ⟨q, h1, h2⟩; exact h2 (h _ _ h1)
    · intro h x t ht
      by_contra hne
      exact h ⟨(x, t), ht, hne⟩
  rw [key]
  refine (measurableSet_exists (s := {p : Wit × (ℝ × Ioo (0:ℝ) 1) |
    (p.2.2:ℝ) = bk p.1 s p.2.1} ∩ {p | chart p.1 (edge s p.2.1) ≠ beadWall (path p.1) s p.2.2})
    (Fsig.inter_open ?_ ?_)).compl
  · exact isClosed_eq (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
      ((continuous_bkx s).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
  · exact (isClosed_eq (continuous_chart continuous_fst
      ((continuous_edge s).comp (continuous_fst.comp continuous_snd)) fun _ => im_edge _ _)
      (continuous_wall s continuous_fst (continuous_snd.comp continuous_snd))).isOpen_compl

lemma measurableSet_mono (s : Side) : MeasurableSet {w : Wit | StrictMono (bk w s)} := by
  have key : {w : Wit | StrictMono (bk w s)}
      = {w : Wit | ∃ q : ℝ × ℝ, bk w s q.2 ≤ bk w s q.1 ∧ q.1 < q.2}ᶜ := by
    ext w
    simp only [mem_setOf_eq, mem_compl_iff]
    constructor
    · rintro h ⟨q, h1, h2⟩; exact not_lt_of_ge h1 (h h2)
    · intro h x y hxy
      by_contra hne
      exact h ⟨(x, y), not_lt.1 hne, hxy⟩
  rw [key]
  refine (measurableSet_exists (s := {p : Wit × (ℝ × ℝ) | bk p.1 s p.2.2 ≤ bk p.1 s p.2.1} ∩
    {p | p.2.1 < p.2.2}) (Fsig.inter_open ?_ ?_)).compl
  · exact isClosed_le ((continuous_bkx s).comp (continuous_fst.prodMk
      (continuous_snd.comp continuous_snd))) ((continuous_bkx s).comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd)))
  · exact isOpen_lt (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)

lemma measurableSet_range (s : Side) :
    MeasurableSet {w : Wit | range (bk w s) = Ioo (lo w s) (hi w s)} := by
  have key : {w : Wit | range (bk w s) = Ioo (lo w s) (hi w s)}
      = {w : Wit | ∃ x : ℝ, bk w s x ≤ lo w s ∨ hi w s ≤ bk w s x}ᶜ ∩
        ⋂ q : ℚ, ({w | lo w s < (q:ℝ) ∧ (q:ℝ) < hi w s} ∩
          ({w | ∃ x, bk w s x < q} ∩ {w | ∃ x, (q:ℝ) < bk w s x})ᶜ)ᶜ := by
    ext w
    simp only [mem_inter_iff, mem_compl_iff, mem_setOf_eq, mem_iInter, not_exists, not_or, not_le]
    constructor
    · intro h
      have hx : ∀ x, bk w s x ∈ Ioo (lo w s) (hi w s) := fun x => h ▸ mem_range_self x
      refine ⟨hx, fun q ⟨hq, hn⟩ => hn ?_⟩
      have hq' : (q:ℝ) ∈ range (bk w s) := h.symm ▸ (hq : (q:ℝ) ∈ Ioo _ _)
      obtain ⟨x, hxq⟩ := hq'
      have hlo : lo w s < q := hq.1
      obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn hlo
      have hp' : (p:ℝ) ∈ range (bk w s) := h.symm ▸ ⟨hp1, hp2.trans hq.2⟩
      obtain ⟨y, hy⟩ := hp'
      obtain ⟨p2, hp3, hp4⟩ := exists_rat_btwn hq.2
      have hp'' : (p2:ℝ) ∈ range (bk w s) := h.symm ▸ ⟨hq.1.trans hp3, hp4⟩
      obtain ⟨y2, hy2⟩ := hp''
      exact ⟨⟨y, hy ▸ hp2⟩, ⟨y2, hy2 ▸ hp3⟩⟩
    · rintro ⟨h1, h2⟩
      refine Subset.antisymm (range_subset_iff.2 h1) fun t ht => ?_
      obtain ⟨q1, hq1, hq2⟩ := exists_rat_btwn ht.1
      obtain ⟨q2, hq3, hq4⟩ := exists_rat_btwn ht.2
      have e1 := not_not.1 fun c => h2 q1 ⟨⟨hq1, hq2.trans ht.2⟩, c⟩
      have e2 := not_not.1 fun c => h2 q2 ⟨⟨ht.1.trans hq3, hq4⟩, c⟩
      obtain ⟨x, hx⟩ := e1.1
      obtain ⟨y, hy⟩ := e2.2
      exact mem_range_of_exists_le_of_exists_ge (bk w s).continuous ⟨x, (hx.trans hq2).le⟩
        ⟨y, (hq3.trans hy).le⟩
  rw [key]
  have c1 : Continuous fun p : Wit × ℝ => lo p.1 s := (continuous_lo s).comp continuous_fst
  have c2 : Continuous fun p : Wit × ℝ => hi p.1 s := (continuous_hi s).comp continuous_fst
  have hev : ∀ x, Continuous fun w : Wit => bk w s x := fun x =>
    (continuous_bkx s).comp (continuous_id.prodMk continuous_const)
  refine (measurableSet_exists (s := {p : Wit × ℝ | bk p.1 s p.2 ≤ lo p.1 s ∨
    hi p.1 s ≤ bk p.1 s p.2}) (Fsig.closed ?_)).compl.inter (.iInter fun q => ?_)
  · exact (isClosed_le (continuous_bkx s) c1).union (isClosed_le c2 (continuous_bkx s))
  refine ((((isOpen_lt (continuous_lo s) continuous_const).inter
    (isOpen_lt continuous_const (continuous_hi s))).measurableSet).inter
    (MeasurableSet.inter ?_ ?_).compl).compl
  · have : {w : Wit | ∃ x, bk w s x < q} = ⋃ x, {w | bk w s x < q} := by
      ext; simp
    rw [this]
    exact (isOpen_iUnion fun x => isOpen_lt (hev x) continuous_const).measurableSet
  · have : {w : Wit | ∃ x, (q:ℝ) < bk w s x} = ⋃ x, {w | (q:ℝ) < bk w s x} := by
      ext; simp
    rw [this]
    exact (isOpen_iUnion fun x => isOpen_lt continuous_const (hev x)).measurableSet

lemma measurableSet_disj (s : Side) : MeasurableSet {w : Wit |
    Disjoint (beadWall (path w) s '' Ioo (lo w s) (hi w s)) (beadWall (path w) s.opp '' Ioo 0 1) ∨
      ¬ (0 < lo w s ∧ hi w s < 1)} := by
  have key : {w : Wit | Disjoint (beadWall (path w) s '' Ioo (lo w s) (hi w s))
        (beadWall (path w) s.opp '' Ioo 0 1) ∨ ¬ (0 < lo w s ∧ hi w s < 1)}
      = {w : Wit | ∃ q : Ioo (0:ℝ) 1 × Ioo (0:ℝ) 1,
          beadWall (path w) s q.1 = beadWall (path w) s.opp q.2 ∧
          (lo w s < q.1 ∧ (q.1:ℝ) < hi w s)}ᶜ ∪ {w | ¬ (0 < lo w s ∧ hi w s < 1)} := by
    ext w
    simp only [mem_union, mem_compl_iff, mem_setOf_eq]
    by_cases h : 0 < lo w s ∧ hi w s < 1
    swap
    · simp [h]
    simp only [h, and_self, not_true_eq_false, or_false]
    rw [Set.disjoint_left]
    constructor
    · rintro hd ⟨q, h1, h2⟩
      exact hd ⟨q.1, h2, rfl⟩ ⟨q.2, q.2.2, h1.symm⟩
    · rintro hd _ ⟨t, ht, rfl⟩ ⟨t', ht', e⟩
      exact hd ⟨(⟨t, h.1.trans ht.1, ht.2.trans h.2⟩, ⟨t', ht'⟩), e.symm, ht⟩
  rw [key]
  refine (measurableSet_exists (s := {p : Wit × (Ioo (0:ℝ) 1 × Ioo (0:ℝ) 1) |
    beadWall (path p.1) s p.2.1 = beadWall (path p.1) s.opp p.2.2} ∩
    {p | lo p.1 s < p.2.1 ∧ (p.2.1:ℝ) < hi p.1 s}) (Fsig.inter_open ?_ ?_)).compl.union
    (((isOpen_lt continuous_const (continuous_lo s)).inter
      (isOpen_lt (continuous_hi s) continuous_const)).measurableSet.compl)
  · exact isClosed_eq (continuous_wall s continuous_fst (continuous_fst.comp continuous_snd))
      (continuous_wall s.opp continuous_fst (continuous_snd.comp continuous_snd))
  · have c : Continuous fun p : Wit × (Ioo (0:ℝ) 1 × Ioo (0:ℝ) 1) => (p.2.1:ℝ) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
    exact (isOpen_lt ((continuous_lo s).comp continuous_fst) c).inter
      (isOpen_lt c ((continuous_hi s).comp continuous_fst))

lemma measurableSet_projinj (b : Bool) :
    MeasurableSet {w : Wit | InjOn (proj b) (dom w)} := by
  have key : {w : Wit | InjOn (proj b) (dom w)}
      = {w : Wit | ∃ q : H × H, proj b (chart w q.1) = proj b (chart w q.2) ∧
          chart w q.1 ≠ chart w q.2}ᶜ := by
    ext w
    simp only [mem_setOf_eq, mem_compl_iff]
    constructor
    · rintro h ⟨q, h1, h2⟩
      exact h2 (h ⟨q.1, q.1.2, rfl⟩ ⟨q.2, q.2.2, rfl⟩ h1)
    · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
      by_contra hne
      exact h ⟨(⟨x, hx⟩, ⟨y, hy⟩), e, hne⟩
  rw [key]
  have c1 : Continuous fun p : Wit × (H × H) => chart p.1 p.2.1 :=
    continuous_chart continuous_fst
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)) fun p => im_H _
  have c2 : Continuous fun p : Wit × (H × H) => chart p.1 p.2.2 :=
    continuous_chart continuous_fst
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)) fun p => im_H _
  exact (measurableSet_exists (s := {p : Wit × (H × H) |
    proj b (chart p.1 p.2.1) = proj b (chart p.1 p.2.2)} ∩
    {p | chart p.1 p.2.1 ≠ chart p.1 p.2.2}) (Fsig.inter_open
    (isClosed_eq ((continuous_proj' b).comp c1) ((continuous_proj' b).comp c2))
    (isClosed_eq c1 c2).isOpen_compl)).compl

instance : MeasurableSpace RC := borel RC
instance : BorelSpace RC := ⟨rfl⟩

lemma measurableSet_off (b : Bool) : MeasurableSet
    {p : RC × Wit | ∀ z ∈ dom p.2, ∀ t : unitInterval, proj b z ≠ p.1 t} := by
  have key : {p : RC × Wit | ∀ z ∈ dom p.2, ∀ t : unitInterval, proj b z ≠ p.1 t}
      = {p : RC × Wit | ∃ q : H × unitInterval, proj b (chart p.2 q.1) = p.1 q.2}ᶜ := by
    ext p
    simp only [mem_setOf_eq, mem_compl_iff]
    constructor
    · rintro h ⟨q, e⟩
      exact h _ ⟨q.1, q.1.2, rfl⟩ q.2 e
    · rintro h _ ⟨z, hz, rfl⟩ t e
      exact h ⟨(⟨z, hz⟩, t), e⟩
  rw [key]
  refine (measurableSet_exists (s := {q : (RC × Wit) × (H × unitInterval) |
    proj b (chart q.1.2 q.2.1) = q.1.1 q.2.2}) (Fsig.closed (isClosed_eq ?_ ?_))).compl
  · exact (continuous_proj' b).comp (continuous_chart (continuous_snd.comp continuous_fst)
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)) fun _ => im_H _)
  · exact continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_snd.comp continuous_snd))

lemma measurableSet_lift (b : Bool) : MeasurableSet
    {p : RC × Wit | ∀ t : Ioo (0:ℝ) 1, proj b (path p.2 t) = p.1 ⟨t, Ioo_subset_Icc_self t.2⟩} := by
  refine IsClosed.measurableSet ?_
  rw [setOf_forall]
  refine isClosed_iInter fun t => isClosed_eq ?_ ?_
  · have : (fun p : RC × Wit => proj b (path p.2 t)) = fun p => proj b (p.2.1 t) := by
      funext p; rw [show path p.2 t = p.2.1 t from dif_pos t.2]
    rw [this]
    exact (continuous_proj' b).comp (continuous_pathc.comp (continuous_snd.prodMk
      continuous_const))
  · exact continuous_eval.comp (continuous_fst.prodMk continuous_const)

theorem measurableSet_geom' :
    MeasurableSet {p : Bool × RC × Wit | Geom' p.1 p.2.1 p.2.2} := by
  refine measurable_of_bool fun b => ?_
  have hW : ∀ {s : Set Wit}, MeasurableSet s → MeasurableSet {p : RC × Wit | p.2 ∈ s} :=
    fun h => measurable_snd h
  have mw : ∀ s (t : Wit → ℝ), Measurable t → Measurable fun w => beadWall (path w) s (t w) :=
    fun s t ht => measurable_wall s ht
  have h3 : ∀ s, MeasurableSet {w : Wit | 0 < lo w s ∧ lo w s < hi w s ∧ hi w s < 1} :=
    fun s => ((isOpen_lt continuous_const (continuous_lo s)).inter
      ((isOpen_lt (continuous_lo s) (continuous_hi s)).inter
        (isOpen_lt (continuous_hi s) continuous_const))).measurableSet
  have menter : Measurable enter := mw _ _ (continuous_lo _).measurable
  have mleave : Measurable leave := mw _ _ (continuous_hi _).measurable
  have hpole : Measurable fun w : Wit => w.2.2.2 ⟨pole, pole_mem⟩ :=
    ((ContinuousEvalConst.continuous_eval_const _).comp continuous_f).measurable
  have key : {x : RC × Wit | (b, x) ∈ {p : Bool × RC × Wit | Geom' p.1 p.2.1 p.2.2}} =
      {p | p.2 ∈ {w : Wit | InjOn (path w) (Ioo 0 1)}} ∩
      {p : RC × Wit | ∀ t : Ioo (0:ℝ) 1, proj b (path p.2 t) = p.1 ⟨t, Ioo_subset_Icc_self t.2⟩} ∩
      {p | p.2 ∈ ⋂ s, {w : Wit | 0 < lo w s ∧ lo w s < hi w s ∧ hi w s < 1}} ∩
      {p | p.2 ∈ {w : Wit | enter w = beadWall (path w) .left (lo w .left)}} ∩
      {p | p.2 ∈ {w : Wit | leave w = beadWall (path w) .left (hi w .left)}} ∩
      {p | p.2 ∈ ⋂ s, {w : Wit | Disjoint (beadWall (path w) s '' Ioo (lo w s) (hi w s))
        (beadWall (path w) s.opp '' Ioo 0 1) ∨ ¬ (0 < lo w s ∧ hi w s < 1)}} ∩
      {p | p.2 ∈ {w : Wit | Function.Injective w.2.2.2}} ∩
      {p | p.2 ∈ {w : Wit | DifferentiableOn ℂ (chart w) H}} ∩
      {p | p.2 ∈ ⋂ s, {w : Wit | ∀ (x : ℝ) (t : Ioo (0:ℝ) 1),
        (t:ℝ) = bk w s x → chart w (edge s x) = beadWall (path w) s t}} ∩
      {p | p.2 ∈ {w : Wit | chart w 0 = enter w}} ∩
      {p | p.2 ∈ {w : Wit | w.2.2.2 ⟨pole, pole_mem⟩ = leave w}} ∩
      {p | p.2 ∈ ⋂ s, {w : Wit | StrictMono (bk w s)}} ∩
      {p | p.2 ∈ ⋂ s, {w : Wit | range (bk w s) = Ioo (lo w s) (hi w s)}} ∩
      {p | p.2 ∈ {w : Wit | InjOn (proj b) (dom w)}} ∩
      {p : RC × Wit | ∀ z ∈ dom p.2, ∀ t : unitInterval, proj b z ≠ p.1 t} := by
    ext ⟨r, w⟩
    simp only [mem_setOf_eq, mem_inter_iff, mem_iInter]
    have edge_iff : (∀ s, range (bk w s) = Ioo (lo w s) (hi w s)) →
        (∀ s, 0 < lo w s ∧ lo w s < hi w s ∧ hi w s < 1) →
        ((∀ s x, chart w (edge s x) = beadWall (path w) s (bk w s x)) ↔
          ∀ s (x : ℝ) (t : Ioo (0:ℝ) 1), (t:ℝ) = bk w s x →
            chart w (edge s x) = beadWall (path w) s t) := by
      intro hr ho
      constructor
      · intro h s x t ht; rw [ht]; exact h s x
      · intro h s x
        have hm : bk w s x ∈ Ioo (lo w s) (hi w s) := hr s ▸ mem_range_self x
        exact h s x ⟨bk w s x, (ho s).1.trans hm.1, hm.2.trans (ho s).2.2⟩ rfl
    constructor
    · intro h
      refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h.inj, h.lift⟩, h.order⟩, h.enter_eq⟩, h.leave_eq⟩,
        fun s => Or.inl (h.disj s)⟩, h.chart_inj⟩, h.holo⟩,
        (edge_iff h.range_eq h.order).1 h.at_edge⟩, h.at_zero⟩, h.at_pole⟩, h.mono⟩,
        h.range_eq⟩, h.proj_inj⟩, h.off⟩
    · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩,
        h14⟩, h15⟩
      exact
        { inj := h1, lift := h2, order := h3, enter_eq := h4, leave_eq := h5
          disj := fun s => (h6 s).resolve_right (not_not.2 ⟨(h3 s).1, (h3 s).2.2⟩)
          chart_inj := h7, holo := h8, at_edge := (edge_iff h13 h3).2 h9, at_zero := h10
          at_pole := h11, mono := h12, range_eq := h13, proj_inj := h14, off := h15 }
  rw [key]
  refine MeasurableSet.inter (MeasurableSet.inter (MeasurableSet.inter (MeasurableSet.inter
    (MeasurableSet.inter (MeasurableSet.inter (MeasurableSet.inter (MeasurableSet.inter
    (MeasurableSet.inter (MeasurableSet.inter (MeasurableSet.inter (MeasurableSet.inter
    (MeasurableSet.inter (MeasurableSet.inter (hW measurableSet_inj) (measurableSet_lift b))
    (hW (.iInter h3))) (hW (measurableSet_eq_fun menter (mw _ _ (continuous_lo _).measurable))))
    (hW (measurableSet_eq_fun mleave (mw _ _ (continuous_hi _).measurable))))
    (hW (.iInter measurableSet_disj))) (hW measurableSet_inj_chart)) (hW measurableSet_holo))
    (hW (.iInter measurableSet_edge)))
    (hW (measurableSet_eq_fun (measurable_chart (by simp)) menter)))
    (hW (measurableSet_eq_fun hpole mleave))) (hW (.iInter measurableSet_mono)))
    (hW (.iInter measurableSet_range))) (hW (measurableSet_projinj b))) (measurableSet_off b)

end IGBlueprint.Lib.N76_4Geom
