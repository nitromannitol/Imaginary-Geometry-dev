import IGBlueprint.Lib.N46_1LoopCurves
import IGBlueprint.Lib.N46_1LoopJordan
import IGBlueprint.Lib.N46_1ArmsLoop
import IGBlueprint.Lib.N34_3_WideCode

/-! Node 46.1, `loop_zero`: the two arms from `u`, up to their first common point, bound a Jordan disk about
the origin, which is the component of the origin in the complement of the past. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Bornology Complex
open scoped Real

namespace IGBlueprint.Lib.N46_1

open IGBlueprint IGBlueprint.Lib.N29_1
open LQGMetric.JordanMap (IsJordanCurve)

/-- The packed arm on the unit interval. -/
def packArm (α : ℝ → ℂ) (x : ℝ) : Sph := if x < 1 then packed (α (x / (1 - x))) else pt 1

theorem packArm_lt {α : ℝ → ℂ} {x : ℝ} (h : x < 1) : packArm α x = packed (α (x / (1 - x))) := if_pos h

theorem packed_ne_one' (z : ℂ) : packed z ≠ pt 1 := by
  simpa using IGBlueprint.Lib.N34_3.packed_ne_pt z (s := 1) (by norm_num)

theorem packed_ne_neg_one (z : ℂ) : packed z ≠ pt (-1) := by
  simpa using IGBlueprint.Lib.N34_3.packed_ne_pt z (s := -1) (by norm_num)

theorem packArm_cont {α : ℝ → ℂ} (hc : Continuous α) (hi : Tendsto (Complex.re ∘ α) atTop atTop) :
    ContinuousOn (packArm α) unitInterval := by
  refine continuousOn_unit (G := fun x => packed (α (x / (1 - x)))) (fun x hx => packArm_lt hx)
    (fun x hx => ?_) ?_
  · have h0 : (1 : ℝ) - x ≠ 0 := (sub_pos.2 hx).ne'
    exact IGBlueprint.Lib.N34_3.continuous_packed.continuousAt.comp
      (hc.continuousAt.comp (continuousAt_id.div (continuousAt_const.sub continuousAt_id) h0))
  · have e : packArm α 1 = pt ((1 : ℝ) : ℂ) := by
      rw [show ((1 : ℝ) : ℂ) = 1 from Complex.ofReal_one]
      exact if_neg (lt_irrefl _)
    rw [e]
    exact IGBlueprint.Lib.N34_3.tendsto_packed (w := fun s => α (s / (1 - s)))
      (by norm_num) IGBlueprint.Lib.N34_3.tendsto_squeeze_atTop (hi.comp tendsto_clock)

theorem packArm_injOn {α : ℝ → ℂ} (h : InjOn α (Ici 0)) : InjOn (packArm α) unitInterval := by
  intro x hx y hy e
  rcases hx.2.lt_or_eq with h1 | h1 <;> rcases hy.2.lt_or_eq with h2 | h2
  · rw [packArm_lt h1, packArm_lt h2] at e
    exact clock_inj h1 h2 (h (clock_nonneg hx.1 h1) (clock_nonneg hy.1 h2)
      (IGBlueprint.Lib.N34_3.packed_injective e))
  · rw [packArm_lt h1, h2] at e
    exact absurd (e.trans (if_neg (lt_irrefl _))) (packed_ne_one' _)
  · rw [packArm_lt h2, h1] at e
    exact absurd (e.symm.trans (if_neg (lt_irrefl _))) (packed_ne_one' _)
  · rw [h1, h2]

theorem expPacked_one : expPacked (pt 1) = pole := by
  have h : (pt 1 : Sph) ≠ pt (-1) := fun c => by
    have := pt_inj c
    norm_num at this
  unfold expPacked
  rw [if_neg h, if_pos rfl]

theorem expPacked_arm (α : ℝ → ℂ) (x : ℝ) : expPacked (packArm α x) = armF α x := by
  by_cases h : x < 1
  · rw [packArm_lt h, armF_lt h]
    exact IGBlueprint.Lib.N34_3.expPacked_packed' _
  · have e1 : packArm α x = pt 1 := if_neg h
    have e2 : armF α x = pole := if_neg h
    rw [e1, e2, expPacked_one]

/-- The physical curve of an arm runs `armF` on its own clock. -/
theorem phys_run (a : OffRay) (hc : Continuous a.u) (hi : a.toInfinity) (hj : InjOn a.u (Ici 0))
    (hF : ContinuousOn (armF a.u) unitInterval) (hFi : InjOn (armF a.u) unitInterval) :
    a.packedArc.trace = packArm a.u '' Icc 0 1 ∧
      ∃ χ : unitInterval ≃o unitInterval, ∀ t : unitInterval, a.physical.run t = armF a.u (χ t) := by
  have pc := packArm_cont hc hi
  have e : a.packedArc = Curve.ofFun (packArm a.u) := rfl
  refine ⟨?_, ?_⟩
  · rw [e]
    exact IGBlueprint.Lib.N30_2Trace.trace_ofFun pc
  obtain ⟨φ, hφ⟩ := IGBlueprint.Lib.N27_5.run_param pc (packArm_injOn hj)
  rw [← e] at hφ
  set G : ℝ → Sph := fun t => armF a.u (φ (projIcc 0 1 zero_le_one t)) with hG
  have Gs : ∀ t : unitInterval, G t = armF a.u (φ t) := fun t => by
    simp only [hG, projIcc_of_mem zero_le_one t.2, Subtype.coe_eta]
  have Gc : ContinuousOn G unitInterval := by
    refine hF.comp (Continuous.continuousOn ?_) fun s _ => (φ _).2
    exact continuous_subtype_val.comp (φ.continuous.comp continuous_projIcc)
  have Gi : InjOn G unitInterval := by
    intro s hs t ht h
    rw [Gs ⟨s, hs⟩, Gs ⟨t, ht⟩] at h
    exact congrArg Subtype.val (φ.injective (Subtype.ext (hFi (φ _).2 (φ _).2 h)))
  have eq : EqOn (expPacked ∘ a.packedArc.run) G unitInterval := by
    intro t ht
    show expPacked (a.packedArc.run t) = G t
    rw [hφ ⟨t, ht⟩, Gs ⟨t, ht⟩, expPacked_arm]
  obtain ⟨ψ, hψ⟩ := run_reparam Gc Gi eq
  refine ⟨ψ.trans φ, fun t => ?_⟩
  show (Curve.ofFun (expPacked ∘ a.packedArc.run)).run t = _
  rw [hψ t, Gs (ψ t)]
  rfl

theorem armF_image (α : ℝ → ℂ) {x0 : ℝ} (h0 : 0 ≤ x0) (h1 : x0 < 1) :
    armF α '' Icc 0 x0 = pt '' ((fun s => Complex.exp (α s)) '' Icc 0 (x0 / (1 - x0))) := by
  have p : (0 : ℝ) < 1 - x0 := by linarith
  rw [image_image]
  refine Subset.antisymm ?_ ?_
  · rintro y ⟨x, hx, rfl⟩
    have x1 : x < 1 := hx.2.trans_lt h1
    refine ⟨x / (1 - x), ⟨clock_nonneg hx.1 x1, ?_⟩, (armF_lt x1).symm⟩
    rcases hx.2.lt_or_eq with c | c
    · exact (clock_lt x1 h1 c).le
    · rw [c]
  · rintro y ⟨s, hs, rfl⟩
    have s1 : (0 : ℝ) < 1 + s := by linarith [hs.1]
    have x1 : s / (1 + s) < 1 := (div_lt_one s1).2 (by linarith)
    have back : s / (1 + s) / (1 - s / (1 + s)) = s := by
      have : 1 - s / (1 + s) = 1 / (1 + s) := by field_simp; ring
      rw [this]
      field_simp
    refine ⟨s / (1 + s), ⟨div_nonneg hs.1 s1.le, ?_⟩, ?_⟩
    · rw [div_le_iff₀ s1]
      have := (le_div_iff₀ p).1 hs.2
      nlinarith
    · rw [armF_lt x1, back]

section Domain

variable {f g : ℝ → ℂ} (w : TwoWalls f g) {α β : ℝ → ℂ}
include w

/-- The past of the two arms has the Jordan disk bounded by them as its component of the origin. -/
theorem loop_domain (A : ArmOn (upSet f ∩ downSet g) f α) (B : ArmOn (upSet f ∩ downSet g) g β)
    (ta : Tendsto (Complex.re ∘ α) atTop atTop) (tb : Tendsto (Complex.re ∘ β) atTop atTop)
    (ab : α 0 = β 0) (G : Region) (hG : JordanDisk G)
    (hfr : frontier G = packArm α '' Icc 0 1 ∪ packArm β '' Icc 0 1)
    (hsub : closure G ⊆ insert (pt (-1)) (insert (pt 1) (packed '' closure (upSet f ∩ downSet g))))
    {x0 y0 : ℝ} (x00 : 0 < x0) (x01 : x0 ≤ 1) (y00 : 0 < y0) (y01 : y0 ≤ 1)
    (meet : armF α x0 = armF β y0)
    (first : ∀ x ∈ unitInterval, ∀ y ∈ unitInterval, armF α x = armF β y → ¬(x = 0 ∧ y = 0) →
      x0 ≤ x ∧ y0 ≤ y)
    (turned : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ¬(s = 0 ∧ t = 0) → Complex.exp (α s) = Complex.exp (β t) →
      α s = β t + (turn : ℂ) * Complex.I) :
    JordanDisk (zeroComponent (expPacked '' closure G)) ∧
      pt 0 ∈ zeroComponent (expPacked '' closure G) ∧
      frontier (zeroComponent (expPacked '' closure G)) = armF α '' Icc 0 x0 ∪ armF β '' Icc 0 y0 := by
  set V := upSet f ∩ downSet g with hV
  have pinj : Function.Injective pt := OnePoint.coe_injective
  have Fa : ContinuousOn (armF α) (Icc 0 1) := armF_cont A.cont ta
  have Fb : ContinuousOn (armF β) (Icc 0 1) := armF_cont B.cont tb
  have ea := w.arm_exp_inj A w.range_f_closure (fun _ _ h => w.injective_f h)
  have eb := w.arm_exp_inj B w.range_g_closure (fun _ _ h => w.injective_g h)
  have Ia : InjOn (armF α) (Icc 0 1) := armF_injOn ea
  have Ib : InjOn (armF β) (Icc 0 1) := armF_injOn eb
  have Go : IsOpen G := (disk_rim G hG).1
  have Gc : IsConnected G := by
    obtain ⟨φ0, ⟨⟨-, hGr, -, -, -⟩, -⟩, -⟩ := hG
    exact hGr.2
  -- the two ends of the closed room are not in the disk
  have ends : ∀ s : ℝ, |s| = 1 → pt (s : ℂ) ∉ G := by
    intro s hs h
    have o : IsOpen (pt ⁻¹' G) := Go.preimage OnePoint.continuous_coe
    obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 o (s : ℂ) h
    set v : ℂ := ((s * (1 + ε / 2) : ℝ) : ℂ) with hv
    have vm : v ∈ ball (s : ℂ) ε := by
      rw [mem_ball, dist_eq_norm, hv, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        show s * (1 + ε / 2) - s = s * (ε / 2) by ring, abs_mul, hs, one_mul, abs_of_pos (by linarith)]
      linarith
    have vr : 1 < |v.re| := by
      rw [hv, Complex.ofReal_re, abs_mul, hs, one_mul, abs_of_pos (by linarith)]
      linarith
    have re1 : |(s : ℂ).re| = 1 := by rwa [Complex.ofReal_re]
    rcases hsub (subset_closure (hε vm)) with c | c | ⟨y, -, c⟩
    · rw [pinj c] at vr
      norm_num at vr
    · rw [pinj c] at vr
      norm_num at vr
    · rw [packed_eq] at c
      have c' := congrArg Complex.re (pinj c)
      have r : (packC y).re = squeeze y.re := by
        simp [packC, -Complex.ofReal_mul, -Complex.ofReal_sub]
      rw [← c', r] at vr
      exact absurd (abs_squeeze_lt' y.re) (not_lt.2 vr.le)
  have Gsub : G ⊆ packed '' closure V := by
    intro y hy
    rcases hsub (subset_closure hy) with c | c | c
    · have : pt (((-1 : ℝ)) : ℂ) ∈ G := by
        rw [show (((-1 : ℝ)) : ℂ) = -1 by push_cast; ring, ← c]
        exact hy
      exact absurd this (ends (-1) (by norm_num))
    · have : pt (((1 : ℝ)) : ℂ) ∈ G := by
        rw [Complex.ofReal_one, ← c]
        exact hy
      exact absurd this (ends 1 (by norm_num))
    · exact c
  have pc : Continuous packed := IGBlueprint.Lib.N34_3.continuous_packed
  have po : IsOpenMap packed := fun U hU => isOpen_packed hU
  have pi : Function.Injective packed := fun a b h => IGBlueprint.Lib.N34_3.packed_injective h
  have pe : IsOpenEmbedding packed := .of_continuous_injective_isOpenMap pc pi po
  set H := packed ⁻¹' G with hH
  have GH : packed '' H = G :=
    image_preimage_eq_of_subset (Gsub.trans (image_subset_range _ _))
  have Ho : IsOpen H := Go.preimage pc
  have Hc : IsPreconnected H :=
    Gc.isPreconnected.preimage_of_isOpenMap pi po (Gsub.trans (image_subset_range _ _))
  have Hcl : H ⊆ closure V := fun z hz => pi.mem_set_image.1 (Gsub hz)
  have HV : H ⊆ V := by
    intro z hz
    have zc := Hcl hz
    have cu : closure V ⊆ closure (upSet f) := closure_mono inter_subset_left
    have cd : closure V ⊆ closure (downSet g) := closure_mono inter_subset_right
    have nf : z ∉ range f := by
      intro h
      obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 (range_down w.hf h) H Ho hz
      exact disjoint_left.1 w.hf.disjoint_closure_up hy2 (cu (Hcl hy1))
    have ng : z ∉ range g := by
      intro h
      obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 (range_up w.hg h) H Ho hz
      exact disjoint_left.1 w.hg.disjoint_closure_down hy2 (cd (Hcl hy1))
    refine ⟨?_, ?_⟩
    · rcases mem_side w.hf nf with h | h
      · exact h
      · exact absurd (cu zc) fun c => disjoint_left.1 w.hf.disjoint_closure_up h c
    · rcases mem_side w.hg ng with h | h
      · exact absurd (cd zc) fun c => disjoint_left.1 w.hg.disjoint_closure_down h c
      · exact h
  set E := Complex.exp '' H with hE
  have Eo : IsOpen E := Complex.isOpenMap_exp _ Ho
  have Ec : IsPreconnected E := Hc.image _ Complex.continuous_exp.continuousOn
  have pEo : IsOpen (pt '' E) := OnePoint.isOpenMap_coe _ Eo
  have pEc : IsPreconnected (pt '' E) := Ec.image _ OnePoint.continuous_coe.continuousOn
  -- the arms lie on the rim
  have rimA : packArm α '' Icc 0 1 ⊆ frontier G := hfr ▸ subset_union_left
  have rimB : packArm β '' Icc 0 1 ⊆ frontier G := hfr ▸ subset_union_right
  have rim : ∀ (γ : ℝ → ℂ), packArm γ '' Icc 0 1 ⊆ frontier G → ∀ s : ℝ, 0 ≤ s →
      packed (γ s) ∈ frontier G := by
    intro γ hγ s hs
    have s1 : (0 : ℝ) < 1 + s := by linarith
    have x1 : s / (1 + s) < 1 := (div_lt_one s1).2 (by linarith)
    have back : s / (1 + s) / (1 - s / (1 + s)) = s := by
      have : 1 - s / (1 + s) = 1 / (1 + s) := by field_simp; ring
      rw [this]
      field_simp
    refine hγ ⟨s / (1 + s), ⟨div_nonneg hs s1.le, x1.le⟩, ?_⟩
    rw [packArm_lt x1, back]
  have Eu : ¬IsBounded E := by
    intro hb
    obtain ⟨R, hR⟩ := hb.closure.subset_closedBall (0 : ℂ)
    have mem : ∀ s : ℝ, 0 ≤ s → Complex.exp (α s) ∈ closure E := by
      intro s hs
      have : α s ∈ closure H := by
        have := frontier_subset_closure (rim α rimA s hs)
        rw [hH, ← po.preimage_closure_eq_closure_preimage pc]
        exact this
      exact map_mem_closure Complex.continuous_exp this (mapsTo_image _ _)
    have n : Tendsto (fun s : ℝ => ‖Complex.exp (α s)‖) atTop atTop := by
      simp only [Complex.norm_exp]
      exact Real.tendsto_exp_atTop.comp ta
    obtain ⟨s, h1, h2⟩ := ((n.eventually_gt_atTop R).and (eventually_ge_atTop (0 : ℝ))).exists
    have := hR (mem s h2)
    rw [mem_closedBall, dist_zero_right] at this
    exact absurd this (not_le.2 h1)
  set AI := armF α '' Icc 0 1 ∪ armF β '' Icc 0 1 with hAI
  set Γ := armF α '' Icc 0 x0 ∪ armF β '' Icc 0 y0 with hΓ
  have ΓA : Γ ⊆ AI := union_subset_union (image_mono (Icc_subset_Icc_right x01))
    (image_mono (Icc_subset_Icc_right y01))
  have dEA : Disjoint (pt '' E) AI := by
    refine disjoint_left.2 ?_
    rintro y ⟨v, ⟨z, hz, rfl⟩, rfl⟩ h
    have key : ∀ (h' : ℝ → ℂ) (γ : ℝ → ℂ), ArmOn V h' γ → range h' ⊆ closure V →
        packArm γ '' Icc 0 1 ⊆ frontier G → pt (Complex.exp z) ∈ armF γ '' Icc 0 1 → False := by
      rintro h' γ C hr hγ ⟨x, hx, e⟩
      have x1 : x < 1 := lt_one_of_armF hx.2 (e ▸ pt_ne_pole' _)
      rw [armF_lt x1] at e
      have s0 := clock_nonneg hx.1 x1
      have := w.unique (HV hz) (w.arm_closed C hr s0) (pt_inj e).symm
      have f1 := rim γ hγ _ s0
      rw [← this, Go.frontier_eq] at f1
      exact f1.2 hz
    rcases h with h | h
    · exact key f α A w.range_f_closure rimA h
    · exact key g β B w.range_g_closure rimB h
  set S := expPacked '' closure G with hS
  have expH : ∀ z, expPacked (packed z) = pt (Complex.exp z) :=
    fun z => IGBlueprint.Lib.N34_3.expPacked_packed' z
  have SG : expPacked '' G = pt '' E := by
    rw [← GH, hE, image_image, image_image]
    exact image_congr fun z _ => expH z
  have Seq : S = pt '' E ∪ AI := by
    have c : closure G = G ∪ frontier G := closure_eq_self_union_frontier G
    have a : ∀ γ : ℝ → ℂ, expPacked '' (packArm γ '' Icc 0 1) = armF γ '' Icc 0 1 := by
      intro γ
      rw [image_image]
      exact image_congr fun x _ => expPacked_arm γ x
    rw [hS, c, image_union, SG, hfr, image_union, a, a]
  have Gin : closure G ⊆ insert (pt 1) (range packed) := by
    rw [closure_eq_self_union_frontier, hfr]
    have a : ∀ γ : ℝ → ℂ, packArm γ '' Icc 0 1 ⊆ insert (pt 1) (range packed) := by
      rintro γ y ⟨x, -, rfl⟩
      by_cases h : x < 1
      · rw [packArm_lt h]
        exact Or.inr (mem_range_self _)
      · exact Or.inl (if_neg h)
    exact union_subset ((Gsub.trans (image_subset_range _ _)).trans (subset_insert _ _))
      (union_subset (a α) (a β))
  have cont : ContinuousOn expPacked (closure G) := by
    intro y hy
    rcases Gin hy with rfl | ⟨z, rfl⟩
    · refine ContinuousWithinAt.mono ?_ Gin
      rw [continuousWithinAt_insert_self]
      show Tendsto expPacked (𝓝[range packed] (pt 1)) (𝓝 (expPacked (pt 1)))
      rw [expPacked_one, nhdsWithin, ← map_comap, tendsto_map'_iff]
      have e : expPacked ∘ packed = fun z => pt (Complex.exp z) := funext expH
      rw [e]
      have re : Tendsto Complex.re (comap packed (𝓝 (pt 1))) atTop := by
        refine tendsto_atTop.2 fun M => ?_
        have o : IsOpen (pt '' {v : ℂ | squeeze M < v.re}) :=
          OnePoint.isOpenMap_coe _ (isOpen_lt continuous_const Complex.continuous_re)
        have m : pt 1 ∈ pt '' {v : ℂ | squeeze M < v.re} :=
          ⟨1, (abs_lt.1 (abs_squeeze_lt' M)).2, rfl⟩
        refine mem_comap.2 ⟨_, o.mem_nhds m, ?_⟩
        rintro z ⟨v, hv, c⟩
        rw [packed_eq] at c
        have r : (packC z).re = squeeze z.re := by
          simp [packC, -Complex.ofReal_mul, -Complex.ofReal_sub]
        have h1 : squeeze M < squeeze z.re := by
          rw [← r, ← pinj c]
          exact hv
        show M ≤ z.re
        refine le_of_lt (lt_of_not_ge fun c' => ?_)
        have : squeeze z.re ≤ squeeze M := by
          unfold squeeze
          have := Real.arctan_strictMono.monotone c'
          gcongr
        exact absurd h1 (not_lt.2 this)
      have n : Tendsto (fun z : ℂ => ‖Complex.exp z‖) (comap packed (𝓝 (pt 1))) atTop := by
        simp only [Complex.norm_exp]
        exact Real.tendsto_exp_atTop.comp re
      have m : Tendsto Complex.exp (comap packed (𝓝 (pt 1))) (coclosedCompact ℂ) := by
        rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
        exact tendsto_norm_atTop_iff_cobounded.1 n
      exact OnePoint.tendsto_coe_infty.comp m
    · refine ContinuousAt.continuousWithinAt ?_
      rw [← pe.continuousAt_iff]
      have e : expPacked ∘ packed = fun z => pt (Complex.exp z) := funext expH
      rw [e]
      exact (OnePoint.continuous_coe.comp Complex.continuous_exp).continuousAt
  have Sc : IsClosed S :=
    (isClosed_closure.isCompact.image_of_continuousOn cont).isClosed
  have z0S : pt 0 ∉ S := by
    rw [Seq]
    rintro (⟨v, ⟨z, -, rfl⟩, h⟩ | h)
    · exact Complex.exp_ne_zero z (pinj h)
    · have key : ∀ γ : ℝ → ℂ, pt 0 ∉ armF γ '' Icc 0 1 := by
        rintro γ ⟨x, hx, e⟩
        have x1 : x < 1 := lt_one_of_armF hx.2 (e ▸ pt_ne_pole' _)
        rw [armF_lt x1] at e
        exact Complex.exp_ne_zero _ (pinj e)
      rcases h with h | h
      · exact key α h
      · exact key β h
  have Γc : IsClosed Γ :=
    ((isCompact_Icc.image_of_continuousOn (Fa.mono (Icc_subset_Icc_right x01))).union
      (isCompact_Icc.image_of_continuousOn (Fb.mono (Icc_subset_Icc_right y01)))).isClosed
  set D := connectedComponentIn Γᶜ (pt 0) with hD
  have ΓS : Γ ⊆ S := ΓA.trans (Seq ▸ subset_union_right)
  have z0Γ : pt 0 ∈ Γᶜ := fun h => z0S (ΓS h)
  have z0D : pt 0 ∈ D := mem_connectedComponentIn z0Γ
  have Do : IsOpen D := Γc.isOpen_compl.connectedComponentIn
  have both : x0 = 1 ↔ y0 = 1 := by
    constructor <;> intro h
    · rw [h, armF_one] at meet
      refine le_antisymm y01 (not_lt.1 fun c => armF_ne_pole c meet.symm)
    · rw [h, armF_one] at meet
      refine le_antisymm x01 (not_lt.1 fun c => armF_ne_pole c meet)
  have apart : Disjoint (pt '' E) D := by
    by_contra hc
    obtain ⟨v, v1, v2⟩ := not_disjoint_iff.1 hc
    have ED : pt '' E ⊆ D := by
      have := pEc.subset_connectedComponentIn v1 (dEA.mono_right ΓA).subset_compl_right
      rwa [← connectedComponentIn_eq v2] at this
    rcases x01.lt_or_eq with x1 | x1
    swap
    · have y1 := both.1 x1
      have ΓAI : Γ = AI := by rw [hΓ, hAI, x1, y1]
      have s : D ⊆ pt '' E := by
        refine (isPreconnected_connectedComponentIn (F := Γᶜ)
          (x := pt 0)).subset_left_of_subset_union pEo Sc.isOpen_compl ?_ ?_ ⟨v, v2, v1⟩
        · exact disjoint_left.2 fun y hy c => c (Seq ▸ Or.inl hy)
        · intro y hy
          by_cases c : y ∈ S
          · rw [Seq] at c
            rcases c with c | c
            · exact Or.inl c
            · exact absurd (ΓAI ▸ c) (connectedComponentIn_subset _ _ hy)
          · exact Or.inr c
      exact z0S (Seq ▸ Or.inl (s z0D))
    have y1 : y0 < 1 := lt_of_le_of_ne y01 fun c => x1.ne (both.2 c)
    set s0 := x0 / (1 - x0) with hs0
    set t0 := y0 / (1 - y0) with ht0
    have s00 : 0 < s0 := div_pos x00 (by linarith)
    have t00 : 0 < t0 := div_pos y00 (by linarith)
    have mt : Complex.exp (α s0) = Complex.exp (β t0) := by
      rw [armF_lt x1, armF_lt y1] at meet
      exact pinj meet
    have turn0 := turned s0 t0 s00.le t00.le (fun c => s00.ne' c.1) mt
    set p : ℝ → ℂ := fun r => Complex.exp (α (s0 * r)) with hp
    set q : ℝ → ℂ := fun r => Complex.exp (β (t0 * r)) with hq
    set Γ0 := p '' Icc 0 1 ∪ q '' Icc 0 1 with hΓ0
    have scale : ∀ (γ : ℝ → ℂ) (c : ℝ), 0 < c →
        (fun r => Complex.exp (γ (c * r))) '' Icc 0 1 = (fun s => Complex.exp (γ s)) '' Icc 0 c := by
      intro γ c c0
      have : (fun r => c * r) '' Icc (0 : ℝ) 1 = Icc 0 c := by
        rw [image_mul_left_Icc c0.le zero_le_one, mul_zero, mul_one]
      rw [← this, image_image]
    have ΓΓ0 : Γ = pt '' Γ0 := by
      rw [hΓ, hΓ0, image_union, hp, hq, scale α s0 s00, scale β t0 t00, armF_image α x00.le x1,
        armF_image β y00.le y1]
    have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    have J : IsJordanCurve Γ0 := by
      have cp : Continuous p :=
        Complex.continuous_exp.comp (A.cont.comp (continuous_const.mul continuous_id))
      have cq : Continuous q :=
        Complex.continuous_exp.comp (B.cont.comp (continuous_const.mul continuous_id))
      have ip : InjOn p (Icc 0 1) := fun a ha b hb h =>
        mul_left_cancel₀ s00.ne' (ea (mul_nonneg s00.le ha.1) (mul_nonneg s00.le hb.1) h)
      have iq : InjOn q (Icc 0 1) := fun a ha b hb h =>
        mul_left_cancel₀ t00.ne' (eb (mul_nonneg t00.le ha.1) (mul_nonneg t00.le hb.1) h)
      refine InteractingSLE.Sec7.isJordanCurve_image_union cp.continuousOn cq.continuousOn ip iq
        ?_ ?_ ?_
      · simp only [hp, hq, mul_zero, ab]
      · simp only [hp, hq, mul_one]
        exact mt
      · rintro y ⟨⟨a, ha, rfl⟩, b, hb, h⟩
        have clock : ∀ s : ℝ, 0 ≤ s → ∃ x ∈ Icc (0 : ℝ) 1, x < 1 ∧ x / (1 - x) = s := by
          intro s hs
          have s1 : (0 : ℝ) < 1 + s := by linarith
          have x1' : s / (1 + s) < 1 := (div_lt_one s1).2 (by linarith)
          have : 1 - s / (1 + s) = 1 / (1 + s) := by field_simp; ring
          refine ⟨s / (1 + s), ⟨div_nonneg hs s1.le, x1'.le⟩, x1', ?_⟩
          rw [this]
          field_simp
        obtain ⟨x, hx, x1', ex⟩ := clock (s0 * a) (mul_nonneg s00.le ha.1)
        obtain ⟨y', hy, y1', ey⟩ := clock (t0 * b) (mul_nonneg t00.le hb.1)
        have m : armF α x = armF β y' := by
          rw [armF_lt x1', armF_lt y1', ex, ey]
          exact congrArg pt h.symm
        by_cases c : x = 0 ∧ y' = 0
        · have : s0 * a = 0 := by rw [← ex, c.1, zero_div]
          have a0 : a = 0 := (mul_eq_zero.1 this).resolve_left s00.ne'
          exact Or.inl (by rw [a0])
        · have le := (first x hx y' hy m c).1
          have : s0 ≤ s0 * a := by
            rw [← ex, hs0]
            rcases le.lt_or_eq with d | d
            · exact (clock_lt x1 x1' d).le
            · rw [d]
          have a1 : a = 1 := le_antisymm ha.2 (le_of_mul_le_mul_left (by rwa [mul_one]) s00)
          exact Or.inr (by rw [a1, mem_singleton_iff])
    have Γ00 : (0 : ℂ) ∉ Γ0 := by
      rintro (⟨r, -, h⟩ | ⟨r, -, h⟩)
      · exact Complex.exp_ne_zero _ h
      · exact Complex.exp_ne_zero _ h
    -- the logarithm along the curve does not come back
    set L : ℝ → ℂ := fun τ => if τ ≤ 1 then α (τ * s0) else β ((2 - τ) * t0) + (turn : ℂ) * Complex.I
      with hL
    have Lc : Continuous L := by
      refine Continuous.if_le (A.cont.comp (continuous_id.mul continuous_const))
        ((B.cont.comp ((continuous_const.sub continuous_id).mul continuous_const)).add
          continuous_const) continuous_id continuous_const fun τ h => ?_
      simp only [h, one_mul, show (2 : ℝ) - 1 = 1 by norm_num]
      exact turn0
    have L0 : L 0 = α 0 := by simp only [hL, zero_le_one, if_true, zero_mul]
    have L2 : L 2 = β 0 + (turn : ℂ) * Complex.I := by
      simp only [hL, show ¬((2 : ℝ) ≤ 1) by norm_num, if_false, sub_self, zero_mul]
    have Lm : ∀ τ ∈ Icc (0 : ℝ) 2, Complex.exp (L τ) ∈ Γ0 := by
      intro τ hτ
      by_cases c : τ ≤ 1
      · refine Or.inl ⟨τ, ⟨hτ.1, c⟩, ?_⟩
        simp only [hp, hL, c, if_true, mul_comm s0]
      · refine Or.inr ⟨2 - τ, ⟨by linarith [hτ.2], by linarith [not_le.1 c]⟩, ?_⟩
        simp only [hq, hL, c, if_false, mul_comm t0]
        exact (exp_turn _).symm
    have Lr : Complex.exp (L 0) = Complex.exp (L 2) := by
      rw [L0, L2, ab]
      exact (exp_turn _).symm
    have Lne : L 0 ≠ L 2 := by
      rw [L0, L2, ab]
      exact fun h => vshift_ne _ h.symm
    have bd := zero_inside J Γ00 Lc Lm Lr Lne
    set Bd := connectedComponentIn Γ0ᶜ 0 with hBd
    have Γ0c : IsClosed Γ0 := by
      have : IsClosed (pt ⁻¹' Γ) := Γc.preimage OnePoint.continuous_coe
      rwa [ΓΓ0, preimage_image_eq _ pinj] at this
    have Bo : IsOpen Bd := Γ0c.isOpen_compl.connectedComponentIn
    have Dsub : D ⊆ pt '' Bd := by
      have fr : frontier Bd = Γ0 := jordan_bounded_frontier J Γ00 bd
      refine (isPreconnected_connectedComponentIn (F := Γᶜ)
        (x := pt 0)).subset_left_of_subset_union (v := (closure (pt '' Bd))ᶜ)
        (OnePoint.isOpenMap_coe _ Bo) isClosed_closure.isOpen_compl
        (disjoint_left.2 fun y hy c => c (subset_closure hy)) ?_
        ⟨pt 0, z0D, mem_image_of_mem pt (mem_connectedComponentIn Γ00)⟩
      intro y hy
      by_cases c : y ∈ closure (pt '' Bd)
      · rw [N29_5Fin.closure_pt_image bd, closure_eq_self_union_frontier, fr, image_union] at c
        rcases c with c | c
        · exact Or.inl c
        · exact absurd (ΓΓ0 ▸ c) (connectedComponentIn_subset _ _ hy)
      · exact Or.inr c
    refine Eu (bd.subset fun v hv => ?_)
    exact pinj.mem_set_image.1 (Dsub (ED (mem_image_of_mem pt hv)))
  have Acl : AI ⊆ closure (pt '' E) := by
    have key : AI ⊆ expPacked '' closure G := by
      rw [← hS, Seq]
      exact subset_union_right
    have img : expPacked '' closure G ⊆ closure (expPacked '' G) := cont.image_closure
    rw [← SG]
    exact key.trans img
  have DS : D ⊆ Sᶜ := by
    intro y hy h
    rw [Seq] at h
    rcases h with h | h
    · exact disjoint_left.1 apart h hy
    · exact disjoint_left.1 (apart.closure_left Do) (Acl h) hy
  have CD : zeroComponent S = D := by
    refine Subset.antisymm ?_ ?_
    · exact connectedComponentIn_mono _ (compl_subset_compl.2 ΓS)
    · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn z0D DS
  rw [CD]
  -- the Jordan disk
  have Hne : H.Nonempty := by
    obtain ⟨y, hy⟩ := Gc.nonempty
    rw [← GH] at hy
    exact ⟨_, hy.choose_spec.1⟩
  obtain ⟨z1, hz1⟩ := Hne
  set c := Complex.exp z1 with hcdef
  have cE : pt c ∈ pt '' E := mem_image_of_mem pt (mem_image_of_mem _ hz1)
  set P : ℝ → Sph := fun r => armF α (x0 * r) with hP
  set Q : ℝ → Sph := fun r => armF β (y0 * r) with hQ
  have img : ∀ (γ : ℝ → ℂ) (k : ℝ), 0 < k → (fun r => armF γ (k * r)) '' Icc 0 1 = armF γ '' Icc 0 k := by
    intro γ k k0
    have : (fun r => k * r) '' Icc (0 : ℝ) 1 = Icc 0 k := by
      rw [image_mul_left_Icc k0.le zero_le_one, mul_zero, mul_one]
    rw [← this, image_image]
  have PQ : P '' Icc 0 1 ∪ Q '' Icc 0 1 = Γ := by
    rw [hP, hQ, img α x0 x00, img β y0 y00]
  have mp : ∀ (k : ℝ), 0 < k → k ≤ 1 → MapsTo (fun r => k * r) (Icc (0 : ℝ) 1) (Icc 0 1) :=
    fun k k0 k1 r hr => ⟨mul_nonneg k0.le hr.1, mul_le_one₀ k1 hr.1 hr.2⟩
  have key := sphere_disk (P := P) (Q := Q) (c := c) (z := 0)
    (Fa.comp (continuous_const.mul continuous_id).continuousOn (mp x0 x00 x01))
    (Fb.comp (continuous_const.mul continuous_id).continuousOn (mp y0 y00 y01))
    (fun a ha b hb h => mul_left_cancel₀ x00.ne' (Ia (mp x0 x00 x01 ha) (mp x0 x00 x01 hb) h))
    (fun a ha b hb h => mul_left_cancel₀ y00.ne' (Ib (mp y0 y00 y01 ha) (mp y0 y00 y01 hb) h))
    (by simp only [hP, hQ, mul_zero, armF_zero, ab])
    (by simp only [hP, hQ, mul_one]; exact meet)
    (by
      rintro y ⟨⟨a, ha, rfl⟩, b, hb, h⟩
      by_cases d : x0 * a = 0 ∧ y0 * b = 0
      · refine Or.inl ?_
        simp only [hP, mul_zero, d.1]
      · have le := (first _ (mp x0 x00 x01 ha) _ (mp y0 y00 y01 hb) h.symm d).1
        have a1 : a = 1 := le_antisymm ha.2 (le_of_mul_le_mul_left (by rwa [mul_one]) x00)
        exact Or.inr (by rw [a1, mem_singleton_iff]))
    (by rw [PQ]; exact fun h => disjoint_left.1 dEA cE (ΓA h))
    (by rw [PQ]; exact z0Γ)
    (by
      rw [PQ, ← hD]
      exact fun h => disjoint_left.1 (apart.symm.closure_left pEo) h cE)
  rw [PQ, ← hD] at key
  exact ⟨key.1, z0D, key.2⟩

end Domain

/-- The loop about the origin for two arms in the sector of the walls. -/
theorem loop_of_arms {f g : ℝ → ℂ} (w : TwoWalls f g) (a b : OffRay)
    (A : ArmOn (upSet f ∩ downSet g) f a.u) (B : ArmOn (upSet f ∩ downSet g) g b.u)
    (ta : a.toInfinity) (tb : b.toInfinity) (ab : a.u 0 = b.u 0)
    (apart : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → a.u s = b.u t → s = 0 ∧ t = 0)
    (G : Region) (hG : JordanDisk G) (hfr : frontier G = a.packedArc.trace ∪ b.packedArc.trace)
    (hsub : closure G ⊆ insert (pt (-1)) (insert (pt 1) (packed '' closure (upSet f ∩ downSet g)))) :
    loopAtZero a.physical b.physical (zeroComponent (expPacked '' closure G)) := by
  have ea := w.arm_exp_inj A w.range_f_closure (fun _ _ h => w.injective_f h)
  have eb := w.arm_exp_inj B w.range_g_closure (fun _ _ h => w.injective_g h)
  have Fa := armF_cont A.cont ta
  have Fb := armF_cont B.cont tb
  have Ia := armF_injOn ea
  have Ib := armF_injOn eb
  obtain ⟨tra, χa, ha⟩ := phys_run a A.cont ta A.inj Fa Ia
  obtain ⟨trb, χb, hb⟩ := phys_run b B.cont tb B.inj Fb Ib
  obtain ⟨T, T0, hpos, hchain⟩ := w.arms_chain A B apart
  have T1 : (0 : ℝ) < 1 + T := by linarith
  have low : ∀ x : ℝ, 0 ≤ x → x < 1 → T ≤ x / (1 - x) → T / (1 + T) ≤ x := by
    intro x _ x1 h
    rw [div_le_iff₀ T1]
    have := (le_div_iff₀ (show (0 : ℝ) < 1 - x by linarith)).1 h
    nlinarith
  have x11 : T / (1 + T) ≤ 1 := (div_le_one T1).2 (by linarith)
  have zero : ∀ x : ℝ, x < 1 → x / (1 - x) = 0 → x = 0 := fun x x1 h =>
    (div_eq_zero_iff.1 h).resolve_right (by linarith : (1 : ℝ) - x ≠ 0)
  have data : ∀ x ∈ unitInterval, ∀ y ∈ unitInterval, armF a.u x = armF b.u y → x < 1 →
      y < 1 ∧ Complex.exp (a.u (x / (1 - x))) = Complex.exp (b.u (y / (1 - y))) := by
    intro x _ y hy e x1
    have y1 : y < 1 := lt_one_of_armF hy.2 (e ▸ armF_ne_pole x1)
    rw [armF_lt x1, armF_lt y1] at e
    exact ⟨y1, pt_inj e⟩
  have ends : ∀ y ∈ unitInterval, armF b.u y = pole → y = 1 := fun y hy e =>
    le_antisymm hy.2 (not_lt.1 fun c => armF_ne_pole c e)
  obtain ⟨x0, y0, x00, x01, y00, y01, meet, first⟩ := first_meet (F := armF a.u) (G := armF b.u)
    Fa Fb Ib (by rw [armF_one, armF_one]) (x1 := T / (1 + T)) (div_pos T0 T1) x11
    (by
      intro x hx y hy e nz
      rcases hx.2.lt_or_eq with x1 | x1
      · obtain ⟨y1, m⟩ := data x hx y hy e x1
        obtain ⟨h1, h2, -⟩ := hpos _ _ (clock_nonneg hx.1 x1) (clock_nonneg hy.1 y1)
          (fun c => nz ⟨zero x x1 c.1, zero y y1 c.2⟩) m
        exact ⟨low x hx.1 x1 h1, low y hy.1 y1 h2⟩
      · rw [x1, armF_one] at e
        rw [x1, ends y hy e.symm]
        exact ⟨x11, x11⟩)
    (by
      intro x hx y hy x' hx' y' hy' e e' lx lx' lt
      rcases hx'.2.lt_or_eq with x1' | x1'
      swap
      · rw [x1', armF_one] at e'
        rw [ends y' hy' e'.symm]
        exact hy.2
      have x1 : x < 1 := lt.trans x1'
      obtain ⟨y1, m⟩ := data x hx y hy e x1
      obtain ⟨y1', m'⟩ := data x' hx' y' hy' e' x1'
      have pos : ∀ z : ℝ, T / (1 + T) ≤ z → z < 1 → z / (1 - z) ≠ 0 := by
        intro z hz z1 c
        rw [zero z z1 c] at hz
        exact absurd hz (not_le.2 (div_pos T0 T1))
      have t := hchain _ _ _ _ (clock_nonneg hx.1 x1) (clock_nonneg hy.1 y1)
        (clock_nonneg hx'.1 x1') (clock_nonneg hy'.1 y1')
        (fun c => pos x lx x1 c.1) (fun c => pos x' lx' x1' c.1) m m' (clock_lt x1 x1' lt)
      refine le_of_not_gt fun c => ?_
      exact absurd t (not_lt.2 (clock_lt y1' y1 c).le))
  have turned : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ¬(s = 0 ∧ t = 0) →
      Complex.exp (a.u s) = Complex.exp (b.u t) → a.u s = b.u t + (turn : ℂ) * Complex.I :=
    fun s t hs ht nz e => (hpos s t hs ht nz e).2.2
  obtain ⟨JC, z0C, frC⟩ := loop_domain w A B ta tb ab G hG (tra ▸ trb ▸ hfr) hsub x00 x01 y00 y01
    meet first turned
  set q1 := χa.symm ⟨x0, x00.le, x01⟩ with hq1
  set q2 := χb.symm ⟨y0, y00.le, y01⟩ with hq2
  have c1 : (χa q1 : ℝ) = x0 := by rw [hq1, χa.apply_symm_apply]
  have c2 : (χb q2 : ℝ) = y0 := by rw [hq2, χb.apply_symm_apply]
  have pos1 : ∀ (χ : unitInterval ≃o unitInterval) (q : unitInterval), (0 : ℝ) < χ q → (0 : ℝ) < q := by
    intro χ q h
    refine lt_of_le_of_ne q.2.1 fun e => ?_
    have : q = ⟨0, by simp⟩ := Subtype.ext e.symm
    rw [this, iso_zero] at h
    exact lt_irrefl _ h
  obtain ⟨ls, lt, lf⟩ := part_facts Fa Ia a.physical χa ha x00 x01 q1 c1
  obtain ⟨rs, rt, -⟩ := part_facts Fb Ib b.physical χb hb y00 y01 q2 c2
  have start : a.physical.start = armF a.u 0 := by
    have := ha ⟨0, by simp⟩
    rwa [iso_zero] at this
  refine ⟨JC, z0C, ((q1 : ℝ), (q2 : ℝ)), ⟨⟨⟨pos1 χa q1 (c1 ▸ x00), q1.2.2⟩,
    ⟨pos1 χb q2 (c2 ▸ y00), q2.2.2⟩, ?_⟩, ?_⟩, ls, rs, ?_, ?_⟩
  · show a.physical.run q1 = b.physical.run q2
    rw [ha q1, hb q2, c1, c2]
    exact meet
  · rintro ⟨s, t⟩ ⟨hs, ht, e⟩
    have sI : s ∈ unitInterval := Ioc_subset_Icc_self hs
    have tI : t ∈ unitInterval := Ioc_subset_Icc_self ht
    change a.physical.run s = b.physical.run t at e
    rw [ha ⟨s, sI⟩, hb ⟨t, tI⟩] at e
    have nz : (0 : ℝ) < χa ⟨s, sI⟩ := by
      have h0 : (⟨0, by simp⟩ : unitInterval) < ⟨s, sI⟩ := hs.1
      have := χa.strictMono h0
      change (χa ⟨0, _⟩ : ℝ) < χa ⟨s, sI⟩ at this
      rwa [iso_zero] at this
    obtain ⟨h1, h2⟩ := first _ (χa _).2 _ (χb _).2 e fun c => nz.ne' c.1
    refine Prod.le_def.2 ⟨?_, ?_⟩
    · show (q1 : ℝ) ≤ s
      have : q1 ≤ ⟨s, sI⟩ := by
        rw [hq1, χa.symm_apply_le]
        exact h1
      exact this
    · show (q2 : ℝ) ≤ t
      have : q2 ≤ ⟨t, tI⟩ := by
        rw [hq2, χb.symm_apply_le]
        exact h2
      exact this
  · show frontier _ = (a.physical.part 0 q1).trace ∪ (b.physical.part 0 q2).trace
    rw [lt, rt]
    exact frC
  · show (a.physical.part 0 q1).trace ∩ (b.physical.part 0 q2).trace =
      {a.physical.start, (a.physical.part 0 q1).finish}
    rw [lt, rt, start, lf]
    refine Subset.antisymm ?_ ?_
    · rintro y ⟨⟨x, hx, rfl⟩, z, hz, e⟩
      have xI : x ∈ unitInterval := ⟨hx.1, hx.2.trans x01⟩
      have zI : z ∈ unitInterval := ⟨hz.1, hz.2.trans y01⟩
      by_cases c : x = 0 ∧ z = 0
      · exact Or.inl (by rw [c.1])
      · have le := (first x xI z zI e.symm c).1
        exact Or.inr (by rw [le_antisymm hx.2 le, mem_singleton_iff])
    · rintro y (rfl | rfl)
      · refine ⟨⟨0, left_mem_Icc.2 x00.le, rfl⟩, 0, left_mem_Icc.2 y00.le, ?_⟩
        rw [armF_zero, armF_zero, ab]
      · exact ⟨⟨x0, right_mem_Icc.2 x00.le, rfl⟩, y0, right_mem_Icc.2 y00.le, meet.symm⟩

/-- The trace of a curve cut at any time is in the trace of the curve. -/
theorem part_trace_subset (c : Curve) (a b : ℝ) : (c.part a b).trace ⊆ c.trace := by
  have cr : Continuous c.run := by
    have e : c.run = IccExtend (zero_le_one : (0 : ℝ) ≤ 1) (fun u : unitInterval => c.run u) := by
      funext t
      unfold IccExtend Curve.run
      simp only [Function.comp_apply, (projIcc 0 1 zero_le_one t).2, dif_pos, Subtype.coe_eta]
      split_ifs with h1 h2
      · rw [projIcc_of_mem zero_le_one h1]
      · rw [projIcc_of_le_left zero_le_one h2.le]
        rfl
      · have : 1 ≤ t := le_of_lt (lt_of_not_ge fun c' => h1 ⟨not_lt.1 h2, c'⟩)
        rw [projIcc_of_right_le zero_le_one this]
        rfl
    rw [e]
    refine Continuous.Icc_extend' ?_
    have : (fun u : unitInterval => c.run u) = fun u => c.rep u := by
      funext u
      unfold Curve.run
      rw [dif_pos u.2]
    rw [this]
    exact c.rep.continuous
  have mem : ∀ t, c.run t ∈ c.trace := by
    intro t
    unfold Curve.trace Curve.run
    split_ifs with h1 h2
    · refine ⟨t, h1, ?_⟩
      exact dif_pos h1
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨1, by simp, by simp⟩
  rw [Curve.part, IGBlueprint.Lib.N30_2Trace.trace_ofFun
    (show ContinuousOn (fun s => c.run (a + (b - a) * s)) unitInterval from
      (cr.comp (by fun_prop)).continuousOn)]
  rintro y ⟨s, -, rfl⟩
  exact mem _

private theorem strip_lens (K : ℝ) (p : Seed) (hK : 8 ≤ K) (d : Walls) (hs : sectorShape K p d) :
    (occupiedStrip p d).valid ∧ points (occupiedStrip p d).dom = sectorInterior p d := by
  obtain ⟨-, -, hne, -, hlens, h8, -⟩ := hs
  have hconn := (h8 hK).2
  have hcomp : IsComp (sectorInterior p d) (sectorInterior p d) := by
    obtain ⟨a, ha⟩ := hne
    exact ⟨a, ha, (hconn.isPreconnected.connectedComponentIn ha).symm⟩
  have hex : ∃ l : Lens, l.occupied p d ∧ l.scaled := by
    obtain ⟨l, h1, h2, -⟩ := hlens _ hcomp
    exact ⟨l, h1, h2⟩
  have hsp : (occupiedStrip p d).occupied p d ∧ (occupiedStrip p d).scaled := Classical.epsilon_spec hex
  refine ⟨hsp.1.1.1, ?_⟩
  obtain ⟨a, ha, he⟩ : IsComp (sectorInterior p d) (points (occupiedStrip p d).dom) := hsp.1.1.2.1
  rw [he]
  exact hconn.isPreconnected.connectedComponentIn ha

/-- 46.1, `loop_zero`, from the band picture, the shape of the walls and the two facts on the arms. -/
theorem loop_zero_of (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) (u : ℂ)
    (harm : ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      (regularArms p x.rep u).1.toInfinity ∧ (regularArms p x.rep u).2.toInfinity ∧
        (regularArms p x.rep u).1.u 0 = u ∧ (regularArms p x.rep u).2.u 0 = u)
    (hband : ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      ∃ G : Region, JordanDisk G ∧ (stripPrefix K p u x.rep).trace = closure G ∧
        frontier G = (regularArms p x.rep u).1.packedArc.trace ∪
          (regularArms p x.rep u).2.packedArc.trace)
    (hshape : ∀ᵐ x ∂wpField p.r, sectorShape K p (sectorWalls p x.rep))
    (hin : ∀ᵐ x ∂wpField p.r, (highStrip K p x.rep).trace ⊆ packedSector p (sectorWalls p x.rep))
    (hchart : ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      ((graphPath K (criticalPair K)
        (signedIn (dual K) (shift ((occupiedStrip p (sectorWalls p x.rep)).field p 0 x.rep) (π * chi (dual K)))))).trace = closure half ∧
      ∀ z ∈ H, ((occupiedStrip p (sectorWalls p x.rep)).chart ∘ exchange) (pt z) = packed u →
        ∃ L R : Curve, ∃ A : Region, ∃ T₁ T₂ : ℝ,
          L.start = pt z ∧ R.start = pt z ∧
          L.finish ∈ Side.left.physicalRay ∧ R.finish ∈ Side.right.physicalRay ∧
          L.trace ∩ R.trace = {pt z} ∧
          JordanDisk A ∧ A ⊆ half ∧
          frontier A = (linePiece (value L.finish).re (value R.finish).re).trace ∪ L.trace ∪ R.trace ∧
          (((graphPath K (criticalPair K)
        (signedIn (dual K) (shift ((occupiedStrip p (sectorWalls p x.rep)).field p 0 x.rep) (π * chi (dual K)))))).through {pt z}).trace = closure A ∧
          ChartSide ((occupiedStrip p (sectorWalls p x.rep)).chart ∘ exchange) p (sectorWalls p x.rep)
            (regularArms p x.rep u).1 (wallLines p (sectorWalls p x.rep)).1 L T₁ ∧
          ChartSide ((occupiedStrip p (sectorWalls p x.rep)).chart ∘ exchange) p (sectorWalls p x.rep)
            (regularArms p x.rep u).2 (wallLines p (sectorWalls p x.rep)).2 R T₂)
    (hwall : ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      WallFrom p (sectorWalls p x.rep) (regularArms p x.rep u).1 (wallLines p (sectorWalls p x.rep)).1 ∧
      WallFrom p (sectorWalls p x.rep) (regularArms p x.rep u).2 (wallLines p (sectorWalls p x.rep)).2) :
    ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      loopAtZero (regularArms p x.rep u).1.physical (regularArms p x.rep u).2.physical
        (zeroComponent (expPacked '' (stripPrefix K p u x.rep).trace)) := by
  filter_upwards [harm, hband, hshape, hin, hchart, hwall, ae_arms_simple K p hK hp u,
    arms_apart K p hK hp u harm hshape hchart hwall] with x ha hb hs hi hc hw hsim hap hu
  obtain ⟨ta, tb, a0, b0⟩ := ha hu
  obtain ⟨G, hG, htr, hfr⟩ := hb hu
  obtain ⟨⟨ca, -, -⟩, ⟨cb, -, -⟩⟩ := hsim
  obtain ⟨ia, ib, meet⟩ := hap hu
  obtain ⟨hval, hdom⟩ := strip_lens K p hK _ hs
  obtain ⟨-, -, hroom, -⟩ := push_disk (occupiedStrip p (sectorWalls p x.rep)) hval
  have hu' : packed u ∈ ((occupiedStrip p (sectorWalls p x.rep)).chart ∘ exchange) '' half := by
    rw [hroom]
    refine mem_image_of_mem packed ?_
    change u ∈ points (occupiedStrip p (sectorWalls p x.rep)).dom
    rw [hdom]; exact hu
  obtain ⟨y, ⟨z, hz, rfl⟩, hzu⟩ := hu'
  obtain ⟨L, R, A, T1, T2, -, -, -, -, -, -, -, -, -, hcs1, hcs2⟩ := (hc hu).2 z hz hzu
  obtain ⟨hw1, hw2⟩ := hw hu
  have side : ∀ (arm : OffRay) (wl : Passage) (F : SphereMap) (C : Curve) (T : ℝ),
      ChartSide F p (sectorWalls p x.rep) arm wl C T →
      WallFrom p (sectorWalls p x.rep) arm wl → Continuous arm.u → InjOn arm.u (Ici 0) →
      ArmOn (sectorInterior p (sectorWalls p x.rep)) wl.pos arm.u := by
    intro arm wl F C T cs wf cc ij
    obtain ⟨T0, -, -, hint, hwl⟩ := cs
    obtain ⟨σ, σm, -, hσ⟩ := wf T T0 hint hwl
    exact ⟨cc, ij, T, T0, hint, σ, σm, fun t ht => (hσ t ht).2⟩
  have A1 := side _ _ _ _ _ hcs1 hw1 ca ia
  have A2 := side _ _ _ _ _ hcs2 hw2 cb ib
  obtain ⟨l1, l2, hne, hinj, -, h8, -⟩ := hs
  have walls : TwoWalls (wallLines p (sectorWalls p x.rep)).1.pos
      (wallLines p (sectorWalls p x.rep)).2.pos :=
    ⟨IGBlueprint.Lib.N29_5.properLine_of_line l1, IGBlueprint.Lib.N29_5.properLine_of_line l2,
      disjoint_iff_inter_eq_empty.2 (h8 hK).1, hne, (h8 hK).2.isPreconnected, hinj⟩
  have sub : closure G ⊆ insert (pt (-1)) (insert (pt 1) (packed ''
      closure (upSet (wallLines p (sectorWalls p x.rep)).1.pos ∩
        downSet (wallLines p (sectorWalls p x.rep)).2.pos))) := by
    have e : sectorClosed p (sectorWalls p x.rep) =
        closure (upSet (wallLines p (sectorWalls p x.rep)).1.pos ∩
          downSet (wallLines p (sectorWalls p x.rep)).2.pos) := walls.closed_eq
    rw [← htr, ← e]
    refine Subset.trans ?_ hi
    exact part_trace_subset _ _ _
  rw [htr]
  exact loop_of_arms walls _ _ A1 A2 ta tb (a0.trans b0.symm) meet G hG hfr sub

end IGBlueprint.Lib.N46_1
