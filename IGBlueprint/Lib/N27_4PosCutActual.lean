import IGBlueprint.Lib.N27_4ClearTransfer
import IGBlueprint.Lib.N27_4StdCoupling
import IGBlueprint.Lib.N4_6ClockAlive
import IGBlueprint.S27OrderData
import IGBlueprint.S05
import IGBlueprint.Lib.N4_6LiftDense
import IGBlueprint.Lib.N4_6LandingDensity
import IGBlueprint.Lib.N4_6PrefixGeom
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.StrongMarkovPrefix
import IGBlueprint.Lib.N5_2FiniteSimple
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N3_2
import IGBlueprint.Lib.N4_5ZT
import IGBlueprint.Lib.N5_3PhysicalHolder
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N27_4RefPair
import IGBlueprint.Lib.N27_4CutEvent
import IGBlueprint.Lib.N27_4TwoSlitFiber
import IGBlueprint.Lib.N27_4TwoSlitConstruct

/-!
# Node 27.4, part 20: concrete proof of positive-probability two-slit capacity separation

Proves directly from ONLY the original blueprint inputs (`n5_1`, `n5_3`, `N4_6LiftDense`,
`N4_6LandingDensity`, `N62_4.uniformStageGraph`, `N61_1.life_eq_top_of_legal`) with ZERO
assumed witnesses:
* `run_cl_eq_pt_eta_alive`: for ANY generated stage `a` with `Continuous a.W`, `a.W 0 = 0`,
  `0 < a.life`, and `(s : ℝ≥0∞) < a.life`, `a.path.run (StrongMarkov.cl a s) = pt (a.η s)`.
* `noRealInterval_of_simple_generated`: for any simple generated stage `a` with `Continuous a.W`,
  `a.W 0 = 0`, `0 < a.life`, `a.path.start = pt 0`, `a.path.finish = pole`, we have
  `noRealInterval a.path s` for every `s : Side` (direct from `N4_6LiftDense.exists_interior_between`).
* `ae_noRealInterval_chordal`: for `flowing k` and any `w.ready`, a.e. curve from `chordal k w`
  is simple, `halfChord`, and satisfies `noRealInterval c s` for both sides `s`.
* `measurableSet_disjoint_run`, `measurableSet_orderBreak`: Borel sets of pairs of curves.
* `exists_pocket_of_readsSecond`: the branch in the single pocket of an interior first curve.
* `ae_excursion_and_order`: the second curve leaves the first one at a rational time, and their
  contacts come in the same order on both curves.
* `refPair_ae_facts`: the almost sure facts about the two reference stages on `P_ref`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

/-! ### `a.path.run (cl a s) = pt (a.η s)` for any alive time `s < a.life` -/

theorem run_cl_eq_pt_eta_alive {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (h0 : a.W 0 = 0) (hl : 0 < a.life) {s : ℝ≥0} (hs : (s : ℝ≥0∞) < a.life) :
    a.path.run (StrongMarkov.cl a s) = pt (a.η s) := by
  exact N4_6ClockAlive.run_cl_eq hg (N4_6PrefixGeom.clock_raw_pos_alive hg hW h0 hl) s

/-! ### `noRealInterval` for any simple generated stage via `N4_6LiftDense.exists_interior_between` -/

theorem noRealInterval_of_simple_generated {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (h0 : a.W 0 = 0) (hl : 0 < a.life)
    (hsimp : a.path.Simple) (hstart : a.path.start = pt 0) (hfin : a.path.finish = pole)
    (s : Side) : noRealInterval a.path s := by
  unfold noRealInterval
  by_contra hne
  obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.2 hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x₀ hx₀
  have hIcc_sub : Icc (x₀ - ε / 2) (x₀ + ε / 2) ⊆ a.path.realTrace ∩ s.ray := fun x hx => by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  -- `a.path.run` is a homeomorphism `unitInterval ≃ₜ a.path.trace` (compact to Hausdorff).
  have hrun_cont : Continuous a.path.run := N17_2Window.continuous_run a.path
  let e_run : unitInterval ≃ₜ a.path.trace :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (fun u : unitInterval =>
        (⟨a.path.run u.1, ⟨u.1, u.2, rfl⟩⟩ : a.path.trace))
        ⟨fun u₁ u₂ h => Subtype.ext (hsimp u₁.2 u₂.2 (congrArg Subtype.val h)),
         fun ⟨_, t, ht, rfl⟩ => ⟨⟨t, ht⟩, rfl⟩⟩)
      (show Continuous (fun u : unitInterval =>
        (⟨a.path.run u.1, ⟨u.1, u.2, rfl⟩⟩ : a.path.trace)) from
        (hrun_cont.comp continuous_subtype_val).subtype_mk _)
  -- Preimage of the connected interval `realPt '' Icc (x₀ - ε/2) (x₀ + ε/2)` is connected in `unitInterval`.
  let K : Set Sph := realPt '' Icc (x₀ - ε / 2) (x₀ + ε / 2)
  have hK_sub_trace : K ⊆ a.path.trace := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨t, ht, hrt⟩ := (hIcc_sub hx).1
    exact ⟨t, ht, hrt⟩
  let K_sub : Set a.path.trace := {p | p.1 ∈ K}
  have hK_conn : IsConnected K_sub := by
    let f_K : Icc (x₀ - ε / 2) (x₀ + ε / 2) → a.path.trace :=
      fun x => ⟨realPt x.1, hK_sub_trace ⟨x.1, x.2, rfl⟩⟩
    have hf_cont : Continuous f_K :=
      (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp continuous_subtype_val)).subtype_mk _
    have hrange : K_sub = range f_K := by
      ext ⟨p, hp⟩
      simp only [K_sub, mem_setOf_eq, mem_range, Subtype.mk.injEq, K, mem_image, f_K]
      exact ⟨fun ⟨x, hx, hxp⟩ => ⟨⟨x, hx⟩, hxp⟩, fun ⟨⟨x, hx⟩, hxp⟩ => ⟨x, hx, hxp⟩⟩
    rw [hrange]
    haveI : ConnectedSpace (Icc (x₀ - ε / 2) (x₀ + ε / 2)) :=
      isConnected_iff_connectedSpace.1 ⟨⟨x₀, by linarith, by linarith⟩, isPreconnected_Icc⟩
    exact isConnected_range hf_cont
  let J : Set ℝ := Subtype.val '' (e_run.symm '' K_sub)
  have hJ_conn : IsConnected J :=
    (hK_conn.image e_run.symm e_run.symm.continuous.continuousOn).image
      Subtype.val continuous_subtype_val.continuousOn
  have hJ_mem : ∀ t ∈ J, t ∈ Ioo (0 : ℝ) 1 ∧ a.path.run t ∈ K := by
    intro t ht
    obtain ⟨⟨t', ht'⟩, ⟨⟨p, hp⟩, hpK, hsym⟩, rfl⟩ := ht
    have hrun_t : a.path.run t' = p := by
      have h1 : e_run ⟨t', ht'⟩ = ⟨p, hp⟩ := by rw [← hsym, e_run.apply_symm_apply]
      exact congrArg Subtype.val h1
    have ht0 : t' ≠ 0 := by
      intro h0'
      rw [h0'] at hrun_t
      obtain ⟨x, hx, hxp⟩ := hpK
      have h0x : pt (0 : ℂ) = realPt x := hstart.symm.trans (hrun_t.trans hxp.symm)
      have hx0' : x = 0 := by exact_mod_cast (OnePoint.coe_injective h0x).symm
      have hray : 0 < s.sign * x := (hIcc_sub hx).2
      rw [hx0', mul_zero] at hray
      exact lt_irrefl 0 hray
    have ht1 : t' ≠ 1 := by
      intro h1'
      rw [h1'] at hrun_t
      obtain ⟨x, -, hxp⟩ := hpK
      have hpx : pole = realPt x := hfin.symm.trans (hrun_t.trans hxp.symm)
      exact OnePoint.coe_ne_infty (x : ℂ) hpx.symm
    exact ⟨⟨lt_of_le_of_ne ht'.1 (Ne.symm ht0), lt_of_le_of_ne ht'.2 ht1⟩, hrun_t ▸ hpK⟩
  -- Pick the two distinct preimages `u₁, u₂ ∈ J` of `x₀ - ε/2` and `x₀ + ε/2`.
  let p₁ : a.path.trace := ⟨realPt (x₀ - ε / 2), hK_sub_trace ⟨x₀ - ε / 2, by constructor <;> linarith, rfl⟩⟩
  let p₂ : a.path.trace := ⟨realPt (x₀ + ε / 2), hK_sub_trace ⟨x₀ + ε / 2, by constructor <;> linarith, rfl⟩⟩
  let u₁ : ℝ := (e_run.symm p₁).1
  let u₂ : ℝ := (e_run.symm p₂).1
  have hu₁J : u₁ ∈ J := ⟨e_run.symm p₁, ⟨p₁, ⟨x₀ - ε / 2, ⟨by linarith, by linarith⟩, rfl⟩, rfl⟩, rfl⟩
  have hu₂J : u₂ ∈ J := ⟨e_run.symm p₂, ⟨p₂, ⟨x₀ + ε / 2, ⟨by linarith, by linarith⟩, rfl⟩, rfl⟩, rfl⟩
  have hu12 : u₁ ≠ u₂ := by
    intro heq
    have h1 : e_run.symm p₁ = e_run.symm p₂ := Subtype.ext heq
    have h2 : p₁ = p₂ := e_run.symm.injective h1
    have h3 : ((x₀ - ε / 2 : ℝ) : ℂ) = ((x₀ + ε / 2 : ℝ) : ℂ) :=
      OnePoint.coe_injective (congrArg Subtype.val h2)
    have h4 : x₀ - ε / 2 = x₀ + ε / 2 := Complex.ofReal_injective h3
    linarith
  -- Order the pair as `v₁ < v₂` with `Icc v₁ v₂ ⊆ J`.
  let v₁ := min u₁ u₂
  let v₂ := max u₁ u₂
  have hv₁J : v₁ ∈ J := by rcases le_total u₁ u₂ with h | h <;> simp [v₁, h, hu₁J, hu₂J]
  have hv₂J : v₂ ∈ J := by rcases le_total u₁ u₂ with h | h <;> simp [v₂, h, hu₁J, hu₂J]
  have hv12 : v₁ < v₂ := by
    rcases lt_or_gt_of_ne hu12 with h | h
    · simp [v₁, v₂, h.le, h]
    · simp [v₁, v₂, h.le, h]
  have hIcc_J : Icc v₁ v₂ ⊆ J := hJ_conn.Icc_subset hv₁J hv₂J
  have hv₁_Ioo := (hJ_mem v₁ hv₁J).1
  have hv₂_Ioo := (hJ_mem v₂ hv₂J).1
  obtain ⟨τ₁, hτ₁L, hcl₁, -⟩ :=
    N4_6LandingDensity.exists_alive_time_of_run hg hW h0 hl ⟨hv₁_Ioo.1.le, hv₁_Ioo.2⟩
  obtain ⟨τ₂, hτ₂L, hcl₂, -⟩ :=
    N4_6LandingDensity.exists_alive_time_of_run hg hW h0 hl ⟨hv₂_Ioo.1.le, hv₂_Ioo.2⟩
  have hτ12 : τ₁ < τ₂ := by
    by_contra hge
    have hle : τ₂ ≤ τ₁ := not_lt.1 hge
    have : v₂ ≤ v₁ := hcl₂ ▸ hcl₁ ▸ StrongMarkov.cl_mono a hle
    exact hv12.not_ge this
  obtain ⟨τ, hτ_in, hτH⟩ := N4_6LiftDense.exists_interior_between hg hW h0 hτ12 hτ₂L
  have hτL : (τ : ℝ≥0∞) < a.life := (ENNReal.coe_le_coe.2 hτ_in.2.le).trans_lt hτ₂L
  have hcl_in : StrongMarkov.cl a τ ∈ Icc v₁ v₂ :=
    ⟨hcl₁ ▸ StrongMarkov.cl_mono a hτ_in.1.le, hcl₂ ▸ StrongMarkov.cl_mono a hτ_in.2.le⟩
  have hrun_in : a.path.run (StrongMarkov.cl a τ) ∈ K := (hJ_mem _ (hIcc_J hcl_in)).2
  rw [run_cl_eq_pt_eta_alive hg hW h0 hl hτL] at hrun_in
  obtain ⟨x, -, hpx⟩ := hrun_in
  have hzx : a.η τ = (x : ℂ) := OnePoint.coe_injective hpx.symm
  have him : 0 < (a.η τ).im := hτH
  rw [hzx, Complex.ofReal_im] at him
  exact lt_irrefl 0 him

/-- For `flowing k` and any `w.legal`, almost every curve from `chordal k w` is simple,
`halfChord`, and satisfies `noRealInterval c s` for every `s : Side`. -/
theorem ae_noRealInterval_chordal {k : ℝ} (hk : flowing k) {w : Word} (hw : w.legal)
    (s : Side) :
    ∀ᵐ c ∂chordal k w, c.Simple ∧ halfChord c ∧ noRealInterval c s := by
  have hord : ordinary k := ⟨hk.1, hk.2.le⟩
  obtain ⟨e, X, h, hstd, ⟨hXm, ⟨F, B, hC⟩, -⟩, -, hlaw⟩ := exists_standard_coupling hk.1 hw.1
  haveI : IsProbabilityMeasure e.law := hC.1
  haveI : StandardBorelSpace e.space := hstd
  have hXh : Measurable fun ω => (X ω, h ω) := hXm.prodMk hC.2.1.2.1
  have hstage : ∀ᵐ ω ∂e.law, (X ω).generated ∧ Continuous (X ω).W ∧ (X ω).W 0 = 0 ∧
      (X ω).life = ⊤ := by
    have h1 := ae_coupled_stage hord hw
    rw [← hlaw] at h1
    exact ae_of_ae_map hXh.aemeasurable h1
  have hX_law : e.law.map X = stageLaw k w := by
    rw [← N15_6.coupled_fst hk.1 hw.1, ← hlaw, Measure.map_map measurable_fst hXh]
    rfl
  have hpath_aem : AEMeasurable Stage.path (e.law.map X) := by
    rw [hX_law]
    exact PathMeasurable.aemeasurable_path hk.1 hw.1
  have hchord : chordal k w = e.law.map (Stage.path ∘ X) := by
    rw [N3_2.chordal_eq hk.1 hw.1 (N2_6.isStageLaw_stageLaw hk.1 hw.1), ← hX_law,
      AEMeasurable.map_map_of_aemeasurable hpath_aem hXm.aemeasurable]
  have hpath_e : AEMeasurable (Stage.path ∘ X) e.law := hpath_aem.comp_measurable hXm
  have hsimp : ∀ᵐ ω ∂e.law, (X ω).path.Simple ∧ halfChord (X ω).path := by
    have h1 := N5_3.ae_legal_chord hord hw
    rw [hchord] at h1
    exact ae_of_ae_map hpath_e h1
  rw [hchord, Measure.map_congr hpath_e.ae_eq_mk]
  refine AeFactor.ae_map_of_ae hpath_e.measurable_mk ?_
  filter_upwards [hsimp, hstage, hpath_e.ae_eq_mk] with ω h1 h2 h3
  rw [← h3]
  exact ⟨h1.1, h1.2, noRealInterval_of_simple_generated h2.1 h2.2.1 h2.2.2.1
    (by rw [h2.2.2.2]; exact ENNReal.zero_lt_top) h1.1 h1.2.1 h1.2.2.1 s⟩

/-! ### Borel sets of pairs of curves -/

theorem measurableSet_exists_of_countable {ι α : Type*} [Countable ι] [MeasurableSpace α]
    {p : ι → α → Prop} (h : ∀ i, MeasurableSet {a | p i a}) : MeasurableSet {a | ∃ i, p i a} := by
  have e : {a | ∃ i, p i a} = ⋃ i, {a | p i a} := by
    ext a
    simp
  rw [e]
  exact MeasurableSet.iUnion h

/-- Disjointness of two compact pieces of curves is a Borel condition: it says that the distances
at countably many pairs of times stay away from zero. -/
theorem measurableSet_disjoint_run {K L : Set ℝ} (hK : IsCompact K) (hL : IsCompact L) :
    MeasurableSet {p : Curve × Curve | Disjoint (p.1.run '' K) (p.2.run '' L)} := by
  letI : MetricSpace Sph := CurveBorel.sphMetric
  haveI : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  haveI : BorelSpace Sph := PathMeasurable.sph_borel
  obtain ⟨s, hs, hsd⟩ := TopologicalSpace.exists_countable_dense ↥(K ×ˢ L)
  have hset : {p : Curve × Curve | Disjoint (p.1.run '' K) (p.2.run '' L)} =
      ⋃ n : ℕ, ⋂ x ∈ s, {p : Curve × Curve |
        1 / ((n : ℝ) + 1) ≤ dist (p.1.run x.1.1) (p.2.run x.1.2)} := by
    ext p
    have hf : Continuous fun x : ℝ × ℝ => dist (p.1.run x.1) (p.2.run x.2) :=
      ((N17_2Window.continuous_run p.1).comp continuous_fst).dist
        ((N17_2Window.continuous_run p.2).comp continuous_snd)
    simp only [mem_iUnion, mem_iInter]
    constructor
    · intro hd
      obtain ⟨δ, hδ, hle⟩ := (hK.prod hL).exists_forall_le' (a := 0) hf.continuousOn
        fun x hx => dist_pos.2 fun he =>
          Set.disjoint_left.1 hd ⟨x.1, hx.1, rfl⟩ ⟨x.2, hx.2, he.symm⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      exact ⟨n, fun x _ => hn.le.trans (hle x.1 x.2)⟩
    · rintro ⟨n, hn⟩
      have hcl : IsClosed {x : ↥(K ×ˢ L) |
          1 / ((n : ℝ) + 1) ≤ dist (p.1.run x.1.1) (p.2.run x.1.2)} :=
        isClosed_le continuous_const (hf.comp continuous_subtype_val)
      have hall : ∀ x : ↥(K ×ˢ L), 1 / ((n : ℝ) + 1) ≤ dist (p.1.run x.1.1) (p.2.run x.1.2) :=
        fun x => closure_minimal (fun y hy => hn y hy) hcl (hsd x)
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
      have h1 : 1 / ((n : ℝ) + 1) ≤ dist (p.1.run u) (p.2.run v) := hall ⟨(u, v), hu, hv⟩
      rw [he, dist_self] at h1
      exact absurd h1 (not_le.2 (by positivity))
  rw [hset]
  exact MeasurableSet.iUnion fun n => MeasurableSet.biInter hs fun x _ =>
    measurableSet_le measurable_const
      (((N1_1.measurable_run x.1.1).comp measurable_fst).dist
        ((N1_1.measurable_run x.1.2).comp measurable_snd))

/-- Two contacts of `c` and `y` come in opposite orders. -/
def OrderBreak (c y : Curve) : Prop :=
  ∃ t : (ℚ × ℚ) × (ℚ × ℚ), ((t.1.1 : ℝ) < t.1.2 ∧ (t.2.1 : ℝ) < t.2.2) ∧
    ¬ Disjoint (c.run '' Icc 0 (t.1.1 : ℝ)) (y.run '' Icc (t.2.2 : ℝ) 1) ∧
    ¬ Disjoint (c.run '' Icc (t.1.2 : ℝ) 1) (y.run '' Icc 0 (t.2.1 : ℝ))

theorem measurableSet_orderBreak : MeasurableSet {p : Curve × Curve | OrderBreak p.1 p.2} :=
  measurableSet_exists_of_countable fun t => (MeasurableSet.const _).inter
    ((measurableSet_disjoint_run isCompact_Icc isCompact_Icc).compl.inter
      (measurableSet_disjoint_run isCompact_Icc isCompact_Icc).compl)

theorem order_of_not_orderBreak {c y : Curve} (hc : c.Simple) (hy : y.Simple)
    (h : ¬ OrderBreak c y) :
    ∀ u₁ ∈ Ioo (0 : ℝ) 1, ∀ u₂ ∈ Ioo (0 : ℝ) 1, ∀ v₁ ∈ Ioo (0 : ℝ) 1, ∀ v₂ ∈ Ioo (0 : ℝ) 1,
      c.run u₁ = y.run v₁ → c.run u₂ = y.run v₂ → (u₁ ≤ u₂ ↔ v₁ ≤ v₂) := by
  have key : ∀ u₁ ∈ Ioo (0 : ℝ) 1, ∀ u₂ ∈ Ioo (0 : ℝ) 1, ∀ v₁ ∈ Ioo (0 : ℝ) 1,
      ∀ v₂ ∈ Ioo (0 : ℝ) 1, c.run u₁ = y.run v₁ → c.run u₂ = y.run v₂ → u₁ < u₂ → ¬ v₂ < v₁ := by
    intro u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ h1 h2 hu hv
    obtain ⟨r₁, hr₁, hr₁'⟩ := exists_rat_btwn hu
    obtain ⟨r₂, hr₂, hr₂'⟩ := exists_rat_btwn hr₁'
    obtain ⟨q₁, hq₁, hq₁'⟩ := exists_rat_btwn hv
    obtain ⟨q₂, hq₂, hq₂'⟩ := exists_rat_btwn hq₁'
    exact h ⟨((r₁, r₂), (q₁, q₂)), ⟨hr₂, hq₂⟩,
      Set.not_disjoint_iff.2 ⟨_, ⟨u₁, ⟨hu₁.1.le, hr₁.le⟩, rfl⟩, ⟨v₁, ⟨hq₂'.le, hv₁.2.le⟩, h1.symm⟩⟩,
      Set.not_disjoint_iff.2 ⟨_, ⟨u₂, ⟨hr₂'.le, hu₂.2.le⟩, rfl⟩, ⟨v₂, ⟨hv₂.1.le, hq₁.le⟩, h2.symm⟩⟩⟩
  intro u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ h1 h2
  constructor
  · intro hle
    rcases eq_or_lt_of_le hle with he | hlt
    · exact (hy (Ioo_subset_Icc_self hv₁) (Ioo_subset_Icc_self hv₂)
        (h1.symm.trans ((congrArg c.run he).trans h2))).le
    · exact not_lt.1 (key u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ h1 h2 hlt)
  · intro hle
    by_contra hgt
    rcases eq_or_lt_of_le hle with he | hlt
    · exact hgt (hc (Ioo_subset_Icc_self hu₁) (Ioo_subset_Icc_self hu₂)
        (h1.trans ((congrArg y.run he).trans h2.symm))).le
    · exact key u₂ hu₂ u₁ hu₁ v₂ hv₂ v₁ hv₁ h2 h1 (not_le.1 hgt) hlt

theorem not_orderBreak_of_order {c y : Curve} (hc : c.Simple) (hcc : halfChord c)
    (hy : y.Simple) (hyc : halfChord y)
    (h : ∀ u₁ v₁ u₂ v₂, u₁ ∈ Ioo (0 : ℝ) 1 → v₁ ∈ Ioo (0 : ℝ) 1 → u₂ ∈ Ioo (0 : ℝ) 1 →
      v₂ ∈ Ioo (0 : ℝ) 1 → c.run u₁ = y.run v₁ → c.run u₂ = y.run v₂ → (u₁ ≤ u₂ ↔ v₁ ≤ v₂)) :
    ¬ OrderBreak c y := by
  rintro ⟨⟨⟨r₁, r₂⟩, ⟨q₁, q₂⟩⟩, ⟨hr, hq⟩, hA, hB⟩
  dsimp only at hr hq hA hB
  obtain ⟨_, ⟨u₁, hu₁, rfl⟩, ⟨v₁, hv₁, h1⟩⟩ := Set.not_disjoint_iff.1 hA
  obtain ⟨_, ⟨u₂, hu₂, rfl⟩, ⟨v₂, hv₂, h2⟩⟩ := Set.not_disjoint_iff.1 hB
  have hu : u₁ < u₂ := hu₁.2.trans_lt (hr.trans_le hu₂.1)
  have hv : v₂ < v₁ := hv₂.2.trans_lt (hq.trans_le hv₁.1)
  have hu₁I : u₁ ∈ unitInterval := ⟨hu₁.1, hu.le.trans hu₂.2⟩
  have hu₂I : u₂ ∈ unitInterval := ⟨hu₁.1.trans hu.le, hu₂.2⟩
  have hv₁I : v₁ ∈ unitInterval := ⟨hv₂.1.trans hv.le, hv₁.2⟩
  have hv₂I : v₂ ∈ unitInterval := ⟨hv₂.1, hv.le.trans hv₁.2⟩
  have h0 : c.run 0 = y.run 0 := hcc.1.trans hyc.1.symm
  have h1' : c.run 1 = y.run 1 := hcc.2.1.trans hyc.2.1.symm
  have hu₁0 : u₁ ≠ 0 := fun e => (hv₂.1.trans_lt hv).ne'
    (hy hv₁I unitInterval.zero_mem (h1.trans (by rw [e]; exact h0)))
  have hu₂1 : u₂ ≠ 1 := fun e => (hv.trans_le hv₁.2).ne
    (hy hv₂I unitInterval.one_mem (h2.trans (by rw [e]; exact h1')))
  have hv₁1 : v₁ ≠ 1 := fun e => (hu.trans_le hu₂.2).ne
    (hc hu₁I unitInterval.one_mem (h1.symm.trans (by rw [e]; exact h1'.symm)))
  have hv₂0 : v₂ ≠ 0 := fun e => (hu₁.1.trans_lt hu).ne'
    (hc hu₂I unitInterval.zero_mem (h2.symm.trans (by rw [e]; exact h0.symm)))
  exact absurd ((h u₁ v₁ u₂ v₂ ⟨lt_of_le_of_ne hu₁.1 hu₁0.symm, hu.trans_le hu₂.2⟩
    ⟨hv₂.1.trans_lt hv, lt_of_le_of_ne hv₁.2 hv₁1⟩ ⟨hu₁.1.trans_lt hu, lt_of_le_of_ne hu₂.2 hu₂1⟩
    ⟨lt_of_le_of_ne hv₂.1 hv₂0.symm, hv.trans_le hv₁.2⟩ h1.symm h2.symm).1 hu.le) (not_le.2 hv)

/-! ### The second curve of a conditional pair -/

/-- Almost sure facts about the second observation hold on almost every fiber. -/
theorem ae_ae_of_given {Ω X Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y} {K : X → Measure Y}
    (hG : Given P F G K) {Q : Y → Prop} (h : ∀ᵐ ω ∂P, Q (G ω)) :
    ∀ᵐ x ∂P.map F, ∀ᵐ y ∂K x, Q y := by
  obtain ⟨κ, hκ, hκK, hlaw⟩ := N1_1.map_pair_eq_compProd hG
  haveI := hκ
  have h1 : ∀ᵐ y ∂P.map G, Q y := AeFactor.ae_map_of_aemeasurable hG.2.1 h
  have h2 : ((P.map F) ⊗ₘ κ).map Prod.snd = P.map G := by
    rw [← hlaw, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
      (hG.1.prodMk hG.2.1)]
    rfl
  rw [← h2] at h1
  have h3 : ∀ᵐ z ∂(P.map F) ⊗ₘ κ, Q z.2 := ae_of_ae_map measurable_snd.aemeasurable h1
  filter_upwards [Measure.ae_ae_of_ae_compProd h3, hκK] with x hx hk
  rw [← hk]
  exact hx

/-- An interior first curve has one pocket on the side `s`. The second curve follows this pocket,
and its branch there is a simple chord that contains no real interval on the opposite side. -/
theorem exists_pocket_of_readsSecond {k d : ℝ} (hk : flowing k) (hd : 0 < d) {s : Side}
    {w_opp : Word} (hw_nn : ∀ x ∈ s.ray, 0 ≤ w_opp.cum s |x|) {c : Curve}
    (hc_simp : c.Simple) (hc_ch : halfChord c) (hc_int : MapsTo c.run (Ioo 0 1) half)
    {μ : Measure (Curve × HField)} (hR : ReadsSecond k s w_opp (d / lam k - 2) c μ) :
    ∃ p : Pocket, p.ofChord c ∧ p.side = s ∧ p.first = 0 ∧ p.last = 1 ∧
      ∀ᵐ y ∂μ.map Prod.fst, Pasted c y s ∧
        (p.branch y).Simple ∧ halfChord (p.branch y) ∧ noRealInterval (p.branch y) s.opp := by
  obtain ⟨p, hp_of, hp_side, hp0, hp1⟩ := exists_single_pocket_of_interior hc_simp hc_ch hc_int s
  refine ⟨p, hp_of, hp_side, hp0, hp1, ?_⟩
  obtain ⟨hP_K, hPasted, hBranch, -⟩ := hR.1
  obtain ⟨v, hv_reads, hv_law⟩ := hBranch p hp_of hp_side
  have hv_legal : v.legal := by
    refine ⟨hv_reads.1, fun s' r hr => ?_⟩
    by_cases hs' : s' = s.opp
    · subst hs'
      have hopp := hv_reads.2.1 r hr
      rw [hp_side] at hopp
      rw [hopp]
      linarith [div_pos hd (N4_3.lam_pos hk.1)]
    · have hss' : s = s' := by
        revert hs'
        cases s <;> cases s' <;> simp [Side.opp]
      subst hss'
      have hread : ∀ x ∈ s.ray, v.cum s |x| = w_opp.cum s |p.atReal x| := fun x hx => by
        have h1 := hv_reads.2.2 x (by rw [hp_side]; exact hx)
        unfold Pocket.read at h1
        rwa [hp_side] at h1
      have hray : ∀ x ∈ s.ray, p.atReal x ∈ s.ray := fun x hx => by
        have hmem := hp_of.2.2.2.2.2.1 ⟨realPt x, ⟨x, by rw [hp_side]; exact hx, rfl⟩, rfl⟩
        rw [hp_side] at hmem
        obtain ⟨y, hy, hye⟩ := hmem
        have hxy : p.atReal x = y := by
          change (value (p.chart (realPt x))).re = y
          rw [← hye]
          change (value (pt (y : ℂ))).re = y
          rw [N21_3.value_pt, Complex.ofReal_re]
        rwa [hxy]
      by_cases hr0 : r = 0
      · subst hr0
        -- `v.cum s 0 = lim_{x → 0} v.cum s |x| = v.cum s |x|` for small `x ∈ s.ray`!
        -- Even simpler: `w_opp.cum s |p.atReal x| ≥ 0` for all `x ∈ s.ray`, and `v.cum s 0`
        -- equals `v.cum s |x|` for small positive `x` since `v.marks` is finite.
        -- Every `x ∈ s.ray` with `|x|` smaller than the min nonzero mark gives `v.cum s 0 = v.cum s |x|`.
        have hex_small : ∃ x ∈ s.ray, v.cum s |x| = v.cum s 0 := by
          have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), v.cum s r = v.cum s 0 := by
            have h1 : ∀ i : Fin (v.atSide s).length, ∀ᶠ r in 𝓝[>] (0 : ℝ),
                (|((v.atSide s).get i).1| ≤ r ↔ |((v.atSide s).get i).1| ≤ 0) := fun i => by
              by_cases h : |((v.atSide s).get i).1| ≤ 0
              · filter_upwards [self_mem_nhdsWithin] with r hr
                exact iff_of_true (h.trans (le_of_lt (show (0 : ℝ) < r from hr))) h
              · filter_upwards [Ioo_mem_nhdsGT (not_le.1 h)] with r hr
                exact iff_of_false (not_le.2 hr.2) h
            filter_upwards [Filter.eventually_all.2 h1] with r hr
            unfold Word.cum
            exact Finset.sum_congr rfl fun i _ => if_congr (hr i) rfl rfl
          obtain ⟨r, hr, hr0⟩ := (hev.and self_mem_nhdsWithin).exists
          have hrpos : (0 : ℝ) < r := hr0
          refine ⟨s.sign * r, ?_, ?_⟩
          · change 0 < s.sign * (s.sign * r)
            cases s <;> simpa [Side.sign] using hrpos
          · rw [show |s.sign * r| = r by
              rw [abs_mul, show |s.sign| = 1 by cases s <;> simp [Side.sign], one_mul, abs_of_pos hrpos]]
            exact hr
        obtain ⟨x, hx, hxc⟩ := hex_small
        rw [← hxc, hread x hx]
        linarith [hw_nn _ (hray x hx)]
      · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
        have hx_ray : s.sign * r ∈ s.ray := by
          change 0 < s.sign * (s.sign * r)
          cases s <;> simpa [Side.sign] using hrpos
        have habs : |s.sign * r| = r := by
          rw [abs_mul, show |s.sign| = 1 by cases s <;> simp [Side.sign], one_mul,
            abs_of_pos hrpos]
        rw [← habs, hread (s.sign * r) hx_ray]
        linarith [hw_nn _ (hray _ hx_ray)]
  have hbr_noInt := ae_noRealInterval_chordal hk hv_legal s.opp
  rw [← hv_law.2] at hbr_noInt
  filter_upwards [hPasted, ae_of_ae_map hv_law.1 hbr_noInt] with y h1 h2
  exact ⟨h1, h2⟩

/-- Almost surely the second curve is off the first one at some rational time, and the contacts
of the two curves come in the same order on both. -/
theorem ae_excursion_and_order {k d : ℝ} (hk : flowing k) (hd : 0 < d) {P : Measure HField}
    [IsProbabilityMeasure P] {A B : HField → Curve} {H' : HField → HField} {w_opp : Word} {s : Side}
    (hA : ∀ᵐ g ∂P, (A g).Simple ∧ halfChord (A g) ∧ MapsTo (A g).run (Ioo 0 1) half)
    (hB : ∀ᵐ g ∂P, (B g).Simple ∧ halfChord (B g) ∧ MapsTo (B g).run (Ioo 0 1) half)
    (hw_nn : ∀ x ∈ s.ray, 0 ≤ w_opp.cum s |x|)
    (hC : Conditional P A (fun g => (B g, H' g)) (ReadsSecond k s w_opp (d / lam k - 2))) :
    ∀ᵐ g ∂P, (∃ q : ℚ, (q : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ (B g).run q ∉ (A g).trace) ∧
      ¬ OrderBreak (A g) (B g) := by
  obtain ⟨K, hGiv, hReads⟩ := hC
  let E : Set (Curve × Curve) := {p | (∃ q : ℚ, (q : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ p.2.run q ∉ p.1.trace) ∧
    ¬ OrderBreak p.1 p.2}
  have hE : MeasurableSet E := by
    refine MeasurableSet.inter (measurableSet_exists_of_countable fun q => ?_)
      measurableSet_orderBreak.compl
    have h1 := measurableSet_disjoint_run (K := unitInterval) (L := {(q : ℝ)}) isCompact_Icc
      isCompact_singleton
    simp only [image_singleton, disjoint_singleton_right] at h1
    exact (MeasurableSet.const _).inter h1
  have hE' : MeasurableSet {z : Curve × (Curve × HField) | (z.1, z.2.1) ∈ E} :=
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) hE
  have hA_map : ∀ᵐ c ∂P.map A, c.Simple ∧ halfChord c ∧ MapsTo c.run (Ioo 0 1) half :=
    AeFactor.ae_map_of_aemeasurable hGiv.1 hA
  have hB_fib : ∀ᵐ c ∂P.map A, ∀ᵐ r ∂K c,
      r.1.Simple ∧ halfChord r.1 ∧ MapsTo r.1.run (Ioo 0 1) half :=
    ae_ae_of_given (Q := fun r : Curve × HField =>
      r.1.Simple ∧ halfChord r.1 ∧ MapsTo r.1.run (Ioo 0 1) half) hGiv hB
  refine N1_1.ae_of_given hGiv hE' ?_
  filter_upwards [hA_map, hB_fib, hReads] with c hc hBc hR
  obtain ⟨p, hp_of, hp_side, hp0, hp1, hy⟩ :=
    exists_pocket_of_readsSecond hk hd hw_nn hc.1 hc.2.1 hc.2.2 hR
  filter_upwards [hBc, ae_of_ae_map measurable_fst.aemeasurable hy] with r hr hyr
  obtain ⟨hyP, hbr_s, hbr_ch, hbr_no⟩ := hyr
  have hfol := hyP.2.2.2.1 p hp_of hp_side
  obtain ⟨q, hq⟩ := exists_good_rat_cut_of_pasted hc.1 hc.2.1 hc.2.2 hr.1 hr.2.1 hr.2.2
    hp_of hp_side hp0 hp1 hfol hbr_s hbr_ch hbr_no
  exact ⟨⟨q.2, hq.2.1, hq.2.2.2⟩, not_orderBreak_of_order hc.1 hc.2.1 hr.1 hr.2.1
    (contact_order_of_single_pocket hc.1 hc.2.1 hr.1 hr.2.1 hp_of hp_side hp0 hp1 hfol
      hbr_s hbr_ch hbr_no).1⟩

/-! ### The two reference stages -/

theorem refWordL_cum_const {k d : ℝ} (hk : flowing k) (hd : 0 < d) (s : Side) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ x ∈ s.ray, (refWordL k d).cum s |x| = r := by
  cases s
  · exact ⟨0, le_rfl, fun x _ => by
      rw [N14_1.cum_list']; simp [refWordL, Word.one, Word.atSide, Side.select, abs_nonneg]⟩
  · exact ⟨d / lam k, (div_pos hd (N4_3.lam_pos hk.1)).le, fun x _ => by
      rw [N14_1.cum_list']; simp [refWordL, Word.one, Word.atSide, Side.select, abs_nonneg]⟩

theorem refWordR_cum_const {k d : ℝ} (hk : flowing k) (hd : 0 < d) (s : Side) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ x ∈ s.ray, (refWordR k d).cum s |x| = r := by
  cases s
  · exact ⟨d / lam k, (div_pos hd (N4_3.lam_pos hk.1)).le, fun x _ => by
      rw [N14_1.cum_list']; simp [refWordR, Word.one, Word.atSide, Side.select, abs_nonneg]⟩
  · exact ⟨0, le_rfl, fun x _ => by
      rw [N14_1.cum_list']; simp [refWordR, Word.one, Word.atSide, Side.select, abs_nonneg]⟩

/-- `ae_interior_chord` for the stage coordinate of the coupled law. -/
theorem ae_coupled_interior {k : ℝ} (hk : flowing k) {w : Word} (hw : w.legal)
    (hconst : ∀ s : Side, ∃ r : ℝ, 0 ≤ r ∧ ∀ x ∈ s.ray, w.cum s |x| = r) :
    ∀ᵐ p ∂coupled k w,
      p.1.path.Simple ∧ halfChord p.1.path ∧ MapsTo p.1.path.run (Ioo 0 1) half := by
  have h1 : (coupled k w).map Prod.fst = stageLaw k w := N15_6.coupled_fst hk.1 hw.1
  have hpath : AEMeasurable Stage.path ((coupled k w).map Prod.fst) := by
    rw [h1]
    exact PathMeasurable.aemeasurable_path hk.1 hw.1
  have hch := ae_interior_chord hk hw hconst
  rw [N3_2.chordal_eq hk.1 hw.1 (N2_6.isStageLaw_stageLaw hk.1 hw.1), ← h1] at hch
  exact ae_of_ae_map measurable_fst.aemeasurable (ae_of_ae_map hpath hch)

/-- The almost sure facts about the reference stages: they realize the field graphs, they are
generated with infinite lifetime, and their paths are simple chords inside the half-plane. -/
theorem refPair_ae_facts {k d : ℝ} (hk : flowing k) (hd : 0 < d) :
    let P_ref := (refWordL k d).field k
    let S_L : HField → Stage := fun g => N62_4.uniformStageGraph ((k, refWordL k d), g)
    let S_R : HField → Stage := fun g => N62_4.uniformStageGraph ((k, refWordR k d), shift g (-d))
    let L : HField → Curve := graphPath k (refWordL k d)
    let R : HField → Curve := fun g => graphPath k (refWordR k d) (shift g (-d))
    (∀ᵐ g ∂P_ref, (S_L g).path = L g) ∧ (∀ᵐ g ∂P_ref, (S_R g).path = R g) ∧
    (∀ᵐ g ∂P_ref, (S_L g).generated ∧ Continuous (S_L g).W ∧ (S_L g).W 0 = 0 ∧ (S_L g).life = ⊤) ∧
    (∀ᵐ g ∂P_ref, (S_R g).generated ∧ Continuous (S_R g).W ∧ (S_R g).W 0 = 0 ∧ (S_R g).life = ⊤) ∧
    (∀ᵐ g ∂P_ref, (L g).Simple ∧ halfChord (L g) ∧ MapsTo (L g).run (Ioo 0 1) half) ∧
    (∀ᵐ g ∂P_ref, (R g).Simple ∧ halfChord (R g) ∧ MapsTo (R g).run (Ioo 0 1) half) := by
  intro P_ref S_L S_R L R
  obtain ⟨hP, hSL, hSR, hL_path, hR_path⟩ := refPair_couplings hk hd
  haveI : IsProbabilityMeasure P_ref := hP
  have hord : ordinary k := ⟨hk.1, hk.2.le⟩
  have hL_leg := refWordL_legal hk hd
  have hR_leg := refWordR_legal hk hd
  -- Verify `S_L.path = L` and `S_R.path = R` a.s. under `P_ref`.
  have hSL_path_ae : ∀ᵐ g ∂P_ref, (S_L g).path = L g := by
    have hfg : ∀ᵐ p ∂paired k (refWordL k d), graphPath k (refWordL k d) p.2 = p.1 :=
      (Classical.epsilon_spec (N4_1Stage.exists_fieldGraph hk.1 hL_leg.1)).2
    have hm := N4_1.aemeasurable_pathPair hk.1 hL_leg.1
    rw [← hSL.2] at hm
    have hmap_p : P_ref.map (fun g => ((S_L g).path, g)) = paired k (refWordL k d) := by
      unfold paired
      rw [← hSL.2]
      exact (AEMeasurable.map_map_of_aemeasurable hm hSL.1).symm
    rw [← hmap_p] at hfg
    exact (ae_of_ae_map (hm.comp_aemeasurable hSL.1) hfg).mono fun g hg => hg.symm
  have hSR_path_ae : ∀ᵐ g ∂P_ref, (S_R g).path = R g := by
    have hfg : ∀ᵐ p ∂paired k (refWordR k d), graphPath k (refWordR k d) p.2 = p.1 :=
      (Classical.epsilon_spec (N4_1Stage.exists_fieldGraph hk.1 hR_leg.1)).2
    have hm := N4_1.aemeasurable_pathPair hk.1 hR_leg.1
    rw [← hSR.2] at hm
    have hmap_p : P_ref.map (fun g => ((S_R g).path, shift g (-d))) = paired k (refWordR k d) := by
      unfold paired
      rw [← hSR.2]
      exact (AEMeasurable.map_map_of_aemeasurable hm hSR.1).symm
    rw [← hmap_p] at hfg
    exact (ae_of_ae_map (hm.comp_aemeasurable hSR.1) hfg).mono fun g hg => hg.symm
  -- Both `S_L` and `S_R` are a.s. generated with `Continuous W`, `W 0 = 0`, `life = ⊤`.
  have hSL_stage : ∀ᵐ g ∂P_ref, (S_L g).generated ∧ Continuous (S_L g).W ∧ (S_L g).W 0 = 0 ∧
      (S_L g).life = ⊤ := by
    have h1 := ae_coupled_stage hord hL_leg
    rw [← hSL.2] at h1
    exact ae_of_ae_map hSL.1 h1
  have hSR_stage : ∀ᵐ g ∂P_ref, (S_R g).generated ∧ Continuous (S_R g).W ∧ (S_R g).W 0 = 0 ∧
      (S_R g).life = ⊤ := by
    have h1 := ae_coupled_stage hord hR_leg
    rw [← hSR.2] at h1
    exact ae_of_ae_map hSR.1 h1
  -- Both `L` and `R` are a.s. simple interior half-chords via `ae_interior_chord` (`n5_1`).
  have hL_int : ∀ᵐ g ∂P_ref, (L g).Simple ∧ halfChord (L g) ∧ MapsTo (L g).run (Ioo 0 1) half := by
    have hch := ae_interior_chord hk hL_leg (refWordL_cum_const hk hd)
    have hL_law : P_ref.map L = chordal k (refWordL k d) := by
      rw [← N4_5ZT.paired_fst hk.1 hL_leg.1, ← hL_path.2,
        AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hL_path.1]; rfl
    rw [← hL_law] at hch
    exact ae_of_ae_map (measurable_fst.comp_aemeasurable hL_path.1) hch
  have hR_int : ∀ᵐ g ∂P_ref, (R g).Simple ∧ halfChord (R g) ∧ MapsTo (R g).run (Ioo 0 1) half := by
    have hch := ae_interior_chord hk hR_leg (refWordR_cum_const hk hd)
    have hR_law : P_ref.map R = chordal k (refWordR k d) := by
      rw [← N4_5ZT.paired_fst hk.1 hR_leg.1, ← hR_path.2,
        AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hR_path.1]; rfl
    rw [← hR_law] at hch
    exact ae_of_ae_map (measurable_fst.comp_aemeasurable hR_path.1) hch
  exact ⟨hSL_path_ae, hSR_path_ae, hSL_stage, hSR_stage, hL_int, hR_int⟩

/-- For the reference pair, the stage on the side opposite to `e` leaves the other stage at a
rational time, and the contacts come in the same order on both curves. -/
theorem refPair_ae_excursion {k d : ℝ} (hk : flowing k) (hd : 0 < d) (e : Side) :
    let P_ref := (refWordL k d).field k
    let L : HField → Curve := graphPath k (refWordL k d)
    let R : HField → Curve := fun g => graphPath k (refWordR k d) (shift g (-d))
    ∀ᵐ g ∂P_ref, (∃ q : ℚ, (q : ℝ) ∈ Ioo (0 : ℝ) 1 ∧
      ((e.select R L) g).run q ∉ ((e.select L R) g).trace) ∧
      ¬ OrderBreak ((e.select L R) g) ((e.select R L) g) := by
  intro P_ref L R
  obtain ⟨hP, -, -, hL_path, hR_path⟩ := refPair_couplings hk hd
  haveI : IsProbabilityMeasure P_ref := hP
  obtain ⟨-, -, -, -, hL_int, hR_int⟩ := refPair_ae_facts hk hd
  have h53 := n5_3 P_ref hP k d ⟨hk.1, hk.2.le⟩ hd (refWordL k d) (refWordR k d)
    (refWordL_legal hk hd) (refWordR_legal hk hd) (refWord_diffBy (d := d) hk)
    (fun hk4 => (hk.2.ne hk4).elim) id L R hL_path hR_path
  cases e with
  | left =>
    exact ae_excursion_and_order hk hd (A := L) (B := R) (H' := fun g => shift g (-d))
      hL_int hR_int (fun x _ => by
        rw [N14_1.cum_list']; simp [refWordR, Word.one, Word.atSide, Side.select, abs_nonneg]) h53.1
  | right =>
    exact ae_excursion_and_order hk hd (A := R) (B := L) (H' := id)
      hR_int hL_int (fun x _ => by
        rw [N14_1.cum_list']; simp [refWordL, Word.one, Word.atSide, Side.select, abs_nonneg]) h53.2

end IGBlueprint.Lib.N27_4
