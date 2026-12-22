import IGBlueprint.Lib.N34_4SlotDefs
import IGBlueprint.Lib.N34_4Read44Tools
import IGBlueprint.Lib.CurveBorel

/-!
# Measurability facts for the reader of node 34.4

Countable reductions of conditions on continuous functions, the distance to an arc of a curve, and
the Borel set of curves whose boundary passage is tame.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable N24_5.sph_borel'

/-! ### Conditions on all points of a set -/

theorem meas_forall_le44 {Ω α : Type*} [MeasurableSpace Ω] [TopologicalSpace α]
    [SecondCountableTopology α] {S : Set α} {h g : Ω → α → ℝ}
    (hh : ∀ ω, ContinuousOn (h ω) S) (hg : ∀ ω, ContinuousOn (g ω) S)
    (mh : ∀ x ∈ S, Measurable fun ω => h ω x) (mg : ∀ x ∈ S, Measurable fun ω => g ω x) :
    MeasurableSet {ω | ∀ x ∈ S, h ω x ≤ g ω x} := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense S
  have he : {ω | ∀ x ∈ S, h ω x ≤ g ω x} = ⋂ x ∈ D, {ω | h ω x.1 ≤ g ω x.1} := by
    ext ω
    simp only [mem_setOf_eq, mem_iInter]
    refine ⟨fun H x _ => H x.1 x.2, fun H x hx => ?_⟩
    have hcl : IsClosed {y : S | h ω y.1 ≤ g ω y.1} :=
      isClosed_le (hh ω).restrict (hg ω).restrict
    have hsub : D ⊆ {y : S | h ω y.1 ≤ g ω y.1} := fun y hy => H y hy
    have h2 := (hDd.mono hsub).closure_eq
    rw [hcl.closure_eq] at h2
    have h3 : (⟨x, hx⟩ : S) ∈ {y : S | h ω y.1 ≤ g ω y.1} := h2 ▸ mem_univ _
    exact h3
  rw [he]
  exact MeasurableSet.biInter hDc fun x _ => measurableSet_le (mh x.1 x.2) (mg x.1 x.2)

theorem meas_forall_pos44 {Ω α : Type*} [MeasurableSpace Ω] [TopologicalSpace α]
    [SecondCountableTopology α] {K : Set α} (hK : IsCompact K) {h : Ω → α → ℝ}
    (hh : ∀ ω, ContinuousOn (h ω) K) (mh : ∀ x ∈ K, Measurable fun ω => h ω x) :
    MeasurableSet {ω | ∀ x ∈ K, 0 < h ω x} := by
  have he : {ω | ∀ x ∈ K, 0 < h ω x}
      = ⋃ m : ℕ, {ω | ∀ x ∈ K, 1 / ((m : ℝ) + 1) ≤ h ω x} := by
    ext ω
    simp only [mem_setOf_eq, mem_iUnion]
    refine ⟨fun H => ?_, fun ⟨m, hm⟩ x hx => lt_of_lt_of_le (by positivity) (hm x hx)⟩
    rcases K.eq_empty_or_nonempty with hK0 | hK0
    · exact ⟨0, fun x hx => absurd hx (hK0 ▸ notMem_empty x)⟩
    obtain ⟨x0, hx0, hmin⟩ := hK.exists_isMinOn hK0 (hh ω)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (H x0 hx0)
    exact ⟨m, fun x hx => hm.le.trans (hmin hx)⟩
  rw [he]
  exact MeasurableSet.iUnion fun m => meas_forall_le44 (fun _ => continuousOn_const) hh
    (fun _ _ => measurable_const) mh

/-- The distance to the image of a compact set, read on a dense sequence. -/
theorem infDist_image_eq_iInf44 {α : Type*} [TopologicalSpace α] {S : Set α} {f : α → ℂ}
    (hf : ContinuousOn f S) {e : ℕ → S} (he : DenseRange e) (z : ℂ) :
    infDist z (f '' S) = ⨅ n, dist z (f (e n)) := by
  haveI : Nonempty S := ⟨e 0⟩
  have hcl : closure (f '' S) = closure (range fun n => f (e n)) := by
    refine subset_antisymm (closure_minimal ?_ isClosed_closure)
      (closure_mono ?_)
    · rintro _ ⟨x, hx, rfl⟩
      have h1 := hf.restrict.range_subset_closure_image_dense he
      have h2 : f x ∈ closure (S.restrict f '' range e) := h1 ⟨⟨x, hx⟩, rfl⟩
      rwa [← range_comp] at h2
    · rintro _ ⟨n, rfl⟩
      exact mem_image_of_mem _ (e n).2
  rw [← infDist_closure, hcl, infDist_closure, infDist_eq_iInf]
  refine le_antisymm (le_ciInf fun n => ?_) (le_ciInf fun y => ?_)
  · exact ciInf_le_of_le ⟨0, fun _ ⟨_, h⟩ => h ▸ dist_nonneg⟩
      (⟨f (e n), n, rfl⟩ : range fun n => f (e n)) le_rfl
  · obtain ⟨n, hn⟩ := y.2
    exact ciInf_le_of_le ⟨0, fun _ ⟨_, h⟩ => h ▸ dist_nonneg⟩ n (le_of_eq (by rw [← hn]))

/-! ### The distance to an arc of a curve -/

/-- The plane position of a curve. -/
def pos44 (c : Curve) (t : ℝ) : ℂ := value (c.run t)

/-- The curve is finite before time one. -/
def Fin44 (c : Curve) : Prop := ∀ t ∈ Ico (0 : ℝ) 1, c.run t ≠ pole

theorem run_of_nonpos44 (c : Curve) {t : ℝ} (ht : t ≤ 0) : c.run t = c.run 0 := by
  rw [N17_2Window.run_eq, N17_2Window.run_eq, projIcc_of_le_left zero_le_one ht,
    projIcc_left zero_le_one]

theorem run_of_one_le44 (c : Curve) {t : ℝ} (ht : 1 ≤ t) : c.run t = c.run 1 := by
  rw [N17_2Window.run_eq, N17_2Window.run_eq, projIcc_of_right_le zero_le_one ht,
    projIcc_right zero_le_one]

theorem Fin44.ne {c : Curve} (h : Fin44 c) {t : ℝ} (ht : t < 1) : c.run t ≠ pole := by
  rcases le_total 0 t with h0 | h0
  · exact h t ⟨h0, ht⟩
  · rw [run_of_nonpos44 c h0]
    exact h 0 ⟨le_rfl, zero_lt_one⟩

theorem pt_value44 {p : Sph} (hp : p ≠ pole) : pt (value p) = p := by
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hp
  rfl

theorem continuousAt_pos44 {c : Curve} {t : ℝ} (h : c.run t ≠ pole) :
    ContinuousAt (pos44 c) t := by
  have h1 : ContinuousAt value (c.run t) := by
    rw [← pt_value44 h]
    exact N1_1.continuousAt_value _
  exact h1.comp (N17_2Window.continuous_run c).continuousAt

theorem continuousOn_pos44 {c : Curve} (h : Fin44 c) : ContinuousOn (pos44 c) (Iio 1) :=
  fun _ ht => (continuousAt_pos44 (h.ne ht)).continuousWithinAt

theorem isClosed_arc44 (c : Curve) (l u : ℝ) : IsClosed (pos44 c '' Icc l u) := by
  have hK : IsCompact (c.run '' Icc l u) := isCompact_Icc.image (N17_2Window.continuous_run c)
  have hpt : Continuous pt := OnePoint.continuous_coe
  have he : pos44 c '' Icc l u
      = pt ⁻¹' (c.run '' Icc l u) ∪ value '' (c.run '' Icc l u ∩ {pole}) := by
    have h1 : pos44 c '' Icc l u = value '' (c.run '' Icc l u) := (image_image value c.run _).symm
    rw [h1]
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      by_cases h : p = pole
      · exact Or.inr ⟨p, ⟨hp, h⟩, rfl⟩
      · exact Or.inl (show pt (value p) ∈ _ by rwa [pt_value44 h])
    · rintro (h | ⟨p, hp, rfl⟩)
      · exact ⟨pt z, h, rfl⟩
      · exact ⟨p, hp.1, rfl⟩
  rw [he]
  refine (hK.isClosed.preimage hpt).union ?_
  exact (((Set.finite_singleton pole).subset inter_subset_right).image _).isClosed

/-- Times of an arc used to measure the distance to it: its end and a dense sequence. -/
def times44 (l u : ℝ) : ℕ → ℝ
  | 0 => u
  | n + 1 => l + (TopologicalSpace.denseSeq unitInterval n : ℝ) * (u - l)

/-- The distance from `z` to the arc of `c` on `[l, u]`. -/
def gap44 (c : Curve) (l u : ℝ) (z : ℂ) : ℝ := ⨅ n, dist z (pos44 c (times44 l u n))

theorem gap44_eq_infDist (c : Curve) (l u : ℝ) (z : ℂ) :
    gap44 c l u z = infDist z (range fun n => pos44 c (times44 l u n)) := by
  rw [infDist_eq_iInf]
  refine le_antisymm (le_ciInf fun y => ?_) (le_ciInf fun n => ?_)
  · obtain ⟨n, hn⟩ := y.2
    exact ciInf_le_of_le ⟨0, fun _ ⟨_, h⟩ => h ▸ dist_nonneg⟩ n (le_of_eq (by rw [← hn]))
  · exact ciInf_le_of_le ⟨0, fun _ ⟨_, h⟩ => h ▸ dist_nonneg⟩
      (⟨_, n, rfl⟩ : range fun n => pos44 c (times44 l u n)) le_rfl

theorem gap44_nonneg (c : Curve) (l u : ℝ) (z : ℂ) : 0 ≤ gap44 c l u z :=
  le_ciInf fun _ => dist_nonneg

theorem continuous_gap44 (c : Curve) (l u : ℝ) : Continuous (gap44 c l u) := by
  have h : gap44 c l u = fun z => infDist z (range fun n => pos44 c (times44 l u n)) :=
    funext (gap44_eq_infDist c l u)
  rw [h]
  exact continuous_infDist_pt _

theorem times44_mem {l u : ℝ} (h : l ≤ u) (n : ℕ) : times44 l u n ∈ Icc l u := by
  cases n with
  | zero => exact ⟨h, le_rfl⟩
  | succ n =>
    have h1 := (TopologicalSpace.denseSeq unitInterval n).2
    have h2 := mul_le_mul_of_nonneg_right h1.2 (sub_nonneg.2 h)
    have h3 := mul_nonneg h1.1 (sub_nonneg.2 h)
    exact ⟨by simp only [times44]; linarith, by simp only [times44]; linarith⟩

theorem gap44_le_zero {c : Curve} (hc : Fin44 c) {l u : ℝ} (hlu : l ≤ u) {z : ℂ} :
    gap44 c l u z ≤ 0 ↔ z ∈ pos44 c '' Icc l u := by
  have hsub : (range fun n => pos44 c (times44 l u n)) ⊆ pos44 c '' Icc l u := by
    rintro _ ⟨n, rfl⟩
    exact mem_image_of_mem _ (times44_mem hlu n)
  have hdense : pos44 c '' Icc l u ⊆ closure (range fun n => pos44 c (times44 l u n)) := by
    rintro _ ⟨s, hs, rfl⟩
    rcases le_or_gt 1 s with h1 | h1
    · refine subset_closure ⟨0, ?_⟩
      show pos44 c u = pos44 c s
      unfold pos44
      rw [run_of_one_le44 c h1, run_of_one_le44 c (h1.trans hs.2)]
    rcases hlu.eq_or_lt with h | h
    · refine subset_closure ⟨0, ?_⟩
      show pos44 c u = pos44 c s
      rw [le_antisymm hs.2 (h ▸ hs.1)]
    have hul : (0 : ℝ) < u - l := sub_pos.2 h
    let r : unitInterval := ⟨(s - l) / (u - l), div_nonneg (sub_nonneg.2 hs.1) hul.le,
      (div_le_one hul).2 (by linarith [hs.2])⟩
    let τ : unitInterval → ℝ := fun x => l + (x : ℝ) * (u - l)
    have hτ : Continuous τ := continuous_const.add (continuous_subtype_val.mul continuous_const)
    have hr : τ r = s := by
      show l + (s - l) / (u - l) * (u - l) = s
      rw [div_mul_cancel₀ _ hul.ne']
      ring
    have hca : ContinuousAt (fun x => pos44 c (τ x)) r :=
      (hr ▸ continuousAt_pos44 (hc.ne h1) : ContinuousAt (pos44 c) (τ r)).comp hτ.continuousAt
    have h2 := mem_closure_image hca
      (TopologicalSpace.denseRange_denseSeq unitInterval r)
    rw [hr] at h2
    refine closure_mono ?_ h2
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n + 1, rfl⟩
  have hcl : closure (range fun n => pos44 c (times44 l u n)) = pos44 c '' Icc l u :=
    subset_antisymm (closure_minimal hsub (isClosed_arc44 c l u)) hdense
  have hne : (range fun n => pos44 c (times44 l u n)).Nonempty := range_nonempty _
  rw [← hcl, mem_closure_iff_infDist_zero hne, ← gap44_eq_infDist]
  exact ⟨fun h => le_antisymm h (gap44_nonneg _ _ _ _), fun h => h.le⟩

theorem gap44_pos {c : Curve} (hc : Fin44 c) {l u : ℝ} (hlu : l ≤ u) {z : ℂ} :
    0 < gap44 c l u z ↔ z ∉ pos44 c '' Icc l u := by
  rw [← not_le, gap44_le_zero hc hlu]

theorem measurable_pos44 {Ω : Type*} [MeasurableSpace Ω] {c : Ω → Curve} {t : Ω → ℝ}
    (hc : Measurable c) (ht : Measurable t) : Measurable fun ω => pos44 (c ω) (t ω) :=
  N1_1.measurable_value.comp (N27_4.measurable_curve_run_uncurry.comp (ht.prodMk hc))

theorem measurable_gap44 {Ω : Type*} [MeasurableSpace Ω] {c : Ω → Curve} {l u : Ω → ℝ}
    {z : Ω → ℂ} (hc : Measurable c) (hl : Measurable l) (hu : Measurable u) (hz : Measurable z) :
    Measurable fun ω => gap44 (c ω) (l ω) (u ω) (z ω) := by
  refine Measurable.iInf fun n => hz.dist (measurable_pos44 hc ?_)
  cases n with
  | zero => exact hu
  | succ n => exact hl.add (measurable_const.mul (hu.sub hl))

/-! ### Tame curves -/

/-- The curves whose boundary passage is tame. -/
def tameSet44 : Set Curve :=
  {c | Fin44 c ∧ InjOn (pos44 c) (Ico 0 1) ∧ MapsTo (pos44 c) (Ioo 0 1) IGBlueprint.H ∧
    (pos44 c 0).im = 0}

theorem tame44_iff_mem {k θ : ℝ} {c : Curve} :
    Tame44 (IGBlueprint.boundaryPassage k θ c) ↔ c ∈ tameSet44 := by
  have hpos : (IGBlueprint.boundaryPassage k θ c).pos = pos44 c := rfl
  unfold Tame44 tameSet44
  rw [hpos, mem_setOf_eq]
  constructor
  · rintro ⟨hcont, hinj, hmap, him⟩
    refine ⟨fun t ht hp => ?_, hinj, hmap, him⟩
    have h0 : ∀ s ∈ Ioo (0 : ℝ) 1, c.run s ≠ pole := by
      intro s hs hs'
      have h1 : (0 : ℝ) < (pos44 c s).im := hmap hs
      rw [show pos44 c s = 0 by rw [pos44, hs']; rfl] at h1
      exact lt_irrefl 0 h1
    rcases ht.1.eq_or_lt with h | h
    swap
    · exact h0 t ⟨h, ht.2⟩ hp
    subst h
    have hne : (𝓝[Ioo (0 : ℝ) 1] 0).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (by
        rw [closure_Ioo (zero_ne_one' ℝ)]
        exact ⟨le_rfl, zero_le_one⟩)
    have h1 : Tendsto (pos44 c) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 (pos44 c 0)) :=
      (hcont 0 ⟨le_rfl, zero_lt_one⟩).mono Ioo_subset_Ico_self
    have h2 : Tendsto (fun s => pt (pos44 c s)) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 (pt (pos44 c 0))) :=
      (OnePoint.continuous_coe.tendsto _).comp h1
    have h3 : Tendsto (fun s => pt (pos44 c s)) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 (c.run 0)) := by
      refine ((N17_2Window.continuous_run c).tendsto 0 |>.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (pt_value44 (h0 s hs)).symm
    have h4 := tendsto_nhds_unique h2 h3
    rw [hp] at h4
    exact OnePoint.coe_ne_infty _ h4
  · rintro ⟨hf, hinj, hmap, him⟩
    exact ⟨(continuousOn_pos44 hf).mono Ico_subset_Iio_self, hinj, hmap, him⟩

private def cut44 (n : ℕ) : Set ℝ := Icc 0 (1 - 1 / ((n : ℝ) + 1))

private theorem cut44_sub (n : ℕ) : cut44 n ⊆ Ico (0 : ℝ) 1 := by
  intro t ht
  have h : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  exact ⟨ht.1, by linarith [ht.2]⟩

private theorem mem_cut44 {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : ∀ᶠ n in atTop, t ∈ cut44 n := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (eventually_lt_nhds (sub_pos.2 ht.2))
  filter_upwards [h] with n hn
  exact ⟨ht.1, by linarith⟩

theorem measurableSet_fin44 : MeasurableSet {c : Curve | Fin44 c} := by
  have he : {c : Curve | Fin44 c}
      = ⋂ n : ℕ, {c : Curve | ∀ t ∈ cut44 n, 0 < dist (c.run t) pole} := by
    ext c
    simp only [mem_setOf_eq, mem_iInter]
    refine ⟨fun h n t ht => dist_pos.2 (h t (cut44_sub n ht)), fun h t ht => ?_⟩
    obtain ⟨n, hn⟩ := (mem_cut44 ht).exists
    exact dist_pos.1 (h n t hn)
  rw [he]
  refine MeasurableSet.iInter fun n => meas_forall_pos44 isCompact_Icc
    (fun c => ((N17_2Window.continuous_run c).dist continuous_const).continuousOn) fun t _ => ?_
  exact (N1_1.measurable_run t).dist measurable_const

theorem measurableSet_tame44 : MeasurableSet tameSet44 := by
  let Ω := {c : Curve | Fin44 c}
  have hm : ∀ t : ℝ, Measurable fun c : Ω => pos44 c.1 t := fun t =>
    measurable_pos44 measurable_subtype_coe measurable_const
  have hco : ∀ (c : Ω) (n : ℕ), ContinuousOn (pos44 c.1) (cut44 n) := fun c n =>
    (continuousOn_pos44 c.2).mono fun t ht => (cut44_sub n ht).2
  let B : Set Ω := {c | InjOn (pos44 c.1) (Ico 0 1) ∧ MapsTo (pos44 c.1) (Ioo 0 1) IGBlueprint.H ∧
    (pos44 c.1 0).im = 0}
  have hB : MeasurableSet B := by
    have h1 : MeasurableSet {c : Ω | InjOn (pos44 c.1) (Ico 0 1)} := by
      have he : {c : Ω | InjOn (pos44 c.1) (Ico 0 1)} = ⋂ n : ℕ, ⋂ m : ℕ,
          {c : Ω | ∀ p ∈ (cut44 n ×ˢ cut44 n) ∩ {p : ℝ × ℝ | 1 / ((m : ℝ) + 1) ≤ |p.1 - p.2|},
            0 < dist (pos44 c.1 p.1) (pos44 c.1 p.2)} := by
        ext c
        simp only [mem_setOf_eq, mem_iInter]
        constructor
        · rintro h n m p ⟨⟨hp1, hp2⟩, hp⟩
          refine dist_pos.2 fun heq => ?_
          have h3 := h (cut44_sub n hp1) (cut44_sub n hp2) heq
          rw [mem_setOf_eq, h3, sub_self, abs_zero] at hp
          exact absurd hp (not_le.2 (by positivity))
        · intro h s hs t ht heq
          by_contra hne
          obtain ⟨n, hn1, hn2⟩ := ((mem_cut44 hs).and (mem_cut44 ht)).exists
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt (abs_pos.2 (sub_ne_zero.2 hne))
          exact (dist_pos.1 (h n m (s, t) ⟨⟨hn1, hn2⟩, hm.le⟩)) heq
      rw [he]
      refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun m => ?_
      refine meas_forall_pos44 ((isCompact_Icc.prod isCompact_Icc).inter_right
        (isClosed_le continuous_const (continuous_fst.sub continuous_snd).abs))
        (fun c => ?_) fun p _ => (hm p.1).dist (hm p.2)
      have h3 : ContinuousOn (fun p : ℝ × ℝ => pos44 c.1 p.1)
          ((cut44 n ×ˢ cut44 n) ∩ {p : ℝ × ℝ | 1 / ((m : ℝ) + 1) ≤ |p.1 - p.2|}) :=
        ContinuousOn.comp (g := pos44 c.1) (f := Prod.fst) (t := cut44 n) (hco c n)
          continuousOn_fst fun p hp => hp.1.1
      have h4 : ContinuousOn (fun p : ℝ × ℝ => pos44 c.1 p.2)
          ((cut44 n ×ˢ cut44 n) ∩ {p : ℝ × ℝ | 1 / ((m : ℝ) + 1) ≤ |p.1 - p.2|}) :=
        ContinuousOn.comp (g := pos44 c.1) (f := Prod.snd) (t := cut44 n) (hco c n)
          continuousOn_snd fun p hp => hp.1.2
      exact fun x hx => (h3 x hx).dist (h4 x hx)
    have h2 : MeasurableSet {c : Ω | MapsTo (pos44 c.1) (Ioo 0 1) IGBlueprint.H} := by
      have he : {c : Ω | MapsTo (pos44 c.1) (Ioo 0 1) IGBlueprint.H} = ⋂ n : ℕ,
          {c : Ω | ∀ t ∈ cut44 n ∩ Ici (1 / ((n : ℝ) + 1)), 0 < (pos44 c.1 t).im} := by
        ext c
        simp only [mem_setOf_eq, mem_iInter]
        constructor
        · intro h n t ht
          have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          exact h ⟨h0.trans_le ht.2, (cut44_sub n ht.1).2⟩
        · intro h t ht
          have h3 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
            (eventually_lt_nhds ht.1)
          obtain ⟨n, hn1, hn2⟩ := ((mem_cut44 ⟨ht.1.le, ht.2⟩).and h3).exists
          exact h n t ⟨hn1, hn2.le⟩
      rw [he]
      refine MeasurableSet.iInter fun n => meas_forall_pos44 (isCompact_Icc.inter_right isClosed_Ici)
        (fun c => Complex.continuous_im.comp_continuousOn ((hco c n).mono inter_subset_left))
        fun t _ => Complex.measurable_im.comp (hm t)
    have h3 : MeasurableSet {c : Ω | (pos44 c.1 0).im = 0} :=
      measurableSet_eq_fun (Complex.measurable_im.comp (hm 0)) measurable_const
    exact h1.inter (h2.inter h3)
  have he : tameSet44 = Subtype.val '' B := by
    ext c
    constructor
    · rintro ⟨hf, h⟩
      exact ⟨⟨c, hf⟩, h, rfl⟩
    · rintro ⟨d, hd, rfl⟩
      exact ⟨d.2, hd⟩
  rw [he]
  exact measurableSet_fin44.subtype_image hB

end IGBlueprint.Lib.N34_4
