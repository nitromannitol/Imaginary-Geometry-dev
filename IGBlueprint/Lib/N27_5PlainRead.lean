import IGBlueprint.Lib.N27_5SignalsDefs
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.PathMeasurable

/-! Reading `Shines` for a curve given by an injective path, and Borel measurability of
`Shines`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N4_3Rep

local notation "I" => unitInterval

theorem isOpen_sphere_window (A : Window) : IsOpen (onSphere A) :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _ A.2

/-! ### An injective path and its normalized curve -/

theorem run_param {F : ℝ → Sph} (hF : ContinuousOn F I) (hinj : InjOn F I) :
    ∃ φ : I ≃o I, ∀ t : I, (Curve.ofFun F).run t = F (φ t) := by
  have hp : ∀ u : I, N5_2.rawOf F u = F u := fun u => N1_2.ofFun_spec hF u
  have hinj' : ∀ a b : I, N5_2.rawOf F a = N5_2.rawOf F b → a = b := fun a b h => by
    rw [hp, hp] at h
    exact Subtype.ext (hinj a.2 b.2 h)
  have hL : 0 < Curve.clock (N5_2.rawOf F) 1 := by
    refine lt_of_le_of_ne (clock_nonneg _ _) fun h => ?_
    have h01 : N5_2.rawOf F 0 = N5_2.rawOf F 1 :=
      eq_of_clock_eq _ unitInterval.nonneg' (by rw [clock_zero, ← h])
    exact zero_ne_one (congrArg Subtype.val (hinj' _ _ h01))
  have hsm : StrictMono (Phi (N5_2.rawOf F)) :=
    (Phi_mono _).strictMono_of_injective fun a b h => hinj' a b (eq_of_Phi_eq _ hL h)
  let e := hsm.orderIsoOfSurjective _ (Phi_surj _ hL)
  refine ⟨e.symm, fun t => ?_⟩
  have h := N5_2.run_Phi hF hL (e.symm t)
  have he : Phi (N5_2.rawOf F) (e.symm t) = t := e.apply_symm_apply t
  rwa [he] at h

/-- A part of the normalized curve of an injective path is a part of the path. -/
theorem part_ofFun_param {g : ℝ → Sph} (hg : ContinuousOn g I) {φ : I ≃o I}
    (hφ : ∀ t : I, (Curve.ofFun g).run t = g (φ t)) {r s : I} (hrs : r < s) :
    (Curve.ofFun g).part r s =
      Curve.ofFun (fun t => g ((φ r : ℝ) + ((φ s : ℝ) - (φ r : ℝ)) * t)) := by
  set α : ℝ := (φ r : ℝ) with hα
  set β : ℝ := (φ s : ℝ) with hβ
  have hαβ : α < β := φ.strictMono hrs
  have hd : 0 < β - α := sub_pos.2 hαβ
  have hrs' : (r : ℝ) < s := hrs
  let w : ℝ → I := fun x => projIcc (0 : ℝ) 1 zero_le_one ((r : ℝ) + ((s : ℝ) - r) * x)
  have hw : ∀ x ∈ I, (w x : ℝ) = (r : ℝ) + ((s : ℝ) - r) * x := fun x hx => by
    have h1 : (r : ℝ) + ((s : ℝ) - r) * x ∈ Icc (0 : ℝ) 1 := by
      constructor
      · nlinarith [r.2.1, hx.1]
      · nlinarith [s.2.2, hx.2]
    change (projIcc (0 : ℝ) 1 zero_le_one _ : ℝ) = _
    rw [projIcc_of_mem zero_le_one h1]
  have hwm : Monotone w := fun x y h =>
    monotone_projIcc zero_le_one (by nlinarith)
  have hwc : Continuous w :=
    continuous_projIcc.comp (continuous_const.add (continuous_const.mul continuous_id))
  have hw0 : w 0 = r := Subtype.ext (by rw [hw 0 unitInterval.zero_mem]; ring)
  have hw1 : w 1 = s := Subtype.ext (by rw [hw 1 unitInterval.one_mem]; ring)
  let ψ : ℝ → ℝ := fun x => ((φ (w x) : ℝ) - α) / (β - α)
  have hψmem : ∀ x ∈ I, ψ x ∈ I := fun x hx => by
    have h1 : r ≤ w x := by
      rw [← hw0]; exact hwm hx.1
    have h2 : w x ≤ s := by
      rw [← hw1]; exact hwm hx.2
    have a1 : α ≤ φ (w x) := φ.monotone h1
    have a2 : (φ (w x) : ℝ) ≤ β := φ.monotone h2
    exact ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩
  have hψc : Continuous ψ :=
    ((continuous_subtype_val.comp (φ.toHomeomorph.continuous.comp hwc)).sub
      continuous_const).div_const _
  have hψm : MonotoneOn ψ I := fun x _ y _ h => by
    have : (φ (w x) : ℝ) ≤ φ (w y) := φ.monotone (hwm h)
    exact div_le_div_of_nonneg_right (by linarith) hd.le
  have h0 : ψ 0 = 0 := by
    change ((φ (w 0) : ℝ) - α) / (β - α) = 0
    rw [hw0, ← hα, sub_self, zero_div]
  have h1 : ψ 1 = 1 := by
    change ((φ (w 1) : ℝ) - α) / (β - α) = 1
    rw [hw1, ← hβ, div_self hd.ne']
  have hGc : ContinuousOn (fun x => g (α + (β - α) * x)) I := by
    refine hg.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      fun x hx => ?_
    refine ⟨?_, ?_⟩
    · change 0 ≤ α + (β - α) * x
      have : 0 ≤ α := (φ r).2.1
      nlinarith [hx.1]
    · change α + (β - α) * x ≤ 1
      have : β ≤ 1 := (φ s).2.2
      nlinarith [hx.2]
  rw [← N5_2.ofFun_comp hGc hψmem hψc.continuousOn hψm h0 h1]
  refine N5_2.ofFun_congr fun u hu => ?_
  change (Curve.ofFun g).run ((r : ℝ) + ((s : ℝ) - r) * u) = g (α + (β - α) * ψ u)
  rw [← hw u hu, hφ (w u)]
  congr 1
  change _ = α + (β - α) * (((φ (w u) : ℝ) - α) / (β - α))
  field_simp
  ring

/-- `Shines` from success on all short pieces of an injective path around each of its times
in a rational ball. -/
theorem shines_of_local {R : Test} {V : Window} {g : ℝ → Sph} (hg : ContinuousOn g I)
    (hinj : InjOn g I) (H : Fld V)
    (h : ∀ A, QBall A → insideCompactly A V → ∀ τ ∈ Ioo (0 : ℝ) 1, g τ ∈ onSphere A →
      ∃ α β : ℝ, 0 ≤ α ∧ α < τ ∧ τ < β ∧ β ≤ 1 ∧ ∀ α' β' : ℝ, α ≤ α' → α' < τ → τ < β' →
        β' ≤ β → AreaHit R (restrictField A H) (Curve.ofFun fun t => g (α' + (β' - α') * t))) :
    Shines R (Curve.ofFun g, H) := by
  intro A hA hAV t ht htA
  change (Curve.ofFun g).run t ∈ onSphere A at htA
  obtain ⟨φ, hφ⟩ := run_param hg hinj
  let tI : I := ⟨t, Ioo_subset_Icc_self ht⟩
  have htA' : g (φ tI) ∈ onSphere A := by rw [← hφ tI]; exact htA
  have hφ0 : φ 0 = 0 := by
    have := φ.map_bot
    exact this
  have hφ1 : φ 1 = 1 := by
    have := φ.map_top
    exact this
  have h0t : (0 : I) < tI := ht.1
  have ht1 : tI < (1 : I) := ht.2
  have hτ : (φ tI : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    have a := φ.strictMono h0t
    have b := φ.strictMono ht1
    rw [hφ0] at a
    rw [hφ1] at b
    exact ⟨a, b⟩
  set τ : ℝ := (φ tI : ℝ) with hτd
  obtain ⟨α, β, hα0, hατ, hτβ, hβ1, hall⟩ := h A hA hAV τ hτ htA'
  have hev : ∀ᶠ x in 𝓝[I] τ, g x ∈ onSphere A :=
    (hg τ (Ioo_subset_Icc_self hτ)).preimage_mem_nhdsWithin
      ((isOpen_sphere_window A).mem_nhds htA')
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  let α1 : ℝ := max α (τ - ε / 2)
  let β1 : ℝ := min β (τ + ε / 2)
  have hα1τ : α1 < τ := max_lt hατ (by linarith)
  have hτβ1 : τ < β1 := lt_min hτβ (by linarith)
  have hα1 : α1 ∈ I := ⟨hα0.trans (le_max_left _ _), (hα1τ.trans hτ.2).le⟩
  have hβ1' : β1 ∈ I := ⟨(hτ.1.trans hτβ1).le, (min_le_left _ _).trans hβ1⟩
  have h1 : φ.symm ⟨α1, hα1⟩ < tI := by
    rw [← φ.lt_iff_lt, φ.apply_symm_apply]
    exact hα1τ
  have h2 : tI < φ.symm ⟨β1, hβ1'⟩ := by
    rw [← φ.lt_iff_lt, φ.apply_symm_apply]
    exact hτβ1
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show ((φ.symm ⟨α1, hα1⟩ : I) : ℝ) < t from h1)
  obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (show t < ((φ.symm ⟨β1, hβ1'⟩ : I) : ℝ) from h2)
  have hr0 : 0 < (r : ℝ) := lt_of_le_of_lt (φ.symm ⟨α1, hα1⟩).2.1 hr1
  have hs1' : (s : ℝ) < 1 := lt_of_lt_of_le hs2 (φ.symm ⟨β1, hβ1'⟩).2.2
  have hrs : (r : ℝ) < s := hr2.trans hs1
  let rI : I := ⟨r, hr0.le, (hrs.trans hs1').le⟩
  let sI : I := ⟨s, (hr0.trans hrs).le, hs1'.le⟩
  have hrsI : rI < sI := hrs
  have hA1 : α1 < φ rI := by
    have : φ.symm ⟨α1, hα1⟩ < rI := hr1
    have := φ.strictMono this
    rwa [φ.apply_symm_apply] at this
  have hB1 : (φ sI : ℝ) < β1 := by
    have : sI < φ.symm ⟨β1, hβ1'⟩ := hs2
    have := φ.strictMono this
    rwa [φ.apply_symm_apply] at this
  have hrτ : (φ rI : ℝ) < τ := φ.strictMono (show rI < tI from hr2)
  have hτs : τ < φ sI := φ.strictMono (show tI < sI from hs1)
  have hmem : ∀ u ∈ Icc (r : ℝ) s, ∃ uI : I, (uI : ℝ) = u ∧ rI ≤ uI ∧ uI ≤ sI := fun u hu =>
    ⟨⟨u, hr0.le.trans hu.1, hu.2.trans hs1'.le⟩, rfl, hu.1, hu.2⟩
  refine ⟨r, s, hr0, hr2, hs1, hs1', ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨uI, rfl, a, b⟩ := hmem u hu
    change (Curve.ofFun g).run uI ∈ onSphere A
    rw [hφ uI]
    refine hball ⟨?_, (φ uI).2⟩
    have c1 : (φ rI : ℝ) ≤ φ uI := φ.monotone a
    have c2 : (φ uI : ℝ) ≤ φ sI := φ.monotone b
    have c3 : τ - ε / 2 ≤ α1 := le_max_right _ _
    have c4 : β1 ≤ τ + ε / 2 := min_le_right _ _
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  · intro u hu v hv huv
    obtain ⟨uI, rfl, -, -⟩ := hmem u hu
    obtain ⟨vI, rfl, -, -⟩ := hmem v hv
    change (Curve.ofFun g).run uI = (Curve.ofFun g).run vI at huv
    rw [hφ uI, hφ vI] at huv
    have := φ.injective (Subtype.ext (hinj (φ uI).2 (φ vI).2 huv))
    rw [this]
  · change AreaHit R (restrictField A H) ((Curve.ofFun g).part rI sI)
    rw [part_ofFun_param hg hφ hrsI]
    exact hall _ _ ((le_max_left _ _).trans hA1.le) hrτ hτs (hB1.le.trans (min_le_left _ _))

/-! ### Measurability of `Shines` -/

section Meas

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

theorem continuousOn_run_Icc (c : Curve) (a b : ℝ) : ContinuousOn c.run (Icc a b) :=
  (N17_2Window.continuous_run c).continuousOn

/-- Staying in an open ball of the plane over a time interval, read at rational times. -/
theorem mapsTo_ball_iff (c : Curve) {a b : ℝ} (hab : a < b) (w : ℂ) (ρ : ℝ) :
    MapsTo c.run (Icc a b) (pt '' Metric.ball w ρ) ↔
      ∃ n : ℕ, ∀ q : ℚ, (q : ℝ) ∈ Icc a b →
        c.run q ∈ pt '' Metric.closedBall w (ρ - 1 / (n + 1)) := by
  have hpt : Topology.IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe
  have hcl : ∀ n : ℕ, IsClosed (pt '' Metric.closedBall w (ρ - 1 / (n + 1))) := fun n =>
    ((isCompact_closedBall _ _).image hpt.continuous).isClosed
  constructor
  · intro h
    have hK : IsCompact (c.run '' Icc a b) :=
      isCompact_Icc.image (N17_2Window.continuous_run c)
    have hsub : c.run '' Icc a b ⊆ ⋃ n : ℕ, pt '' Metric.ball w (ρ - 1 / (n + 1)) := by
      rintro x ⟨u, hu, rfl⟩
      obtain ⟨z, hz, he⟩ := h hu
      rw [Metric.mem_ball] at hz
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hz)
      refine mem_iUnion.2 ⟨n, z, ?_, he⟩
      rw [Metric.mem_ball]
      linarith
    obtain ⟨n, hn⟩ := hK.elim_directed_cover _
      (fun n => hpt.isOpenMap _ Metric.isOpen_ball) hsub
      (Monotone.directed_le fun i j hij => image_mono (Metric.ball_subset_ball (by
        have : (1 : ℝ) / (j + 1) ≤ 1 / (i + 1) := Nat.one_div_le_one_div hij
        linarith)))
    refine ⟨n, fun q hq => ?_⟩
    exact image_mono Metric.ball_subset_closedBall (hn ⟨q, hq, rfl⟩)
  · rintro ⟨n, hn⟩
    have h1 : Icc a b ⊆ closure (Ioo a b ∩ range ((↑) : ℚ → ℝ)) := by
      rw [← closure_Ioo hab.ne]
      exact closure_minimal (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo)
        isClosed_closure
    have h2 : closure (Ioo a b ∩ range ((↑) : ℚ → ℝ)) ⊆
        c.run ⁻¹' (pt '' Metric.closedBall w (ρ - 1 / (n + 1))) := by
      refine closure_minimal ?_ ((hcl n).preimage (N17_2Window.continuous_run c))
      rintro x ⟨hx, q, rfl⟩
      exact hn q (Ioo_subset_Icc_self hx)
    intro u hu
    refine image_mono (Metric.closedBall_subset_ball ?_) (h2 (h1 hu))
    have : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
    linarith

/-- Injectivity of a path on a time interval, read at rational times. -/
theorem injOn_iff_rat {X : Type*} [MetricSpace X] {g : ℝ → X} (hc : Continuous g) {a b : ℝ}
    (hab : a < b) :
    InjOn g (Icc a b) ↔
      ∀ n : ℕ, ∃ m : ℕ, ∀ q q' : ℚ, (q : ℝ) ∈ Icc a b → (q' : ℝ) ∈ Icc a b →
        1 / ((n : ℝ) + 1) ≤ |(q : ℝ) - q'| → 1 / ((m : ℝ) + 1) ≤ dist (g q) (g q') := by
  have hd : Continuous fun x : ℝ × ℝ => dist (g x.1) (g x.2) :=
    (hc.comp continuous_fst).dist (hc.comp continuous_snd)
  constructor
  · intro h n
    set K : Set (ℝ × ℝ) := (Icc a b ×ˢ Icc a b) ∩ {x | 1 / ((n : ℝ) + 1) ≤ |x.1 - x.2|}
    have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le continuous_const (continuous_fst.sub continuous_snd).abs)
    rcases K.eq_empty_or_nonempty with he | hne
    · refine ⟨0, fun q q' hq hq' hqq => ?_⟩
      have : ((q : ℝ), (q' : ℝ)) ∈ K := ⟨⟨hq, hq'⟩, hqq⟩
      rw [he] at this
      exact this.elim
    obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne hd.continuousOn
    have hpos : 0 < dist (g x.1) (g x.2) := by
      refine dist_pos.2 fun heq => ?_
      have e := h hx.1.1 hx.1.2 heq
      have := hx.2
      simp only [mem_setOf_eq] at this
      rw [e, sub_self, abs_zero] at this
      exact (Nat.one_div_pos_of_nat (α := ℝ) (n := n)).not_ge this
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
    refine ⟨m, fun q q' hq hq' hqq => hm.le.trans ?_⟩
    exact isMinOn_iff.1 hmin ((q : ℝ), (q' : ℝ)) ⟨⟨hq, hq'⟩, hqq⟩
  · intro h u hu v hv huv
    by_contra hne
    have huv0 : 0 < |u - v| := abs_pos.2 (sub_ne_zero.2 hne)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt huv0
    obtain ⟨m, hm⟩ := h n
    have hD : DenseRange (fun q : ℚ × ℚ => ((q.1 : ℝ), (q.2 : ℝ))) :=
      Rat.denseRange_cast.prodMap Rat.denseRange_cast
    set O : Set (ℝ × ℝ) := (Ioo a b ×ˢ Ioo a b) ∩ {x | 1 / ((n : ℝ) + 1) < |x.1 - x.2|}
    have hO : IsOpen O := (isOpen_Ioo.prod isOpen_Ioo).inter
      (isOpen_lt continuous_const (continuous_fst.sub continuous_snd).abs)
    have hmem : (u, v) ∈ closure O := by
      have h1 : (u, v) ∈ closure (Ioo a b ×ˢ Ioo a b) := by
        rw [closure_prod_eq, closure_Ioo hab.ne]
        exact ⟨hu, hv⟩
      have h2 : IsOpen {x : ℝ × ℝ | 1 / ((n : ℝ) + 1) < |x.1 - x.2|} :=
        isOpen_lt continuous_const (continuous_fst.sub continuous_snd).abs
      have h3 := h2.inter_closure ⟨show (u, v) ∈ {x : ℝ × ℝ | 1 / ((n : ℝ) + 1) < |x.1 - x.2|}
        from hn, h1⟩
      rwa [inter_comm] at h3
    have hsub : O ⊆ {x | 1 / ((m : ℝ) + 1) ≤ dist (g x.1) (g x.2)} := by
      intro x hx
      have hcl : IsClosed {x : ℝ × ℝ | 1 / ((m : ℝ) + 1) ≤ dist (g x.1) (g x.2)} :=
        isClosed_le continuous_const hd
      refine closure_minimal ?_ hcl (hD.open_subset_closure_inter hO hx)
      rintro y ⟨hy, q, rfl⟩
      exact hm q.1 q.2 (Ioo_subset_Icc_self hy.1.1) (Ioo_subset_Icc_self hy.1.2) hy.2.le
    have := closure_minimal hsub (isClosed_le continuous_const hd) hmem
    simp only [mem_setOf_eq, huv, dist_self] at this
    exact (Nat.one_div_pos_of_nat (α := ℝ) (n := m)).not_ge this

theorem injOn_run_iff (c : Curve) {a b : ℝ} (hab : a < b) :
    InjOn c.run (Icc a b) ↔
      ∀ n : ℕ, ∃ m : ℕ, ∀ q q' : ℚ, (q : ℝ) ∈ Icc a b → (q' : ℝ) ∈ Icc a b →
        1 / ((n : ℝ) + 1) ≤ |(q : ℝ) - q'| → 1 / ((m : ℝ) + 1) ≤ dist (c.run q) (c.run q') :=
  injOn_iff_rat (N17_2Window.continuous_run c) hab

theorem measurableSet_mapsTo_run {a b : ℝ} (hab : a < b) (w : ℂ) (ρ : ℝ) :
    MeasurableSet {c : Curve | MapsTo c.run (Icc a b) (pt '' Metric.ball w ρ)} := by
  have hpt : Topology.IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe
  have e : {c : Curve | MapsTo c.run (Icc a b) (pt '' Metric.ball w ρ)} =
      ⋃ n : ℕ, ⋂ q : ℚ, ⋂ _ : (q : ℝ) ∈ Icc a b,
        {c : Curve | c.run q ∈ pt '' Metric.closedBall w (ρ - 1 / (n + 1))} := by
    ext c
    simp only [mem_setOf_eq, mem_iUnion, mem_iInter]
    exact mapsTo_ball_iff c hab w ρ
  rw [e]
  exact .iUnion fun n => .iInter fun q => .iInter fun _ => (N1_1.measurable_run _)
    ((isCompact_closedBall _ _).image hpt.continuous).isClosed.measurableSet

theorem measurableSet_injOn_run {a b : ℝ} (hab : a < b) :
    MeasurableSet {c : Curve | InjOn c.run (Icc a b)} := by
  have e : {c : Curve | InjOn c.run (Icc a b)} =
      ⋂ n : ℕ, ⋃ m : ℕ, ⋂ q : ℚ, ⋂ q' : ℚ, ⋂ _ : (q : ℝ) ∈ Icc a b,
        ⋂ _ : (q' : ℝ) ∈ Icc a b, ⋂ _ : 1 / ((n : ℝ) + 1) ≤ |(q : ℝ) - q'|,
          {c : Curve | 1 / ((m : ℝ) + 1) ≤ dist (c.run q) (c.run q')} := by
    ext c
    simp only [mem_setOf_eq, mem_iUnion, mem_iInter]
    exact injOn_run_iff c hab
  rw [e]
  exact .iInter fun n => .iUnion fun m => .iInter fun q => .iInter fun q' => .iInter fun _ =>
    .iInter fun _ => .iInter fun _ => measurableSet_le measurable_const
      ((N1_1.measurable_run _).dist (N1_1.measurable_run _))

end Meas

theorem measurableSet_areaHit {R : Test} {k : ℝ} (hr : Sites k R) {A V : Window} (hA : Disk A)
    (hAV : A ≤ V) (a b : ℝ) :
    MeasurableSet {y : Curve × Fld V | AreaHit R (restrictField A y.2) (y.1.part a b)} := by
  have hf : Measurable fun x : (Curve × Fld V) × ℂ =>
      (restrictField A x.1.2, x.2, x.1.1.part a b) :=
    ((N2_3R.measurable_restrictField hAV).comp (measurable_snd.comp measurable_fst)).prodMk
      (measurable_snd.prodMk (CurveMeas.measurable_part.comp
        ((measurable_fst.comp measurable_fst).prodMk (measurable_const (a := (a, b))))))
  have hS : MeasurableSet {x : (Curve × Fld V) × ℂ |
      x.2 ∈ points A ∧ R A (restrictField A x.1.2) x.2 (x.1.1.part a b)} :=
    (measurable_snd A.2.measurableSet).inter (hf (hr.1 A hA))
  exact measurableSet_lt measurable_const (measurable_measure_prodMk_left (ν := volume) hS)

theorem measurableSet_shines {R : Test} {k : ℝ} (hr : Sites k R) (V : Window) :
    MeasurableSet {y : Curve × Fld V | Shines R y} := by
  classical
  let G : Window → ℚ × ℚ → Set (Curve × Fld V) := fun A p =>
    {y | 0 < (p.1 : ℝ) ∧ (p.1 : ℝ) < p.2 ∧ (p.2 : ℝ) < 1 ∧
      MapsTo y.1.run (Icc (p.1 : ℝ) p.2) (onSphere A) ∧ InjOn y.1.run (Icc (p.1 : ℝ) p.2) ∧
      AreaHit R (restrictField A y.2) (y.1.part p.1 p.2)}
  let Q : Set Window := {A | QBall A ∧ insideCompactly A V}
  have hQ : Q.Countable := by
    refine (countable_range fun p : ℚ × ℚ × ℚ =>
      win (Metric.ball (⟨p.1, p.2.1⟩ : ℂ) (p.2.2 : ℝ))).mono ?_
    rintro A ⟨⟨u, v, r, -, hA⟩, -⟩
    refine ⟨(u, v, r), ?_⟩
    apply TopologicalSpace.Opens.ext
    change interior (Metric.ball (⟨u, v⟩ : ℂ) (r : ℝ)) = points A
    rw [Metric.isOpen_ball.interior_eq, hA]
  have hMaps : ∀ A ∈ Q, ∀ a b : ℝ, a < b →
      MeasurableSet {y : Curve × Fld V | MapsTo y.1.run (Icc a b) (onSphere A)} := by
    rintro A ⟨⟨u, v, r, -, hA⟩, -⟩ a b hab
    have e : onSphere A = pt '' Metric.ball (⟨u, v⟩ : ℂ) (r : ℝ) := by rw [onSphere, hA]
    rw [e]
    exact measurable_fst (measurableSet_mapsTo_run hab _ _)
  have hG : ∀ A ∈ Q, ∀ p, MeasurableSet (G A p) := by
    intro A hA p
    by_cases hp : 0 < (p.1 : ℝ) ∧ (p.1 : ℝ) < p.2 ∧ (p.2 : ℝ) < 1
    · have e : G A p = {y | MapsTo y.1.run (Icc (p.1 : ℝ) p.2) (onSphere A)} ∩
          {y | InjOn y.1.run (Icc (p.1 : ℝ) p.2)} ∩
          {y | AreaHit R (restrictField A y.2) (y.1.part p.1 p.2)} := by
        ext y
        simp only [G, mem_setOf_eq, mem_inter_iff, hp.1, hp.2.1, hp.2.2, true_and, and_assoc]
      rw [e]
      have hD : Disk A := by
        obtain ⟨u, v, r, hr0, hAe⟩ := hA.1
        exact ⟨⟨u, v⟩, r, by exact_mod_cast hr0, hAe⟩
      have hAV : A ≤ V := fun z hz => hA.2.2 (subset_closure hz)
      exact ((hMaps A hA _ _ hp.2.1).inter
        (measurable_fst (measurableSet_injOn_run hp.2.1))).inter
        (measurableSet_areaHit hr hD hAV _ _)
    · have e : G A p = ∅ := eq_empty_of_forall_notMem fun y hy => hp ⟨hy.1, hy.2.1, hy.2.2.1⟩
      rw [e]
      exact .empty
  have e : {y : Curve × Fld V | Shines R y} =
      ⋂ A ∈ Q, ⋂ a : ℚ, ⋂ b : ℚ, ⋂ _ : 0 < (a : ℝ) ∧ (a : ℝ) < b ∧ (b : ℝ) < 1,
        ({y : Curve × Fld V | MapsTo y.1.run (Icc (a : ℝ) b) (onSphere A)}ᶜ ∪
          ⋃ F : Finset (ℚ × ℚ), ⋃ _ : Icc (a : ℝ) b ⊆ ⋃ p ∈ F, Ioo (p.1 : ℝ) p.2,
            ⋂ p ∈ F, G A p) := by
    ext y
    simp only [mem_iInter, mem_union, mem_compl_iff, mem_iUnion, mem_setOf_eq]
    constructor
    · intro h A hA a b hab
      by_cases hm : MapsTo y.1.run (Icc (a : ℝ) b) (onSphere A)
      swap
      · exact Or.inl hm
      right
      have hcov : Icc (a : ℝ) b ⊆ ⋃ p : {p : ℚ × ℚ // y ∈ G A p}, Ioo (p.1.1 : ℝ) p.1.2 := by
        intro t ht
        have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨hab.1.trans_le ht.1, ht.2.trans_lt hab.2.2⟩
        obtain ⟨r, s, h1, h2, h3, h4, h5, h6, h7⟩ := h A hA.1 hA.2 t ht' (hm ht)
        exact mem_iUnion.2 ⟨⟨(r, s), h1, h2.trans h3, h4, h5, h6, h7⟩, h2, h3⟩
      obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover _ (fun p => isOpen_Ioo) hcov
      refine ⟨F.image Subtype.val, ?_, fun p hp => ?_⟩
      · intro t ht
        obtain ⟨p, hp, htp⟩ := mem_iUnion₂.1 (hF ht)
        exact mem_iUnion₂.2 ⟨p.1, Finset.mem_image_of_mem _ hp, htp⟩
      · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hp
        exact q.2
    · intro h A hA hAV t ht htA
      obtain ⟨u, v, r, -, hAe⟩ := id hA
      have hopen : IsOpen (y.1.run ⁻¹' onSphere A ∩ Ioo (0 : ℝ) 1) :=
        ((isOpen_sphere_window A).preimage (N17_2Window.continuous_run y.1)).inter isOpen_Ioo
      obtain ⟨l, u', hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1
        (hopen.mem_nhds ⟨htA, ht⟩)
      obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hlu.1
      obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn hlu.2
      have hab' : Icc (a : ℝ) b ⊆ y.1.run ⁻¹' onSphere A ∩ Ioo (0 : ℝ) 1 := fun x hx =>
        hsub ⟨ha1.trans_le hx.1, hx.2.trans_lt hb2⟩
      have hab : (a : ℝ) < b := ha2.trans hb1
      have ha0 := (hab' (left_mem_Icc.2 hab.le)).2.1
      have hb0 := (hab' (right_mem_Icc.2 hab.le)).2.2
      rcases h A ⟨hA, hAV⟩ a b ⟨ha0, hab, hb0⟩ with hm | ⟨F, hF, hFG⟩
      · exact absurd (fun x hx => (hab' hx).1) hm
      obtain ⟨p, hp, htp⟩ := mem_iUnion₂.1 (hF ⟨ha2.le, hb1.le⟩)
      obtain ⟨h1, -, h3, h4, h5, h6⟩ := mem_iInter₂.1 (show y ∈ ⋂ p ∈ F, G A p from
        mem_iInter₂.2 hFG) p hp
      exact ⟨p.1, p.2, h1, htp.1, htp.2, h3, h4, h5, h6⟩
  rw [e]
  refine .biInter hQ fun A hA => .iInter fun a => .iInter fun b => .iInter fun hab => ?_
  exact (hMaps A hA _ _ hab.2.1).compl.union (.iUnion fun F => .iUnion fun _ =>
    .biInter F.countable_toSet fun p _ => hG A hA p)

end IGBlueprint.Lib.N27_5
