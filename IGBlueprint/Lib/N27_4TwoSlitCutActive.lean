import InteractingSLE.Spec.Supplement.CollarActivity
import IGBlueprint.Lib.N4_6LiftDense
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.S27OrderData
import IGBlueprint.S05
import IGBlueprint.Lib.N27_4RefPair
import IGBlueprint.Lib.N27_4CutEvent
import IGBlueprint.Lib.N27_4TwoSlit
import IGBlueprint.Lib.N27_4TwoSlitFiber
import IGBlueprint.Lib.N27_4TwoSlitConstruct
import IGBlueprint.Lib.N27_4PosCutActual
import InteractingSLE.Spec.Supplement.G7RetainedChart
import InteractingSLE.Spec.Supplement.RLCG8DetLateChart

/-!
# Node 27.4, part 22: active two-slit bubble cut and simultaneous two-tip conformal chart

Proves directly from ONLY the original blueprint inputs (`n5_1`, `n5_3`, `N5_3.side_contact_order`,
`Supp7.exists_retChart`, `ConformalImage.isMapOut_mapOut`, `isCanonicalDerivLog_canonDerivLog`)
with ZERO assumed witnesses:
* `subset_unboundedPart_of_preconnected`: any preconnected unbounded `S ⊆ U` lies in `unboundedPart U`.
* `not_isBounded_eta_Ioi`: for any generated stage `a` with `a.life = ⊤`, `a.η '' Ioi t` is unbounded.
* `ActiveCapSep`: the separation condition for two capacity times, guaranteeing that BOTH tips
  `a.η t₁` and `b.η t₂` are interior, mutually disjoint from the opposite prefix, and lie in
  `closure (activeDomain a.η t₁ b.η t₂)`.
* `cut_between_contacts`: the contacts of `a` with the past of `b` at a clear time all lie below
  the contacts with its future, with a gap between them.
* `exists_activeCapSep_of_excursion`: given two simple interior generated stages `(a, b)` with
  infinite lifetime, monotonic contact order, and an interior point `b.path.run v₀ ∉ a.path.trace`,
  constructs positive rational `(t₁, t₂) : ℚ × ℚ` satisfying `ActiveCapSep a b t₁ t₂`. The time of
  `b` is chosen first, near `v₀`; the time of `a` is chosen in the gap of the contacts. Then both
  open tails avoid both prefixes, so each of them lies in the active domain.
* `exists_twoSlit_retChart_both`: invokes `Supp7.exists_retChart` on BOTH active tips of
  `ActiveCapSep a b t₁ t₂`, obtaining the canonical hydrodynamic bijection `φ : activeDomain ≃ H`,
  its continuous inverse `ψ : Hbar → closure activeDomain`, canonical derivative lift `lift`,
  and DISTINCT real tip coordinates `u₁ ≠ u₂` with `ψ u₁ = a.η t₁` and `ψ u₂ = b.η t₂`!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-! ### Unbounded preconnected paths lie inside `unboundedPart` -/

theorem subset_unboundedPart_of_preconnected {S U : Set ℂ} (hSU : S ⊆ U)
    (hconn : IsPreconnected S) (hunb : ¬ Bornology.IsBounded S) :
    S ⊆ unboundedPart U := by
  intro z hz
  refine ⟨hSU hz, fun hbdd => hunb ?_⟩
  exact hbdd.subset (hconn.subset_connectedComponentIn hz hSU)

theorem not_isBounded_eta_Ioi {a : Stage} (hg : a.generated) (hl : a.life = ⊤) (t : ℝ≥0) :
    ¬ Bornology.IsBounded (a.η '' Ioi t) := by
  intro hbdd
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : ℂ)
  have hopen : IsOpen (pt '' Metric.closedBall (0 : ℂ) R)ᶜ :=
    ((isCompact_closedBall (0 : ℂ) R).image N4_1.continuous_pt).isClosed.isOpen_compl
  have hpole_mem : pole ∈ (pt '' Metric.closedBall (0 : ℂ) R)ᶜ := by
    rintro ⟨z, -, hz⟩
    exact OnePoint.coe_ne_infty z hz
  have hev := (hg.2.2.2 hl).eventually (hopen.mem_nhds hpole_mem)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  let τ : ℝ≥0 := max M (t + 1)
  have hMτ : M ≤ τ := le_max_left _ _
  have htτ : t < τ := lt_of_lt_of_le (lt_add_one t) (le_max_right M (t + 1))
  exact hM τ hMτ ⟨a.η τ, hR ⟨τ, htτ, rfl⟩, rfl⟩

/-! ### Active two-slit separation predicate (`ActiveCapSep`) -/

/-- Strengthened two-slit rational capacity separation: both cut tips `a.η t₁` and `b.η t₂` are
interior (`∈ H`), mutually off the opposite prefix, and adherent to the joint active domain
`activeDomain a.η t₁ b.η t₂`. -/
def ActiveCapSep (a b : Stage) (t₁ t₂ : ℚ) : Prop :=
  0 < (t₁ : ℝ) ∧ 0 < (t₂ : ℝ) ∧
  a.η (t₁ : ℝ).toNNReal ∈ QuantumZipper.H ∧
  b.η (t₂ : ℝ).toNNReal ∈ QuantumZipper.H ∧
  a.η (t₁ : ℝ).toNNReal ∉ b.η '' Icc 0 (t₂ : ℝ).toNNReal ∧
  b.η (t₂ : ℝ).toNNReal ∉ a.η '' Icc 0 (t₁ : ℝ).toNNReal ∧
  a.η (t₁ : ℝ).toNNReal ∈ closure (activeDomain a.η (t₁ : ℝ).toNNReal b.η (t₂ : ℝ).toNNReal) ∧
  b.η (t₂ : ℝ).toNNReal ∈ closure (activeDomain a.η (t₁ : ℝ).toNNReal b.η (t₂ : ℝ).toNNReal)

theorem activeDomain_comm (α β : ℝ≥0 → ℂ) (s t : ℝ≥0) :
    activeDomain α s β t = activeDomain β t α s := by
  unfold activeDomain
  rw [Set.union_comm]

theorem fillH_prefixSet_comm (α β : ℝ≥0 → ℂ) (s t : ℝ≥0) :
    InteractingSLE.fillH (Restart.prefixSet α s β t) = InteractingSLE.fillH (Restart.prefixSet β t α s) := by
  unfold Restart.prefixSet
  rw [Set.union_comm]

/-! ### Injectivity of `a.η` and order-compatibility with `StrongMarkov.cl` on a simple stage -/

theorem life_pos_of_top {a : Stage} (hl : a.life = ⊤) : 0 < a.life := by
  rw [hl]
  exact ENNReal.zero_lt_top

theorem alive_of_life_top {a : Stage} (hl : a.life = ⊤) (s : ℝ≥0) : (s : ℝ≥0∞) < a.life := by
  rw [hl]
  exact ENNReal.coe_lt_top

theorem cl_strictMono_of_eta_inj {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (h0 : a.W 0 = 0) (hl : a.life = ⊤) :
    StrictMono (StrongMarkov.cl a) := by
  intro s₁ s₂ hlt
  refine lt_of_le_of_ne (StrongMarkov.cl_mono a hlt.le) fun heq => ?_
  have hconst : ∀ s ∈ Icc s₁ s₂, a.η s = a.η s₁ := fun s hs => by
    have hcs : StrongMarkov.cl a s = StrongMarkov.cl a s₁ :=
      le_antisymm (heq ▸ StrongMarkov.cl_mono a hs.2) (StrongMarkov.cl_mono a hs.1)
    have h1 := run_cl_eq_pt_eta hg hl s
    rw [hcs] at h1
    exact OnePoint.coe_injective (h1.symm.trans (run_cl_eq_pt_eta hg hl s₁))
  have hU : a.η '' Icc 0 s₂ = a.η '' Icc 0 s₁ := by
    refine subset_antisymm ?_ (image_mono (Icc_subset_Icc_right hlt.le))
    rintro z ⟨s, hs, rfl⟩
    by_cases hs1 : s ≤ s₁
    · exact ⟨s, ⟨hs.1, hs1⟩, rfl⟩
    · exact ⟨s₁, ⟨zero_le, le_rfl⟩, (hconst s ⟨le_of_not_ge hs1, hs.2⟩).symm⟩
  -- Equal prefixes have equal hulls, but the capacity of the hull at time `s` is `2 s`.
  let W := fun x : ℝ => a.W x.toNNReal
  have hWc : Continuous W := hW.comp continuous_real_toNNReal
  have hW0 : W 0 = 0 := by simpa only [W, Real.toNNReal_zero] using h0
  have hA := Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hg.1 (alive_of_life_top hl s₁)
  have hB := Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hg.1 (alive_of_life_top hl s₂)
  have he : (⟨QuantumZipper.fwdHull W s₁, isHPHull_fwdHull hWc s₁.coe_nonneg⟩ : HPHull) =
      ⟨QuantumZipper.fwdHull W s₂, isHPHull_fwdHull hWc s₂.coe_nonneg⟩ := by
    apply Subtype.ext
    change QuantumZipper.fwdHull W s₁ = QuantumZipper.fwdHull W s₂
    rw [hA, hB, hU]
  have hc := congrArg HPHull.hcap he
  rw [hcap_fwdHull hWc hW0 s₁.coe_nonneg, hcap_fwdHull hWc hW0 s₂.coe_nonneg] at hc
  exact hlt.ne (Subtype.ext (show (s₁ : ℝ) = s₂ by linarith only [hc]))

theorem eta_injective_of_simple {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (h0 : a.W 0 = 0) (hl : a.life = ⊤) (hsimp : a.path.Simple) :
    Function.Injective a.η := by
  intro s₁ s₂ heq
  have hcl_eq : StrongMarkov.cl a s₁ = StrongMarkov.cl a s₂ :=
    hsimp (StrongMarkov.cl_mem a s₁) (StrongMarkov.cl_mem a s₂)
      ((run_cl_eq_pt_eta hg hl s₁).trans ((congrArg pt heq).trans (run_cl_eq_pt_eta hg hl s₂).symm))
  exact (cl_strictMono_of_eta_inj hg hW h0 hl).injective hcl_eq

/-- On a simple interior stage with infinite lifetime, `a.η s ∈ H` for every `s > 0`. -/
theorem eta_mem_H_of_pos {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (h0 : a.W 0 = 0) (hl : a.life = ⊤) (hsimp : a.path.Simple) (hch : halfChord a.path)
    (hint : MapsTo a.path.run (Ioo 0 1) half) {s : ℝ≥0} (hs : 0 < s) :
    a.η s ∈ QuantumZipper.H := by
  have hcl_mem := StrongMarkov.cl_mem a s
  have hr := run_cl_eq_pt_eta hg hl s
  have hcl_lt1 : StrongMarkov.cl a s < 1 := by
    refine lt_of_le_of_ne hcl_mem.2 fun h1 => ?_
    rw [h1, show a.path.run 1 = a.path.finish from rfl, hch.2.1] at hr
    exact OnePoint.coe_ne_infty (a.η s) hr.symm
  have hcl_pos : 0 < StrongMarkov.cl a s :=
    (StrongMarkov.cl_mem a 0).1.trans_lt (cl_strictMono_of_eta_inj hg hW h0 hl hs)
  have hmem := hint ⟨hcl_pos, hcl_lt1⟩
  rw [hr] at hmem
  obtain ⟨z, hz, he⟩ := hmem
  exact (OnePoint.coe_injective he : z = a.η s) ▸ hz

/-! ### Cutting between the contacts -/

/-- At a time `t` when `b` is off `a`, the contacts of `a` with the past of `b` lie below the
contacts of `a` with the future of `b`, with a gap `(l, r)` between them. -/
theorem cut_between_contacts {a b : ℝ → Sph} (ha : Continuous a) (hb : Continuous b)
    (h0 : a 0 = b 0) (h1 : a 1 = b 1)
    (ho : ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, ∀ v' ∈ Icc (0 : ℝ) 1,
      a u = b v → a u' = b v' → v < v' → u < u')
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hoff : b t ∉ a '' Icc 0 1) :
    ∃ l r : ℝ, 0 ≤ l ∧ l < r ∧ r ≤ 1 ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) t, a u = b v → u ≤ l) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc t 1, a u = b v → r ≤ u) := by
  have hLc : IsCompact (Icc (0 : ℝ) 1 ∩ a ⁻¹' (b '' Icc 0 t)) :=
    isCompact_Icc.inter_right ((isCompact_Icc.image hb).isClosed.preimage ha)
  have hRc : IsCompact (Icc (0 : ℝ) 1 ∩ a ⁻¹' (b '' Icc t 1)) :=
    isCompact_Icc.inter_right ((isCompact_Icc.image hb).isClosed.preimage ha)
  obtain ⟨l, hl, hlmax⟩ := hLc.exists_isGreatest
    ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, ht.1.le⟩, h0.symm⟩
  obtain ⟨r, hr, hrmin⟩ := hRc.exists_isLeast
    ⟨1, ⟨zero_le_one, le_rfl⟩, 1, ⟨ht.2.le, le_rfl⟩, h1.symm⟩
  obtain ⟨v, hv, hvl⟩ := hl.2
  obtain ⟨v', hv', hvr⟩ := hr.2
  have hvt : v ≠ t := fun h => hoff ⟨l, hl.1, by rw [← h]; exact hvl.symm⟩
  have hvt' : v' ≠ t := fun h => hoff ⟨r, hr.1, by rw [← h]; exact hvr.symm⟩
  have hvv : v < v' := (lt_of_le_of_ne hv.2 hvt).trans (lt_of_le_of_ne hv'.1 hvt'.symm)
  have hlr : l < r := ho l hl.1 r hr.1 v ⟨hv.1, hv.2.trans ht.2.le⟩ v' ⟨ht.1.le.trans hv'.1, hv'.2⟩
    hvl.symm hvr.symm hvv
  exact ⟨l, r, hl.1.1, hlr, hr.1.2, fun u hu v hv h => hlmax ⟨hu, v, hv, h.symm⟩,
    fun u hu v hv h => hrmin ⟨hu, v, hv, h.symm⟩⟩

/-- Every open clock interval contains the clock value of a positive rational capacity time. -/
theorem exists_rat_time_cl_mem {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (h0 : a.W 0 = 0) (hl : a.life = ⊤) {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1) :
    ∃ (r : ℚ) (s : ℝ≥0), (r : ℝ).toNNReal = s ∧ 0 < (r : ℝ) ∧ StrongMarkov.cl a s ∈ Ioo p q := by
  obtain ⟨τ, -, hτ, -⟩ := N4_6LandingDensity.exists_alive_time_of_run hg hW h0 (life_pos_of_top hl)
    (t := (p + q) / 2) ⟨by linarith, by linarith⟩
  have hcont : Continuous fun x : ℝ => StrongMarkov.cl a x.toNNReal :=
    (StrongMarkov.continuous_cl a).comp continuous_real_toNNReal
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_Ioo.preimage hcont) (τ : ℝ) (by
    change StrongMarkov.cl a (τ : ℝ).toNNReal ∈ Ioo p q
    rw [Real.toNNReal_coe, hτ]
    exact ⟨by linarith, by linarith⟩)
  obtain ⟨r, h1, h2⟩ := exists_rat_btwn (show (τ : ℝ) < τ + ε by linarith)
  refine ⟨r, _, rfl, τ.coe_nonneg.trans_lt h1, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The start of an open tail inside `D` lies in the closure of `D`. -/
theorem mem_closure_of_tail_subset {η : ℝ≥0 → ℂ} (hη : Continuous η) {s : ℝ≥0} {D : Set ℂ}
    (h : η '' Ioi s ⊆ D) : η s ∈ closure D := by
  have hs : s ∈ closure (Ioi s) := by
    rw [closure_Ioi]
    exact mem_Ici.2 le_rfl
  exact closure_mono h (image_closure_subset_closure_image hη ⟨s, hs, rfl⟩)

/-- Given two simple interior generated stages `a, b` with infinite lifetime, monotonic contact
order on `(0, 1)`, and an excursion point `b.path.run v₀ ∉ a.path.trace` (`v₀ ∈ Ioo 0 1`),
there exist positive rational capacity times `(t₁, t₂) : ℚ × ℚ` satisfying `ActiveCapSep a b t₁ t₂`. -/
theorem exists_activeCapSep_of_excursion {a b : Stage}
    (hga : a.generated) (hWa : Continuous a.W) (h0a : a.W 0 = 0) (hla : a.life = ⊤)
    (hgb : b.generated) (hWb : Continuous b.W) (h0b : b.W 0 = 0) (hlb : b.life = ⊤)
    (hsa : a.path.Simple) (hcha : halfChord a.path) (hinta : MapsTo a.path.run (Ioo 0 1) half)
    (hsb : b.path.Simple) (hchb : halfChord b.path) (hintb : MapsTo b.path.run (Ioo 0 1) half)
    (hmono : ∀ u₁ ∈ Ioo (0 : ℝ) 1, ∀ u₂ ∈ Ioo (0 : ℝ) 1, ∀ v₁ ∈ Ioo (0 : ℝ) 1, ∀ v₂ ∈ Ioo (0 : ℝ) 1,
      a.path.run u₁ = b.path.run v₁ → a.path.run u₂ = b.path.run v₂ → (u₁ ≤ u₂ ↔ v₁ ≤ v₂))
    {v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (0 : ℝ) 1) (hv₀_off : b.path.run v₀ ∉ a.path.trace) :
    ∃ t : ℚ × ℚ, ActiveCapSep a b t.1 t.2 ∧ pt (b.η (t.2 : ℝ).toNNReal) ∉ a.path.trace := by
  have hca_run : Continuous a.path.run := N17_2Window.continuous_run a.path
  have hcb_run : Continuous b.path.run := N17_2Window.continuous_run b.path
  have hca : Continuous a.η := N2_5.continuous_eta_of_generated hga
  have hcb : Continuous b.η := N2_5.continuous_eta_of_generated hgb
  have hinj_a := eta_injective_of_simple hga hWa h0a hla hsa
  have hinj_b := eta_injective_of_simple hgb hWb h0b hlb hsb
  have h0ab : a.path.run 0 = b.path.run 0 := hcha.1.trans hchb.1.symm
  have h1ab : a.path.run 1 = b.path.run 1 := hcha.2.1.trans hchb.2.1.symm
  have h0I : (0 : ℝ) ∈ unitInterval := unitInterval.zero_mem
  have h1I : (1 : ℝ) ∈ unitInterval := unitInterval.one_mem
  -- The contact order extends to the closed interval, because the curves are simple.
  have ho : ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, ∀ v' ∈ Icc (0 : ℝ) 1,
      a.path.run u = b.path.run v → a.path.run u' = b.path.run v' → v < v' → u < u' := by
    intro u hu u' hu' v hv v' hv' he he' hvv
    have hv0' : v' ≠ 0 := (hv.1.trans_lt hvv).ne'
    have hv1 : v ≠ 1 := (hvv.trans_le hv'.2).ne
    have hu0' : u' ≠ 0 := fun h => hv0' (hsb hv' h0I (he'.symm.trans (by rw [h]; exact h0ab)))
    have hu1 : u ≠ 1 := fun h => hv1 (hsb hv h1I (he.symm.trans (by rw [h]; exact h1ab)))
    have hu'pos : 0 < u' := lt_of_le_of_ne hu'.1 hu0'.symm
    have hult : u < 1 := lt_of_le_of_ne hu.2 hu1
    by_cases hu0 : u = 0
    · rw [hu0]
      exact hu'pos
    by_cases hu1' : u' = 1
    · rw [hu1']
      exact hult
    have hv0 : v ≠ 0 := fun h => hu0 (hsa hu h0I (he.trans (by rw [h]; exact h0ab.symm)))
    have hv1' : v' ≠ 1 := fun h => hu1' (hsa hu' h1I (he'.trans (by rw [h]; exact h1ab.symm)))
    by_contra hge
    exact absurd ((hmono u' ⟨hu'pos, lt_of_le_of_ne hu'.2 hu1'⟩ u ⟨lt_of_le_of_ne hu.1 (Ne.symm hu0), hult⟩
      v' ⟨hv.1.trans_lt hvv, lt_of_le_of_ne hv'.2 hv1'⟩ v ⟨lt_of_le_of_ne hv.1 hv0.symm, hvv.trans_le hv'.2⟩
      he' he).1 (not_lt.1 hge)) (not_le.2 hvv)
  -- The time of `b`: a rational capacity time close to `v₀`, still off the trace of `a`.
  have hopen : IsOpen (b.path.run ⁻¹' (a.path.trace)ᶜ) :=
    (N4_1.isCompact_trace a.path).isClosed.isOpen_compl.preimage hcb_run
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen v₀ hv₀_off
  obtain ⟨q₂, s₂, hr₂, hq₂, hcl₂⟩ := exists_rat_time_cl_mem hgb hWb h0b hlb
    (p := max 0 (v₀ - ε)) (q := min 1 (v₀ + ε)) (le_max_left _ _)
    (max_lt (lt_min one_pos (by linarith [hv₀.1])) (lt_min (by linarith [hv₀.2]) (by linarith)))
    (min_le_left _ _)
  have ht : StrongMarkov.cl b s₂ ∈ Ioo (0 : ℝ) 1 :=
    ⟨(le_max_left _ _).trans_lt hcl₂.1, hcl₂.2.trans_le (min_le_left _ _)⟩
  have hoff : b.path.run (StrongMarkov.cl b s₂) ∉ a.path.trace := by
    have h1 : v₀ - ε < StrongMarkov.cl b s₂ := (le_max_right _ _).trans_lt hcl₂.1
    have h2 : StrongMarkov.cl b s₂ < v₀ + ε := hcl₂.2.trans_le (min_le_right _ _)
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  -- The time of `a`: a rational capacity time in the gap between past and future contacts.
  obtain ⟨l, r, hl0, hlr, hr1, hpast, hfut⟩ :=
    cut_between_contacts hca_run hcb_run h0ab h1ab ho ht hoff
  obtain ⟨q₁, s₁, hr₁, hq₁, hcl₁⟩ := exists_rat_time_cl_mem hga hWa h0a hla hl0 hlr hr1
  have hs₁ : 0 < s₁ := hr₁ ▸ Real.toNNReal_pos.2 hq₁
  have hs₂ : 0 < s₂ := hr₂ ▸ Real.toNNReal_pos.2 hq₂
  have hcontact : ∀ s u : ℝ≥0, a.η s = b.η u →
      a.path.run (StrongMarkov.cl a s) = b.path.run (StrongMarkov.cl b u) := fun s u h =>
    (run_cl_eq_pt_eta hga hla s).trans ((congrArg pt h).trans (run_cl_eq_pt_eta hgb hlb u).symm)
  have hlate : ∀ s u : ℝ≥0, s₁ ≤ s → u ≤ s₂ → a.η s ≠ b.η u := fun s u hs hu h => by
    have h1 := hpast _ (StrongMarkov.cl_mem a s) _
      ⟨(StrongMarkov.cl_mem b u).1, StrongMarkov.cl_mono b hu⟩ (hcontact s u h)
    exact absurd (hcl₁.1.trans_le (StrongMarkov.cl_mono a hs)) (not_lt.2 h1)
  have hearly : ∀ s u : ℝ≥0, s ≤ s₁ → s₂ ≤ u → a.η s ≠ b.η u := fun s u hs hu h => by
    have h1 := hfut _ (StrongMarkov.cl_mem a s) _
      ⟨StrongMarkov.cl_mono b hu, (StrongMarkov.cl_mem b u).2⟩ (hcontact s u h)
    exact absurd ((StrongMarkov.cl_mono a hs).trans_lt hcl₁.2) (not_lt.2 h1)
  -- Both open tails avoid both prefixes, so each one lies in the active domain.
  have hact_a : a.η '' Ioi s₁ ⊆ activeDomain a.η s₁ b.η s₂ := by
    refine subset_unboundedPart_of_preconnected ?_ (isPreconnected_Ioi.image _ hca.continuousOn)
      (not_isBounded_eta_Ioi hga hla s₁)
    rintro z ⟨s, hs, rfl⟩
    refine ⟨eta_mem_H_of_pos hga hWa h0a hla hsa hcha hinta (hs₁.trans hs), ?_⟩
    rintro (⟨s', hs', h⟩ | ⟨u, hu, h⟩)
    · exact (hs'.2.trans_lt hs).ne (hinj_a h)
    · exact hlate s u (mem_Ioi.1 hs).le hu.2 h.symm
  have hact_b : b.η '' Ioi s₂ ⊆ activeDomain a.η s₁ b.η s₂ := by
    refine subset_unboundedPart_of_preconnected ?_ (isPreconnected_Ioi.image _ hcb.continuousOn)
      (not_isBounded_eta_Ioi hgb hlb s₂)
    rintro z ⟨u, hu, rfl⟩
    refine ⟨eta_mem_H_of_pos hgb hWb h0b hlb hsb hchb hintb (hs₂.trans hu), ?_⟩
    rintro (⟨s, hs, h⟩ | ⟨u', hu', h⟩)
    · exact hearly s u hs.2 (mem_Ioi.1 hu).le h
    · exact (hu'.2.trans_lt hu).ne (hinj_b h)
  refine ⟨(q₁, q₂), ?_⟩
  unfold ActiveCapSep
  dsimp only
  rw [hr₁, hr₂]
  refine ⟨⟨hq₁, hq₂, eta_mem_H_of_pos hga hWa h0a hla hsa hcha hinta hs₁,
    eta_mem_H_of_pos hgb hWb h0b hlb hsb hchb hintb hs₂, ?_, ?_,
    mem_closure_of_tail_subset hca hact_a, mem_closure_of_tail_subset hcb hact_b⟩, ?_⟩
  · rintro ⟨u, hu, h⟩
    exact hlate s₁ u le_rfl hu.2 h.symm
  · rintro ⟨s, hs, h⟩
    exact hearly s s₂ hs.2 le_rfl h
  · rw [← run_cl_eq_pt_eta hgb hlb s₂]
    exact hoff

/-! ### Simultaneous two-tip conformal chart from `ActiveCapSep` via `Supp7.exists_retChart` -/

/-- For ANY simple generated stages `(a, b)` with `ActiveCapSep a b t₁ t₂`, invoking
`Supp7.exists_retChart` on BOTH tips yields the canonical mapping-out function
`φ = ConformalImage.mapOut (InteractingSLE.fillH (Restart.prefixSet a.η s₁ b.η s₂))`,
its continuous inverse `ψ : Hbar → closure activeDomain`, canonical derivative lift `lift`,
and DISTINCT real boundary coordinates `u₁ ≠ u₂` mapping to the two active tips! -/
theorem exists_twoSlit_retChart_both {a b : Stage} {t₁ t₂ : ℚ}
    (hga : a.generated) (hWa : Continuous a.W) (h0a : a.W 0 = 0) (hla : a.life = ⊤)
    (hgb : b.generated) (hWb : Continuous b.W) (h0b : b.W 0 = 0) (hlb : b.life = ⊤)
    (hsa : a.path.Simple) (hsb : b.path.Simple)
    (hsep : ActiveCapSep a b t₁ t₂) :
    let s₁ := (t₁ : ℝ).toNNReal
    let s₂ := (t₂ : ℝ).toNNReal
    let D := activeDomain a.η s₁ b.η s₂
    let g := ConformalImage.mapOut (InteractingSLE.fillH (Restart.prefixSet a.η s₁ b.η s₂))
    ∃ (u₁ u₂ : ℝ) (ψ : ℂ → ℂ) (lift : ℂ → ℝ),
      u₁ ≠ u₂ ∧
      Tendsto g (𝓝[D] (a.η s₁)) (𝓝 (u₁ : ℂ)) ∧
      Tendsto g (𝓝[D] (b.η s₂)) (𝓝 (u₂ : ℂ)) ∧
      ContinuousOn ψ QuantumZipper.Hbar ∧
      BijOn ψ QuantumZipper.H D ∧
      (∀ w ∈ QuantumZipper.H, g (ψ w) = w) ∧
      (∀ z ∈ D, ψ (g z) = z) ∧
      (∀ w ∉ QuantumZipper.H, ψ w ∉ D) ∧
      ψ (u₁ : ℂ) = a.η s₁ ∧
      ψ (u₂ : ℂ) = b.η s₂ ∧
      ContinuousOn lift D ∧
      (∀ z ∈ D, deriv g z = (‖deriv g z‖ : ℂ) * Complex.exp (Complex.I * (lift z : ℂ))) := by
  intro s₁ s₂ D g
  obtain ⟨ht₁, ht₂, haH, hbH, ha_off, hb_off, ha_cl, hb_cl⟩ := hsep
  have hca : Continuous a.η := N2_5.continuous_eta_of_generated hga
  have hcb : Continuous b.η := N2_5.continuous_eta_of_generated hgb
  have h0a_eta : a.η 0 = 0 := hga.1.1
  have h0b_eta : b.η 0 = 0 := hgb.1.1
  have h0a_im : (a.η 0).im = 0 := by rw [h0a_eta]; rfl
  have h0b_im : (b.η 0).im = 0 := by rw [h0b_eta]; rfl
  have hHa : MapsTo a.η (Icc 0 s₁) QuantumZipper.Hbar := fun t _ =>
    hga.2.1 t (alive_of_life_top hla t).le
  have hHb : MapsTo b.η (Icc 0 s₂) QuantumZipper.Hbar := fun t _ =>
    hgb.2.1 t (alive_of_life_top hlb t).le
  have hne_b : ∀ t < s₂, b.η t ≠ b.η s₂ := fun t ht heq =>
    ht.ne (eta_injective_of_simple hgb hWb h0b hlb hsb heq)
  have hne_a : ∀ t < s₁, a.η t ≠ a.η s₁ := fun t ht heq =>
    ht.ne (eta_injective_of_simple hga hWa h0a hla hsa heq)
  -- Invoke `Supp7.exists_retChart` for tip 2 (`b.η s₂`) AND tip 1 (`a.η s₁`, by symmetry)!
  obtain ⟨u₂, hu₂_lim, hcharts₂⟩ := Supp7.exists_retChart hca.continuousOn hcb.continuousOn
    hHa hHb h0a_im h0b_im hbH hb_off hne_b hb_cl
  obtain ⟨u₁, hu₁_lim', hcharts₁⟩ := Supp7.exists_retChart hcb.continuousOn hca.continuousOn
    hHb hHa h0b_im h0a_im haH ha_off hne_a (by rwa [activeDomain_comm])
  have hu₁_lim : Tendsto g (𝓝[D] (a.η s₁)) (𝓝 (u₁ : ℂ)) := by
    simpa only [g, D, activeDomain_comm, fillH_prefixSet_comm] using hu₁_lim'
  -- Canonical continuous derivative argument lift from `isCanonicalDerivLog_canonDerivLog`.
  have hB := InteractingSLE.RLC.G8Det.isHPHull_jointHull hca hcb h0a_eta h0b_eta s₁ s₂
  have hlog : InteractingSLE.Restart.IsCanonicalDerivLog
      (InteractingSLE.fillH (Restart.prefixSet a.η s₁ b.η s₂)) g
      (InteractingSLE.Restart.canonDerivLog
        (InteractingSLE.fillH (Restart.prefixSet a.η s₁ b.η s₂))) :=
    InteractingSLE.Restart.isCanonicalDerivLog_canonDerivLog hB
  have hdom_eq : D = QuantumZipper.H \ InteractingSLE.fillH (Restart.prefixSet a.η s₁ b.η s₂) :=
    Supp7.activeDomain_eq_H_diff_fillH
      ((isCompact_Icc.image hca).union (isCompact_Icc.image hcb)).isClosed
  let lift : ℂ → ℝ := fun z => (InteractingSLE.Restart.canonDerivLog (InteractingSLE.fillH (Restart.prefixSet a.η s₁ b.η s₂)) z).im
  have hlift_cont : ContinuousOn lift D := by
    rw [hdom_eq]
    exact Complex.continuous_im.comp_continuousOn hlog.1.1.continuousOn
  have hlift_g : ∀ z ∈ D, deriv g z = (‖deriv g z‖ : ℂ) * Complex.exp (Complex.I * (lift z : ℂ)) := by
    intro z hz
    rw [hdom_eq] at hz
    have h := hlog.1.2 z hz
    exact h.symm.trans ((InteractingSLE.Restart.exp_eq_norm_mul_exp_im _).trans
      (congrArg (fun c : ℂ => (‖c‖ : ℂ) * Complex.exp (Complex.I * (lift z : ℂ))) h))
  obtain ⟨ψ₂, hC₂⟩ := hcharts₂ lift hlift_cont fun z hz => by
    rw [deriv_sub_const]; exact hlift_g z hz
  obtain ⟨ψ₁, hC₁⟩ := hcharts₁ lift (by rwa [activeDomain_comm]) fun z hz => by
    have hzD : z ∈ D := by rwa [activeDomain_comm] at hz
    rw [fillH_prefixSet_comm, deriv_sub_const]
    exact hlift_g z hzD
  -- Shift `ψ₂` to hydrodynamic coordinates: `ψ w := ψ₂ (w - u₂)`.
  let ψ : ℂ → ℂ := fun w => ψ₂ (w - (u₂ : ℂ))
  have hsubH : ∀ w ∈ QuantumZipper.H, w - (u₂ : ℂ) ∈ QuantumZipper.H := fun w hw =>
    Restart.sub_ofReal_mem_H hw u₂
  have hψ_cont : ContinuousOn ψ QuantumZipper.Hbar :=
    hC₂.continuousOn_inv.comp (continuous_id.sub continuous_const).continuousOn fun w hw => by
      change 0 ≤ (w - (u₂ : ℂ)).im
      change 0 ≤ w.im at hw
      simpa only [sub_im, ofReal_im, sub_zero] using hw
  have hψ_bij : BijOn ψ QuantumZipper.H D := by
    refine ⟨fun w hw => (hC₂.bijOn h0b_im).mapsTo (hsubH w hw),
      fun w₁ hw₁ w₂ hw₂ heq => sub_left_injective ((hC₂.bijOn h0b_im).injOn (hsubH w₁ hw₁) (hsubH w₂ hw₂) heq),
      fun z hz => ?_⟩
    obtain ⟨w, hw, hwz⟩ := (hC₂.bijOn h0b_im).surjOn hz
    refine ⟨w + (u₂ : ℂ), ?_, by simp [ψ, hwz]⟩
    have hw' : 0 < w.im := hw
    change 0 < (w + (u₂ : ℂ)).im
    simpa using hw'
  have hg_ψ : ∀ w ∈ QuantumZipper.H, g (ψ w) = w := fun w hw => by
    have h1 := hC₂.fwd_inv (w - (u₂ : ℂ)) (hsubH w hw)
    exact sub_left_injective h1
  have hψ_g : ∀ z ∈ D, ψ (g z) = z := fun z hz => by
    exact hC₂.inv_fwd (by rwa [Supp7.activeDomain_retPath h0b_im])
  have hψ_not : ∀ w ∉ QuantumZipper.H, ψ w ∉ D := fun w hw => by
    have hnot : w - (u₂ : ℂ) ∉ QuantumZipper.H := fun h => hw (by
      change 0 < (w - (u₂ : ℂ)).im at h
      change 0 < w.im
      simpa using h)
    exact hC₂.inv_notMem h0b_im _ hnot
  have hψ_u₂ : ψ (u₂ : ℂ) = b.η s₂ := by
    simp only [ψ, sub_self]
    exact hC₂.inv_zero h0b_im
  -- Also `ψ` agrees with `fun w => ψ₁ (w - u₁)` on `H`, hence by continuity on `Hbar`, so `ψ u₁ = a.η s₁`!
  have hψ_eq_ψ₁_H : EqOn ψ (fun w => ψ₁ (w - (u₁ : ℂ))) QuantumZipper.H := fun w hw => by
    have h1 : ψ₁ (w - (u₁ : ℂ)) ∈ D := by
      have := (hC₁.bijOn h0a_im).mapsTo (Restart.sub_ofReal_mem_H hw u₁)
      rwa [activeDomain_comm] at this
    have hg1 : g (ψ₁ (w - (u₁ : ℂ))) = w := by
      have h2 := hC₁.fwd_inv (w - (u₁ : ℂ)) (Restart.sub_ofReal_mem_H hw u₁)
      rw [fillH_prefixSet_comm] at h2
      exact sub_left_injective h2
    exact (congrArg ψ hg1).symm.trans (hψ_g _ h1)
  have hψ₁_cont : ContinuousOn (fun w => ψ₁ (w - (u₁ : ℂ))) QuantumZipper.Hbar :=
    hC₁.continuousOn_inv.comp (continuous_id.sub continuous_const).continuousOn fun w hw => by
      change 0 ≤ (w - (u₁ : ℂ)).im
      change 0 ≤ w.im at hw
      simpa only [sub_im, ofReal_im, sub_zero] using hw
  have hψ_u₁ : ψ (u₁ : ℂ) = a.η s₁ := by
    have hu₁_bar : (u₁ : ℂ) ∈ QuantumZipper.Hbar := by
      change 0 ≤ ((u₁ : ℂ)).im; simp
    have hne : (𝓝[QuantumZipper.H] (u₁ : ℂ)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, QuantumZipper.CA.Car.closure_H_eq_Hbar]
      exact hu₁_bar
    have hl1 : Tendsto ψ (𝓝[QuantumZipper.H] (u₁ : ℂ)) (𝓝 (ψ (u₁ : ℂ))) :=
      (hψ_cont _ hu₁_bar).mono QuantumZipper.H_subset_Hbar
    have hl2 : Tendsto (fun w => ψ₁ (w - (u₁ : ℂ))) (𝓝[QuantumZipper.H] (u₁ : ℂ)) (𝓝 (ψ₁ 0)) := by
      have h0 : ψ₁ ((u₁ : ℂ) - (u₁ : ℂ)) = ψ₁ 0 := by rw [sub_self]
      rw [← h0]
      exact (hψ₁_cont _ hu₁_bar).mono QuantumZipper.H_subset_Hbar
    have heq := tendsto_nhds_unique (hl1.congr' (eventually_mem_nhdsWithin.mono hψ_eq_ψ₁_H)) hl2
    exact heq.trans (hC₁.inv_zero h0a_im)
  -- Since `a.η s₁ ≠ b.η s₂` (as `a.η s₁ ∉ b.η '' Icc 0 s₂`), we get `u₁ ≠ u₂`!
  have hu12 : u₁ ≠ u₂ := fun heq => by
    have : a.η s₁ = b.η s₂ := hψ_u₁.symm.trans ((congrArg (fun r : ℝ => ψ (r : ℂ)) heq).trans hψ_u₂)
    exact ha_off ⟨s₂, ⟨zero_le, le_rfl⟩, this.symm⟩
  exact ⟨u₁, u₂, ψ, lift, hu12, hu₁_lim, hu₂_lim, hψ_cont, hψ_bij, hg_ψ, hψ_g, hψ_not,
    hψ_u₁, hψ_u₂, hlift_cont, hlift_g⟩

end IGBlueprint.Lib.N27_4
